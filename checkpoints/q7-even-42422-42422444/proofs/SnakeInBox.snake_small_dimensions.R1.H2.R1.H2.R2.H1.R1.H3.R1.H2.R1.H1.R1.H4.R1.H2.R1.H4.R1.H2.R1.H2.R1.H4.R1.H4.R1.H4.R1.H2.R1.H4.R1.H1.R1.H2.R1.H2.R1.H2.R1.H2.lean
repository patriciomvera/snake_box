import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s18292 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 90170759266330) (lf 2113540) (lf 2113540)) (node (lf 131403519221927) (lf 1126034060818202698) (lf 131403519221927) (lf 131403519221927)) (lf 14430036119) (lf 3195211)) (node (node (lf 7527046280383705464964) (lf 738668413341253640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12282290327) (lf 14967038111) (lf 7379382255796850196496)) (node (node (lf 963870386017198226) (lf 909817294212382734) (lf 963870386017198226) (lf 963870386017198226)) (lf 1564861) (lf 16846315731) (lf 9371927859933582409756)) (node (node (lf 1319071) (lf 1125990077131866138) (lf 1319071) (lf 1319071)) (lf 61029271330891) (lf 2105597) (lf 9372026973210245202010))) (node (node (node (lf 11074084997) (lf 108862658060358) (lf 11074084997) (lf 11074084997)) (lf 7583703057) (lf 16711884953) (lf 3375457)) (node (node (lf 927837191354310794) (lf 909817293809729544) (lf 927837191354310794) (lf 927837191354310794)) (lf 1531963) (lf 1777873) (lf 7896107262643771342864)) (node (node (lf 50031738740763) (lf 134150485098516) (lf 50031738740763) (lf 50031738740763)) (lf 1630403) (lf 139654621708470) (lf 9298140884738121613342)) (node (node (lf 100617059377319) (lf 945847192219435046) (lf 100617059377319) (lf 100617059377319)) (lf 8781650092566125297862) (lf 3482023) (lf 88520081440780))) (node (node (node (lf 756688309946753156) (lf 909824992068845618) (lf 756688309946753156) (lf 756688309946753156)) (lf 837769598330101906) (lf 138003407855771) (lf 3408249)) (node (node (lf 12013723795) (lf 693631310173995020) (lf 12013723795) (lf 12013723795)) (lf 16845856923) (lf 16980517037) (lf 7379535382582227583000)) (node (node (lf 8043618172539944263826) (lf 909835981346619412) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 117661167575234) (lf 1702428837122097210) (lf 7379508373079091216430)) (node (node (lf 11342749833) (lf 1071967772995338314) (lf 11342749833) (lf 11342749833)) (lf 14027432137) (lf 3424537) (lf 88520215658510))) (node (node (node (lf 15944059559941) (lf 1157555959674814538) (lf 15944059559941) (lf 15944059559941)) (lf 1499191) (lf 16980353243) (lf 981891930814890000)) (node (node (lf 30238650343447) (lf 1125990076192342028) (lf 30238650343447) (lf 30238650343447)) (lf 4228341807) (lf 131957436039342) (lf 7379481341585722294300)) (node (node (lf 86441664369572614550798350) (lf 7453232285785140805654) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 981897982089117834) (lf 139105067049149) (lf 9371873833230728282170)) (node (node (lf 12684992677) (lf 1098989370893484070) (lf 12684992677) (lf 12684992677)) (lf 120960776315090) (lf 3227955) (lf 17248321556)))) (node (node (node (node (lf 1204363) (lf 909815645750247450) (lf 1204363) (lf 1204363)) (lf 16040452263) (lf 5973385289) (lf 3342667)) (node (node (lf 1171471) (lf 693629111150739464) (lf 1171471) (lf 1171471)) (lf 8120639529) (lf 778329) (lf 6862891436130552741904)) (node (node (lf 84628054252200188107210772) (lf 1125990076326559758) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 2105535) (lf 1135043461982863540) (lf 6862963501421172195358)) (node (node (lf 99517413531813) (lf 1098969578878582810) (lf 99517413531813) (lf 99517413531813)) (lf 114912858300615) (lf 3187075) (lf 9372081032898448162936))) (node (node (node (lf 22541666230281) (lf 115459727441953) (lf 22541666230281) (lf 22541666230281)) (lf 16174686383) (lf 67626341195803) (lf 3490145)) (node (node (lf 26939175854089) (lf 1125990075923906568) (lf 26939175854089) (lf 26939175854089)) (lf 138001394393267) (lf 1712289) (lf 9372080975723843518480)) (node (node (lf 1270064576834289691) (lf 91270471270420) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 696393) (lf 1693423836756377656) (lf 7379508369780556333096)) (node (node (lf 12215238823) (lf 891810593760657458) (lf 12215238823) (lf 12215238823)) (lf 8781650092566125265038) (lf 3211529) (lf 725164211797442572))) (node (node (node (lf 900812294652559497) (lf 141303620190258) (lf 900812294652559497) (lf 900812294652559497)) (lf 1482805) (lf 9224371956933029675162) (lf 3506553)) (node (node (lf 14161436819) (lf 909804095509004300) (lf 14161436819) (lf 14161436819)) (lf 8389107765) (lf 16913399980) (lf 8043699234030272217112)) (node (node (lf 1286173) (lf 134154512121876) (lf 1286173) (lf 1286173)) (lf 14027399367) (lf 140204578660539) (lf 7822320306140008218676)) (node (node (lf 12550791341) (lf 134154512793682) (lf 12550791341) (lf 12550791341)) (lf 185823237144659) (lf 3391773) (lf 90170759168014))) (node (node (node (lf 42334217805837) (lf 1157555960211685458) (lf 42334217805837) (lf 42334217805837)) (lf 12416639155) (lf 14832803997) (lf 981891931620196380)) (node (node (lf 1252047979033067543) (lf 9224119711366920847372) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 12819325103) (lf 13577380161132323012656) (lf 7379517370382741323804)) (node (node (lf 122606218076303) (lf 9224119716864478986262) (lf 122606218076303) (lf 122606218076303)) (lf 114912724082829) (lf 17114816751) (lf 9372026955618059157562)) (node (node (lf 1548461) (lf 9224317884044176670758) (lf 1548461) (lf 1548461)) (lf 52232641470487) (lf 3359031) (lf 111061479538708)))) (node (node (node (node (lf 1089541) (lf 1071945232335880218) (lf 1089541) (lf 1089541)) (lf 131404458746023) (lf 14564384981) (lf 3227987)) (node (node (lf 1216014782356914191) (lf 945830694041583624) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 12416639129) (lf 1827037) (lf 6346391609265000529936)) (node (node (lf 972865490711134344) (lf 8781397854696597929998) (lf 972865490711134344) (lf 972865490711134344)) (lf 2105533) (lf 17114800371) (lf 7822230222052832739358)) (node (node (lf 98967322140804) (lf 1098987171064889370) (lf 98967322140804) (lf 98967322140804)) (lf 122609439695047) (lf 3260675) (lf 141296371138568))) (node (node (node (lf 84122371432581) (lf 801732003941990438) (lf 84122371432581) (lf 84122371432581)) (lf 1466419) (lf 67626072629275) (lf 3285391)) (node (node (lf 97316511015053) (lf 1098969577670623240) (lf 97316511015053) (lf 97316511015053)) (lf 12819325107) (lf 16712081577) (lf 7822122132363240767512)) (node (node (lf 120407060603027) (lf 115459727441940) (lf 120407060603027) (lf 120407060603027)) (lf 696325) (lf 16712114361) (lf 7822320299542938452008)) (node (node (lf 11342766245) (lf 134152365310002) (lf 11342766245) (lf 11342766245)) (lf 5436448785) (lf 3244303) (lf 801729253753634828))) (node (node (node (lf 13624254603) (lf 945864784204152902) (lf 13624254603) (lf 13624254603)) (lf 103915996995749) (lf 6241869909) (lf 3277179)) (node (node (lf 29138736029701) (lf 738672811656265740) (lf 29138736029701) (lf 29138736029701)) (lf 12685107381) (lf 69826572574799) (lf 6862900449926877265948)) (node (node (lf 103914386186381) (lf 801730903692165142) (lf 103914386186381) (lf 103914386186381)) (lf 1663051) (lf 1144052310303523002) (lf 9371900852629469298742)) (node (node (lf 12483674284) (lf 137455329378426) (lf 12483674284) (lf 12483674284)) (lf 8929188018558074372242) (lf 3490079) (lf 909815644944941070))) (node (node (node (lf 95117487743109) (lf 141303620681838) (lf 95117487743109) (lf 95117487743109)) (lf 105015642841239) (lf 6376087583) (lf 981891933633462330)) (node (node (lf 118207768879251) (lf 1098989369148653580) (lf 118207768879251) (lf 118207768879251)) (lf 12819292319) (lf 1974449) (lf 8855274910680699322396)) (node (node (lf 8191210140627843104918) (lf 1098993767866318870) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14027432077) (lf 17114718399) (lf 8043708269816829296716)) (node (node (lf 12684992677) (lf 1098987172675502130) (lf 12684992677) (lf 12684992677)) (lf 14564384967) (lf 3440961) (lf 90170759233558)))) (node (node (node (node (lf 1409392645) (lf 91270472278054) (lf 1409392645) (lf 1409392645)) (lf 3288719377) (lf 14564368585) (lf 3359063)) (node (node (lf 113811198828687) (lf 6125012661583527231496) (lf 113811198828687) (lf 113811198828687)) (lf 12416524441) (lf 1826977) (lf 7600770206279531741200)) (node (node (lf 1269787) (lf 1098989369282871310) (lf 1269787) (lf 1269787)) (lf 1450145) (lf 17114751159) (lf 9297996769550045495326)) (node (node (lf 1324087980348211239) (lf 1126034057596977178) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 131405532717199) (lf 3326211) (lf 134151224229896))) (node (node (node (lf 92919001391241) (lf 141303620091942) (lf 92919001391241) (lf 92919001391241)) (lf 168229171789875) (lf 138003542139035) (lf 3457393)) (node (node (lf 7674638256168252850316) (lf 1098989368880218120) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 138001528610971) (lf 16107765928) (lf 7527046284777389129752)) (node (node (lf 120409073901723) (lf 891803990382395412) (lf 120409073901723) (lf 120409073901723)) (lf 179226167279687) (lf 69827377979483) (lf 7822320301741961707564)) (node (node (lf 97318121808009) (lf 1071965573972082758) (lf 97318121808009) (lf 97318121808009)) (lf 14027448525) (lf 3277077) (lf 1157540562351046668))) (node (node (node (lf 1269899) (lf 141303620354118) (lf 1269899) (lf 1269899)) (lf 134702859460773) (lf 6241755165) (lf 3416479)) (node (node (lf 10182836931263069331460) (lf 909817294078165004) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 12685058221) (lf 1648386740299874350) (lf 9371657643955939688476)) (node (node (lf 990895282853224588) (lf 1071946881334886422) (lf 990895282853224588) (lf 990895282853224588)) (lf 181425459019851) (lf 1711438235534327868) (lf 8043699252721969889338)) (node (node (lf 1417261) (lf 7748524314949199642662) (lf 1417261) (lf 1417261)) (lf 48933972369429) (lf 3260711) (lf 1157562552718147598))) (node (node (node (lf 112711552868493) (lf 630578715964833800) (lf 112711552868493) (lf 112711552868493)) (lf 12282388631) (lf 17114587355) (lf 1080983770423492698)) (node (node (lf 118208171532435) (lf 738672811790483470) (lf 118208171532435) (lf 118208171532435)) (lf 17114325151) (lf 16443662515) (lf 7822320292945868685340)) (node (node (lf 270367) (lf 909817295017689114) (lf 270367) (lf 270367)) (lf 61028331806795) (lf 1056893) (lf 9372026969911710318676)) (node (node (lf 61026049777679) (lf 1098989373040967750) (lf 61026049777679) (lf 61026049777679)) (lf 118211661586583) (lf 3227975) (lf 945844442500841494))))) (node (node (node (node (node (lf 1138821) (lf 747686059164614682) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 1126034061355073618) (lf 131403519221903) (lf 131403519221903)) (lf 8191327264458147414166) (lf 3244363)) (node (node (lf 7527046286980976582794) (lf 6124958618387998687240) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 7010591510958326464662) (lf 17114587343) (lf 7526956208386795044880)) (node (node (lf 963870386419851410) (lf 945846091231412238) (lf 963870386419851410) (lf 963870386419851410)) (lf 1564857) (lf 16846315699) (lf 9372026939125384740892)) (node (node (lf 1319069) (lf 7305658335394219212826) (lf 1319069) (lf 1319069)) (lf 61028197556239) (lf 2105593) (lf 9372081016405773746266))) (node (node (node (lf 11074117765) (lf 111061680865313) (lf 11074117765) (lf 11074117765)) (lf 11879702701) (lf 1794139) (lf 3408225)) (node (node (lf 1187857) (lf 945846090828759048) (lf 1187857) (lf 1187857)) (lf 67623924949019) (lf 2105561) (lf 8043681215233716191248)) (node (node (lf 1270046982769180699) (lf 90170288455700) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1663171) (lf 136355683942582) (lf 9371927861033094037534)) (node (node (lf 100067236446375) (lf 1071947981786038310) (lf 100067236446375) (lf 100067236446375)) (lf 8191291231262545068174) (lf 3514795) (lf 141296639574028))) (node (node (node (lf 900803498022609028) (lf 1157536166854606898) (lf 900803498022609028) (lf 900803498022609028)) (lf 1089971177462849682) (lf 138003407790235) (lf 3424633)) (node (node (lf 14161207443) (lf 90169348882444) (lf 14161207443) (lf 14161207443)) (lf 9224227824150620029082) (lf 16174915757) (lf 8043618169236979400728)) (node (node (lf 8043618172539944263818) (lf 1126008766681628692) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 117661570228418) (lf 1702429936633724986) (lf 9372026949020989390894)) (node (node (lf 11879653513) (lf 134153975922762) (lf 11879653513) (lf 11879653513)) (lf 16174948557) (lf 3244315) (lf 141296773791758))) (node (node (node (lf 24740957921293) (lf 134153975898186) (lf 24740957921293) (lf 24740957921293)) (lf 30239992635415) (lf 14832853149) (lf 878288799225069596)) (node (node (lf 47830836387863) (lf 7305658327697637818380) (lf 47830836387863) (lf 47830836387863)) (lf 4228341791) (lf 1144046262788145326) (lf 7822203199355556839452)) (node (node (lf 86441664369572614550765582) (lf 7748380190965030502422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1679437) (lf 16980549821) (lf 8855419042361449857082)) (node (node (lf 11611185293) (lf 9224281855247157641254) (lf 11611185293) (lf 11611185293)) (lf 1098999269854716114) (lf 3277107) (lf 91270269943828)))) (node (node (node (node (lf 1597579) (lf 1157536165243994138) (lf 1597579) (lf 1597579)) (lf 12819226767) (lf 8120901717) (lf 3391821)) (node (node (lf 25840603766799) (lf 90169080446984) (lf 25840603766799) (lf 25840603766799)) (lf 8120639513) (lf 761937) (lf 7379400270195359711248)) (node (node (lf 84628054252200188107194376) (lf 7305658328797149446158) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1548473) (lf 1117027414004367540) (lf 7527046288075924013086)) (node (node (lf 99517145063557) (lf 9224119719063502241818) (lf 99517145063557) (lf 99517145063557)) (lf 114912858300559) (lf 3195139) (lf 725156514947497992))) (node (node (node (lf 40133852274697) (lf 115459728089170) (lf 40133852274697) (lf 40133852274697)) (lf 11879686313) (lf 67626072694859) (lf 3514795)) (node (node (lf 82209907429036952849072136) (lf 7305658325498614562824) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685107355) (lf 9445732885817342951584) (lf 6862891440528599253016)) (node (node (lf 87421711769747) (lf 97867541135380) (lf 87421711769747) (lf 87421711769747)) (lf 598021) (lf 1693423836756377656) (lf 7379517376979811090472)) (node (node (lf 1384489) (lf 909824992270172210) (lf 1384489) (lf 1384489)) (lf 8781650092016033906830) (lf 3178765) (lf 90170759151628))) (node (node (node (lf 9597722763) (lf 1125997774183022642) (lf 9597722763) (lf 9597722763)) (lf 33538661834773) (lf 9224371956933029609626) (lf 3187075)) (node (node (lf 945853788618670227) (lf 945832893064839180) (lf 945853788618670227) (lf 945853788618670227)) (lf 4094009373) (lf 16107798700) (lf 9372026936926361485336)) (node (node (lf 15944730714125) (lf 137455329034260) (lf 15944730714125) (lf 15944730714125)) (lf 14564270279) (lf 1144052860663513306) (lf 9372026952319524274228)) (node (node (lf 11745468555) (lf 1126015366570393682) (lf 11745468555) (lf 11745468555)) (lf 185823505580115) (lf 3490077) (lf 747686058359308302))) (node (node (node (lf 9887797112474236461060) (lf 134154512769106) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 101717107859607) (lf 16980353229) (lf 927848736225869854)) (node (node (lf 1252047979033116695) (lf 1098976175008923660) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 12819325087) (lf 1657395039200477232) (lf 9371765730346996776988)) (node (node (lf 105014031999119) (lf 1098976175680012310) (lf 105014031999119) (lf 105014031999119)) (lf 14832738507) (lf 17114816703) (lf 9372080998813587701818)) (node (node (lf 1417357) (lf 1099009162103078950) (lf 1417357) (lf 1417357)) (lf 47834326425623) (lf 3506491) (lf 16375881748)))) (node (node (node (node (lf 872488965) (lf 134151224377370) (lf 872488965) (lf 872488965)) (lf 131404458745999) (lf 14564384969) (lf 3277139)) (node (node (lf 1216014783430656015) (lf 134149545558024) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 16711622839) (lf 1827033) (lf 6862900443329807499280)) (node (node (lf 972878685320454294) (lf 1098969578073276430) (lf 972878685320454294) (lf 972878685320454294)) (lf 1515697) (lf 16712098007) (lf 7527109338470707314718)) (node (node (lf 98967590576260) (lf 7748542322750639390746) (lf 98967590576260) (lf 98967590576260)) (lf 131405532717255) (lf 3285391) (lf 90170759118856))) (node (node (node (lf 92918464454789) (lf 945847192018108454) (lf 92918464454789) (lf 92918464454789)) (lf 32439284441139) (lf 104576584825608357357895706) (lf 3342703)) (node (node (lf 114908697059465) (lf 9224119709167897591816) (lf 114908697059465) (lf 114908697059465)) (lf 138001528610995) (lf 16711753897) (lf 6862900447727854010392)) (node (node (lf 102814874558603) (lf 130852890460180) (lf 102814874558603) (lf 102814874558603)) (lf 1459212463857270788) (lf 2039993) (lf 9372026945722454507560)) (node (node (lf 101716168335497) (lf 1125997774384349234) (lf 101716168335497) (lf 101716168335497)) (lf 7583965257) (lf 3375377) (lf 891801246301208588))) (node (node (node (lf 10403045515) (lf 1157540566243360838) (lf 10403045515) (lf 10403045515)) (lf 134702859460787) (lf 6241869901) (lf 3342715)) (node (node (lf 46732801155093) (lf 6124994649384040972300) (lf 46732801155093) (lf 46732801155093)) (lf 12685107373) (lf 69826438094895) (lf 7379409283991684235292)) (node (node (lf 121506572230797) (lf 891802896239738902) (lf 121506572230797) (lf 121506572230797)) (lf 50033081294923) (lf 2072701) (lf 9372026953419035902006)) (node (node (lf 11678351498) (lf 7305712385186817523750) (lf 11678351498) (lf 11678351498)) (lf 8929206032956583854226) (lf 3162407) (lf 1157536164438687758))) (node (node (node (lf 112709673787525) (lf 1157562559160598638) (lf 112709673787525) (lf 112709673787525)) (lf 12819292339) (lf 6376054815) (lf 981897981551394894)) (node (node (lf 118208171548823) (lf 1098993767195230220) (lf 118208171548823) (lf 118208171548823)) (lf 17114325175) (lf 2007283) (lf 9150422815860589019164)) (node (node (lf 8191210140627843104910) (lf 1126034057328541718) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14832738445) (lf 9445881521099197104318) (lf 9372081008709192351820)) (node (node (lf 11611185293) (lf 1098989371698790450) (lf 11611185293) (lf 11611185293)) (lf 14564384919) (lf 3178821) (lf 141298251251734)))) (node (node (node (node (lf 106501) (lf 97867542044722) (lf 106501) (lf 106501)) (lf 3288702993) (lf 16711885013) (lf 3424599)) (node (node (lf 783713206245908618) (lf 7453178234893030866952) (lf 783713206245908618) (lf 783713206245908618)) (lf 16711622825) (lf 1810649) (lf 7379517363785671557136)) (node (node (lf 32437673631771) (lf 1126034056791670798) (lf 32437673631771) (lf 32437673631771)) (lf 2105521) (lf 16309215415) (lf 9371783745845017919518)) (node (node (lf 161631296618535) (lf 801732004143317030) (lf 161631296618535) (lf 161631296618535)) (lf 122609439662223) (lf 3350935) (lf 141303619846152))) (node (node (node (lf 110511187435657) (lf 1125991177113255974) (lf 110511187435657) (lf 110511187435657)) (lf 168229171806259) (lf 122610245001371) (lf 3482023)) (node (node (lf 7674638256168252850312) (lf 738668413609689100) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824091) (lf 16644636840) (lf 7379508360984463310872)) (node (node (lf 120409073868947) (lf 945847186716147732) (lf 120409073868947) (lf 120409073868947)) (lf 179226167328839) (lf 69827377979451) (lf 8043708252224643252268)) (node (node (lf 11879653541) (lf 134153707487302) (lf 11879653541) (lf 11879653541)) (lf 14027448521) (lf 3277079) (lf 134151224262668))) (node (node (node (lf 13624369291) (lf 1157562556476244038) (lf 13624369291) (lf 13624369291)) (lf 846777897163571364) (lf 8389369885) (lf 3473789)) (node (node (lf 10182981059645284720644) (lf 945846091097194508) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12685058205) (lf 140203907735759) (lf 7379454319987958022172)) (node (node (lf 1302559) (lf 134151425671190) (lf 1302559) (lf 1302559)) (lf 120410416455883) (lf 16980599029) (lf 9298077849736501100602)) (node (node (lf 11879686309) (lf 1098987171870195750) (lf 11879686309) (lf 11879686309)) (lf 51132995624981) (lf 3309863) (lf 88520752545812))) (node (node (node (lf 112711552966797) (lf 738667313829609480) (lf 112711552966797) (lf 112711552966797)) (lf 105015642742935) (lf 14967070879) (lf 1144034165206794330)) (node (node (lf 118209782210711) (lf 747687707626749966) (lf 118209782210711) (lf 118209782210711)) (lf 516145) (lf 2056435) (lf 8043699236229295472668)) (node (node (lf 270365) (lf 945846092036718618) (lf 270365) (lf 270365)) (lf 44535523106831) (lf 1056889) (lf 9372081013107238862932)) (node (node (lf 11879702695) (lf 9224281872839343685702) (lf 11879702695) (lf 11879702695)) (lf 14430134423) (lf 3260743) (lf 134151224344598))))) (node (node (node (node (node (lf 1204357) (lf 801729254693158938) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 5973401673) (lf 3260747)) (node (node (lf 7527046286980775231620) (lf 1098956383530893320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8120639543) (lf 14966972575) (lf 8043465042451602014224)) (node (node (lf 1253401) (lf 1071946880798015502) (lf 1253401) (lf 1253401)) (lf 1564849) (lf 16309182643) (lf 9372080982320913285148)) (node (node (lf 1319065) (lf 7453232287984164061210) (lf 1319065) (lf 1319065)) (lf 52232104501263) (lf 2105585) (lf 9372063014101892137072))) (node (node (node (lf 90169349832837) (lf 111061681578058) (lf 90169349832837) (lf 90169349832837)) (lf 11879702697) (lf 51133398212635) (lf 3440993)) (node (node (lf 9346855575561) (lf 1071946880395362312) (lf 9346855575561) (lf 9346855575561)) (lf 11585104751533025091610) (lf 1777825) (lf 8043708236831480463376)) (node (node (lf 1270064574955225115) (lf 909811792090447892) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1728707) (lf 139654621479094) (lf 9372026940224896368670)) (node (node (lf 11678318759) (lf 134151560003622) (lf 11678318759) (lf 11678318759)) (lf 8781587041621250719886) (lf 3383707) (lf 725162012774154252))) (node (node (node (lf 900812294115631236) (lf 945853789087875122) (lf 900812294115631236) (lf 900812294115631236)) (lf 1089973376486105234) (lf 9224371956933029675210) (lf 3449251)) (node (node (lf 12013756563) (lf 747674506507747340) (lf 12013756563) (lf 12013756563)) (lf 4094124077) (lf 16980222125) (lf 7822320290746845429784)) (node (node (lf 8043618171440365453450) (lf 134153975185428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1646665) (lf 139105067229371) (lf 9371765743541136310324)) (node (node (lf 12416524425) (lf 1126010968523882570) (lf 12416524425) (lf 12416524425)) (lf 16174948553) (lf 3277083) (lf 725162012908371982))) (node (node (node (lf 42333143965709) (lf 1126010968322555978) (lf 42333143965709) (lf 42333143965709)) (lf 93694038668630720082395158) (lf 14832804045) (lf 918841536836894748)) (node (node (lf 47832447049751) (lf 7748380185467472363532) (lf 47832447049751) (lf 47832447049751)) (lf 4228309023) (lf 139654017433774) (lf 7379508363183486566428)) (node (node (lf 87421577519247) (lf 8781397859094644441110) (lf 87421577519247) (lf 87421577519247)) (lf 5167996941) (lf 9445872513900345000124) (lf 9298140900131284402234)) (node (node (lf 1417381) (lf 8781596026274342125606) (lf 1417381) (lf 1417381)) (lf 134155184308437) (lf 3309875) (lf 97867339808788)))) (node (node (node (node (lf 1597587) (lf 945844442769276954) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 8120901705) (lf 3162451)) (node (node (lf 43432789811215) (lf 747672307484491784) (lf 43432789811215) (lf 43432789811215)) (lf 12416639157) (lf 729169) (lf 7600761199080276983824)) (node (node (lf 101715094462601) (lf 7453232281387094294542) (lf 101715094462601) (lf 101715094462601)) (lf 1548465) (lf 1135041812513849524) (lf 8043555122140730982430)) (node (node (lf 98967590600869) (lf 1098976175948447770) (lf 98967590600869) (lf 98967590600869)) (lf 131405666967751) (lf 3219847) (lf 1157502079175065608))) (node (node (node (lf 9740061028098951421956) (lf 16375906465) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 11879686289) (lf 50033349713947) (lf 3211631)) (node (node (lf 82209907429036952849055752) (lf 7748380183268449107976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16845873339) (lf 1990851) (lf 7379400274593406222360)) (node (node (lf 102815008792731) (lf 108862657576980) (lf 102815008792731) (lf 102815008792731)) (lf 696397) (lf 1693423836756377656) (lf 9371765736944066543656)) (node (node (lf 97318121824421) (lf 945853789289201714) (lf 97318121824421) (lf 97318121824421)) (lf 5436448841) (lf 3244301) (lf 141298251169804))) (node (node (node (lf 10403029131) (lf 909835987185123398) (lf 10403029131) (lf 10403029131)) (lf 101716973740197) (lf 9224362949183415074970) (lf 3219847)) (node (node (lf 29139004497941) (lf 134149813993484) (lf 29139004497941) (lf 29139004497941)) (lf 8389107757) (lf 16913105068) (lf 9372080980121890029592)) (node (node (lf 85837127663781805736280076) (lf 7453178242589612261398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 13490512009) (lf 1144052860663513274) (lf 9372080995515052818484)) (node (node (lf 12550774923) (lf 134156391841902) (lf 12550774923) (lf 12550774923)) (lf 185823505596499) (lf 3359007) (lf 801729253887852558))) (node (node (node (lf 9887797121270329483268) (lf 1126015366369067090) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12416639143) (lf 14832738461) (lf 981891931754414110)) (node (node (lf 87421443301523) (lf 7453376395475658784780) (lf 87421443301523) (lf 87421443301523)) (lf 17114325179) (lf 1974511) (lf 7527109337371195686940)) (node (node (lf 122606218043535) (lf 1098987170796453910) (lf 122606218043535) (lf 122606218043535)) (lf 121509793849485) (lf 140204578824383) (lf 9372026963314640552008)) (node (node (lf 11879686309) (lf 9224443984833743274022) (lf 11879686309) (lf 11879686309)) (lf 12617996333166656897046) (lf 3350935) (lf 17248976916)))) (node (node (node (node (lf 1409359877) (lf 141303619993626) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715618958) (lf 16711885015) (lf 3293523)) (node (node (lf 1216014783430770703) (lf 738672811387830280) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 12416622761) (lf 1827025) (lf 7379409277394614468624)) (node (node (lf 7969822190145161576584) (lf 9224119712466432475150) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515681) (lf 16711868599) (lf 8855274911780210950174)) (node (node (lf 1368103) (lf 1098989370088177690) (lf 1368103) (lf 1368103)) (lf 113813078204559) (lf 3293443) (lf 801729253485199368))) (node (node (node (lf 92919001325701) (lf 1157555957258895398) (lf 92919001325701) (lf 92919001325701)) (lf 1378133375436881971) (lf 138003542139091) (lf 3408241)) (node (node (lf 114908697043081) (lf 1098976174740488200) (lf 114908697043081) (lf 114908697043081)) (lf 12819325083) (lf 16644964552) (lf 7379409281792660979736)) (node (node (lf 120409073885339) (lf 16375906324) (lf 120409073885339) (lf 120409073885339)) (lf 1630279) (lf 16712114361) (lf 9372080988917983051816)) (node (node (lf 12416524455) (lf 909835987386449990) (lf 12416524455) (lf 12416524455)) (lf 5436416017) (lf 3408145) (lf 909815644810723340))) (node (node (node (lf 1171595) (lf 1157555959406379078) (lf 1171595) (lf 1171595)) (lf 134702322573477) (lf 8389369947) (lf 3375485)) (node (node (lf 46732801187861) (lf 6125012663782550487052) (lf 46732801187861) (lf 46732801187861)) (lf 12685107357) (lf 1648386740367253582) (lf 7526983236581629083676)) (node (node (lf 990895282853224602) (lf 909817294749253654) (lf 990895282853224602) (lf 990895282853224602)) (lf 181424653697099) (lf 1711438235534573660) (lf 9372062982216054931510)) (node (node (lf 12483657866) (lf 1098976176753754150) (lf 12483657866) (lf 12483657866)) (lf 8929206034056095482002) (lf 3211559) (lf 945844441963970574))) (node (node (node (lf 95118293082253) (lf 137455329353850) (lf 95118293082253) (lf 95118293082253)) (lf 100617327796375) (lf 14967070935) (lf 1135020368882270286)) (node (node (lf 118209782161559) (lf 90169483100174) (lf 118209782161559) (lf 118209782161559)) (lf 12819226783) (lf 16846332147) (lf 9297996768450533867548)) (node (node (lf 8191210140627843072142) (lf 801730903960600602) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 990906280989769868) (lf 2105473) (lf 9298140911126400680014)) (node (node (lf 12684992653) (lf 1098993769745367090) (lf 12684992653) (lf 12684992653)) (lf 122609976631447) (lf 3342661) (lf 801729254424723478)))) (node (node (node (node (lf 172037) (lf 108862657576993) (lf 172037) (lf 172037)) (lf 3288670225) (lf 14564368537) (lf 3391835)) (node (node (lf 927828394321764490) (lf 801730902752641032) (lf 927828394321764490) (lf 927828394321764490)) (lf 16711622809) (lf 2105565) (lf 8043618164838932889616)) (node (node (lf 50029859676187) (lf 90170019987476) (lf 50029859676187) (lf 50029859676187)) (lf 2105505) (lf 17114521783) (lf 7822338308443889827870)) (node (node (lf 161631833489447) (lf 891803996690890790) (lf 161631833489447) (lf 161631833489447)) (lf 131405532684431) (lf 3416479) (lf 1125988426656464904))) (node (node (node (lf 110512261177481) (lf 1157562554328760358) (lf 110512261177481) (lf 110512261177481)) (lf 102816619602099) (lf 138003407855819) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 6124958620587021942796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845856947) (lf 136355549610152) (lf 7379517368183718068248)) (node (node (lf 6862900449933387776138) (lf 134151558971412) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 963883583378350274) (lf 68727731871803) (lf 9372026947921477763116)) (node (node (lf 101716168319113) (lf 1126008769500627014) (lf 101716168319113) (lf 101716168319113)) (lf 16174948559) (lf 3293463) (lf 141303619878924))) (node (node (node (lf 1663115) (lf 945866983227408458) (lf 1663115) (lf 1663115)) (lf 1098981675520925874) (lf 14832853205) (lf 3506557)) (node (node (lf 10182981059645553156100) (lf 1071946880663797772) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 16980091061) (lf 139654084813006) (lf 6862963500321660567580)) (node (node (lf 17044242358287) (lf 1125990076863430678) (lf 17044242358287) (lf 17044242358287)) (lf 927853687049044106) (lf 139105067245789) (lf 8043708259921224646714)) (node (node (lf 11879686285) (lf 9224263840848648126502) (lf 11879686285) (lf 11879686285)) (lf 5704933397) (lf 3326247) (lf 88521021014036))) (node (node (node (lf 6346382602072256233604) (lf 6124949611188743929864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12819292327) (lf 14967038159) (lf 1144046259834699888)) (node (node (lf 819742003801809042) (lf 801730903155294222) (lf 819742003801809042) (lf 819742003801809042)) (lf 466993) (lf 1990867) (lf 8043708243428550230044)) (node (node (lf 270361) (lf 1071946881603321882) (lf 270361) (lf 270361)) (lf 61028197556295) (lf 1056881) (lf 9372026971011221946454)) (node (node (lf 11879702671) (lf 1126034060549767238) (lf 11879702671) (lf 11879702671)) (lf 14967038151) (lf 3293511) (lf 141303619960854))))) (node (node (node (node (node (lf 1597573) (lf 891801247240732698) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 8120901719) (lf 3293515)) (node (node (lf 7527046286980976582788) (lf 675614712372822024) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 8120639541) (lf 17114587295) (lf 5829873768000938803216)) (node (node (lf 13745439023113) (lf 134151425605646) (lf 13745439023113) (lf 13745439023113)) (lf 1564833) (lf 1135043461982863572) (lf 7379454321087469649950)) (node (node (lf 1319057) (lf 7748380193164053757978) (lf 1319057) (lf 1319057)) (lf 61028197523471) (lf 3162371) (lf 9372081028500401651824))) (node (node (node (lf 1122313) (lf 111061681315914) (lf 1122313) (lf 1122313)) (lf 11879702673) (lf 67626206978075) (lf 3473761)) (node (node (lf 26939175854093) (lf 134151425556488) (lf 26939175854093) (lf 26939175854093)) (lf 12685107379) (lf 2105553) (lf 9372026932528314974224)) (node (node (lf 1270064576834273307) (lf 134150753566740) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 630857) (lf 139654218825910) (lf 9372080983420424912926)) (node (node (lf 12215189671) (lf 1125991177314582566) (lf 12215189671) (lf 12215189671)) (lf 8781650092566125297806) (lf 3178761) (lf 1157507577001721868))) (node (node (node (lf 900812294652502148) (lf 134152365285426) (lf 900812294652502148) (lf 900812294652502148)) (lf 1089973376620322962) (lf 8191345281055680184474) (lf 3473785)) (node (node (lf 14161240211) (lf 891789696731086860) (lf 14161240211) (lf 14161240211)) (lf 8389107771) (lf 16913400012) (lf 7822338305145354944536)) (node (node (lf 8043618172539877081226) (lf 1126010965704917012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4899528713) (lf 139105067032763) (lf 7822257255745224917044)) (node (node (lf 6789194545579406164104) (lf 1071972171041849426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1728595) (lf 3293467) (lf 725164211931660302))) (node (node (node (lf 42334217707533) (lf 1157562556744679498) (lf 42334217707533) (lf 42334217707533)) (lf 101717107957911) (lf 16980353237) (lf 927848736091652124)) (node (node (lf 1252030385236410391) (lf 1098969577939058700) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 12819325111) (lf 1974385) (lf 7822230220953321111580)) (node (node (lf 105014032031887) (lf 1098969578610147350) (lf 105014032031887) (lf 105014032031887)) (lf 12249052440094493458444) (lf 2089087) (lf 9371927876426256826426)) (node (node (lf 12684992653) (lf 1098993768940060710) (lf 12684992653) (lf 12684992653)) (lf 1761367) (lf 3326259) (lf 108862456250388)))) (node (node (node (node (lf 106662426919044) (lf 1157540563290570778) (lf 106662426919044) (lf 106662426919044)) (lf 16040452239) (lf 8120901657) (lf 3195219)) (node (node (lf 1215997190170869775) (lf 891787497707831304) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 12416639145) (lf 106390194915959185433296928) (lf 7822122127965194256400)) (node (node (lf 119307280507017) (lf 7748380186566983991310) (lf 119307280507017) (lf 119307280507017)) (lf 1548449) (lf 1135043461982617780) (lf 7379508364282998194206)) (node (node (lf 94569275629700) (lf 7453376403172240179226) (lf 94569275629700) (lf 94569275629700)) (lf 131405666967695) (lf 3227907) (lf 88519813005320))) (node (node (node (lf 9740205152083657170948) (lf 17248977060) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 16174686381) (lf 67626072694811) (lf 3244399)) (node (node (lf 79724190736521) (lf 8781397851398063046664) (lf 79724190736521) (lf 79724190736521)) (lf 138001394393243) (lf 1982658) (lf 7526974227183351070744)) (node (node (lf 102814874558611) (lf 111061680865300) (lf 102814874558611) (lf 102814874558611)) (lf 630789) (lf 2040053) (lf 7379535391378320605224)) (node (node (lf 92919941079177) (lf 1071954578855804978) (lf 92919941079177) (lf 92919941079177)) (lf 7583965261) (lf 3211535) (lf 747686058225090572))) (node (node (node (lf 1155211) (lf 1157536168196784198) (lf 1155211) (lf 1155211)) (lf 134702591025331) (lf 9224371956382669815962) (lf 3244411)) (node (node (lf 46731190542357) (lf 1125976880844013580) (lf 46731190542357) (lf 46731190542357)) (lf 8389107741) (lf 1957999) (lf 6346391615862070296604)) (node (node (lf 85837127663781805736230924) (lf 747687708163620886) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 972891882211819656) (lf 1135045111048782010) (lf 9371846809433940754486)) (node (node (lf 102266259734666) (lf 1126030759733182574) (lf 102266259734666) (lf 102266259734666)) (lf 120410953392339) (lf 3408159) (lf 891801246435426318))) (node (node (node (lf 9887797121271134789636) (lf 134156391817326) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12416639127) (lf 6376087639) (lf 1144021519950659638)) (node (node (lf 100615582834835) (lf 1098987170125365260) (lf 100615582834835) (lf 100615582834835)) (lf 12819292335) (lf 1974481) (lf 8043618171436002656284)) (node (node (lf 7010483411371519295630) (lf 1098989369819742230) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 13758980237) (lf 17114718431) (lf 9372081006510169096264)) (node (node (lf 11879686285) (lf 1126034058402283558) (lf 11879686285) (lf 11879686285)) (lf 12617996333166656798742) (lf 3408193) (lf 725164212468531222)))) (node (node (node (node (lf 73733) (lf 1125988427864424474) (lf 73733) (lf 73733)) (lf 3288719405) (lf 14564384921) (lf 3342675)) (node (node (lf 113811198713999) (lf 6124994647185017716744) (lf 113811198713999) (lf 113811198713999)) (lf 12416622745) (lf 2105567) (lf 7526983229984559317008)) (node (node (lf 972878685320454280) (lf 1098987170259582990) (lf 972878685320454280) (lf 972878685320454280)) (lf 2105529) (lf 17114751191) (lf 9150422816960100646942)) (node (node (lf 1324087980348211239) (lf 1098993768134754330) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 122609439694991) (lf 3318163) (lf 945844441561317384))) (node (node (node (lf 110512261111941) (lf 134151559979046) (lf 110512261111941) (lf 110512261111941)) (lf 168228903354419) (lf 121510733373595) (lf 3441009)) (node (node (lf 7674566190327676371080) (lf 1098987169856929800) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16845889723) (lf 16644964520) (lf 7379454317788934766616)) (node (node (lf 120407194820747) (lf 137449960325140) (lf 120407194820747) (lf 120407194820747)) (lf 179225630408775) (lf 2056315) (lf 8043618180232095678508)) (node (node (lf 11342766217) (lf 945864784405479494) (lf 11342766217) (lf 11342766217)) (lf 7583965201) (lf 3440913) (lf 945844441829752844))) (node (node (node (lf 13624270987) (lf 134153707462726) (lf 13624270987) (lf 13624270987)) (lf 134702591025317) (lf 6241869853) (lf 3391869)) (node (node (lf 46732801122309) (lf 891802895568650252) (lf 46732801122309) (lf 46732801122309)) (lf 16980091067) (lf 1648379043718479918) (lf 7822131141761518780444)) (node (node (lf 8117414157133615939724) (lf 945846091768283158) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 181425459003467) (lf 14020102025499227422780) (lf 9372080996614564446262)) (node (node (lf 12483674250) (lf 7453376409769309945894) (lf 12483674250) (lf 12483674250)) (lf 1744981) (lf 3227943) (lf 134151224279054))) (node (node (node (lf 112710479126669) (lf 5239505895649074839560) (lf 112710479126669) (lf 112710479126669)) (lf 12282388647) (lf 14967070927) (lf 1144027568137027662)) (node (node (lf 100615985488019) (lf 747675606019375118) (lf 100615985488019) (lf 100615985488019)) (lf 17114325167) (lf 16443662547) (lf 9371783744745506291740)) (node (node (lf 1318945) (lf 891802896508174362) (lf 1318945) (lf 1318945)) (lf 1695823) (lf 1056895) (lf 9371927887421373104206)) (node (node (lf 1433647) (lf 1126034059207589938) (lf 1433647) (lf 1433647)) (lf 14430134471) (lf 3211591) (lf 909815645481811990)))) (node (node (node (node (lf 9463472261) (lf 108862658322502) (lf 9463472261) (lf 9463472261)) (lf 7583703081) (lf 16711885001) (lf 3318163)) (node (node (lf 927837190414786698) (lf 891802895300214792) (lf 927837190414786698) (lf 927837190414786698)) (lf 9150418326558640242840) (lf 1810593) (lf 7822320286348798918672)) (node (node (lf 50031738724379) (lf 747680004065902612) (lf 50031738724379) (lf 50031738724379)) (lf 9445588753034933305504) (lf 139654621708502) (lf 8043699237328807100446)) (node (node (lf 161631833538599) (lf 909818395200405542) (lf 161631833538599) (lf 161631833538599)) (lf 131406606491791) (lf 3449251) (lf 725157614727577612))) (node (node (node (lf 110512261243017) (lf 891810593559330866) (lf 110512261243017) (lf 110512261243017)) (lf 100617462112403) (lf 120410684874907) (lf 3375481)) (node (node (lf 10403111059) (lf 675616911396077580) (lf 10403111059) (lf 10403111059)) (lf 138001260109979) (lf 16980517069) (lf 9371765728147973521432)) (node (node (lf 8043492070650799079562) (lf 134152364376084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 113263121064130) (lf 69827243499579) (lf 9372080991117006307372)) (node (node (lf 12416524453) (lf 945866983428735050) (lf 12416524453) (lf 12416524453)) (lf 14027448465) (lf 3408153) (lf 1125988426924900364))) (node (node (node (lf 1155085) (lf 1157540566511796298) (lf 1155085) (lf 1155085)) (lf 1098981675520925860) (lf 14832853197) (lf 3383707)) (node (node (lf 1237015) (lf 134151425589260) (lf 1237015) (lf 1237015)) (lf 12684992669) (lf 139654084812974) (lf 9297933718055750565916)) (node (node (lf 86441664369572614550798358) (lf 7305658333195195957270) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 981896882577490058) (lf 16980598973) (lf 9298086856935755857978)) (node (node (lf 1450157) (lf 7748542329347709157414) (lf 1450157) (lf 1450157)) (lf 134705007206611) (lf 3195187) (lf 11007172628))) (node (node (node (lf 7526974222789667537028) (lf 1098955284019249160) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12819292311) (lf 17114587351) (lf 1144052856904466556)) (node (node (lf 963857191877664914) (lf 891802895702867982) (lf 963857191877664914) (lf 963857191877664914)) (lf 96718788214909369626001440) (lf 1990835) (lf 9298140883638609985564)) (node (node (lf 270353) (lf 134151425703962) (lf 270353) (lf 270353)) (lf 43435743043599) (lf 2105599) (lf 9298239996915272777818)) (node (node (lf 16040468655) (lf 1098993771355979850) (lf 16040468655) (lf 16040468655)) (lf 14967038103) (lf 3342663) (lf 1125988427595989014))))))
set_option maxRecDepth 524288 in
private def p18292 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17242f88071048e04b42058170825b15fc2c280ef0d9605f402f85810f0e046409687bd0e0501c607b857f0b0616143c280ef0d960a2c0be85810f0e15d411e81a10ed21d0c16382e105fe086410b86a700e21cf21fbc14d09f2160c2c08508829b04ac2bf858501de1b2c33e8317062205340078023003e096c39684fd07ee2a42396c5830b02128c24e86df07c2143a0a6c57f0b0a0c2424b831d0e5a03dc14081710232160c3c280ef0d960a2c207817d00be16043c3857501f21c0c22d82cf029a1d14294472d8afe161407786cb0b06148427984fd0dbf15fc2c284a3093a0c5c188825d07c61de211fc70308b603345388753021104ae18e804b152503e624e831d062204ac0aa40f78b0a15fc33e8583154608fc027800f0dbe1c9407b80f90a491b7e2bf858501de1b2c2c187850516103c2ba8a730b0215fc2c28787062208fc551867d009e003c05f849d063a055438182cf08b603bc36580c302fa017c2ba84970b92195c0a68557023a14dc2248780847f2a8c2bf858501de1b2c33e8497063a0c5c18883090fe6013c0078aa510921b7c11f825c8dbf0c5c18486df09e60a0c39648498b0a160c2c0857f0e962a9c2bf8585093a0c741888848954b15fc2c280ef0d961fcc027867d1546003c24e831d06222a943a58aa910931fb442480cd018a05543814aa981de1fcc2bf85850d96013c33e8aa3001e2a9452b4aa789e61422552c5850afe125c18e831706220c2412d823f847e031403d817101c21c92551c5850b060c6c18b8023003e071c25b4a2b87ca097c3bcc77914561d2a550c34d09691fce51987f2953f15d42964a9d894e0d3a54dc5850b0612da077ca97153615fc2c180f101de149254dca990b0a15fc33e804f001d2a66251831d062e007c08b4a97863a0c5c2518112952b015c0074a71859e053a424c84910720c5c18487fd050629c2085c10b0ea6053a549c04d026518a6247852d0c521892548c5850b06129c251834f09692a3e2c28583036e12da538c26300f5295e2c1858109461274284850f09ee0f8242fc57514e11d5e253831d063600f405e47558b0a160c0d884b68ea7172432c85be8b43168431c4751881e0a2c514474f8b0a160c25b803f09691cb62c1857f0a411bae27f85208d7f128c18e831702260304007440b87f204020abc4a3063a0c5c08b40ad84420edc056407b8afe160c3aa84a3093a055c03d840b07c21d421d9c43110bd0bf611083b709d501ee2c28581098e13242bf849d063a0c4417e86eb00f6056217ec57f0b061d542c287530b021d5c2ba84a3063a0c5c22d82cf0ab228a432b82fd05120a2c2ce872d0d7e18d408b84eb007e0ecc3a74a29859e116c29685590c8219be32c865682af15fc33788150b0a160426481eb02ad205627b84ae806f00dc00747bd88b60b3c0a6474594ae19020abc57f0cde127418e83110e8a055c02c800f0fda056451486ea8e8b1ef42bf88150e8a1baa40ac49d063a0c440ac4745902a15fc251831d062e0c4406280bf04ba044c3f68745019a1afa40aca8f1029055e40a87bd0afe1274188831d02ae1bac547c14b0fd928a6417857f09460c7418b8a2900421d4408b80cf0d7d2a3628182bf018a091a50dc85b06fa21ca36fc4f914351b7602981468c970f34309c0010c2618c42c845dd857e04f22e9c5d30b4f192c2d3459b8bba166c19c42cd88560f2a162c2cd058e0b1436f42cd8dba0b3437a4a8b8af6101c237848e86870c841a14a89877629f41a741338612125c0b9412f826604bc0074a8783060552542c2db030604c40aa4a8383060b54173831e950313d425744198bee0ce20a1c41907c505060a18009028129fe23283748fc31f843ef831e94fb0c840074a7b809a01f253cc4fb0a3d14ae29586298b3e190a2d1c5a30c52123a53bc493074529d64e5842d138929ce2ce8a718c8214a2537c6110b8718f42e147ad8f5a1eac18f4a6d89f612ba535c56d09bd29a60c2811482df0604175816e8b5f16bc326860094cf180c3084a6594c217e2531ca090c01175e04a85d714c318f42d84a5f8646294252ec32306c1163619b85f70b1a18041aa4a5b857a075a52cc5690a4d0cf6190833c94af19642e44593825217142c9860506b12956308864f8c7a193a529c04f03c601f2528c4ff095d186632f8618949f13fc1234a4d8bb216ee31885ba8bfb187c2fe4a4b8032292651b80010b2f287c2e145958002165c2ca4a478bba0cec2cdc59b0bfd291632685ae8bab17540cf4a438b0a160c25a84b7068a06ac19b819b0bfa187c2ed4a418bee16343008358947f056c0814a3d94720cea51dc33b079a28e62fb864d0c1d180e31e8602946716142c08a32946f052c0934a2f847228bc1e546158c3e185251ac6310c2528ce0f284c894630f3411d8a2f8c2a187c2f24a2d83f2067a2eac5d50b1a177c11d4a2b81a61fb2514c4a3093a0f92513c2370bbe16342ea819c944b092411c45ab8c9616aa2f1c6310bc5288e1ab8a218002180c50fc63d0b1d2876057804b013d286e2c1858104aa1422303c61f0c0d28661ac833b141e180250bc64b0be50fde2c1857f07ee147a50ac1ab0335284e2c28583096906660d581989423012c0074a0f8c9a17da506c51f04f2100a505c339068a12d2504c64d0ba9281e1be833a940b16142bf820909bd) (ReplayFast.packedGroup 6 0xf9401dc159007502ae2bf8581063a160c3c4857509460c5c08a86cd0516103c29580a38afe1604253831b063a00fc05e86a9007215d40e5403f807e00ac02580890b0215fc33f8039063a1274188810b004e02bc00786a9014605fc11083b701561c142d98155025e03e4098865f02321dac39387830b9a0b8c2388160821715fc2c0831d062e128c08b86cd015a12741f2877b007e19fc188879b0fda033c08387050ffa05340aa403f803e008c01f40b989f61532051c0ad0b0215fc33f84a3093a0c5c18883e50ef601e406a80cf0e9a1b3435f825c80f302b43f640778b360672022c20703ad00ee3bd80cf0e0900ae015803b14260d3401fc0ad0b0215fc18e84a3093a0c5c188825f022e0f943a686cd0fda034c3bd402b807616042bf85830b0a0c74253831b00561aa455080ba805700ec015834d0056008405181c1008900ae056807700461fb42c0857f00561dbc18e83170946045c36680ad093a00fc03c402b8afe160418e83170946045c36680ad00561e6a03bc57f0b020c7418b84a3022e1b34056849d0622056403b807982c61c1201dc4a300762a7450940778f461e4405287c2807f02b42c0857f0cfe0c74251849d062e0c4408b81550d9a013400780c7018a050c12e877b01a61d3201dc5810afe160c3c48a1302be284c0be803b0afe160403c86390c76191c2c187890aea01dc39a803f0d9a103c2964079807215d4275407783562a6a01dc027015a16042bf85830f1200e418e84a70946127418d848d09160edc1d786a90ee602e401e803b00f201dc02f87350d9a1cfc38282890596042c0b1c0cf02c505f601c85810afe087c1108735007a1aa20b1c3e50ef502b62c0857f0b061e242c28575142602b40b186cd0516103c29686430c8a18dc0be8757096d05f601c85810afe15d417e86a882c71d3c0b140ad82c616042bf80ad0e9e1b32056c05f02c6009c2c0857f0b061e2401c857502fa0a2c207852d0c8619142db8217015a1aa210bc58302c6284c2c2803d096d072e31b82fc82c703dc548415f85120a2c39a803f0d9904ce22d8a710266156209bc3f901fd04ce32e812b8c56172a07bc32101e313cc25740ef89f212ba038c0710e021bdc09086d880e301c438d811d0ecd03b619084ae80e3047c08d8722807316142bf849d063a0c44038803902b21c0a01cc5810afe16143c385830f0a15d401c87510d9502a61e5860d0b1217cc19940398072037c54b40a7879e0f8203dc05d001d00e62c2857f0072167432b85810f0e0b3c22d85750ab100e62bf85850b061e142ba864100721b2c207828b0a5900e6251831d062e044c038857f0b061614253831d063601ec35380bd007200ec25e407b8afe160c2c2878500f61df4053874b015203bc14480ed0e6503be2bf858500f61df4320857f0b0616143c28407153d03b618e83170946045c013857f0b0616143c284070c4616d42c0878708b605ec33e8575007e00d43b683b5091e2a2c05584730f02022439280ed026604dc00740a98b0a15fc33e84a3063a0c5c188821d04360864399873d0e8606240e5811704b600d435f407b8afe16142f785810f0e0b3c0bd85830f0a15d407980f101ea1c9403d828505ca0bfc2bf85850b06128c18e8317022e02a407786a7007212f2077c5850afe19f410e821b04321ccc39e8743006a072c00740a98b0a15fc01d803f0d4e087439940a78bde173c2df85810afe16143c382cf02f601c42c187850aea129c18e831b050e03bc36580f70912101c206877d0eda2a5c07980f50e4a01ec17282ff02c6022405c86a7015216142bf84a3062e0bec10e80a70e66058c01f872501e629a2054c57f0b0a160c3c280f7081a1db4203877d091216fc07786cb050e17bc2e785810f0e0b3c0bd80710aea1e9c07980f50e4a01ec17282ff02c608740548733007e1e3207bc57f0b0a160c3c2828710bd03be143817b081e033408440718b0215fc2c287870b061e1402f80ef0d9605f4207828b042e1d2c07b823f01ee01c42bf858502561c9407786cb02fa19f424e831d0622055408c804d025e099400787690caa04c417185a50f021734238815e84cb16042bf85850f0e085c3a582c900e219f42ba804d025e003c3b481310f02115429e855681ef16042bf85850f0e160c3c282170e9601c4095872501de1b2c145840f00be19f42ba80e301c21df403d80f70a3614a4320859d0b920b1c3818265009a003c06385090dbd0b1e0be845b019a29c2132c49d063a0c440aa40f781ee160c2bf82770dd5085e07b831706221d5412f82170b06160427c850700e215fc2c185850f0a03bc365828b081e16043c3867d0aea128c24e831d06220f84064800f009a05545148702821705f4085421781ee0c5c188875504b5053605f812d809a003a038c57f0b0a03bc36583170622008c0968a5704b615fc2c185850f0a03bc3658023025a0a2c2078575153614b4321859f0be218fc2d285e914ae04ac39280f7032a08c4038807b01c20b94132412d8afe1614251849d062e0c44515412b825615fc2c2867d029a085c007802301de1b2c251849d062e0c440968a2a842f125c18e8309018203140b8412d87ee053427c857f0b0616143c280ef0d960a2c20785810aea128c24e8497063a0c24002801f153614b42838a910c82190c1f0859d0b3e)) (q (ReplayFast.packedGroup 6 0x101c17041258512116409245ed85b2088c18f45eb8f721edc18f42a9901e203418f4211842229aa128c50304a20aa22f4c1b10349179e1eb83ca8baf095412145d1837e173e12b81908b9b008c50845cb868a0f9c1a045c98192091a2e3c01705c117162f18288871b005c00e888a810f021c001808286930e341a4833e8b83032412245bf803a24aa2dec50106c116e60da826b034d16de0a8813c8b6b005414445b386b216c653383ca8b5b178c11d459f8b3e0d522d4c13f0306054c2554555885a15522d2c6130791167e3028a35079102e605c83568b3b140c12344a3894617aa2ccc66f0c69165e28180ec8b2306ac0d3458f8672162e51c83c88b1303a42dd82888b0f16542f282368b070f042bfc60906a915d600a83c085530aa41224573855e0ae418f456585e205d22acc35907ce0ddc1a14557885a0cfc1a0837707ce15561ac8a6702f501b6052801305c2101c036453d86422a02296c2550a57140c15f8529818a09120aac15502f1149611d849d0c1105ee21683cc826705ec09944eb8af228a2165c05b059513462bd8528897b15e42ac44a78af21552251c62b0ba10f062f683c0893b17b42f344978c3e171a247c61f0b791236322861a8917196430e44898cb2182a22cc6310b89106631885b8880f18f42d643f78c9a16a21eac625091d0f4e311848e87a3188424740018b0e00021e0c599000105e62c5800082c305e40b040a3864a028a17ec57d05f90ed61e08a7e8767008c52940bd830e02f205bc187016d02ee0c380ba86bb0c8c1ae4175830205d20b8c18102e10eae19283d086830c841a0433f86420cfa1d2c32507a50d8619283d4822f061408b4111830a0442089c18502250d7e191835e82e706040b9431d8afe15ca18dc5810ac90c5e02784588623118c542430980ba2972172c16501390b1e1ce8342829f02fc0b286dc8277014c0a7412f86b202e653383cc80e70eac24a83a4805700ac01bc4fd00670c94257402b8b0215fc24e8497005613ec05c854b05820bfc223402b805600cc1918406806700ac42d8853076a129c24e84970742213c222842b076a215442d84070b0a15fc20c867b09a219e2015c4bd076a00dc439883d00561f641c3848c805700dc41e82e500560fdc019848b025d00de015832300ba0ed4253849d092e0c6c1848073075208541b081d7089204ec191805d153616142c1831b062e00dc25a407380560c8c17283f7063a128c18b8073017e059425783b3022901ce03982e507ee00ac0198377064603c41888309058612240fb8a43107101ce17283f7005600cc1bb83b5106a290c0fb812e80670174191831d094e127424b831b06ba0d8422480bf02ca003c54d809d00e600ca097c05d06460c4418481d7058602fc0b282ff001e04bc04d402b876a00ac2758873107a1f64163848c89d70ed4184831b0056085424e8497088a129c1d082e507ee16142c18317062213ac24482c70586106402c80bf096a12dc01bc0371466071a015c4a7076a125c1d082e507ee0c441848055005620f44338a1b148607dc0eb814f058500ae17283f700aa129c1da8497074216142c184a306220c24275802b0586059404e84b5096e00f41a744eb8b0a160c4348861085613ac1f383cd0c1e19342fb8a0a89d7160c2bf851f09e621c2274c3b7091e189c31d863905f912f62c28583094e128c25a8a8f069d12360fc8a42891707dc1bb8a42808b01540224489805611ce02e81d688b307ac0ea42c7858e0df43e94033806602f2144c5910001058e10381a882af0044007412f82ae045607e851b01fd02e62c0857f017100e61508a308057127424b8537088a129c1da83a100560b1c1be88430fa601540b1849d092e14dc222857f0512202c01c82a309a21d9a015c115005604ba20cc5810afe19cc33a85390ced04be2c0857f025d103602a80a088170294049440781e221621fbc5830afe128c24b831706120a0c2018524876b129c2bf858509ba125c26f820f07460c8c0fb8377140a03c441c8a4310b10ece3a78116875f10bc1e542ff864612ba17dc5d7033d0b962c1857f0946125c27f8a0d0a410b862c78000859710fc1b042c98c621942163c2c9058e2152164c383070e213a163c37f10c10a2614483b3101d0a26217842b10150a1e0638444807316142c080390efe14ec3b1421b843617e2142c63d0c5d0996215823f94420d6210fc43106b1055e54c831d094e0c6c0ab421d829600ea10dc63d0c5e136210cc19f042f16542ed41cb83ee17520bfc3eb02bd05f605f81650205058e05f8165028d057e19d8159800217dc326858a82af00c405e41558c9a10620a7c16501410536326862c8287291c0cf413187ce0cea015c53f0a7a00aa097c1150eee14ec3ba41158b0215fc3ae87610a721d7a085c5390a7e1d6a084c15d012a000450f85b081f30f0422f84aa815b15f427440ab83060562051c4ff01920f5203cc17f00ca11640a7403f82f60b2c031814e807700042cb812280570c4418b849d09460c742bf85810cfe02b40158055014600ec36683e5007e01e43bd81590e0a03543a6825f04ba008435f403b80f202b42c0857f063a128c24e831107ca00fc01d40a3815a16042bf85830f120c7425384a3093a0c6c188803f017a1aa40bf80ab01be055c366828b081e028c32285c10212) (ReplayFast.packedGroup 6 0x16b4067869f0ba6029c09f86a3023a20022e9c18703021a540c2868101fe1a8407187f08b5b065c0118235861e0c5418c83070fc100be0cb8023062a0c3c18c8307005e1f820d0c187093e0dbc041402f832e06840c281810d6a060c3568023000a000c017813d046a1b02017c011000a008c00f818503061ab40c3802f01aa000450b833306c608f60f58086805f0c5418781850d76096c11e8185062a0c3c35d825b0002169c01781ab0b5900be01787928343065c00f8023000a000c0d045ad862a0c3c27f824304be164629784ba8b1313e412141a1862a061c0c08183063206143c9810700521fc407e85890da61b6c0e381a1013616443704589830a06043c981070fe203f40148315030e0c6406685890e521c3c0e381a101361d042c8c08b0f9116260c2818101fa0c540c1830f0632096c317823d038e04f43978707046b046c4004197862a061c0c08183061e0c641838589032e1a5436985ad0e0e1e84066870f03161eb20cbc315061e0c6418381970dd216420cbc315061e0c641838235032e164637285d2846b0c541878319060e08d43c586fb0f5908d60ca87a10b12004437285910b8a001408382350e061ec211ac0cd046916b60c38185035600a4024878a8b13061c0c08183030a1a0435686b50d36065c2c887b10d7a1ba414087a50b120f9c1a087b30b5a0cdc001818703020ddc046809d0f3d162600885888b5b16b42fd46e9800a000c0c081830542046c09e87a88d37065c2c8818504ee1af22c8c19704c2164400281850302098407e87a50d36065c0d886b7862a0c3c18c83070f591a6e0c081850e0e038435b4197832e12ec29787ba814f129424f80a687f3061c0c2872b0d7a00a434d41978f5e001c002831503020c3c0c287a1032e098407e87a504c61ec427f8243031603c412f41978356000c0c38181030a0fe434086b5032e07dc045809b0f3d065e0088315061e0c6418381970ba71e2c01087ac832f00bc2e9819687f306ac00284a5062a0604187849f06320c1c0c280cf019a1eb4010818b0f161d2408383e10f4a03fc1f383f900ee1eca372c027000a129418a81870302060c24f8319030a1a2c35680290db61e440fb86e904c206840e387af0316065c3d086e50bb6041c06985fd0f4a1be407f83e107ce0fe419c87b28dd306140c186ad03021b4c00280fd0dd203843d247918306060436981870d16000c04d86e101161e7a3c6c291034d1e2614a828d034d1e1e01181f3032518f622e84750c791e160298165029e02fc382c13d0cd7118c0554667869a0cfa26dc37f02bd0fd61468190877b089411484b687770c8419184db077a0e8216ec4ad0a0e142c16e8295063d07c6190832307760e8a0b9c66b0ce60474333416f81921414382824702de0bac0b983f503e11c1628280c905e21c140b981f188f60d820f6c1f103da0c7a3c1c2db00f91e062ad854c8eff0e641ae427b84f606a2311c3eb079106be0d780210bd20644311877d834e0bbc146802a8ef7013c0f181d48ef3062c0d24773852e06323a5c1e30e951dbe0f284ca8edb00840e0876b83ca063a3b4c293063d1d2e0e981d50d4e1d2a3b3c2ef05ce11ca3b0c74306121c9619f834308ea1c923afc1e509991d5624085f68e97008c0f186250e961d540c945b3885616ca3adc05903a91d5e0ea81d3031e064c3a782d10ead1d5616887548eb318ac0e9875785d21d56112831e8ea711b4055475188d202aa3a7c193052a063a3a6c021037a06423a5c1e30046189414a81928e8b06c40d3474380ba0d7239fc42b07991cf6241831c8e6b0a6407e4733820e00ba097c42b025d1cb60eb82d303a51c9e0db81a48e4b104c07c472387060d6238dc1e9055b0ab40ea4135834a1c6c0eb408383d60c5c04182d5026a2a1a390c05d08e6069438dc1d305ce1c36147822a8e13075c11581d28e0b0bc407d848102e916be1c1809586b216bc04a422b84560b4c18f46fb830e061437d47038f5e18bc3d247019006052c3f146fb80421bea317c181030a18ba37fc18103060aec09e46fb835e010237bc18703021bd6103809a8dd70fac51d46df8a0a0eaa36cc4c909960b74366c46b06351b2e20886bf88fa12aa354c5690a3d18b621e835e88430bac23d813902e102de05e80b7044e18b2089c42102251a9e02781d305d2075233fc4ed09c20bdc26e44e189da138233ec45f08ca0e9233dc4ed099517b60da826d034d00ae01585ec8b5300ac2d44573805615ca07cc02b01f119e60158a82895700ac255431f80560c7a33bc01f021e18ea33ac1df03a5197e211837714b918d631a87208cb3047437a46578b8a08ea32ac39514b919462da85bb01cd193628084ae8c8b1bec38f811b0eb1190e12e81928883031c220813e8c7f1b3c386811f0e1118f61e784468c7702bc02146398582075231bc43114810b9602982e48c6b1d9408d86fe8c63016406281468c5f09d407e462d80aa074a315c05d03a9189e1bf858c8c4b078c011818e8c4700840d7818e8c4307ac1ba461f85820c5a2c0c4f305fd00ae2c080ed005518760f5804f03a5161602c82c103ad16062c0858509e613240f2882e8c370aec0eb40b9885602e2306c37d0b19182e50783368bef0bd40b9415982b20cda2f9c345097117c611380bc8bdf0df41aa440789060e82037c14b00de))) (q (q (ReplayFast.packedGroup 6 0xda6028836909560e241ae463594ba0d7423a845f089118c61c88368808f00141a680468c5b060c0c3807c8c530b64168862a86230bbc01540858622021205ac371016a020230dc20503510db6173831e86d30da41b64547868e0ce218dc54705ae0c6a1dcca5d07721afa135c26b0e6a069a0d9c31f04da06ca2fdc5690a9506ce0d981a68b930eac2e483608ba70bd40ba40bb844e02ea2e4c45d07c90ab602782ac83eb0bdc18e41ef83ea07bc18f45bd819216f22e0c42d06ad16f613b82428b532974392835c8b47032412145a185420a2a2ccc45d08ca0d7a2bdc33b0cbe0f322a7c1f70335151621e862d0b7a297229fc04f089e0ab43b4844c8a730d341a04529885a288a275c2bb0a5113a6200834089a308ec0cf84c1854207dc0eb44bf8476150c13085670a4d0ab60f382ac897b0a8c2178a3086db0db425544b7889200fa253c2a3085e28ba244c3eb0b4902f605e8716890707740ff81d288e3184c1e543f5809a16a2167c05d0eb1020e0278082826b04d40d44133859e04ca0d0c28f07e902f602881a0816f02f405b445b8e4206a222bc01f0c75115602a86f688a7015437a444f89f62962226c4fb0d5110a615d8630884f016430d42cb864a0b2a056c0c1015901c61768070881f015437f43bb80ae17ea1dbc483077506be37d81ae876301642e9436780b218e217ec0c90dbd044e14e8112858b14142e4428b8a0a1702110c18f000607520bbc05d06bd05ce27684b6825709640c6412185a2097a08fc2a70d95042e22784910899033e14081a8815b13fc13c8242814f0b5c2a2831a80e31524030c479063900fe0388061007e19c4078406180c201c40538181023600fc33680f0814f060c01f80710cd203c2038c03f00c206040c18071023e048433180f080e301c40308187030618d432c840f0516029c34480ad019e1bb426886410c8e19bc2d082fd0de212fc3228455094d033e0c081830da211c40c386890c6a0a2c207857b02ee0ec42298628815b06040c180a70da211c40c3868900c218d403886590516103c2bd8177084e02b437683b10c5102b603084270302060c05386d108e2061c344863500e21964207857b02ee02b432086490cde168c1db86f1097e130c32282c5097902b6030863500e21964145840f09a1029e030863500e21964145840f0af6061c0c08177023a115c34980a70c8a02b42188429019e1c4c25f84e90e29033e1d8806507a612241b340ad8302061c349803f0dca01840c184d10c8e168417e8715097e130404387130c7e019c3df40a780c218d403886590516103c27540718a5e00fe0b98875061e127c18d80610a7e211c151803f099e13b40388431085e218c43580798646029a038c18703061bbc34e87650ec60b3c22d84bd04420edc2cc80ac807f21d4030853f108e0a8c187849f063612640c3818103060c1c0c2831d00e214e433886ef0d861a743b284af059e116c25e84fd0cb619742d0812b05fa1d8c067803f00f21cdc261810a819f129418a830f093e033c066825d07c61d1a29fc875061e127c18d8061093206040c183070a9e0c74038853f0a7219c4528454f861e127c18d84ed0992131c27f8315061e12a424f84af064600341ba824503e6097a29dc42d0c9507460f281d082e71ba42b484fb00c206040c184a910de12bc1918321080e218c42b837d02e512361918a6c874f13ec2a740618302060c0a080610dca204a030c1810306050440b8061074e202402e872a874f123418a830f06320c1c21584af09fa0aa2030c1810306050403083210e8101860c0818302820e9c29d88090e5e083c3e383170f5212640c384a9100e0e8c1bf86a50dfa0d640308a208a7718ac0f281810306050440043a78302060c0a0881109320c1c18e878b0a760e9c395453b8302060c0a083170f52205c0c38309101214ec1c187c700aa027229dc18703061a943bb875d0dfa14ec03180650eea1cec26287708e571cac0ea478b8302060c0a08817091a1d0607888128e5f06040c1814103a21cae0f288008e5313b426f471987322972246c315061e0c641838323064a123238bc05106de0d7a379c1c100811ace0e0818e8d5714bc25a458b8a5e12da28bc58b06751236154842b10110fb628b84ae87ab0f5424683ec8cb306040c18717023a1bca322c1810306191231ac18103060614355811d0d6514fe0c081830a7e14ec31a45398302060c29c86458cb21c62085c1810306042c32243a7893212a402a805d074d1c3e1ee89348e1b0a9c122800903a91c1e23a84028e07081c0d240bd845a02f237fc20f03ad02561c181f901291ba627d855087730d7c1dc8a5c8dcb13d42ad854e8dc30c9440a46db870608fa369c2bb0c551b2e10581fd063d1b0606286bd848a0a34123467d85ce064c38681908c6f0df431b8a068b7b0ee4280867d0a0216f436583a48d770f741e544a3803e2842171c42b054b0f2c52a854082c30b8c15284a302c1177606285dc8d6b001403f46ad83020614351c40101fd1a861f380fe8d3706040c280bf050203f234ac3eb04c628c2345c3450d0306ac25d462f830e060404e45fb830e06041ca809c8ba7031437f402f868e00ba2d6c263033d04de0c08185018604da0cbc52f0a11029e27e84ae805f061c0c08183030a000c0028197004600bc34586810d2a) (ReplayFast.packedGroup 6 0x11438181d3056e06d411545a587ba1692324c1e506cd0cfe3b183eb0c921692065c7ed067e005c00e801b01961bf433487bd0382189435446fd867e005c00e801b10920cc419586c3125a223c42d88c686bb25dc05f8952867f0d740658861001a1ff405f833f01e21bf23fec35d10cd1226208852286bb1ff41ee848910c2212400680f106ba26ea444c9db1376215c2f4488788560df437547fd90c20034078835d12691d8e198832b0d85032e430811901960cfc00680f113a11bde30986f681971ff4217811910c2032c41a833f0ec51ff63fe8873885e04ce41a842f054613cc09983cb07ae0cc43b28288894f0f7425382a5049215e62a9819789e6065a099c2a30c22185c2e1864f0a1e15042bc8133024d20d600e88108ffb2184151842f106a00741ee86bb0c8a0a9430885530b8628dc1ae89c30ffa237a065c119078e218406547fd83d61ff2438c4f30a5e141a3b2c5e3059208e43b2854082c7081c396804502c60b9c161486f81e226ea19fc0090eae079419f486981e225fa324c3290c91219e00680f10ff61d5c4ad486189fe217e00684ae90b707043124859885e10b44fd4849878e2122263c55b098d21561ee86448197037c065485383d2213e15581d49093003425784ff01e200f41ae89b0908710b41ac483d87821d62042c71706de07cc0428786907310ac35d472b8e560752286c55b0a1917ce0d585f28ffb0dbc26647e38f0e18943ecc2490356289a3cec3dd003a19123c1c2a30de9143628685090b321f8a287c01b0781139e2b1850e89af139c26b477d842e28b23bbca6f146d170600e83c0867f0c1c18782c303a9011e0068838807b011c01e80df0462032c00680f1067e08c41ae433f868220b419f40478b82011c399473589e61f62399c00d0c8703c44e445c184620034078835d800a1702023c35d008e00342e5c0f11385169e29c83e70b490d7602387ed06ba0034078801d0cbe2742023c7ed007a037c1ae85a70b96003407880471171172e00e80df008e197c3ce87568b4f0d742d3803c8b831d5c0f2830f062a190a2d3c3dd003a001408385a70b6a06ac20c877d0321169e2da8001146a169c1e485cb0e650d761ae800d01e225222d8c42d0b62170237ac2630cad1ba62e382890c96170c2f1873486bb00f406f800d095e13cc1ae80170eee19ba1aec341007a037c11880cb001a12bc27984fb12961fac19f865f12890cfe004835f067e0d0c52e835d07fa03e21afc389072212ac1b5843706bd197e21585598782192c30485588c330f9c325403d8462003400280090ffa006c00e80170c321bd437481f30c4a1e1c3a780f112e213a4448825d007a1e0a30cc7fd003a006c00684af09e6186432f8331094e19bc46682490f0d197e00684af09e613ec4a546198ffa007400684af09e6197a28dc51b0a710fbe30c83ee8ffb00343fe8839895e13cc435875713911ff63fe800d095e13ec2798839107a10bc4088834907b21d43ab89d0907302fc409875712fd20d649a87eb0ead203e216823e8ffb00343fe80f112e11d5e002800903ca1d5a3fec231101e1fb4118800d095e13cc3fe80cb001a12bc279800512b61fec0f2818f0c561d3c15582ce8ffb25cc32f83c10ff920be21588118c261aea3a0c42b0e81203e08c80ca896f0c1c24f830f058612da405c36b086e05da3fec6170d7610ac4b747f3885a278a3f6c00d14d91f8e20d83e08fc311fc18e47d98a5e1e8c284846707c116ee0ae85bb0511197e32f89208fa710bc151872f82ba1cbc14447258e4a147a3e1c01b0b2916ee2dd80ea8f7b221c05f88888f7313cc4d247af841204d23d3c4f30f4714bc285479b84761e460fb878b854211ca3bec24901b5066612481988eef011c44941138a5e147a023c1c1069a044c023477588620d5a2aec50b0a1215741f041cf863e1b2c15a81ce8227044c25d45e98bd206c40c8877d031d078e3a581e30c591dc612c81928bef12142fb47658aa61d923b4c1f7033306640c847658492143210cc26304311d8e48e80c112551bf637e895a8b0f098c2c341cb8c3a072c18b475d8036236a1b9c37106e50e6e1fe839b0685125e24b823a8eb310b430b86090ab205ea3a3c42d0e830d6453386ba8e77110c1af41b383f608140d94737815e01fa39ac12901ca08ea397c45902511cae0e981cb8542072a318ca5d0c620d7a349c39507761d82268c7610d26116a210c5db0bca1342206c42108191c9629182f30e791c861ad872486830d2c1f883408e2b0dfc11f471386fe286237fc2b703ad1bf605f897e8def0fac0bd46f5923a030c49846f1841e1872377c3c106fe15fa2f7c6090bdd1bb600d88d88da3006c36846e99196030c45f46df890a05c2098c377026115462b485508da3007446146c38c7628e431142df85be075235fc3dd11991aa645f80bf11811a7610480ce8123291404844978252125c2f2469383ee0ddc0844689803a24a2337c01d126901f6057807c8cd3247405f89228cc7108c518465f817e249a2bdc5ff0c2e15ea226c3f30899197610380ce8cb7081c30e4659868e0cda329c49d0ca519261f581548c8f0af40ea4645885a11c2320c27702c50cee1f5833a8c7f0fac51e86228c770fac19c4639841206a2248c41107c111b6248849b0805020603e808108da2a1a1b9c3730955)) (q (ReplayFast.packedGroup 6 0x1bc06581c7018620aa0e3c323039a129418a84a906320c1c16581c709be0a0c3c987f11036087440c826307760d3c40f834707f1137e06580c910550b2e0c3818108a608760ec87930f9201b40f587aa839b032c0028187030a010c020882b0192030c40d87f1036e06ac1a28819069a12bc131881f122201da037c62100ba0c8c25481e50932061c0c08183030a0734037803f061204fc0e4821d01fa026c26186ad0752137c28c84ae843b0a840c38181001e004400f809b062a0c3c18c83070f9220043f887df0f5a057410e406f91e207940e6862106b6232c40c81d906c60c540c0830f06320c1c0c2807b0022007c3ef87ad00de200416581150fe124461f584fd10550b2e16583b110561c0c40d48f185fe1882465c1e5039a1884191805d001e1f7c0c0801f060e0c3c18c83150f5a00440ec8363030601bc400813d03921c9a0e6c62103ca07640e6835b1172232a476c505095d232e3c9836300ba0c540c38181061e0c6418387ad00da02743e448c787d6192a310c4a9093e18822fdc4fb0bf5073601f81cd007e06040c1813f06460c3c183848d14a20b0a379c021030e061437948c1803a006c3d048b983e622e23c7c017003a1e3a45cc8b906de209245cc4a9093e0d44310488f88460a8401f4885868e16322ebc4f90bad21fe0d381a905ea0c7a0d3c1a7044a06a2245c417083a0eaa235c90d12220df448544678822119c255425f85de0ba4181830104be096c27c824688670dd423584c887a70f4c245843290e713b425c47d380a2003a1e1c3c306e919f6010818e8c8f13e412a867c87bf0f7c3e9436d851a0db2188c28d0c8e0c4452d48618ab61b942a6847908ba111a289c281034d081e1908539040e144c257485389f20912268c20d09a11fce3f9898112f610ac4bc47f394ea10c421789be8b3316644f489870862277a2ccc599085e10ac4c245998fe6262a1d2c50501920e921dcc5990771212602e81d2907b09540c647e381920fec13c81028b7716ec08547d9803e003a135c0c104d506b60fd81ac85bf016416f813c8dbf24f41ee89e68b77112422f874284eb07840ea41ad835a09d204fc09b0dbe027a2d1c5050b4509d60ed85ba834709d40d1467d8cfa09123e9c4f70749036e083801501b50ee620883b88f471174208847509551e6e1b283568a130a3414985088b8b171411c4791885e1cba3c1c3e70a4d1ba611186e88817298420547038f22004438147798bb617943cd819e839f014c0e74369809a0da21afc05b06bd06d602a81b4816b007c05a464d864a19322dec4fd0b79120e02784828e77016c39d476980b2214a3a5c36f01061c5a381c0cb00f51ba60a382f5042918c60fc821886d30da421d86308bd30e642c3c20f09c1152e191886e81f30d2c07c44378846051a1b4c631086e0da203dc32300f515060c987d9031d069610481a489a307fc18f41e38ab6152a0b1c393068504ce19f81630266006c00b8331065e16c4268801d1282219c0f144d191e2270c31281c11171078e43988608267078c07b81e30266058c268836b150226d442685e889a3078c43981630a8227ea1b5c645065a14a2099c1e301ee04ca103c1c103330d3425d413383c6058c06f8133040e1da40cc89d6840f037c3b489b48267221442c813313f5078e0f18163040e0dac41e870286d720f44e1420783c6058c4fc87a30a81078e0f1832114da058c37489c313c228043bc82a306d623c20f1c16313f2161c4474163867e081c19181e300ba03c40b1801b002e1d2a0b1c231064629b408c816301961e0c268842f05461f4c424478393fa1f4c48b41e3867e078a3bcc2630fc5078e103832300ba29b407887790f06004400d801703c621fa3c1c7830d2623043c8c2170f2123064f787d312251e4613186f50f22067a3bcc8a71376274400b86930fa6241a28dc8c11375081e19180cb00ba29b417f80f102ae081c0d788bf0a3626ea103c7830a720f9c34982068e971e6443f874b114d1c0e0d8870310c624642f487d314da28022ddc18d0ef2063a103c2070fa616ec13189ee840f244c48d8263097904d6103845500aa04d2460c323150122fe0db81a6916f013c3a5489183ee222e1bb84e09113013c0f147a3832a13ec257800711111da629784fb046214ec32283e707ae29e429187a30ad60a34141458793b626ec53682630dea161c00580070b2a0a8412481d70bb61da2374c6450dd20f744a546e9885a0a8c37a86e91162155e1a685568a832244216888b0c8a0f5c1ee854112852246216888f003a224409989429123005c00d89bb11de216c45b488f910a1e0a445c9fd05461ba445b81b7034e098432b488589e610b432283d70f4609242c389dd0a830a8c2a0478393fa1e0c4ed4867864229b20c8c1c1004206423a6c05503a917a600385e88333098c536800b000e1d341b587c30542176c2f281d7046e07dc0cc4861803a251a1b5c01b0de9029e02e81e503aa132c264836b014d194e114858a89a30c8c17f805d0d2613cc007891b10ea0044268454189e61e8c43882490aa608e4329854090931ba4442416380aa058a26bc4d70be51ff62ad84cc8fdb13b425a47bd836e12e2042c005001202123a6c1e311d91bf60f286a98ab61322286c4f50a1919a612b874c8be7283c50483370be6066a0dac455040e) (ReplayFast.packedGroup 6 0x16406682a1027a02f400480c701961d0c3158473118204dc01e81f7087e16541d485db041216b441940cd805e016407081c9019a10041d080f110c51006017805901c207240668423080220d407887ea880300bc02c80e103920bfe066828781e221aa0e4c0590302060c0bb813f018e046e065885c81c303841a8802f0a32061c0c1823d01e21eea070c02f01c2098400d836505fd03860c38181005e006c1b2811b00b20d4405e802903060bfc14380e10d2e1b5403181c90e150a1e0c38183030a1abc34180630d7207260e481a88237016408d8a21050d0bfe02c82e10c06195c143c84b06ae06040c18423085604fc0638844823700a437a883b144606040c18423085604fc0638832817b12640c08183093e00fc143813c8093102c170402f860e0c3c1618499093e00fc225847303ee1d0c1bb805d0052061c0c08185017a2014017801b02121f3422983bb106220fc0ac8217068a0d1c0d580490f2900be014818703061ec408d811d00fe0e340178109107e0eec3e640bd860e0c3c1618499093e00fc225840105fe02f221fc029030e0604229821903ca206205ec307061e0b0c24c849f007e112c3a1843f017a1eea21fc029060e0c3c1618499093e00fc225847303ee0ddc0c381810036204c43a810905461f5c37a8453106d030e06585ea81170d9451140298052030c3fb808b06c6061c0c18365047a1e921f2c1f7042d030e19184af005213cc3fd408b8052022c3fb832301850e8606383a0875708240e942ff89ee0bfa08ec01f075604721d1c00b000e18b206bc3770b05022e014808b0f8a0234061c0f10ff5023602a83210185022e01483e50ffe022c1a88499030e0604254849f01120d5c30286090bc628d406b844b087e0c84336866107460234339443f80521fec183830f07ca1ffc04583570c1218142f18a3501ae0d4424c849f089600fc07782c281af00a43ff808b06a2126424f83b10a321fd421f80c70fb61fe422283cb007e0a8411c80d7078110fe01480590ff60d4440a81cc811700a4211843108561fbc3fc80c701150f9601487f100521fec2ad8351030e060c254849f07660dd43af43a18302060c1d043ab80de18b208dc0230235071e02a81c6874310fc02d813e84b713ec29141c790ce29b4061c3230185034628182bd048d0336191800d064a073402140c38932061c0c084a907420272021c499093e0c8c19284468053071c06184a5093e00a41f28581008500e61f38154805300a401c851d107e03443ca83470fca00540aa83e7108e13dc1d540298a3a12a406884a5069e00e441f8795068e1f9418a818703060c3c24f8185108a0f841ee86f90d3e1b1406680290e921cc412d818907661ce403187b08a3b06140c080c30d450fe62cd819e842f085c0cd40c38072030c09bc0cb108904760c38183003e01fa017c7b1003e00bc3ca40438072061c0c180430f620ecc40d40438072210424c849f008602fc06187e5100a21142238019085a00fc1508a48808700e402187cd0d5a0fe2021c043084600e44208181030a04dc4028059023a073209bc043084600e442084990302127c0c28119088e047609b80fe808700e404588051082126425486ad107e0fe43e683a306fe047405280430f2904760c3818103061a3434c811d0d490fe624c8187030212a402a862f0743026c10783a087c71f9c0a587b2838f03041fc413787ce00e409b81c6805f12942548335005d046e0c381830c5a22e403f40d18072010e379881a805f0d3c01740398072030c0c081850085022e0c0818300b204fa021c3fb01fd00e6021803910d501de5368400808708c40c08185008602fc03b855d011501de03b8a6c811703fc07e83e704c2034203bc039008602fc0c08183030a002c09f80ff08461fac00e86188087010c118848d0801010e01c881310c61e743f5403980ee13cc05f82310072157417f81cc807306040c28077017e03f407f851507ce098434d84f300720cd4118808b1066010c2e38796811706040c280bf01fa03fc1f3826109e6034400584ae80ef06040c28231080201dc07e80ff0a3a13d424c849f05fe111c0f14077801a2a0201cc039019601da01cc181030a03f401c83230236022c03b82310302061413080ff07ce0344540840080730f8c130803887c706040c280fc80731ab408d807703020614350884d0932127c0688807088e10b401c803e8237022c118800b15021572068c181030604f409f82a10cc5022e3f5808b017e1ab442b408b902601dc0c38183023620b442b808b02960ecc3dd408b905a127c25283e3030e06040c18319060e06141ee868f0dae1ac40688471084610b443183bb07660c243eb87bb0726022c05286e30f321bec10a411b84620c3c18a825d093e12941f183dd0302060c3738711023a046c517407780ee21422aec059080112de02d813c8803126425b4077807a1ab2021c4a5062a0604187818501fa03fc13082810a2a0f9c200883310a2010c010825b0ab9010e0c381850082010c0d5834500ed171e4288027094a12a41a783470d0201da1fcc181030a0fe228cc4990302060c24f800b001a0c94222813e89bf180c2e343f984f203f2165c1f70135087621187228013061c0c180090d69073624c81810306127c09f813d058211120e3c713107d01be1b181e50c42)))) (q (q (q (ReplayFast.packedGroup 6 0x73206cc22506260c1406c4401883612221dcc2bd017709141dc8246812f025c05d43e387060eee1b2835487730a34239862b0ece00aa1d2c1e50ed607540e981930e9e08941b64175827e05d40a242ab80b207540e982b5055607ec03441ef814607bc1d24139818204e40b787e28767031412286c100550be62818059151a07b4275417185f205c21d8c2c305d2074a1d4c2e701850e9e16b806887470c941918479088903fe006848508fa03fa004c0090bad0e8600d847086e712e425a8225053601a20bac2eb02e905c6243817086db0b44174806886d301640c3435f89da13721adc44305820e9a1a6c017003621ea0b5c05502d6059404c81d70e5a0b0a18fc16501f90c7638789c886330d34274431585a6051212ec30d06260972188c477068500fe07f8103083a00fa187c16501fd04e63f183fb00ce04e4051430784c6067c52680ea85ff1fb40f884e085bf0aec12342dd85560b7a167c18300f50b2e27d855085530d1c361428786fe04ba11ec007095d00260048646846b0024268422b8012119a0f7c009077107b60048310839f00243d141cd80120db20e4c00910fd03e600480f8838f00241b441b380120dca0c3c0090f5d0616004835e830700243ab41818012073a09bc009116d04b60048720825300242d44125801206ca091c0090a89047e004853e823b00240f7411b8012047a08bc00905b9042600481ec81c7002436540d980121c22063c009059d030e004822a817b00243b0408d8012116a015c009005501de004857280df0024255406980120c7a033c279149d019602b871880c70dfc0ac405f803e04b202dc0ff007f0a4408b402f86fa087a014c42b06ad00260178a5f001200bc01f80cb07420c8c1434009801200bc01f805b074206040c1813f05fe00a40c08183005e00fc02d813f084620d419f87e6801300bc01f805b001206040c1805f027e0d6c1a1802f0302060c01f805b027e108c1d0832307ce003c07880110c9621aa02fc02f007e0e8401e81368087041c2da841901b100fe0178323095e294427e8076805f010c24f84a900120dd40c3818300de29ec011802f084600fc1b188250f26137c1ab4043801201bc24f84a906ea0e8c25784a9093e00241ba8317007e1e3c1b1830f060e010c16184f90a0a218c409852910d5010e01482bd0a0213d4423886b0266204a01fc009093e12a41ba804f023900be00484a50932061c0c081830952127c1ba862107ea001453d40098012004446081870306013c03f4009805e002439d8029093212a40bb805d0e86071c211843d06ee00fc3ea87c70266032c3e68503057a165c52d824707521f3c0fb820904c20fac0a187ca807f00a402e803f0782185c183830f062a0c6415486bb0fb900fe39784c1021100260c38183007e010c02f8043005e0c540c08183061e0c64183805900c6110400480c280c706040c1805908820732021c03f005e010c1b288090302060c02c844102360732021c03f005e018c02187dc80c700a4017803f0782185c252831503020c3c24f8319060e061402188130dc20aa41f083dd07921b1c071871c808706040c1805906ce0b04220813d01960794415403f805e060c01f82e10b86071c032836500c6010c3e0814b0cca2a043eb40438052057402181e50801019601487e90fa2052c0ae8123111e031a031c7c9005206040c1815d0daa052c11a4043830e06040c180430daa018c34b4043830e06040c1806900ce1a1a01fc03f005200bc0c38183038e01941d987b50f3e1cbc216864d0f6d00fe01782a1007e04640218a6c80cb061c0c1823d0d6d00ee01086b2805f061c0c180bd00760194017823d0052061c0c087bf0f6a10c4046872f0f3e01541e086090392087a046c01d0f4100be52f802e80cb00ec017818703060ec402fc23d0f5100ee02f8125003602f4017803b011a0194404881706ca288c21588ed1019019602f8125005e02f401d808d0932127c2258065025201540c3818100360f04304835503930ddc04e4129805e02f402f81250932127c225803b011a019400d8865025223b442e4129805206040c2842f0c961c7c07186c880cb00a400d8187030a0d9443282e10b8623b442e842f0c96049c094806501c61a1201dc01b005207241b288090fa2057401d814b0fd1072600d8315061e0c6418380cd0392202440b82a90856288a0e4c2cb00520c7442e81c910d90c76014872f0f2210b443242cb8fa214a43ea41c988621cba092c3b1005d017e01783b1005e049407281c908aa141402f41c98932127c224817681cb015c3bf405f824a02f41838499063a0b2c00d82e10b8605dc21181270e020494072837700bd039602b862e80bf1f0c2ed81250392006c01482e10b8604941dd805f017a05dc2118127025203940af83e285970eec00d880710061d0c1bb85950bb60724130878302bd072602b818703020b2c0cf4125805e126424f81770892102c0e48499093e05dc22483c7024a1d0c0178377003614140648323094a057c1f380ef0b910726014801b017a05dc211872f0391102e28280ec8803061c0c081830e161b3c0328690839329243e0412590a20e8440340e1868e056205ec2a1005e02f4066c5050065031e0ae8124817b00fc24c81810306127c2248445018a12da017c029093206040c184a9005e) (ReplayFast.packedGroup 6 0x15ac3c28509039e14d429142bf927e0f744fa428d88ca0f82138c2bf0a56014c0b2878505b6177203bca8d0a560a34138807683bb007c1568055015e02040ee83d3038b04340e243d3855a116c230438580aa066a1bdc37b070a10241e9443782b610da2d6c05905821614374836688ab13d422a45a986fa210a2d1c3e70aa916861c1835480730d1401c456d846a1bfc03441f189f612bc11e81f081b312bc43987ed0016036414d871b00d208d42b687288b370984137827f0e5607740344597885a1c522c3c38703f205320cdc503033515ce1ee89448adf007449644c5870e057a0a1c26307d6050a1adc73b06ce13141ad456b8e3601a407186748ac7006c45d455d91fe058c482455187ae104418e4545803a23d22a0c01d126114fe191852981e226c224ac8d7003224b214fc055041e074a145c269092a093c298829e845f015408d822f0515147619384aa8a330d9425544e5874e137e27684c8834f032c0d3440b89f612bc005871b08da17b4034826d0c350ef613b80d0857b013c3ec4199836e06620f6c50310be0af20cec00b077a19d20cdc1ed01a104c65048a0f0ad206740cd826103ee113c09884e4848f13fc0d48246841b0f9c106437388160dcc26f45078c260b3226fc3c70fe6137a280c33100c513de2f3876489bf20d449144ab878217ba205c03712f50ea6033827903510dce1d484aa841b09e429141f180161c6c27d80ed0ad213b41af8729041e08340ff840b06e607c454441c5838a01021d4c3a9003a248a1d4c4df12ea0f1c27d85950bca25fc2ad83a9032e0a8451244df81960af615e80d089af098419c414d829a135a1cec39d0b0d12ee12485a0857b140c257885f001607b615e81ed048912ae326897a85e703f43aa810085b3092427b8622834f13fc13b81a6845f00ac0eb411b82360ac4255419185e625e44928995040e263c26f83dd09e6008426f803b0322070429785d105b2162c25d822f068a01a4361858f129a0f9c13f852289d70ce430742f3932a25e444d84f309be14bc27580f7131e0d1c154858f129a0f9c089852305e609bc12cc259090201a4278858a89d713ac26f44f787ae1e9a275c3dd12490ce65078a0906721a2c0ce44df89be264a274c1e50e56000c2a044df8dc2265210dca0706fa086a245c281117d10d6326848d09f6156c29786ab0752065c25d84f1039a0b4414a85210ad601a21efc43507bd0f3e1e7849082d305a404e43ed8e0a051a1c4c38907d911460f2874c87fb299c1664111891604421f8c1f30cf50e5e186821487170a8c11c42a787160e5a02dc05b0205030e28280bb092a0a9c15880c3018d0fb61fe83f087a711441e9433d8036005c43b40f987ce03e419e4393802e228a0c7c18f00d1058e1c9835f06460fb40b141f183e208d426ec53305ff07140b941f18e5215bc2b881f105fe01a414d887289a30ac4034405780ae0394032839908be04ec050816d089112de4d58979137e04cc4aa402b83fa082c015836d0e9912d60fd82a700d112ae1538055095319d403441ef80ba07ba252c3e702f9127e13b863881d705741f580ea8933098451f443f803e10fa0d3c1a704850e9e17483a6892b0a3c14a85a28827104c2014397872e01ba244c41708ad0a6614c878c890f006414442eb85d6026a06dc5b50832036a242c3b103a9018629781130a460bcc03041a7834e091a240c259037e06ec03442278446089c04040e981d229340cf44618096075c15680e2878b0a04081434f8a5e162c25d83c5069d0ea643084108123004c048411f8906047a028c32300a109060628240822713cc08942df818a0b7a187c0bf061d09d6153827486370a3c1d440c188c20c6a033c0c100cd11fe291847f0a41096612c8563032d11b60fd86748897008403d41cf8896073a20ac5270a4211b42258481082a01ba23ec2270d4e085222ac55b08a9119e04e839f08cd0fc61f8806e88f30e1c23bc37d12010fbe1eb841087a30fbc1e84467871e01ba22ac2f705d215321bac49b09420dd2208c55b10e101c6064827900ce0fec0388410858b16f413b82c48823141429343b380b20aec21383b303a909f621686da84db09f4136806884a7093c1298068810b10bc3bb83ae80a301440118085001d096e1a3837d02b1062616082ca81af035c190895f0646258425680070312259c4a78787032606442e888d30212225c1b2834702aa18341f389650ae2044a06bc0d712cd062600b801b112e115446940d7929e247c12a832512c60f7400e825704b20c844af832312c212b429780d712ca0df42d989690822096a06bc32312c213b40b981890376132c034836301ae19fa22dc2b700d1115642d894e84830aec120409f809602bc04f4453864200f40074043802a010a12dc52f0226096c2b58282855f0abc2a6425d84ba0632225c4950942100a208c4f30ab6141c2088707080611fc0f1c4f503c5111e1c3863e858b069c16241a98a46148417687e0834f069c0d4878906d9026624280990ba5025e1df809688870f9c29c4441865e0cc42d8443f86461f4a21ec43d071a0044444418f8376063a21ec01d0036005c43c441d849a00aa205c4a114ed0246052809102f10ee628183b884070f9c08140b180ae195203bc04b02ca02fc058806900ee16da058c04b040602c404d41cd85a2)) (q (ReplayFast.packedGroup 6 0x240447c825b09162202030c42b08c20e8202dc4610b6500d601880350ec60c8c0788121120d00d6018803500ba0c8c0ab832301e2241c1d48436806b00c4030832301fa0c8c0678513050201ec1798035010603c402d85f707f5018619180fd00c2033a041c323070e11da03ac71703d60dbc30e847d010501860fd876904f500c60188061135a04d44d0805500e901860188061091a26fc414895701560dcc16d875d03ba0e4a030c031135a01540308135134201d613181cb0eba0862030c031008a26fc1be89cb135a255c03083730fe60a8c01786370c0a0f9c2f1849280c327242798060808b0c8c3214031806201144d5837d00ea04144a883eb067613f42fc89b106e60a1427a82c10b0a07dc26c85670f0104160f489aa80eb26ac1be850112a226c422084f306e601862978103033a03c2022c03100c20fac099837300ea0b042c2804503ee04141be821b0dd6050c2b3842303c62692082c58503ee0b040228055133e098c18383f901d2056c1a28347020a0b7436e813d1142115c33540758062018403a837d110e18fc1ee893680eb0fac4e1852f026a267c13183390bbe183c16c823680c300c4030813500ea25544a7837d08820dcc2c281f70c3e05344688601077501d603a81e986fa11041878372829f0f5c20889c28157015438d82c10c3e1e1203ac135133e015403a84fb138614bc208871b086a0f5c0ef83450952148a03ac05505820c3c1b38165029e04f41bb82dd013a10e403a80aa80c300c409a81e912aa25741be842b1476256c1f384f30a5e0184392867301e107a601881e906fa11041b9816505ba0df402a820303be05f41f3851714760f74215893683bf0984137827f0e56077c03442038f7226942aa852f033a040a0f4c031133e271402a89c309e614bc078819d02060dcc08587f3054619c40d482e704c20b0c0f4872a820701543b4810303ae06a415a826f00d1040e10580e304de05f43f0852080630c8c294803106461c0c09a8554806314fc1918135006203f6078895a8063123402a8031023211bc07e842f0546080c1f3810304c208ec2ef85e50bc210dc50786150c9e17541d785430652134c19b4203885e046425e8a3b04c20ddc31a810281fb015404484a501fa080c13087790e561f0c47081e70b3503f619180550af6143c47082bd115224dc1a383dd0b1d00c6191886900aa059416e803107ce05f43b3826f00d2038c11688488063059416e8323152a01542bd849d0aa203f4018832301e2229c1a3831d0b1d155607889a4845b08b404d4031821a00c4071809a8aa30984137823b01c61e2a237c16d02d616ec184427987720be41b980d104c20e141de827912aa23e44a7846f0b51145627f83b28a0326cc44389aa89ef161c30044c5936625444d5865d019e10ac47e81f70e2616bc1f3815b078909ee2dc827a894b25744d3865d1211087e1be821e89330f04144861709ed0bde10a842305ee09fc3c18a3a8927164c24c823a861f0b042c28165029e0b7421180e3147609bc252410f821e0fcc187447b80ba0c0418682150e5911de078890680b7017418486350b76124c23d805a82bf131423b815e89fb0df42aa44d794420f8a125c3d70495091e26b824688831104407425384a61622254c3e70b1d110e195860a864f0c9c2c144378b022692070c01701c10fee4e4831d0a2e0f9c1e2409394ca024a1d4c58702f10126009804886c322a400a893682430e1c0bf40ad875202b403385330a5e0482060c0c1062d0d5611a84a881830dbc38b81eb01821332134c26909f90c662f882e480e3032428283fb00e20d82048c091086e08fa02fc20700be140429c83e70b7e04be2d2892a80bf081c02f80b981ee270a02fc20708860d5405c83550632110c02f812f003a184c2be412f8a72199c1f38377025e233a1aac3190886017c076851506ca14e433383e706ee0d543028a350aa20f2228ac3211502237a02fc0ed007a0c8402f83728887081c076803d088603b43ae88db0ad6199a221c3190642017c28a40b986ca15fc22180b88aff24dc1ee85390cce0f9c1bb859e8afb230c41c88e08aef14f4483456b87820d941bb857e8a2b081c1b941998a7222fc28a81988aaf0f74295c2a301090c66103852b023203b418c84b684f701a4102827a8a9f012c22f84630e6d14ae2ab82070a4b03b407b89c883a30a84504854f03a10dae220836a843f168c10f450181da26b227ec24f048510ce131872a837306e433e43b18f36143c304439780ba212431582e9072e0ec2088c0c90a0a04421a4c4ed03ca1dbc1a4843289ab007400d88c88983006c470415d803a24ba04ac15d0862025225fc017114912d600e89328957005c44e449786e605741518431092d11be5318a2c84331bd4260821885930aec02c842904ea1c1210fc431043e0a8c30285e3059212fa076c4fd01d90026011800888cb0d943ba4461865214021d4c4ff0751089e186822688b7081425a431188ea0c421e7c45d079d030e06480c284b7005c12d442584c210261518525043d0ece16f83b305de109a202c423047d092e20889cc82c3092c0b043d583d602021e9c2c10f090eb6160837285b70f0431985ff06fa12ac503823f02b20eb42378425080a0f542be857709a9073e27a80ed0b0a082c16080530c3e1da42ad84110dca) (ReplayFast.packedGroup 6 0x8ba048c0ed012102a626780a881cf0c8452840a981520c84528807481630aec06286d3016211ca06fc4b30a410356281885f070902fe06f843f092902a601789b7015202fc068c977125a15bc42a40bf8a2a01d2058c223042a1d9c12f8240815301d4017809194be26d2044c0df0db501d6044864d00e9022605480890122017a054c08900ea00bc49689b70ade032c05680b111fe0e0c3a38977015210142d640a9805e0e0c3a38977058206dc30f80a906ca235a058c02f135201540da899d0e3602c400f80af0c3e0f52058c055125a1c6c1ee88d706ca16c410c897707a6254a054c3dd005e26ec37284230b220d140544091891a01d2044c08910ce01d2044c075005e26dc044802f113e23fc06f809112ee09f4056c51b13690246160805901960d6c4da83830122187c46b4089805e26a44db80df113e24b4410881d00ea01540da899d091a26d40448977101e14ec3228379070208641ec83db07a10226044892d0a6e0464160858503ee02b44a9835d02ca0b7418b8784815b098c08385d5033e03a42ed85d907d2123c2f180e702c208da03dc3ef137501d6017807501da0c944374075815a01d405f852500f603dc49a407b885e20d203ac0ad00f601d44bd8923003a034203dc07500f626b449589b3095625d4217881080f702c4056807500f60dcc29280d5071a03f41c6890110aa23d207ec27d010e24ba06ac361121209f44e24087854610bc1e085950512185c2f2845901aa0eba03dc075015a02c401e8087072e01ec0f58024810f0174046812908a608140fd80970722009438b812d0892118c04381e701f317b403440b1815a01d405f80b1135a24ac255897501f221544d540f9935a25d421783950c320d0a058c0ad00ea015405887f30a4a0e3409281350ab20482058c39501620c442dd40d581aa049a05fc0bf0159035606a838a815b00bc4d4892d137a26dc03a8977137610bc15184a680eb01d4056805f1016199c1c48538819f1a4c02f40ad80ea00bc4de802f136e26a44968059019e26d421580ad133a1aec30886030ed21e6c39188d711fe007c05781eb0c3a10cc07181c512a502b621586bb0c22180c3cd872311ae196c47f4075871a02b403a80fd015a01d429280bf08561b6c07c80f7120d03e603a80ad00b2049405f8317054207ac292842b06420e6c078834103660c742668553054902fe07b89d0815b01d4017892d135226f44db842b07ba1aec30886170c0612743cd88d7062e0a8417180ad047101d61c68105017214fc0a68693017e071c24d8074817f05343498025017e03e448189a10c62255a07cc14d0d26009405f847b01f20e4401e814f0846160418e8470829f01640bb875302e903e63a18309084610ec07c864a817f02fc03d414d80b20234094809702860094092807b019626b20a1c1c709361d2a092c02508a5042e0fb83770091041601781038a9626d2080c3e7022503f64d6865f1365037e4968015113d03461ee85a6819f0c8c017886e815b09242bc89ba81570c6409d40738a0a0eca01ac41b0a3d00c60d1826b08b500be01b802f096a00d401780311382271c0658073070a0be4482859712f901ce01a802f006227044e380cb139e10ac27f83b312fa1bdc38a8959120a019c158811b00e6273201ac02f096a00bc01889c1006a2414022c37f020100d601a802f138e00c44e0824b0c8a25f40e789cc806b00bc25a802f138e26bc01889c1139e00d44d189cd09e603c4297819d008a25f43b480ab0016256408181df120a148c1f3828681570fac13184eb0e7d011621582a3093100d6205802f096a00bc4e380311382273c21581350e2a2412018c02f0b022732017c02f01961cca017c031008a00d44df837d0156272c28a83730fe600bc11f84430c0102ae1c2819b01a20ef4481804f04c226843ae877c80e70c4c133825280c307ac46d4045806a00c4022838503360be413c8479009e0dcc1f5817f09fa1bb2022c045006a00c428a83730fe60184375844112a901861be847912aa270c32083eb133e0f3429782470c1d011601880df04f202b201aca5f006300c401a8903008a01cc4df8903081601844d04073935a26fc4e5825b114601844d088bf0e4e122c130812512ae1da424b40618b0e18040bc832f0b4100d60188035091a018403983eb088e1d8c26d814e80e711e403080730da2057422080838c3e0dca039c47900e603f44aa80cf0b7207dc10281fb00d20ab44aa88d90916012445040738a3a018a030c47900c218fc1ee88f480c313ec480847911f2020c22083730b0a0d9c2d6822305ed00d6018803511fa26cc29f89ab0a0210ac262872309ee266a01ac031006a11e403083eb0ec618fc1ee807309b624ba039c901110e2422030c479066a01cc03080ab02160414195832f0c4e0482082c32b065e189c082410b82160404090c9c3133e13cc29781cb062e09840d4410b820204164aa89c3050213cc29781a9062d02ae48088f91212241c0f583170c3a1a9c0558215044a194a055c4f30502087c0d483730a620aaa030c47900c21bb4260805b0ac5018623c8061015603f607e8101864e018a07ec3a9133d02ae48082651211018623c808302be0f9c05580590ed211b413680fd12aa257403088d081fb0f140808299039102ae1b9810b0fe6203c33985ca8107))) (q (q (ReplayFast.packedGroup 6 0xd601b8034800b00140b2811481fb13cc2ca85e50b8a08ec12480fc806b17ec2b4845d079e00d41f0410b87ba041e1fe8028820b0dd4146410186ca0f042fa833281fb09843d384010e6903e62c0898c81d70f7421583a081d305e40e885c481a7058c1cb40b780b2078442740a580aa038c05240a180aa028404d83bf016d02960eb80a503a503261b2842b0036288a046c38701190316084818e8187076c0dd825c817f015453e40a583b60ad40344099818a0b2204bc4f304d1024e00f854e812301144d0405b86a2017a01ec0ed0079011609a802c807300e402280371205011601c809100b610441eb855b008a23fc01784f5091a240404985690bf60e842a688bb056e0b0431e811e80b700e448480910a8a23d41ee850700b5024601c890680b716044804045807215dc19083350072242401888f50aba0f7448082cd0c2e15d4483805b110100e601b8045007214944db405b81de017a022c039008a016c048806b8ade01aa048c9bd011e16044da408f925a15bc417406b891a26d41e0861708220f5c32283cb12ee108c035406188560b841e086030c2e0d5c19682cc80b703dc022c0391376219c01c89bb008a274401b831d059a16cc30b83770782199c1c64045938600e44dd816301d100e601b808f007200bc2c089bf008a01843134045805e13b41a286aa8073023c01c8045005e15a41bf841107ae040428b4039807200b44d3804506fe10ac1ac8605146a1aec4944045805a00e40478581133d00e601c8045005e023c2b4805b0846078a02dc56902021c4a022c05b126e0074022405b86fe016a01cc097011e123401c81ed135500e62468823104e00bc2b480910dda05e409881ab0b2200e408940918ad2123427a85370906013c15680910ada2554298826f0a41025e04784f3006e025c297858113560ecc3f9815d118e192c1068954812f00bc04784f3012e0264241852f01e213b40e581eb02e6132c26482610d4e045c1b8852308fe08aa04cc02f09e61bb42ca83c10bfe185c29780f10016108413085230a420f9c2b881550792151c1a283d7114216440e18116812f1604047c08f012b123401784fb10be07c2049c423085a0eb4165409184c610841f585fd091e185419d863b01d60f241bd83cc811f00bc049802d134a0244191802f095e1b440474091806e270c01789c90122024e276831703d619ec26482d70d9902464e886d1009101861b1836500c219ea047c5950bb6023c1bb835f09c214440fb8a1502e5023e0bc84ed02b20d142f987ed03ee1444394408d8cb20294049402d805a023c04682c501ce26da047c02d093e00ba046c1a70059021e017809480c7109c2148099061100b60318091135623f401685bf0089018e031808d00c6240c016802f00c6021c2b1806301222404016802f06d20dcc37b869d11f1018e01b808f00c600b401781050c720da4043826106e61bb4260837f0811023e016802f0122018c04b89cb137e0dfc0474097805a00bc34e83690122018c0168373096e04cc024895c812300b4082802e80c719340488541012200b424689bf005e0f042ff84ed06fe018c32c83450f7a228a048c091087a00b401781b703490246016848d005e0244016848d005e04cc1e0861709f615a404b852f022614841f3828102f6255204bc045138502461b9856909f613b43948091042203e2047c3690c7210941b9408d8dc2241a044c52f02e501ae16086e480930dfc132402d809200b40354087809e061a035c059030e0252024c02d009226d405f89bd12ee10c44d482a3125a025452580c3030d0126016805d020e0252016c0ed005a26b405f89b3009226ac215805f011101260168163015100b60cc802d017e01ac2928049009a061c01880c902162702024c06b005a013c0c383730a4a012405d80c9010d01ae016808d017a025c0a1804902c603b4018838d011602ec043897c809302fc016804f030e01fa016c199069a03f4292865f017e00c41a680fd0a4a042c48488e1126e22a4052859502f217941fb802c8003108c00085ab02f229140528049011e0d4c0ad806b02920502016c52506a2069431c8369035609841b9802d046e034c322410b8cbe273a07ec34d017e03f40b18525138a24bc043836906e503f601889c1120a229407e88dc820f08241d58639034a0c6c239410580ba061a07ec08d021602f207cc20101f103a601889cc81a300c445240c9806212fa05fc867017d030e02788d6817f146c4da80bf0c9a26da05fc0950412161406840bb806224ca058c02f136902a601889ae812b00c44dc40918abe0aba045c031138d0226255855880ff00c44e7407588be01fa038c1070ca10106057801f008100c6018864d015100c6267802f015203b403a89bd00e223fc018899d011225dc04880950272254a044c0a901da133c017807111fe00c44ce81f900ea141405882df136a09841c18a2d05f6176c0ad8607043a10a2018c0a901da133c017807111fe26f403a80c9064a022c4bb816f006226d421880890e460af43048495078100c628280c901da02fc05d80c303de0a8401884230e5e254a045c0a9099e01d4282827705bd01c605480ed099e00bc4de807501920c9403882bd11ae12540398977012210c40454091899e00bc0484071815203b4267802f00ea01c408889bb0516) (ReplayFast.packedGroup 6 0x1f40fa8520801702bc0058a1d02d6026a006c01f007202bc03a8067001a002c012829f081e079c0594025821e012a00fc01f007201d40068321021e012c043401f86420c8c00f802f004a02c200fc03900ea007c33b841f0899007e03a801f04fe00e4005811f015e0ffc07a80fb0082026c03782250126039c165401f807202bc03a83210016007c04e807707e6027c1ff810d01e6026c0378213044e024c03485610bf5027e0208457095a15a406f409d889e021a03ec00b02da03fc04e407580ea00e419284ad064201f4074852308fe100c209848880fb0a6c14e804080eb019c192804d095a0c840058323018e027c01c80af143a026c0b38283082a01d42b48407023a02d203ac04d00ce0a0c057800d0016007c03a807d0e7a120c03440758016035c0a9807481af0c942568323088a0e8c23a8526813f031c01c8325095a0c8400580af013e026c06b81710829031e01c80818016007c07181e7018e075203ec151062a01f2033c231006600e403380e501ba0c4c186830500160474057801f0101039600684ad01ca090c073c0e701d30a44147804081cf0b9c00f867900d20b4c03e40e5815e002c16880e506da0bac03440e5852e0a540204067864a019c04840d780160392033c04d00ce035c190833f1339039617782f10135037625683b281b303a4078402d805a039c072891508220f5c01b890f01b2243447d80ef01ba108c1e586110c061e6c45e812d08d60d62077c8fb01ce242c072891508220f5c06c890d0076049c44188bd067a0d1c08040e781ca14f448a40e581b2243401c8037121e10ac09b88bd0f36181451a86bb11ed036619180f100590336034850904a500b601680cd122500b605f802c819b000c48340bf836206b40f282210e8a07340c640a380320d1c05140bb85d2089410a40b381660b0a054c235011e075a04ac01b11d1008601082ce811f1ca417684dd06a900ae02a811b03ae00ac12240838062268a03dc4ed09ea104426386a901b207ac1da404d835e0112025c0af00960594172804d08ce0e3c04983f4807b00940018094804b009403b8025000600e41a8829f041e07ac2c288d706e60d9432689b700f616c2012c03d000600e405f8011000600e41ce823106a2017c29280bb07ba0094322808280ef000c0434065800600e202bc20f081e01dc1cc806500ae103203bc0e507320194107829f0a92130c271406b86fa221201ac9db08222772019c003006a02a4001803301da00d44d6803902c60b1c02f83e7095604ba01ac0e70067000c01989a9006a26dc035832301de26ea035c003136a26ec0358003011e26f201ac003006603344d44033806a00cc00185bf026500d600189b10067297c0018077006624bc00e8138806713e4001802f006610442ad8034806700cc00181350273000c099c133005d04d600e8331065e24c40838936806713e40194133878217fc27686ab0b160d140d583371122085a03bc00313860334001802f007204cc4e4836b067e0dcc03b895a8267000c18e89c90cde141c4e8407780ee09c2069c00306e5031e16a807c8167084c175406f80de02cc23340bd82c60794424862b05d21a4c09080bd01a611ec10a80c7030a13c41a584b882630794315884900ba1bf4286822904ae0db2095c1ff09c903760f182ed0dc900ee010803b01b904160f2812108a201540e981fd01c600ac1d3812b0ebe132408284b109cd04b62ad81f309bd04a633f812789021892026c04d015e0e7c0b440038006042627980f1047a03a206ec1090ee20372090c257024d03a600583a4818b079420881110306079437e83df07861ff201dc1bd0b9d000e09b876d0076233409080c5000624fa01dc13701d203140ca803b01f3058c0f28693014f212431582e9042a089412e403b825203a402e8323018a065406181e503060464424862b00760ba410a80f911de27c4219896d09d2098453684af13fa029c2ab84ef132204b405540f981d201741d280110252000c07c412d82fa0c7c4058417054d03e607481e5109204640ca80c5018618ac1748215054200ec19188eb116a0f74154834712d6163c1f38a6d13ee021407c8769014a09bc0be4129818a00dc47989f50032000a08cc323095e13b405340e9826e03a426a80c5000627ca08ac1bf0ee503a601b811501d2000e0f2800281d3045406289f506d60afc0f2898d08e20d9c21589f6800703a41248193031a000c0d583e503a5045e01083a481d3171415081e501d206ac110407d809601f2062c1170a0612bc003800d0252094408c80c4825309340d0824282330acc139859c822f045c12a84f9023207940c1883d0e1a214c0df84d0822f0794094805d109218ac13a8117031a06fc0634117849a045c36c41298eda079404c8137006e10f4094812d026215cc1448a35075e2802098c43d085a0b8432286030f361afa096c43d0322249c1ee8289146a0b344cc4129932e25244ff85c10c1223cc2328a02824f06fc0c6409985761d6a031c05d04ea0264369842703b60bd4034841d0482099c2b2843b00c504962eb825510a60b9c04b82588243006400988928233076c0dd883c822f08a41b640dd80d204240dc40a3890e055420c83e702960bf405183d70846037425d8a4a822b006c00e88cc82270f742d84111820a1ff2044c1c10111)) (q (ReplayFast.packedGroup 6 0x400180070071003e00080030072000400188a709f2007c0154005801a00140008003007200bc00480cf0002000c00680d1000b003c01b8001000600e402b800500262282002c0370002000c01c829f081e0b4c1078055000a023c4514005806e0004001803d0072103c150839d0012015c1b580d3002622a42158695000a2252009c001000600e4207829f05a6083c02a808e801f00040018039113a015414f840f05a6004c4d8400d8002003c004800300720e74006400f8002000c01c802f041e000c017888b01c1002600480010006003c01c40098002000c00b88d7001200540008003007226a415d840f010d002600480150002000c4d48977136a004442c83b0801300540008003091a00e44d48977137a10bc0044017806e00040ca8020802b00dc0008195004200040018015137a00f405640158002000c46b80c90205004e054853505fd002600489ba800f00dc02b800680230354032400f8de2021a006c001000600c404380f71399001e000800300721a4c0434001800202fc0228000800b0594107861d014100060068001000e001400981370189001e0068001000a006c0094005800a0004344801101b10016002800d00c20092002c037000a003c00a80191275001601b8005001a0094003804f00aa239401683650ddd001e00383a5001f00dc0484007800e03c4000400989f200ac18183130616005c127802700660a8414985530a160f5c15240058012001401480388013001401b800f001224ea007c009006e003c006803f001a00dc00788e50032009400e89e509ae00b2007c321009e008c007401d826e00341a44005927200dc4ec800d004a00744718365000a044c4c1403380660332015c0330055009e0198252803f00cc04b400b8066002a007c033001d00360138035001a007c4d0400d81da007c01a80390bd2003200fc035007600d400f8033024a000200fc027006a01740f281d503a60004090812b13ca007c3b48027006a01740f28001022e22b402888e50082074c0fb80bd02420084052808d0059007e01a805d03ca07541d280010082007c242818b05ae065a020c03300ba00d409181310001009e0138035817e0112013c02702120002013c3c70072015c041401780661af2009c001004e269c00988b310b623a404a820713ba005c28c89ec8027005c4f68013004a096c01a89dc802f00043708017004f160401240178002269c4f48017011222ca00bc001002e03dc4ee4017804e00044d38335068e005c1b588e913160d9419f86270b1a25a40168377015619fc2508481069d005e12d89ed066a269c00b836307e1005e00b885b1165005e00b89dd00a20094035858313da0ddc094800080771b84000403581da27a4004c009007600d4019835106421734076803f820a000201dc029001100d6349802480530e7404140098072079401c802d006a002401d8025002e0f0430b8609008200fc1b3804306ca0f8c014834913d9010e462883911d1010621683b110aa231201fc02501da23541d885990a7a000201dc163109218ac05d803f107a0002004c009004a00ec01fc163064203c4053403b806621240b1862b01760a84225887d01da0ee4031883d1166226444686df010900260168009040e21f4446836507ba02642d8889880130d44076805f00020d2400488af116622341c18740806b04dc01c4033819600dc0234021936e000c4ec401f80ba1214314818c803b04dc4ce401b80f6020a004c111082100161b289db07ba041c00489d3000a00b44ce80cb13ba016405b813706ce161416083ed11c607640ed82f500da01a433488aa8013267406580090a5a238c07589dc800b0f740658005001622ac4ce812703e61e1c124810b01b627744af84f50ab6115415c86a90b9a04ec1db854c800b26744718053003a032c1e3801b1156007c4af83b10846001407e401f8036014c06583c702ca042c00f803480370004065800b11c60d94029810b13ba00d401d830102ce0ae43a8813c802b04dc47240138b020002002c2a1028a051c0a4815b008608cc0384001800a0094010803313b6016c4588001002a24f2000c021003600cc4ed80ed13ce2694002802500b622c4009802d13d60e0c0004033803627ac002802504b622c43b689a48037006c01b89e68037001401289a500360f0401989db007e2624324865f13dd00fe0028759004900060028025002600b411f880f04ca26244f782c10b0a1dec0fb800111cd00ce0028025002600b400d837f0092165c11f89ef1312108c0c4401b934a006c019401380260a7c0f289a4802727ac00989db007e239c002802506ca01ac4588055022e269201fc1371349004e4d28013006704dc4734013800a009401080ed13ce016c45880130ab210ac43389ee8043269409b88e700421db44584021800a00941b2802113120be44f7807313ce1b7c083402186ca24f401080ed0146276a010c93d0226279a002c07913ce297c00288b100422692002c9d50066276c06088e700ba0f1c191893d0dbe0aa44b38a6d13de12bc29589890ed226940f283a5018604640538181022a0012019c23101f22692012c99f0212278200fc03f09220f3c234813e8017128c42d800b009a020c3788038801b00bc4ce400b806600e403a8067003e003405784ad00160204137810d0a66) (ReplayFast.packedGroup 1 0x1a0014003800f00020044001800b0012004c017400b806e0004001803900160e7404580b9006201fc06488dc800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18292 : (runProg 6 (evenMask 217) (s18292,get4 s18292 0) p18292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h85 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s18292 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z6294 u18 18),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1181,(R Z7816 u58 58),Z1181,Z1181⟩,(R u123 Z2235 123),Z3663⟩,⟨⟨Z296,(R Z6734 u18 18),Z296,Z296⟩,(R u123 Z1406 123),(R u112 Z2434 112),Z4741⟩,⟨⟨(R Z562 u67 67),(R Z7087 u18 18),(R Z562 u67 67),(R Z562 u67 67)⟩,(R u96 Z1643 96),(R u113 Z2936 113),Z5186⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7410 u18 18),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1991,(R u112 (R u96 Z3306 96) 112),Z5865⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6367 u18 18),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1221 32),(R u112 Z2287 112),Z3758⟩,⟨⟨(R Z352 u67 67),(R Z6798 u18 18),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1466,(R u112 Z2481 112),Z4862⟩,⟨⟨Z634,(R (R Z7185 u58 58) u74 74),Z634,Z634⟩,(R u113 (R u65 Z1701 65) 113),(R u123 (R Z3047 u115 115) 123),Z5305⟩,⟨⟨Z967,(R Z7494 u18 18),Z967,Z967⟩,Z2024,Z3335,(R Z6034 u74 74)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6502,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z1301 u81 81),Z2340,Z3859⟩,⟨⟨(R u65 Z446 65),(R Z6902 u74 74),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1512 85),(R u118 Z2775 118),Z5002⟩,⟨⟨Z667,(R Z7257 u74 74),Z667,Z667⟩,(R (R Z1815 u67 67) u115 115),(R (R Z3130 u53 53) u57 57),Z5511⟩,⟨⟨(R u116 Z1031 116),(R Z7542 u18 18),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u112 Z2067 112),Z3434,(R Z6102 u74 74)⟩⟩,⟨⟨⟨Z258,Z6616,Z258,Z258⟩,Z1360,(R u112 Z2377 112),Z4032⟩,⟨⟨Z518,(R Z6958 u18 18),Z518,Z518⟩,(R u32 Z1574 32),(R (R Z2836 u115 115) u117 117),Z5105⟩,⟨⟨Z748,Z7324,Z748,Z748⟩,(R Z1923 u117 117),Z3194,Z5731⟩,⟨⟨(R u85 Z1126 85),(R Z7609 u58 58),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R (R Z2184 u74 74) u98 98),Z3557,(R (R Z6180 u18 18) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6318,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u85 Z1187 85),(R u48 Z2253 48),Z3670⟩,⟨⟨Z300,(R Z6749 u74 74),Z300,Z300⟩,(R u32 Z1431 32),(R u48 Z2457 48),Z4757⟩,⟨⟨Z588,(R Z7094 u18 18),Z588,Z588⟩,(R u96 Z1647 96),(R Z2994 u114 114),Z5211⟩,⟨⟨Z920,(R Z7420 u58 58),Z920,Z920⟩,Z2004,Z3318,Z5872⟩⟩,⟨⟨⟨Z158,(R Z6373 u18 18),Z158,Z158⟩,(R u96 Z1236 96),Z2311,Z3762⟩,⟨⟨Z359,(R Z6805 u18 18),Z359,Z359⟩,Z1499,(R u112 Z2485 112),Z4903⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7202 u18 18) u74 74),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u50 (R u34 Z1726 34) 50),(R (R Z3075 u58 58) u59 59),Z5342⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7513 u18 18),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2028,Z3352,Z6042⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6524 u58 58),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1307,Z2344,Z3863⟩,⟨⟨(R u65 Z452 65),(R Z6909 u74 74),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1532 32),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5024⟩,⟨⟨Z671,(R (R Z7275 u58 58) u74 74),Z671,Z671⟩,(R u116 Z1850 116),Z3147,Z5610⟩,⟨⟨(R u85 Z1070 85),(R (R Z7549 u18 18) u58 58),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3452,(R Z6114 u18 18)⟩⟩,⟨⟨⟨Z267,Z6640,Z267,Z267⟩,(R u123 Z1390 123),(R u112 Z2387 112),Z4172⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6970,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1600 96),(R Z2865 u52 52),Z5128⟩,⟨⟨Z765,Z7331,Z765,Z765⟩,Z1954,(R u123 Z3248 123),Z5749⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z7617,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,Z2202,Z3572,(R Z6202 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6334,Z35,Z35⟩,Z1192,(R u112 Z2269 112),Z3701⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R Z6757 u74 74),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1445 96),(R u112 Z2472 112),Z4769⟩,⟨⟨(R Z613 u74 74),Z7103,(R Z613 u74 74),(R Z613 u74 74)⟩,(R u96 Z1651 96),(R u123 Z3026 123),Z5240⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7458 u58 58),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z2014,Z3323,(R Z5964 u74 74)⟩⟩,⟨⟨⟨Z178,Z6406,Z178,Z178⟩,Z1254,Z2315,Z3823⟩,⟨⟨Z382,(R Z6815 u58 58),Z382,Z382⟩,(R u85 Z1503 85),(R u116 Z2672 116),Z4914⟩,⟨⟨Z651,(R (R Z7208 u18 18) u74 74),Z651,Z651⟩,(R u50 (R u34 Z1732 34) 50),(R u123 Z3082 123),Z5375⟩,⟨⟨(R u116 Z1019 116),(R (R Z7519 u18 18) u58 58),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2045 48),Z3385,Z6058⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6574,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1338,(R u48 Z2349 48),Z3870⟩,⟨⟨Z473,(R Z6918 u18 18),Z473,Z473⟩,(R u96 Z1546 96),Z2795,Z5062⟩,⟨⟨Z705,(R Z7309 u18 18),Z705,Z705⟩,Z1871,(R Z3157 u117 117),Z5692⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z7565 u18 18) u58 58),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,Z2133,Z3465,Z6138⟩⟩,⟨⟨⟨Z285,(R Z6692 u58 58),Z285,Z285⟩,Z1398,(R u48 Z2405 48),Z4536⟩,⟨⟨Z542,(R Z7013 u58 58),Z542,Z542⟩,(R u96 Z1604 96),(R u118 (R u116 Z2879 116) 118),Z5144⟩,⟨⟨Z773,(R Z7380 u58 58),Z773,Z773⟩,(R u118 Z1966 118),(R u123 Z3255 123),Z5791⟩,⟨⟨(R u118 Z1139 118),(R Z7702 u58 58),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u123 Z2223 123),Z3616,(R Z6238 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6350 u18 18),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u32 Z1209 32),(R u112 Z2279 112),Z3716⟩,⟨⟨Z346,Z6780,Z346,Z346⟩,(R u96 Z1456 96),(R u112 Z2476 112),Z4776⟩,⟨⟨Z618,(R Z7149 u58 58),Z618,Z618⟩,(R u96 Z1655 96),(R u123 Z3038 123),Z5266⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7487 u58 58),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2019,Z3327,(R Z6018 u58 58)⟩⟩,⟨⟨⟨Z184,(R Z6440 u58 58),Z184,Z184⟩,(R (R (R Z1279 u9 9) u17 17) u57 57),Z2331,Z3829⟩,⟨⟨Z403,(R Z6860 u58 58),Z403,Z403⟩,Z1508,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4957⟩,⟨⟨Z660,(R Z7218 u74 74),Z660,Z660⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3108,Z5466⟩,⟨⟨Z1027,(R Z7535 u18 18),Z1027,Z1027⟩,(R u112 Z2058 112),Z3417,Z6076⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),(R Z6592 u58 58),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,Z1351,(R u48 Z2363 48),Z3875⟩,⟨⟨(R Z480 u9 9),(R Z6951 u18 18),(R Z480 u9 9),(R Z480 u9 9)⟩,(R u96 Z1556 96),(R (R Z2813 u51 51) u53 53),Z5072⟩,⟨⟨(R Z723 u74 74),(R Z7316 u18 18),(R Z723 u74 74),(R Z723 u74 74)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z3184 u54 54) u58 58),Z5720⟩,⟨⟨Z1095,Z7598,Z1095,Z1095⟩,Z2140,Z3503,Z6168⟩⟩,⟨⟨⟨Z289,(R Z6714 u74 74),Z289,Z289⟩,(R u123 Z1402 123),(R u112 Z2430 112),Z4696⟩,⟨⟨Z551,(R Z7054 u18 18),Z551,Z551⟩,(R u96 Z1608 96),(R u113 Z2928 113),Z5150⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7403 u18 18),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1980,(R u48 (R u32 Z3280 32) 48),Z5849⟩,⟨⟨Z1167,(R Z7773 u58 58),Z1167,Z1167⟩,Z2230,Z3645,Z6266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6298,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1184,(R Z7831 u58 58),Z1184,Z1184⟩,Z2237,Z3665⟩,⟨⟨Z297,Z6735,Z297,Z297⟩,Z1407,(R u112 Z2435 112),Z4742⟩,⟨⟨(R Z564 u67 67),(R Z7088 u18 18),(R Z564 u67 67),(R Z564 u67 67)⟩,(R u96 Z1644 96),(R u113 Z2937 113),Z5189⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1993,(R u112 (R u96 Z3309 96) 112),Z5868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6369 u18 18),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1229 96),Z2295,Z3759⟩,⟨⟨Z353,(R Z6799 u18 18),Z353,Z353⟩,Z1485,(R u112 Z2482 112),Z4863⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7188 u18 18) u74 74),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R u113 (R u65 Z1704 65) 113),(R u123 (R Z3049 u115 115) 123),Z5306⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7497 u18 18),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z2025,Z3337,(R Z6036 u74 74)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6504,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z1304 u81 81),Z2341,Z3860⟩,⟨⟨(R u65 Z447 65),(R (R Z6903 u18 18) u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1515,(R u118 Z2776 118),Z5007⟩,⟨⟨Z668,(R Z7264 u74 74),Z668,Z668⟩,(R (R Z1817 u67 67) u115 115),(R (R Z3131 u53 53) u57 57),Z5583⟩,⟨⟨(R u116 Z1034 116),(R (R Z7543 u18 18) u58 58),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u112 Z2070 112),Z3445,(R Z6104 u74 74)⟩⟩,⟨⟨⟨Z261,(R Z6618 u58 58),Z261,Z261⟩,Z1374,(R u112 Z2378 112),Z4124⟩,⟨⟨Z519,Z6962,Z519,Z519⟩,(R u32 Z1575 32),(R Z2838 u115 115),Z5108⟩,⟨⟨Z749,Z7325,Z749,Z749⟩,Z1924,(R u118 Z3202 118),Z5743⟩,⟨⟨(R u85 Z1127 85),Z7611,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2185 u74 74),Z3559,(R Z6182 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6320,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u85 Z1188 85),(R u48 Z2254 48),Z3672⟩,⟨⟨Z308,(R (R Z6750 u18 18) u74 74),Z308,Z308⟩,(R u32 Z1432 32),(R u48 Z2462 48),Z4758⟩,⟨⟨Z591,Z7098,Z591,Z591⟩,(R u96 Z1648 96),(R Z2996 u114 114),Z5213⟩,⟨⟨Z923,Z7422,Z923,Z923⟩,Z2007,Z3319,Z5954⟩⟩,⟨⟨⟨Z159,(R Z6374 u18 18),Z159,Z159⟩,(R u96 Z1238 96),Z2312,Z3763⟩,⟨⟨Z378,Z6809,Z378,Z378⟩,(R u85 Z1500 85),(R u112 Z2487 112),Z4910⟩,⟨⟨Z645,(R (R Z7204 u18 18) u74 74),Z645,Z645⟩,(R u50 (R u34 Z1728 34) 50),(R (R Z3077 u52 52) u59 59),Z5353⟩,⟨⟨Z989,(R Z7514 u18 18),Z989,Z989⟩,Z2029,Z3372,(R Z6046 u18 18)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6530,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1313,Z2345,Z3866⟩,⟨⟨(R Z455 u74 74),(R Z6910 u74 74),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u32 Z1533 32),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5053⟩,⟨⟨Z676,(R (R Z7291 u58 58) u74 74),Z676,Z676⟩,(R u116 Z1852 116),(R Z3152 u117 117),Z5649⟩,⟨⟨(R u85 Z1071 85),(R Z7551 u18 18),(R u85 Z1071 85),(R u85 Z1071 85)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3456,Z6118⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6642 u58 58),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1394,(R u112 Z2388 112),Z4224⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6989 u58 58),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1601 96),(R (R Z2866 u52 52) u54 54),Z5137⟩,⟨⟨Z767,(R Z7350 u58 58),Z767,Z767⟩,(R u118 Z1958 118),(R u123 Z3250 123),Z5752⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),(R Z7627 u58 58),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,Z2204,Z3595,(R (R Z6222 u58 58) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6338 u58 58),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1194,(R u112 Z2273 112),Z3703⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6761 u58 58) u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1446 96),(R u112 Z2473 112),Z4773⟩,⟨⟨(R Z614 u74 74),(R Z7104 u58 58),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u96 Z1652 96),(R u123 Z3028 123),Z5259⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z7461,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2015,Z3324,(R Z5974 u18 18)⟩⟩,⟨⟨⟨Z179,Z6422,Z179,Z179⟩,Z1255,Z2319,Z3825⟩,⟨⟨Z386,Z6817,Z386,Z386⟩,Z1505,(R u116 Z2674 116),Z4926⟩,⟨⟨Z652,(R (R Z7211 u18 18) u74 74),Z652,Z652⟩,(R u34 (R Z1734 u33 33) 34),(R u123 (R u116 Z3087 116) 123),Z5414⟩,⟨⟨Z1023,(R Z7521 u18 18),Z1023,Z1023⟩,(R u48 Z2047 48),Z3392,Z6066⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6576,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1340,(R u48 Z2350 48),Z3872⟩,⟨⟨Z475,Z6919,Z475,Z475⟩,(R u96 Z1547 96),Z2807,Z5063⟩,⟨⟨Z706,(R Z7311 u18 18),Z706,Z706⟩,Z1873,Z3158,Z5704⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z7579,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,Z2134,Z3498,Z6140⟩⟩,⟨⟨⟨Z286,Z6700,Z286,Z286⟩,(R u123 Z1399 123),(R u48 Z2408 48),Z4632⟩,⟨⟨Z545,(R Z7019 u58 58),Z545,Z545⟩,(R u96 Z1605 96),(R u123 (R u113 Z2921 113) 123),Z5145⟩,⟨⟨Z774,(R Z7396 u58 58),Z774,Z774⟩,(R u118 Z1970 118),Z3261,Z5816⟩,⟨⟨(R u118 Z1140 118),(R Z7709 u58 58),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u123 Z2225 123),Z3632,(R Z6240 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6358 u18 18),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R u32 Z1215 32),(R u112 Z2280 112),Z3719⟩,⟨⟨(R Z347 u67 67),Z6785,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1457 96),(R u112 Z2477 112),Z4839⟩,⟨⟨Z621,(R Z7171 u58 58),Z621,Z621⟩,(R u96 Z1656 96),(R u123 Z3041 123),Z5267⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7490 u18 18),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2021,Z3328,(R Z6020 u58 58)⟩⟩,⟨⟨⟨Z185,Z6446,Z185,Z185⟩,(R (R (R Z1280 u9 9) u17 17) u57 57),Z2336,Z3830⟩,⟨⟨Z404,(R Z6887 u18 18),Z404,Z404⟩,(R u85 Z1509 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4981⟩,⟨⟨Z663,(R Z7220 u74 74),Z663,Z663⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3109,Z5483⟩,⟨⟨(R u116 Z1028 116),(R (R Z7536 u18 18) u58 58),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u112 Z2061 112),Z3427,(R Z6090 u58 58)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6600,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1354 u74 74),(R u48 Z2364 48),Z3877⟩,⟨⟨(R Z483 u9 9),(R Z6952 u18 18),(R Z483 u9 9),(R Z483 u9 9)⟩,(R u96 Z1557 96),Z2821,Z5078⟩,⟨⟨Z724,(R (R Z7317 u18 18) u58 58),Z724,Z724⟩,Z1899,(R u118 Z3189 118),Z5723⟩,⟨⟨(R u85 Z1122 85),(R Z7602 u58 58),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2143,Z3505,(R Z6170 u74 74)⟩⟩,⟨⟨⟨Z293,(R Z6717 u18 18),Z293,Z293⟩,Z1403,(R u112 Z2431 112),Z4708⟩,⟨⟨Z557,(R Z7082 u18 18),Z557,Z557⟩,(R u32 Z1629 32),(R u123 (R u113 Z2930 113) 123),Z5160⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7404 u18 18),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1984,(R u48 (R u32 Z3283 32) 48),Z5852⟩,⟨⟨(R u85 Z1175 85),Z7775,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u123 Z2231 123),Z3647,(R Z6282 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6306,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1185 85),(R u48 Z2247 48),Z3666⟩,⟨⟨Z298,(R Z6745 u58 58),Z298,Z298⟩,(R u32 Z1420 32),(R u112 Z2436 112),Z4746⟩,⟨⟨Z565,(R Z7091 u18 18),Z565,Z565⟩,(R u96 Z1645 96),(R u113 Z2939 113),Z5192⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7415,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1995,(R u112 (R u96 Z3310 96) 112),Z5870⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z6370 u18 18),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R u96 Z1232 96),Z2304,Z3760⟩,⟨⟨Z354,(R Z6802 u18 18),Z354,Z354⟩,(R Z1490 u21 21),(R u112 Z2483 112),Z4878⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z7194 u74 74),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R u113 (R u65 Z1705 65) 113),(R u123 (R Z3050 u115 115) 123),Z5309⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7498 u18 18) u58 58),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2026,Z3341,Z6038⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6506,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z1305 u81 81),Z2342,Z3861⟩,⟨⟨(R u65 Z449 65),(R Z6904 u74 74),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1521 32),(R u118 Z2780 118),Z5014⟩,⟨⟨Z669,(R (R Z7269 u58 58) u74 74),Z669,Z669⟩,Z1818,Z3138,Z5597⟩,⟨⟨(R u116 Z1035 116),(R Z7545 u18 18),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u112 Z2073 112),Z3446,Z6106⟩⟩,⟨⟨⟨Z262,Z6626,Z262,Z262⟩,Z1381,(R u112 Z2385 112),Z4156⟩,⟨⟨Z531,Z6964,Z531,Z531⟩,(R u32 Z1578 32),(R (R Z2839 u115 115) u117 117),Z5117⟩,⟨⟨Z761,Z7328,Z761,Z761⟩,(R u34 Z1931 34),Z3207,Z5745⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z7614,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R (R Z2188 u74 74) u98 98),Z3560,(R Z6190 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6322,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1189 85),(R u48 Z2259 48),Z3697⟩,⟨⟨Z309,(R Z6751 u74 74),Z309,Z309⟩,(R u96 Z1440 96),(R u48 Z2465 48),Z4760⟩,⟨⟨Z599,Z7099,Z599,Z599⟩,(R u96 Z1649 96),(R Z2997 u114 114),Z5217⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7441 u58 58),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2009,Z3320,Z5956⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z6390 u18 18) u58 58),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u96 Z1241 96),Z2313,Z3820⟩,⟨⟨Z379,Z6811,Z379,Z379⟩,(R u85 Z1501 85),(R u113 Z2518 113),Z4911⟩,⟨⟨Z647,(R (R Z7206 u18 18) u74 74),Z647,Z647⟩,(R u50 (R u34 Z1729 34) 50),(R (R Z3078 u52 52) u58 58),Z5362⟩,⟨⟨Z1016,(R Z7515 u18 18),Z1016,Z1016⟩,(R u48 Z2041 48),Z3375,(R Z6048 u18 18)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6570,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1335,Z2346,Z3868⟩,⟨⟨Z471,(R (R Z6914 u58 58) u74 74),Z471,Z471⟩,(R u32 Z1534 32),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5056⟩,⟨⟨Z695,Z7299,Z695,Z695⟩,(R u116 Z1854 116),(R Z3153 u117 117),Z5652⟩,⟨⟨(R u85 Z1076 85),(R (R Z7561 u18 18) u58 58),(R u85 Z1076 85),(R u85 Z1076 85)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3460,Z6126⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6650,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u123 Z1395 123),(R u112 Z2389 112),Z4236⟩,⟨⟨Z539,Z7001,Z539,Z539⟩,(R u96 Z1602 96),(R u118 (R u116 Z2867 116) 118),Z5139⟩,⟨⟨Z768,(R Z7367 u58 58),Z768,Z768⟩,Z1959,Z3252,Z5785⟩,⟨⟨(R u118 Z1134 118),Z7629,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z2212 u59 59),Z3613,(R (R Z6224 u58 58) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6340 u58 58),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1199,(R u112 Z2274 112),Z3704⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6765 u18 18),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1450 96),(R u112 Z2474 112),Z4774⟩,⟨⟨Z616,Z7106,Z616,Z616⟩,(R u96 Z1653 96),(R u123 Z3035 123),Z5264⟩,⟨⟨Z936,(R Z7465 u58 58),Z936,Z936⟩,Z2016,Z3325,Z5986⟩⟩,⟨⟨⟨Z181,Z6436,Z181,Z181⟩,(R (R Z1275 u9 9) u17 17),Z2327,Z3827⟩,⟨⟨Z392,(R Z6836 u58 58),Z392,Z392⟩,(R u85 Z1506 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4927⟩,⟨⟨Z654,(R (R (R Z7212 u18 18) u58 58) u74 74),Z654,Z654⟩,Z1765,(R u116 Z3093 116),Z5417⟩,⟨⟨(R u116 Z1024 116),(R Z7531 u18 18),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u48 Z2048 48),Z3393,Z6070⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z6588,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,Z1342,(R u48 Z2351 48),Z3873⟩,⟨⟨Z478,Z6933,Z478,Z478⟩,(R u96 Z1548 96),(R (R Z2808 u51 51) u53 53),Z5064⟩,⟨⟨(R Z720 u74 74),(R Z7312 u18 18),(R Z720 u74 74),(R Z720 u74 74)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z3179 u54 54) u58 58),Z5706⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R Z7585 u58 58),(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,Z2135,Z3500,Z6142⟩⟩,⟨⟨⟨Z287,(R Z6706 u58 58),Z287,Z287⟩,Z1400,(R u112 Z2428 112),Z4644⟩,⟨⟨Z548,(R (R Z7039 u18 18) u74 74),Z548,Z548⟩,(R u96 Z1606 96),(R u113 Z2924 113),Z5146⟩,⟨⟨Z775,(R Z7400 u18 18),Z775,Z775⟩,(R Z1972 u98 98),Z3264,Z5830⟩,⟨⟨(R u118 Z1141 118),(R Z7715 u58 58),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2228,Z3641,Z6250⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z6365 u18 18),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R u32 Z1218 32),(R u112 Z2281 112),Z3735⟩,⟨⟨(R Z348 u67 67),(R Z6795 u18 18),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1458 96),(R u112 Z2479 112),Z4854⟩,⟨⟨Z622,(R (R Z7174 u18 18) u74 74),Z622,Z622⟩,(R u96 Z1657 96),(R u123 Z3044 123),Z5278⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7492 u18 18),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2022,Z3331,Z6026⟩⟩,⟨⟨⟨Z186,Z6448,Z186,Z186⟩,Z1281,Z2338,Z3854⟩,⟨⟨Z405,Z6888,Z405,Z405⟩,(R u85 Z1510 85),(R u116 (R Z2680 u114 114) 116),Z4992⟩,⟨⟨Z665,(R (R Z7224 u58 58) u74 74),Z665,Z665⟩,(R Z1812 u115 115),Z3115,Z5505⟩,⟨⟨Z1029,(R Z7538 u18 18),Z1029,Z1029⟩,(R u112 Z2064 112),Z3428,(R Z6092 u58 58)⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z6602,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,(R Z1356 u74 74),(R u112 Z2375 112),Z3878⟩,⟨⟨(R Z484 u9 9),(R Z6955 u18 18),(R Z484 u9 9),(R Z484 u9 9)⟩,(R u96 Z1558 96),(R (R Z2834 u115 115) u117 117),Z5091⟩,⟨⟨Z735,(R Z7319 u18 18),Z735,Z735⟩,(R Z1920 u117 117),Z3190,Z5727⟩,⟨⟨(R u85 Z1124 85),Z7604,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u34 Z2145 34),Z3506,(R Z6174 u74 74)⟩⟩,⟨⟨⟨Z294,Z6718,Z294,Z294⟩,(R u123 Z1404 123),(R u112 Z2432 112),Z4720⟩,⟨⟨(R Z559 u67 67),(R Z7084 u18 18),(R Z559 u67 67),(R Z559 u67 67)⟩,(R u32 Z1636 32),(R u123 (R u113 Z2933 113) 123),Z5167⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7407 u18 18),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1989,(R u48 (R u32 Z3284 32) 48),Z5859⟩,⟨⟨(R u85 Z1177 85),(R Z7795 u58 58),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u123 Z2232 123),Z3649,(R Z6284 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6314,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1186 85),(R u48 Z2248 48),Z3668⟩,⟨⟨Z299,(R Z6748 u74 74),Z299,Z299⟩,(R u32 Z1426 32),(R u112 Z2437 112),Z4751⟩,⟨⟨Z567,(R (R Z7092 u18 18) u58 58),Z567,Z567⟩,(R u96 Z1646 96),(R Z2993 u114 114),Z5198⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7416,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1996,Z3317,Z5871⟩⟩,⟨⟨⟨Z141,(R Z6371 u18 18),Z141,Z141⟩,(R u96 Z1235 96),Z2305,Z3761⟩,⟨⟨Z356,(R (R Z6803 u18 18) u58 58),Z356,Z356⟩,(R u85 Z1497 85),(R u112 Z2484 112),Z4900⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7199 u58 58) u74 74),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u50 (R u34 Z1724 34) 50),(R u123 (R Z3051 u115 115) 123),Z5312⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7500 u18 18),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2027,Z3351,Z6040⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6522 u58 58),(R Z191 u67 67),(R Z191 u67 67)⟩,(R Z1306 u81 81),Z2343,Z3862⟩,⟨⟨(R u65 Z450 65),(R Z6908 u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1523 32),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5022⟩,⟨⟨Z670,(R Z7271 u74 74),Z670,Z670⟩,(R u34 Z1822 34),Z3141,Z5601⟩,⟨⟨Z1036,(R Z7548 u18 18),Z1036,Z1036⟩,Z2083,Z3447,Z6110⟩⟩,⟨⟨⟨Z263,Z6628,Z263,Z263⟩,Z1389,(R u112 Z2386 112),Z4160⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6968 u58 58),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u96 Z1599 96),Z2840,Z5120⟩,⟨⟨Z764,(R Z7329 u58 58),Z764,Z764⟩,(R Z1948 u54 54),Z3211,Z5746⟩,⟨⟨(R u85 Z1129 85),(R Z7615 u58 58),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2189,Z3561,(R Z6198 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z6324,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,(R u85 Z1190 85),(R u48 Z2261 48),Z3699⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z6755 u74 74),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u96 Z1444 96),(R u48 Z2471 48),Z4761⟩,⟨⟨Z600,Z7100,Z600,Z600⟩,(R u96 Z1650 96),(R Z2998 u114 114),Z5237⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z7453,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z2013,Z3321,(R Z5962 u74 74)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z6392 u18 18) u58 58),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u96 Z1242 96),Z2314,Z3821⟩,⟨⟨Z380,Z6814,Z380,Z380⟩,Z1502,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z4912⟩,⟨⟨Z650,(R (R Z7207 u18 18) u74 74),Z650,Z650⟩,(R u50 (R u34 Z1731 34) 50),(R u123 (R u116 Z3080 116) 123),Z5363⟩,⟨⟨Z1018,(R Z7518 u18 18),Z1018,Z1018⟩,(R u48 Z2044 48),Z3384,Z6050⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z6572,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,Z1337,Z2347,Z3869⟩,⟨⟨Z472,(R Z6916 u74 74),Z472,Z472⟩,(R u32 Z1535 32),Z2787,Z5058⟩,⟨⟨Z697,(R Z7307 u18 18),Z697,Z697⟩,(R Z1866 u98 98),(R Z3156 u117 117),Z5671⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R Z7563 u18 18),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,Z2110,Z3462,Z6134⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z6690 u58 58),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u123 Z1396 123),(R u48 Z2402 48),Z4512⟩,⟨⟨Z541,(R Z7006 u58 58),Z541,Z541⟩,(R u96 Z1603 96),(R u118 (R u116 Z2878 116) 118),Z5143⟩,⟨⟨Z771,(R Z7374 u58 58),Z771,Z771⟩,(R u118 Z1960 118),(R u123 Z3254 123),Z5788⟩,⟨⟨(R u118 Z1137 118),(R Z7631 u58 58),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R Z2214 u59 59),Z3615,Z6234⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z6346,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,(R u32 Z1203 32),(R u112 Z2275 112),Z3706⟩,⟨⟨Z336,Z6766,Z336,Z336⟩,(R u96 Z1451 96),(R u112 Z2475 112),Z4775⟩,⟨⟨(R Z617 u74 74),(R Z7142 u58 58),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u96 Z1654 96),(R u123 Z3037 123),Z5265⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7471 u58 58),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z2018,Z3326,Z6002⟩⟩,⟨⟨⟨Z183,(R Z6438 u58 58),Z183,Z183⟩,(R (R (R Z1278 u9 9) u17 17) u57 57),Z2330,Z3828⟩,⟨⟨Z401,(R Z6853 u58 58),Z401,Z401⟩,(R u85 Z1507 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4942⟩,⟨⟨Z659,(R (R Z7214 u18 18) u74 74),Z659,Z659⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3105,Z5459⟩,⟨⟨(R u116 Z1025 116),(R Z7532 u18 18),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2050 48),Z3394,Z6074⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6590 u58 58),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1348,(R u48 Z2352 48),Z3874⟩,⟨⟨Z479,(R Z6950 u18 18),Z479,Z479⟩,(R u96 Z1549 96),(R (R Z2810 u51 51) u53 53),Z5066⟩,⟨⟨Z721,(R Z7313 u18 18),Z721,Z721⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z3181 u58 58),Z5707⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z7597,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,Z2136,Z3501,(R Z6158 u58 58)⟩⟩,⟨⟨⟨Z288,Z6713,Z288,Z288⟩,(R u123 Z1401 123),(R u112 Z2429 112),Z4648⟩,⟨⟨Z550,(R Z7040 u74 74),Z550,Z550⟩,(R u96 Z1607 96),(R u113 Z2927 113),Z5147⟩,⟨⟨Z777,(R Z7402 u18 18),Z777,Z777⟩,Z1977,(R u48 (R u32 Z3274 32) 48),Z5831⟩,⟨⟨Z1148,(R Z7731 u58 58),Z1148,Z1148⟩,(R u123 Z2229 123),Z3644,Z6262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6366 u18 18),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1219 32),(R u112 Z2285 112),Z3756⟩,⟨⟨(R Z349 u67 67),(R Z6797 u18 18),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1463,(R u112 Z2480 112),Z4861⟩,⟨⟨Z628,(R Z7175 u74 74),Z628,Z628⟩,(R u96 Z1658 96),(R u123 (R Z3046 u115 115) 123),Z5280⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7493 u18 18),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2023,Z3333,Z6030⟩⟩,⟨⟨⟨Z187,Z6498,Z187,Z187⟩,Z1283,Z2339,Z3858⟩,⟨⟨(R u65 Z443 65),(R Z6901 u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1511,(R u118 Z2774 118),Z5001⟩,⟨⟨Z666,(R (R Z7245 u58 58) u74 74),Z666,Z666⟩,(R (R Z1814 u67 67) u115 115),Z3121,Z5508⟩,⟨⟨(R u116 Z1030 116),(R Z7539 u18 18),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u112 Z2065 112),Z3433,Z6098⟩⟩,⟨⟨⟨Z247,Z6604,Z247,Z247⟩,(R Z1359 u74 74),(R u112 Z2376 112),Z3881⟩,⟨⟨Z512,(R (R Z6956 u18 18) u58 58),Z512,Z512⟩,(R u96 Z1559 96),(R (R Z2835 u115 115) u117 117),Z5100⟩,⟨⟨Z747,Z7323,Z747,Z747⟩,(R Z1922 u117 117),(R u118 Z3193 118),Z5730⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z7605,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,Z2168,Z3555,(R (R Z6178 u18 18) u74 74)⟩⟩,⟨⟨⟨Z295,(R Z6728 u58 58),Z295,Z295⟩,(R u123 Z1405 123),(R u112 Z2433 112),Z4732⟩,⟨⟨(R Z560 u67 67),(R Z7086 u18 18),(R Z560 u67 67),(R Z560 u67 67)⟩,(R u32 Z1642 32),(R u123 (R u113 Z2934 113) 123),Z5185⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7408 u18 18) u58 58),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1990,(R u112 (R u96 Z3300 96) 112),Z5864⟩,⟨⟨(R u85 Z1178 85),(R Z7800 u58 58),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u123 Z2234 123),Z3651,Z6290⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18292 ok18292)
