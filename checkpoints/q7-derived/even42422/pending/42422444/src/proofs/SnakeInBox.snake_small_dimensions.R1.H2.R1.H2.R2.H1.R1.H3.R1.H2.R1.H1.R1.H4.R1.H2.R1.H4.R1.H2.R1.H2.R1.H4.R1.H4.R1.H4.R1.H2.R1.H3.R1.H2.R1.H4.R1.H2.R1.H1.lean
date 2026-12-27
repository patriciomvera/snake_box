import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s41292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 9076545763175022510100) (lf 57349)) (node (lf 828759099802173604) (lf 963870386754863158) (lf 9224444009022999085138) (lf 828759099802173604)) (node (lf 1548465) (lf 7600977387255553949740) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 11409825834) (lf 778321) (lf 778321))) (node (node (lf 1663115) (lf 3457357) (lf 93469494558756) (lf 1663115)) (node (lf 1071953480082866342) (lf 6862873421732043227152) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12249052440094493458444) (lf 8043744285419708792884) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648386740299874350) (lf 16509747233) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 116558702772373) (lf 3473791) (lf 8781541983078813581350) (lf 116558702772373)) (node (lf 134702859460757) (lf 7526974227183351070744) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 9372081009808703979598) (lf 1744981) (lf 1744981)) (node (lf 140204310323383) (lf 97865662087176) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1318945) (lf 954852741804097566) (lf 115460666966066) (lf 1318945)) (node (lf 138001528610987) (lf 7379472335485979164702) (lf 138001528610987) (lf 138001528610987)) (node (lf 1794139) (lf 765700457271476244) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 7453250294686092181516) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 7453376399873705295892) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 927851485340483656) (lf 9224480053213180903534) (lf 6862972516324592599178)) (node (lf 47834058006599) (lf 9371756733043346669614) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 97867340283954) (lf 1777873) (lf 1777873))) (node (node (lf 112710479126669) (lf 3539291) (lf 7748524313849688014884) (lf 112710479126669)) (node (lf 11879702697) (lf 6641539514444890226704) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967755) (lf 9150566945342316298294) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372022478413690945710) (lf 6124949611188743929864) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117659959230598) (lf 981874338628845584) (lf 9224443984833743274022) (lf 117659959230598)) (node (lf 12416639143) (lf 9372080980121890029592) (lf 12416639143) (lf 12416639143)) (node (lf 14832803989) (lf 725156514947497992) (lf 14832803989) (lf 14832803989)) (node (lf 136905775554745) (lf 8781596009781667708936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3020234789) (lf 963862690173468712) (lf 9224471013028577312818) (lf 3020234789)) (node (lf 8389107757) (lf 9372026940224896368670) (lf 8389107757) (lf 8389107757)) (node (lf 16846119115) (lf 747687708901818404) (lf 16846119115) (lf 16846119115)) (node (lf 2105599) (lf 108861046964236) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 945837292856688660) (lf 22541666230281)) (node (lf 97318390292645) (lf 963883580894396494) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 9371864819434403758126) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1071965573770756166) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3408241) (lf 8781596025174830497828) (lf 1187857)) (node (lf 1378131176279400466) (lf 7895981161854204739600) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5436465169) (lf 9371873833230728282170) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 7453151213295266594824) (lf 16846315731) (lf 16846315731))) (node (node (lf 10671595659) (lf 954852741401444376) (lf 111062083518506) (lf 10671595659)) (node (lf 3825655833) (lf 7822194192156302082076) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 1098966828892192776) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 6051198665889813790732) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1324087980348211239) (lf 1080958479508570156) (lf 1071965570348187718) (lf 1324087980348211239)) (node (lf 4228341791) (lf 8043699242826365239336) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 141298250907684) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 9224317869750525509644) (lf 3482023) (lf 3482023)))) (node (node (node (lf 756688309946753158) (lf 3260743) (lf 9224480003735157653524) (lf 756688309946753158)) (node (lf 3288719399) (lf 1144031964036055126) (lf 3288719399) (lf 3288719399)) (node (lf 1486237360156401674) (lf 9371765743541136310324) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 7584194605) (lf 1157560357721391178) (lf 7584194605) (lf 7584194605))) (node (node (lf 3422724115) (lf 3539321) (lf 9224471005331995918372) (lf 3422724115)) (node (lf 93091568025198314593337380) (lf 7600977371862391160848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948497) (lf 9298140910026889052236) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 8781388844198808289288) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10478020867438799912972) (lf 954852741669879836) (lf 1098971775352274986) (lf 10478020867438799912972)) (node (lf 16711622825) (lf 7600977378459460927516) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 909815644810723340) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 7305649320498383061004) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8486322024707295297670) (lf 1144009973803499566) (lf 1071967769371443274) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 9297942734051098345516) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 17248337958) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 7305649324896429572116) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 7748398204264028389396) (lf 155655)) (node (lf 828759099802157192) (lf 1135007172595253302) (lf 16509747308) (lf 828759099802157192)) (node (lf 1515681) (lf 8043708252224643252268) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 1071950180607967274) (lf 729121) (lf 729121))) (node (node (lf 24740957921293) (lf 3277139) (lf 9076563786369625047076) (lf 24740957921293)) (node (lf 1450033) (lf 6420169578360718196752) (lf 1450033) (lf 1450033)) (node (lf 13758980237) (lf 9372080995515052818484) (lf 13758980237) (lf 13758980237)) (node (lf 140203907735727) (lf 141303216980076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282224793) (lf 734172510832263184) (lf 115459861659686) (lf 12282224793)) (node (lf 9002857885867424759956) (lf 6198817661073102192664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368595) (lf 9371927891819419615318) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968363702) (lf 7748524298456525225992) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270353) (lf 1116982328389730334) (lf 11946262578) (lf 270353)) (node (lf 16845856947) (lf 8855211861385427648542) (lf 16845856947) (lf 16845856947)) (node (lf 12765696389844770185290) (lf 1157536164841340948) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204578824415) (lf 8781415867995595816972) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 8781541973183208931348) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 1117002669690388552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1468220762355195910) (lf 9150404811357684154414) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1712289) (lf 1107983372787269665) (lf 1712289) (lf 1712289))) (node (node (lf 918820095555379338) (lf 3440993) (lf 9002902910864219226148) (lf 918820095555379338)) (node (lf 11879686289) (lf 7895918111459421437968) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491851) (lf 9298276005921082507318) (lf 131406606491851) (lf 131406606491851)) (node (lf 13577380161132188794928) (lf 7748263089678137262088) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10330428900450345582600) (lf 1144003925214478352) (lf 97867943788586) (lf 10330428900450345582600)) (node (lf 12819292339) (lf 7379409283991684235292) (lf 12819292339) (lf 12819292339)) (node (lf 1761367) (lf 738678858701897736) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 9127690248) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3557138469) (lf 1134999476013858856) (lf 9002920943954426413126) (lf 3557138469)) (node (lf 12685107357) (lf 8043555127638289121320) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 891802890870751265) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 9076689873965052117004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 9224317874148572020756) (lf 79790579942186610048679940)) (node (lf 103915460059277) (lf 1135020366734786638) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270279) (lf 9150512897748741242926) (lf 14564270279) (lf 14564270279)) (node (lf 16577781927) (lf 1157560357452955718) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473609) (lf 3506545) (lf 11006738468) (lf 3288473609)) (node (lf 837769598330101922) (lf 7379481334988652527632) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 7583965257) (lf 9371909862027747311674) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 8781316786604770230280) (lf 2007157) (lf 2007157))) (node (node (lf 14698127499) (lf 1116982327987077144) (lf 9076707904856236048426) (lf 14698127499)) (node (lf 8120639541) (lf 7527055294175667142684) (lf 8120639541) (lf 8120639541)) (node (lf 16577650899) (lf 725160913262510092) (lf 16577650899) (lf 16577650899)) (node (lf 139105067032763) (lf 7305577262904345001996) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100617059377319) (lf 810743601377476654) (lf 9076870049835984470086) (lf 100617059377319)) (node (lf 8523341879) (lf 8043708250025619996712) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1107975676205760545) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 135249326424076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900812294652559497) (lf 3424585) (lf 7453232293481722200100) (lf 900812294652559497)) (node (lf 7449468971) (lf 1144034163059310682) (lf 7449468971) (lf 7449468971)) (node (lf 113813212455051) (lf 7600977391653600460852) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389501005) (lf 115455969345569) (lf 8389501005) (lf 8389501005))) (node (node (lf 15944596496403) (lf 3277179) (lf 9076563787469136674854) (lf 15944596496403)) (node (lf 101716973740181) (lf 7896134284241535614992) (lf 101716973740181) (lf 101716973740181)) (node (lf 1522266157846528083) (lf 9371900865823608832078) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982617780) (lf 6272640657369000624136) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10537312397) (lf 1116982328255512604) (lf 9076897056040585953322) (lf 10537312397)) (node (lf 34638576115755) (lf 9371864809538799108124) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 10805673996) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 738667311950757900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 22542605918217) (lf 918833290969448500) (lf 9076870052035007725642) (lf 22542605918217)) (node (lf 516153) (lf 7600869300864496861228) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 1157555957258895398) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 738671709997269012) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 9002776801278559600660) (lf 1335431)) (node (lf 1342097980676988938) (lf 927843788759089210) (lf 135256305746036) (lf 1342097980676988938)) (node (lf 2105505) (lf 8043735273822407524396) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 1157560355573907498) (lf 1827033) (lf 1827033))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 7748434241857140441124) (lf 80999653353768227677749252)) (node (lf 7583703087) (lf 7600761199080276983824) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989769868) (lf 9371846809433940754486) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452463) (lf 1157559260625666158) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905049) (lf 783715955024183312) (lf 130853024677926) (lf 14429905049)) (node (lf 1499191) (lf 6862900447727854010392) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 9372026973210245202010) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372058511608756486326) (lf 9002902895471056437256) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319057) (lf 783718705078321192) (lf 137450899849266) (lf 1319057)) (node (lf 4094124085) (lf 7895990176750040891422) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 10805739540) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 97865930522636) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122439) (lf 3277107) (lf 7748542319452104507412) (lf 1122439)) (node (lf 24741897609229) (lf 954875282128011340) (lf 24741897609229) (lf 24741897609229)) (node (lf 113812943986823) (lf 8043618181331607306286) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892515) (lf 909835981346619425) (lf 1892515) (lf 1892515))) (node (node (lf 3154370577) (lf 3178861) (lf 111061680865316) (lf 3154370577)) (node (lf 16174686353) (lf 6346436645261274316816) (lf 16174686353) (lf 16174686353)) (node (lf 1071971074416656582) (lf 7822338323837052616762) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140753663295664) (lf 9002641686692668473352) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10268876937) (lf 774708756306296856) (lf 9076599818465178959914) (lf 10268876937)) (node (lf 16577388723) (lf 9371657643955939688476) (lf 16577388723) (lf 16577388723)) (node (lf 65426781003847) (lf 891801246032773128) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 137448081276936) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 819749701120606252) (lf 9002956972751445442630) (lf 99517413531813)) (node (lf 16980091061) (lf 9371729708147047514152) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 945846092506480676) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 909804097791148044) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92918464454791) (lf 3440961) (lf 135249863294996) (lf 92918464454791)) (node (lf 846773498580123812) (lf 1080980469741125716) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027399305) (lf 8855401021365870575662) (lf 14027399305) (lf 14027399305)) (node (lf 16040943819) (lf 945866981079924810) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316510998665) (lf 3277175) (lf 137449960325156) (lf 97316510998665)) (node (lf 1089973376620322978) (lf 7527082309176361648144) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14027448521) (lf 9372026955618059157562) (lf 14027448521) (lf 14027448521)) (node (lf 8389566517) (lf 6125057697579801018376) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698373279) (lf 756694358065217564) (lf 9002956957358282653738) (lf 14698373279)) (node (lf 12416639157) (lf 7527082315773431414812) (lf 12416639157) (lf 12416639157)) (node (lf 16577650887) (lf 1157515273583230988) (lf 16577650887) (lf 16577650887)) (node (lf 140204578660539) (lf 666609717912698892) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 127004935774343) (lf 918829992434565166) (lf 115462277578826) (lf 127004935774343)) (node (lf 12819325111) (lf 9372080988917983051816) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 1157518573862993958) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1107962482066817036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033271307) (lf 3162443) (lf 8781397866791225835556) (lf 5033271307)) (node (lf 131403519221931) (lf 1135043456478969976) (lf 131403519221931) (lf 131403519221931)) (node (lf 120410416439435) (lf 9371864822732938641460) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314162220) (lf 1157560358258262098) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 46732801187861) (lf 3441021) (lf 801732000385220646) (lf 46732801187861)) (node (lf 99517816152213) (lf 9371927853336512643088) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410953392339) (lf 9371909873022863589454) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 747672312182259720) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14832345229) (lf 774708756708950046) (lf 891810590002561074) (lf 14832345229)) (node (lf 103916399648939) (lf 9372026939125384740892) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384921) (lf 1157555955514064908) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606975676) (lf 9224110704167666089996) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10920724719606218129416) (lf 981883685752750132) (lf 130855977467986) (lf 10920724719606218129416)) (node (lf 401441) (lf 9371756731943835041836) (lf 401441) (lf 401441)) (node (lf 17114587351) (lf 801734202965245994) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 9224110708565712601108) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1409359877) (lf 3457321) (lf 97866467393556) (lf 1409359877)) (node (lf 96218878664843) (lf 1080966176089964602) (lf 1108016358136594540) (lf 96218878664843)) (node (lf 1671368) (lf 9372026947921477763116) (lf 1671368) (lf 1671368)) (node (lf 1810649) (lf 1157540564901183538) (lf 1810649) (lf 1810649))) (node (node (lf 112709673787531) (lf 3359067) (lf 9002812838871671652388) (lf 112709673787531)) (node (lf 3288670225) (lf 9371648630159615164432) (lf 3288670225) (lf 3288670225)) (node (lf 6375989323) (lf 9150512902146787754038) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017710) (lf 1157562559563251828) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429905031) (lf 900809545336029200) (lf 1071947978162143270) (lf 14429905031)) (node (lf 11437512784544570728498) (lf 7822176175558769311768) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16443449557) (lf 9372081032898448162936) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 909801898767892488) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1466531) (lf 900812295390167080) (lf 1125997771565662258) (lf 1466531)) (node (lf 4094074925) (lf 7896017198347805163550) (lf 4094074925) (lf 4094074925)) (node (lf 16846151899) (lf 1157559254585868308) (lf 16846151899) (lf 16846151899)) (node (lf 1056895) (lf 9076599801972504543244) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1630343) (lf 3424565) (lf 9002920916466635718676) (lf 1630343)) (node (lf 59926403915789) (lf 1117004868713644108) (lf 59926403915789) (lf 59926403915789)) (node (lf 963883583378350214) (lf 9371783754641110941742) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 133056612319394) (lf 17248600134) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 9961448981879765155846) (lf 3285391) (lf 9076707901557701165092) (lf 9961448981879765155846)) (node (lf 32439150206995) (lf 6420241635954756255760) (lf 32439150206995) (lf 32439150206995)) (node (lf 1712209) (lf 9371864826031473524794) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563877001) (lf 837759151089598488) (lf 8781541985277836836906) (lf 14563877001)) (node (lf 9076653869361651925158) (lf 6420241642551826022428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384979) (lf 945830697196208136) (lf 14564384979) (lf 14564384979)) (node (lf 69827243499579) (lf 9224443968341068857352) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 98967590576290) (lf 927836092177694764) (lf 130855172161606) (lf 98967590576290)) (node (lf 9298010295745849426076) (lf 7600896320263237877800) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369885) (lf 11006910500) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 115458116829196) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 9003083046053221351444) (lf 92919001391241)) (node (lf 846773498580074636) (lf 981902377450422358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033081294923) (lf 9298239972726016966702) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 1071967772794011722) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155217544) (lf 3424633) (lf 9003083054849314373668) (lf 936836693155217544)) (node (lf 29140480991253) (lf 9371765723749927010320) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 9298086866831360507980) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 7453223270889304653832) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119859250970780) (lf 837759151358033948) (lf 134151828045866) (lf 119859250970780)) (node (lf 12416622761) (lf 9371765730346996776988) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 1157518572118163468) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501134010) (lf 9224038646573628030988) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6715398561535624495238) (lf 981880387217866798) (lf 130855440597066) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 7600842279266732589100) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 909818394999078950) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 9224479999337111142412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155211) (lf 3293515) (lf 6567806592340562624548) (lf 1155211)) (node (lf 131404458746027) (lf 5829855753602429288464) (lf 131404458746027) (lf 131404458746027)) (node (lf 1053962173263995018) (lf 9298086853637220974644) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 62129856700463) (lf 15973228654) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108525703317) (lf 3359103) (lf 7453376409769309945894) (lf 117108525703317)) (node (lf 134702591025317) (lf 6346382606463792283672) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 9371927887421373104206) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672215) (lf 93467615510536) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1564831) (lf 837759151492251678) (lf 111062620389426) (lf 1564831)) (node (lf 16845873339) (lf 7379454321087469649950) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 1157560353560641548) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 747674511205515276) (lf 2089087) (lf 2089087))) (node (node (lf 101716168335497) (lf 1144013272338382900) (lf 1071972167417954386) (lf 101716168335497)) (node (lf 1564849) (lf 7822257251347178405932) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 909820594022334506) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 91269397528596) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 6567806583544469602324) (lf 90117)) (node (lf 792726454291169416) (lf 981884785264377910) (lf 9076897078030818508882) (lf 792726454291169416)) (node (lf 1548449) (lf 9371864818334892130348) (lf 1548449) (lf 1548449)) (node (lf 1056863) (lf 11409563690) (lf 1056863) (lf 1056863))) (node (node (lf 13624500363) (lf 3490125) (lf 765702103854563364) (lf 13624500363)) (node (lf 1071961176731410602) (lf 7600743184681767469072) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 12249124504285802504204) (lf 9371909858729212428340) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140203907735787) (lf 16509837430) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313385109) (lf 3506559) (lf 111061815083046) (lf 116560313385109)) (node (lf 134702322458773) (lf 7600761203478323494936) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158293) (lf 9372026969911710318676) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310192311) (lf 801715507710803976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270367) (lf 963859941058854942) (lf 945853785531105330) (lf 270367)) (node (lf 16845889723) (lf 7527046288075924013086) (lf 16845889723) (lf 16845889723)) (node (lf 52232909905995) (lf 1157518572655034388) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711701987074490430) (lf 7748398199865981878284) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1105927) (lf 3309867) (lf 7748524305053594992660) (lf 1105927)) (node (lf 8633913991695816810658) (lf 963880282359513160) (lf 9224480056511715786868) (lf 8633913991695816810658)) (node (lf 1468220762757857351) (lf 6863008546213539004462) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 141299190431794) (lf 2105561) (lf 2105561))) (node (node (lf 112711552868493) (lf 3318163) (lf 108862657576996) (lf 112711552868493)) (node (lf 11879702673) (lf 6862900443329807499280) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967751) (lf 9298140897932261146678) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323242032) (lf 6272523563778688778248) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 117659959279750) (lf 1080953530431176720) (lf 9224471006431507546150) (lf 117659959279750)) (node (lf 135802102669479) (lf 6198817663272125448220) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 1157502079175065608) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775325369) (lf 9002956938666584981512) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 29139809902597) (lf 981877088682983464) (lf 7748542346939895201862) (lf 29139809902597)) (node (lf 8389107741) (lf 9372080983420424912926) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 765702099425329185) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105597) (lf 891789699281633292) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 8781596016378737475604) (lf 40133852274697)) (node (lf 97318390292621) (lf 981897979403911246) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101460473106039095304) (lf 7896134300734210031662) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911047) (lf 1157555959406379078) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 3441009) (lf 9002956954059747770404) (lf 1140957193)) (node (lf 1378133375302656018) (lf 8043555114444149587984) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5436448841) (lf 8043735281518988918842) (lf 5436448841) (lf 5436448841)) (node (lf 16846315699) (lf 7748299118475156291592) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550660253) (lf 963859940656201752) (lf 909820590465564714) (lf 12550660253)) (node (lf 8120639543) (lf 7895981168451274506268) (lf 8120639543) (lf 8120639543)) (node (lf 14967038163) (lf 1157559253780561928) (lf 14967038163) (lf 14967038163)) (node (lf 140204713140443) (lf 6124985642184786214924) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1324083581899038726) (lf 1116987276527599660) (lf 1098987168515063878) (lf 1324083581899038726)) (node (lf 8523341883) (lf 9371864816135868874792) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 1157555957124677668) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 9396125708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900803498022609030) (lf 3293511) (lf 6272640672762163413028) (lf 900803498022609030)) (node (lf 34637770743847) (lf 1080983768276009050) (lf 34637770743847) (lf 34637770743847)) (node (lf 1486237360290619402) (lf 7527109350565335220276) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 68727060930637) (lf 1157562556744679498) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5570207763) (lf 3187075) (lf 9224480012531250675748) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 7896125277042280857616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 9372026965513663807564) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982863540) (lf 9002749773083725561864) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10478164998020239958036) (lf 963859940924637212) (lf 1107978974741233706) (lf 10478164998020239958036)) (node (lf 16711622809) (lf 7822338307344378200092) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 945832893064945676) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 7453223273088327909388) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 819754099167117364) (lf 1098989367538319434) (lf 1384489)) (node (lf 17114325151) (lf 9371729710346070769708) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 141298385125414) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 7453223277486374420500) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 93468420816916) (lf 155659)) (node (lf 1400875) (lf 1144014371850010678) (lf 16778215532) (lf 1400875)) (node (lf 2105529) (lf 8855364991469339918380) (lf 2105529) (lf 2105529)) (node (lf 663585) (lf 1157555957527330858) (lf 663585) (lf 663585))) (node (node (lf 42333143965709) (lf 3293523) (lf 9224137738959569895460) (lf 42333143965709)) (node (lf 3288719405) (lf 6641530507245635469328) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849485) (lf 8043618185729653817398) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507191861423) (lf 141303619682412) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429708441) (lf 734173610343907344) (lf 945847188461338662) (lf 14429708441)) (node (lf 9002839869819446395028) (lf 6346391613663047041048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771155) (lf 9372026971011221946454) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957968232630) (lf 108860778528776) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1319071) (lf 1134996726899245086) (lf 130853829984306) (lf 1319071)) (node (lf 16845856939) (lf 9297933719155262193694) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139091) (lf 945844442366623764) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578824383) (lf 9002776796880513089548) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 319495) (lf 3506477) (lf 9002902902068126203924) (lf 319495)) (node (lf 1417261) (lf 1135017068199903304) (lf 1417261) (lf 1417261)) (node (lf 1468220762757849094) (lf 9371765740242601426990) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9445732885817342951584) (lf 1107983375673507890) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828891648401546) (lf 3490145) (lf 9076689887159191650340) (lf 918828891648401546)) (node (lf 16174686381) (lf 8043492064049366286352) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491847) (lf 9372062982216054931510) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191877809) (lf 76974940848136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573028833030774804) (lf 734172511369134104) (lf 801734199408476202) (lf 10330573028833030774804)) (node (lf 135802505322675) (lf 7600770212876601507868) (lf 135802505322675) (lf 135802505322675)) (node (lf 48934106587207) (lf 747686057956655112) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 130851011411976) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3020201989) (lf 1144006675268616232) (lf 9076707920249398837318) (lf 3020201989)) (node (lf 16980091067) (lf 9371720700947792756776) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 891802896977936420) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 9224263826554996965388) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 9932996628) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 1144027565989544014) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512009) (lf 9298086850338686091310) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 1157562556476244038) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957257) (lf 3539313) (lf 130852890460196) (lf 5435957257)) (node (lf 8929061901273753084066) (lf 7527055287578597376016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436416017) (lf 8855419042361449857082) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 9002677715489687502856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698373277) (lf 1134996726496591896) (lf 115460130095146) (lf 14698373277)) (node (lf 3825541145) (lf 7600842270470639566876) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 666609719321985036) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578857179) (lf 7453151215494289850380) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 96218610196615) (lf 819750800632234030) (lf 9224444002425929318470) (lf 96218610196615)) (node (lf 4228243487) (lf 9371873823335123632168) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1107975679092113444) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 137448349712396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138699) (lf 3457353) (lf 7748380198661611896868) (lf 1138699)) (node (lf 4228243495) (lf 1117024659922944112) (lf 4228243495) (lf 4228243495)) (node (lf 129207314784459) (lf 7822338320538517733428) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389500973) (lf 141301337915474) (lf 8389500973) (lf 8389500973))) (node (node (lf 29139004497941) (lf 3375485) (lf 7305712385186817523750) (lf 29139004497941)) (node (lf 134702591025331) (lf 8043708236831480463376) (lf 134702591025331) (lf 134702591025331)) (node (lf 1522263958689046546) (lf 8855401038958056620110) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 2023543) (lf 6567788562548890320904) (lf 2023543) (lf 2023543))) (node (node (lf 12684861589) (lf 1134996726765027356) (lf 7453376416366379712562) (lf 12684861589)) (node (lf 67623924949035) (lf 8043708243428550230044) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384981) (lf 17248124940) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792886373586534460) (lf 8781388846397831544844) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 26940786647049) (lf 927840490224205876) (lf 9224444004624952574026) (lf 26940786647049)) (node (lf 516129) (lf 7822230229749414133804) (lf 516129) (lf 516129)) (node (lf 17114587355) (lf 1157559255793827878) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 8781388850795878055956) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 7305712375291212873748) (lf 1335435)) (node (lf 1342104577746755594) (lf 954865386523361338) (lf 137455329034356) (lf 1342104577746755594)) (node (lf 9445588753034933305504) (lf 9371900847131911159852) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 891810593559330866) (lf 1827025) (lf 1827025))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 97867541135396) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 7822122127965194256400) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 9371864823832450269238) (lf 1695823) (lf 1695823)) (node (lf 131407143362735) (lf 1157560360137310318) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12282224775) (lf 810737552788455440) (lf 134151559610406) (lf 12282224775)) (node (lf 34638307680295) (lf 7379409281792660979736) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416787) (lf 9372081016405773746266) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 9076689871766028861448) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 810740302842593320) (lf 1071954575231909938) (lf 1351843)) (node (lf 4094124077) (lf 6862999530218191224862) (lf 4094124077) (lf 4094124077)) (node (lf 14967070931) (lf 17248190484) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099197104318) (lf 801717706734059532) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208302727) (lf 3309875) (lf 111060607123476) (lf 11208302727)) (node (lf 59926403964965) (lf 963882481382768716) (lf 59926403964965) (lf 59926403964965)) (node (lf 118210990497927) (lf 8855274920576303972398) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 909835987185123398) (lf 1990891) (lf 1990891))) (node (node (lf 5301854225) (lf 3211631) (lf 909817291930681380) (lf 5301854225)) (node (lf 8855234388183685070992) (lf 6420223621556246741008) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1071978771065200842) (lf 8043699252721969889338) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16577896691) (lf 9076428662987640897544) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393365) (lf 783715955561054232) (lf 7453376411968333201450) (lf 12416393365)) (node (lf 12819292327) (lf 7527028272577902870556) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856315822162) (lf 909815644542287880) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827377979483) (lf 1098953083654602760) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 810742502202319010) (lf 837764099630121004) (lf 9076743949046417866822) (lf 810742502202319010)) (node (lf 12684992669) (lf 9371756729744811786280) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1157540563961659428) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 8781559983183671934988) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110510650499207) (lf 3473729) (lf 137448886583316) (lf 110510650499207)) (node (lf 792728653582860428) (lf 1117009266760155220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564270217) (lf 9150548926545760272430) (lf 14564270217) (lf 14564270217)) (node (lf 16040943787) (lf 13557309514) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 3309943) (lf 1098968476817391652) (lf 114910844559501)) (node (lf 1482805) (lf 7600869285471334072336) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 9372026963314640552008) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 6272631650169745866760) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14698373259) (lf 774708756574732316) (lf 9076743933653255077930) (lf 14698373259)) (node (lf 12416639145) (lf 7600869292068403839004) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 747686058225090572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138005018534075) (lf 8781316788803793485836) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 100617059360903) (lf 927837191689322542) (lf 8781596046065551425610) (lf 100617059360903)) (node (lf 12819325103) (lf 6641611587432091074604) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 801732003941990438) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 1125976880844734476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 352267) (lf 3195211) (lf 9002758795676143108132) (lf 352267)) (node (lf 131403519221927) (lf 1144050655733727352) (lf 131403519221927) (lf 131403519221927)) (node (lf 1053962173398221003) (lf 7822347327737772490804) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1957999) (lf 1157562557281550418) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 3473789) (lf 8781451911086266007590) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 9372026932528314974224) (lf 134702322573477) (lf 134702322573477)) (node (lf 133605092925651) (lf 8855419053356566134862) (lf 133605092925651) (lf 133605092925651)) (node (lf 69826975031351) (lf 8781397851398063046664) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8117414157133615890572) (lf 783715955963707422) (lf 8781541989675883348018) (lf 8117414157133615890572)) (node (lf 12685107379) (lf 9372080982320913285148) (lf 12685107379) (lf 12685107379)) (node (lf 14564368585) (lf 1098966829160628236) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 6567788564747913576460) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 97318121824421) (lf 1080962877555081268) (lf 134154512400466) (lf 97318121824421)) (node (lf 96718788214909369626001440) (lf 7600878308063751618604) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1157522972178006058) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 6272640663966070390804) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 2483101701) (lf 3522857) (lf 801722104780570644) (lf 2483101701)) (node (lf 102815948431499) (lf 1116994973108994106) (lf 1126030756914511980) (lf 102815948431499)) (node (lf 1736904) (lf 9372080991117006307372) (lf 1736904) (lf 1736904)) (node (lf 1810641) (lf 11945787425) (lf 1810641) (lf 1810641))) (node (node (lf 112710479093899) (lf 3391835) (lf 9076599815166644076580) (lf 112710479093899)) (node (lf 7583703081) (lf 6198817656675055681552) (lf 7583703081) (lf 7583703081)) (node (lf 7449731147) (lf 9371873831031705026614) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 1157562559697469558) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100066162573446) (lf 918823943845543952) (lf 1098969576329019430) (lf 100066162573446)) (node (lf 101717107957927) (lf 7600842268271616311320) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368533) (lf 93469293944874) (lf 14564368533) (lf 14564368533)) (node (lf 13872528070710259286072) (lf 9002920909869565952008) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1351717) (lf 918826693899681832) (lf 9003083062545895768114) (lf 1351717)) (node (lf 4094074909) (lf 7600977379558972555294) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 1107974028952256532) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 9224173754562449391628) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 9076707892761608142868) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 1135019267223158860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035941177416278150) (lf 7822338317239982850094) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 958573) (lf 108858899480609) (lf 958573) (lf 958573))) (node (node (lf 9961593097067841011718) (lf 3309935) (lf 9224281854147646013476) (lf 9961593097067841011718)) (node (lf 32439284424723) (lf 6862963493724590800912) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436465229) (lf 7822347331036307374138) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 6272559592575707807752) (lf 16846348531) (lf 16846348531))) (node (node (lf 14564139161) (lf 900809545872900120) (lf 9002902914162754109482) (lf 14564139161)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 10805641224) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702429936701104218) (lf 9076897037348888281096) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1368103) (lf 954857689941966892) (lf 134153707094086) (lf 1368103)) (node (lf 1564735) (lf 9371783751342576058408) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 17248321572) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 945832894810177548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3162439) (lf 9076870022348193775636) (lf 110511187435657)) (node (lf 1433647) (lf 1080981569252753494) (lf 1433647) (lf 1433647)) (node (lf 50033081278475) (lf 9372026949020989390894) (lf 50033081278475) (lf 50033081278475)) (node (lf 1126030764498567338) (lf 1157555959674814538) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 936845490254913676) (lf 3449251) (lf 9076870031144286797860) (lf 936845490254913676)) (node (lf 64324987412517) (lf 7527109330774125920272) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 8043735291414593568844) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 7748371176069194350600) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119859250954378) (lf 900809546141335580) (lf 135251339690026) (lf 119859250954378)) (node (lf 12416622745) (lf 7527109337371195686940) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 801729253753634828) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501002938) (lf 6125057699778824273932) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 8486322024707362447522) (lf 1080959579020197934) (lf 134153975529546) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 7822203208151649861676) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 945847192018108454) (lf 6376054863) (lf 6376054863)) (node (lf 3293455) (lf 6125057704176870785044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11476770955) (lf 3342667) (lf 7305676355290286866468) (lf 11476770955)) (node (lf 131404458746023) (lf 6198790635077291409424) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053962173398212746) (lf 9371873829932193398836) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826438094895) (lf 17248927854) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136316053) (lf 3383707) (lf 7748524314949199642662) (lf 117110136316053)) (node (lf 134702591025301) (lf 6420169582758764707864) (lf 134702591025301) (lf 134702591025301)) (node (lf 133055269994707) (lf 9298239990318203011150) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672183) (lf 8781415865796572561416) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1826975) (lf 900809546275553310) (lf 909824988512075826) (lf 1826975)) (node (lf 105015911276715) (lf 7600815249972386922526) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 1157562552583929868) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 8781397853597086302220) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 97318121808009) (lf 900819991971561526) (lf 1108000964973789266) (lf 97318121808009)) (node (lf 1564833) (lf 7896044227642150830124) (lf 1564833) (lf 1564833)) (node (lf 9371950412022486253726) (lf 945849391041364010) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522845) (lf 747678909252026388) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 7305676346494193844244) (lf 155653)) (node (lf 828755251310133384) (lf 1080963977066709046) (lf 15972810860) (lf 828755251310133384)) (node (lf 2105533) (lf 7822347323339725979692) (lf 2105533) (lf 2105533)) (node (lf 778273) (lf 17248370730) (lf 778273) (lf 778273))) (node (node (lf 1155085) (lf 3195219) (lf 8781415881189735350308) (lf 1155085)) (node (lf 1071961176731410598) (lf 5829873768000938803216) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432139) (lf 9371927873127721943092) (lf 14027432139) (lf 14027432139)) (node (lf 132507192090831) (lf 17248993398) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 116560313417877) (lf 3539327) (lf 909818391442309158) (lf 116560313417877)) (node (lf 6936804533563976614036) (lf 7895909108658213191704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 9372081013107238862932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805189939383) (lf 8781451894593591590920) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270365) (lf 981874339568369694) (lf 8781596032871411892274) (lf 270365)) (node (lf 12550824107) (lf 7600833264370896437278) (lf 12550824107) (lf 12550824107)) (node (lf 67626072694859) (lf 891801246838079508) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889967) (lf 93467883945996) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 73735) (lf 3326251) (lf 108861583835156) (lf 73735)) (node (lf 8633859947400709554314) (lf 981894680869027912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664488512367419398) (lf 7600878309163263246382) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1777825) (lf 1157555958064201778) (lf 1777825) (lf 1777825))) (node (node (lf 112711552966797) (lf 3375457) (lf 891802893421166628) (lf 112711552966797)) (node (lf 16174686383) (lf 7526983229984559317008) (lf 16174686383) (lf 16174686383)) (node (lf 122609439695047) (lf 9371927874227233570870) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 6567671468958578475016) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1253401) (lf 1116982327450206224) (lf 7305712387385840779306) (lf 1253401)) (node (lf 16577405111) (lf 6346391615862070296604) (lf 16577405111) (lf 16577405111)) (node (lf 16443416725) (lf 725160912994074632) (lf 16443416725) (lf 16443416725)) (node (lf 136905641107641) (lf 9076743914961557405704) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3557105701) (lf 1080956280485314600) (lf 111063962566726) (lf 3557105701)) (node (lf 12685107381) (lf 7527046293573482151976) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 765702107411333156) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 8781541968785162420236) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 9002956945263654748180) (lf 40134926016521)) (node (lf 103915460059301) (lf 1080977171206242382) (lf 103915460059301) (lf 103915460059301)) (node (lf 1477229061658451976) (lf 8043708253324154880046) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16040911015) (lf 1098987171535028294) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 3457393) (lf 9076743930354720194596) (lf 3288473613)) (node (lf 1378133375436873746) (lf 9371720687753653223440) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 7583965261) (lf 8043744288718243676218) (lf 7583965261) (lf 7583965261)) (node (lf 16309182643) (lf 81372987424776) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698143901) (lf 981874339165716504) (lf 8781559999676346351658) (lf 14698143901)) (node (lf 3825639465) (lf 8043555121041219354652) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 1107974028146950152) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140411) (lf 6272559594774731063308) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1324087979945549830) (lf 1135001675037114412) (lf 1107994367904022598) (lf 1324087979945549830)) (node (lf 4228309039) (lf 7822347321140702724136) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 1098968479837356068) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 130851279847436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294115631238) (lf 3342663) (lf 6567788577942053109796) (lf 900812294115631238)) (node (lf 3154468903) (lf 1117012565295038554) (lf 3154468903) (lf 3154468903)) (node (lf 120410416455883) (lf 7600896326860307644468) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 14094180434) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570453523) (lf 3219847) (lf 6567806593440074252326) (lf 5570453523)) (node (lf 93091568025198314593222676) (lf 8043699229632225706000) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 9076536749378697986056) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10478164998020239958028) (lf 981874339434151964) (lf 9003083058147849257002) (lf 10478164998020239958028)) (node (lf 9150418326558640242840) (lf 7896125283639350624284) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 945844441829752844) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 7748371178268217606156) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26940786663461) (lf 837768497676632116) (lf 1107996566927278154) (lf 26940786663461)) (node (lf 9371806279240076607646) (lf 6862999537914772619308) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 1071947978161569825) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 7748371182666264117268) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1161938600137375748) (lf 3227943) (lf 765693307761541140) (lf 1161938600137375748)) (node (lf 32438747504683) (lf 900822190994817082) (lf 134156391448686) (lf 32438747504683)) (node (lf 1450145) (lf 9298086849239174463532) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 1157559256062263338) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 42334217707533) (lf 3342675) (lf 7305712384087305895972) (lf 42334217707533)) (node (lf 3288719401) (lf 6862891436130552741904) (lf 3288719401) (lf 3288719401)) (node (lf 14027432077) (lf 9297996782744185028662) (lf 14027432077) (lf 14027432077)) (node (lf 140203773485263) (lf 141303753916524) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282175623) (lf 756694357259911184) (lf 8781596026274342125606) (lf 12282175623)) (node (lf 9002857884217955877012) (lf 6420178589958019465240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 9372081014206750490710) (lf 119311307530389) (lf 119311307530389)) (node (lf 9150697582724241866934) (lf 891787500258377736) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319069) (lf 1144003926154002462) (lf 134152364916786) (lf 1319069)) (node (lf 9224227824150620029098) (lf 6641611579735509680158) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853203) (lf 1157540562887917588) (lf 14832853203) (lf 14832853203)) (node (lf 140204310388959) (lf 9076563773175485513740) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 581639) (lf 3195187) (lf 9076689878363098628116) (lf 581639)) (node (lf 26941055131685) (lf 1144024267454660680) (lf 26941055131685) (lf 26941055131685)) (node (lf 118211393167559) (lf 7527109347266800336942) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 1157560356110778418) (lf 1925351) (lf 1925351))) (node (node (lf 918828892453707914) (lf 3514795) (lf 9224263839749136498724) (lf 918828892453707914)) (node (lf 11879653521) (lf 8855148803294062952464) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 9372080996614564446262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541456) (lf 630578721870413832) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10330573028833030774792) (lf 734173610880778264) (lf 8781451913285289263146) (lf 10330573028833030774792)) (node (lf 12282388647) (lf 7895918118056491204636) (lf 12282388647) (lf 12282388647)) (node (lf 52232641470535) (lf 765700456466169864) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153058410315055288) (lf 134149546344456) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3557072901) (lf 783720904101576748) (lf 115462009143366) (lf 3557072901)) (node (lf 12685058221) (lf 7600842277067709333544) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 1157533966891794468) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 7748542315054057996300) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 130851816718356) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 963886879429279828) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614601) (lf 9371873826633658515502) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720617126) (lf 945866977925742625) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 44533509398537) (lf 3211639) (lf 134151425392676) (lf 44533509398537)) (node (lf 1089971177462849698) (lf 7600842263873569800208) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 7583965201) (lf 9371927876426256826426) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 9076464691784659927048) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550660235) (lf 1144003925751349272) (lf 945849387484594218) (lf 12550660235)) (node (lf 8120639529) (lf 7895990175650529263644) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 738667307118895116) (lf 14967038151) (lf 14967038151)) (node (lf 140204578857147) (lf 7748299120674179547148) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 100616656707719) (lf 837765199141748782) (lf 9076897071433748742214) (lf 100616656707719)) (node (lf 8523341871) (lf 8043735271623384268840) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 1157560355171254308) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 1071933684510982156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106507) (lf 3490121) (lf 91270471270436) (lf 106507)) (node (lf 7449468967) (lf 1135039058432458864) (lf 7449468967) (lf 7449468967)) (node (lf 120410282221707) (lf 7896125296833490157620) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315497005) (lf 1071972170840522834) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190542357) (lf 3391869) (lf 7748434242956652068902) (lf 46731190542357)) (node (lf 103915996995749) (lf 9150512881256066826256) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522266157712302098) (lf 9150548944137946316878) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 69827109511255) (lf 7305658325498614562824) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14832345237) (lf 1144003926019784732) (lf 7748524321546269409330) (lf 14832345237)) (node (lf 11585104751533025091634) (lf 9371873816738053865500) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384969) (lf 76973061971980) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245789) (lf 9002749775282748817420) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 89462576903014139050622984) (lf 954862087988478004) (lf 9224480033421971603530) (lf 89462576903014139050622984)) (node (lf 499745) (lf 7896017206044386557996) (lf 499745) (lf 499745)) (node (lf 14967070879) (lf 1107976778603741222) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 9002749779680795328532) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 10872766598) (lf 3408169) (lf 7453286327881157722132) (lf 10872766598)) (node (lf 1342104577880973322) (lf 963872585778118714) (lf 137455463252086) (lf 1342104577880973322)) (node (lf 14295867593) (lf 9371909854331165917228) (lf 14295867593) (lf 14295867593)) (node (lf 2105567) (lf 1157533967831318578) (lf 2105567) (lf 2105567))) (node (node (lf 86321394720907) (lf 3424599) (lf 801730900873592868) (lf 86321394720907)) (node (lf 3288702993) (lf 7895909104260166680592) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556295) (lf 7896134305132256542774) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773255855) (lf 1157562559160598638) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429708423) (lf 819744752043212816) (lf 135251071254566) (lf 14429708423)) (node (lf 65424633258023) (lf 7600770210677578252312) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916693) (lf 9372063014101892137072) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515480) (lf 9224263824355973709832) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1368227) (lf 819747502097350696) (lf 1098976173398786098) (lf 1368227)) (node (lf 4094124061) (lf 7379508364282998194206) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 141297177165844) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881518900173848766) (lf 8781451896792614846476) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 909808495837659156) (lf 13355786375)) (node (lf 59927477723179) (lf 981896879892283468) (lf 59927477723179) (lf 59927477723179)) (node (lf 127007486173319) (lf 9150422825756193669166) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925283) (lf 945864784204152902) (lf 1925283) (lf 1925283))) (node (node (lf 5301985297) (lf 3244399) (lf 8781559996377811468324) (lf 5301985297)) (node (lf 1466419) (lf 7527028265980833103888) (lf 1466419) (lf 1466419)) (node (lf 1071978771065200838) (lf 8855355991966666555450) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16846332147) (lf 9224002615577585745928) (lf 16846332147) (lf 16846332147))) (node (node (lf 14563877013) (lf 810737553325326360) (lf 108863060230186) (lf 14563877013)) (node (lf 16577454263) (lf 7600815248872875294748) (lf 16577454263) (lf 16577454263)) (node (lf 12618104422856315822150) (lf 945830694041690120) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827377979451) (lf 1107960283043561480) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 94569275629730) (lf 900814494413422636) (lf 9224317901636362715206) (lf 94569275629730)) (node (lf 16980091053) (lf 9371765736944066543656) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 11006148641) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 9076707888363561631756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187370119) (lf 3506497) (lf 1098959680724369428) (lf 110511187370119)) (node (lf 846773498580123788) (lf 1135023665269669972) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 972891882211819656) (lf 9298122879135705120814) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846250187) (lf 17248632906) (lf 16846250187) (lf 16846250187))) (node (node (lf 114910844559497) (lf 3342711) (lf 1107975676206350372) (lf 114910844559497)) (node (lf 31339638579237) (lf 8043591143241168617488) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 9372081006510169096264) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 6567779555349635563528) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 102265185861770) (lf 783715955829489692) (lf 11409391658) (lf 102265185861770)) (node (lf 12416639129) (lf 8043591149838238384156) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 1157516373094875148) (lf 1777753) (lf 1777753)) (node (lf 138004481663163) (lf 9002677717688710758412) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 127005875364007) (lf 954858789453594670) (lf 9224317903835385970762) (lf 127005875364007)) (node (lf 12819325087) (lf 6862972516317008347180) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 891803996489564198) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 9003083041655174840332) (lf 3162383) (lf 3162383)))) (node (node (node (lf 614411) (lf 3244363) (lf 9076545771971115532324) (lf 614411)) (node (lf 105015105904807) (lf 1144052854756982908) (lf 105015105904807) (lf 105015105904807)) (node (lf 981897982156300426) (lf 7896134304032744914996) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574799) (lf 1319020) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 83418980840616371454885892) (lf 3506557) (lf 9002812839971183280166) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 9372080975723843518480) (lf 134702322573461) (lf 134702322573461)) (node (lf 133605361361107) (lf 9150566958536455831630) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684412239320891446) (lf 7305676339897124077576) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1302559) (lf 810737553727979550) (lf 9002902918560800620594) (lf 1302559)) (node (lf 138001394393267) (lf 6420223629252828135454) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885013) (lf 1157559254048997388) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606779068) (lf 7453232280287582666764) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 101716168335525) (lf 1116991674574110772) (lf 135254024044626) (lf 101716168335525)) (node (lf 1564861) (lf 9371765739143089799212) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 891806195512819754) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 6567788569145960087572) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1409392645) (lf 3195179) (lf 8781451901190661357588) (lf 1409392645)) (node (lf 129205167038635) (lf 1135009371618508858) (lf 1126034055449444460) (lf 129205167038635)) (node (lf 1736908) (lf 7527082325669036064814) (lf 1736908) (lf 1736908)) (node (lf 2105565) (lf 11946696754) (lf 2105565) (lf 2105565))) (node (node (lf 112711552835723) (lf 3440987) (lf 9224173767756588924964) (lf 112711552835723)) (node (lf 7583703057) (lf 6346391609265000529936) (lf 7583703057) (lf 7583703057)) (node (lf 7449731143) (lf 9371900852629469298742) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762365821102) (lf 5460866824533992112136) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117658348617862) (lf 927831143100301328) (lf 1107976775717978150) (lf 117658348617862)) (node (lf 12416639155) (lf 9371765728147973521432) (lf 12416639155) (lf 12416639155)) (node (lf 134704738771093) (lf 2105377) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872528070710125068344) (lf 115457848393736) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 29140078370853) (lf 927833893154439208) (lf 9076870038840868192306) (lf 29140078370853)) (node (lf 8389107765) (lf 9150512888952648220702) (lf 8389107765) (lf 8389107765)) (node (lf 14698569931) (lf 1157562553120800788) (lf 14698569931) (lf 14698569931)) (node (lf 1056889) (lf 7453376395475658784780) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1122313) (lf 3359031) (lf 9224281845351552991252) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 1144026466477916236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575462789254) (lf 8855355985369596788782) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 892965) (lf 108862456561734) (lf 892965) (lf 892965))) (node (node (lf 9961593105863934033926) (lf 3342703) (lf 115459727441956) (lf 9961593105863934033926)) (node (lf 11289668611578937106450) (lf 7527046280379342618640) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5436465225) (lf 8043708259921224646714) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 6567707497755597504520) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007061) (lf 918823944382414872) (lf 9076689890457726533674) (lf 119309428007061)) (node (lf 3825655861) (lf 7527046286976412385308) (lf 3825655861) (lf 3825655861)) (node (lf 14564384967) (lf 17248092168) (lf 14564384967) (lf 14564384967)) (node (lf 1702428837122097210) (lf 9224470989938833129480) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 30239724216359) (lf 963864889196724268) (lf 135253218738246) (lf 30239724216359)) (node (lf 4228341815) (lf 7600977385056530694184) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 90167201529889) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 8781596011980690964492) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261177481) (lf 3211591) (lf 9076897043945958047764) (lf 110512261177481)) (node (lf 26941189349415) (lf 1117010366271782998) (lf 26941189349415) (lf 26941189349415)) (node (lf 12175256455500821782538) (lf 9372062977818008420398) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8389533805) (lf 1098989370558283850) (lf 8389533805) (lf 8389533805))) (node (node (lf 936845490254913672) (lf 3473785) (lf 9224443983734231646244) (lf 936845490254913672)) (node (lf 64324987412501) (lf 7600896307069098344464) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 9371900864724097204300) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 90169080578056) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119859250970762) (lf 918823944650850332) (lf 137450362978346) (lf 119859250970762)) (node (lf 16711622837) (lf 7600896313666168111132) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 891789696731193356) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034554964132026) (lf 6272631652368769122316) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8486285992611741450374) (lf 1116988376039227438) (lf 135253487173706) (lf 8486285992611741450374)) (node (lf 17114325175) (lf 7895990184446622285868) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1157540564095877158) (lf 8523604055) (lf 8523604055)) (node (lf 3326223) (lf 6272631656766815633428) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13624254603) (lf 3375437) (lf 7453250307880231714852) (lf 13624254603)) (node (lf 855780697969082534) (lf 6346364587667236257808) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1679437) (lf 8043735278220454035508) (lf 1679437) (lf 1679437)) (node (lf 1648386740367253550) (lf 16375881844) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 117110136348821) (lf 3408255) (lf 108862791794726) (lf 117110136348821)) (node (lf 103915996881045) (lf 6862891440528599253016) (lf 103915996881045) (lf 103915996881045)) (node (lf 133055538430163) (lf 9372026966613175435342) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905775308983) (lf 9224137723566407106568) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14966841503) (lf 918823944785068062) (lf 8781560004074392862770) (lf 14966841503)) (node (lf 12819325107) (lf 7895963155152276619294) (lf 12819325107) (lf 12819325107)) (node (lf 16711884953) (lf 738678859507204116) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634747966) (lf 6567806579146423091212) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 101716168319113) (lf 918834390481076278) (lf 1126015363751706706) (lf 101716168319113)) (node (lf 2105535) (lf 8043618180232095678508) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 1157540564364312618) (lf 778333) (lf 778333)) (node (lf 3359007) (lf 8781397857995132813332) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 7453250299084138692628) (lf 90119)) (node (lf 828759099802173576) (lf 1116992774085738550) (lf 16375513196) (lf 828759099802173576)) (node (lf 1515697) (lf 7896134299634698403884) (lf 1515697) (lf 1515697)) (node (lf 761889) (lf 141298653560874) (lf 761889) (lf 761889))) (node (node (lf 24740152582149) (lf 3227987) (lf 9002776810074652622884) (lf 24740152582149)) (node (lf 1071961176664260774) (lf 6198808649475800924176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832738507) (lf 9372026952319524274228) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735759) (lf 17249026170) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671562887) (lf 734170311808974864) (lf 8781559997477323096102) (lf 10671562887)) (node (lf 9002857885867424759972) (lf 8043483061248158040088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230484) (lf 9298140915524447191126) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9372063017957968363734) (lf 9002812823478508863496) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 270361) (lf 1080953531370700830) (lf 9002956961756329164850) (lf 270361)) (node (lf 138001260109995) (lf 7895981169550786134046) (lf 138001260109995) (lf 138001260109995)) (node (lf 12765696389844770185298) (lf 909815645347594260) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204578889951) (lf 765688909715030028) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 891794097328144404) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 1080973872671359048) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1468216364308684806) (lf 7896026214343152943150) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 2105553) (lf 1157559256599134258) (lf 2105553) (lf 2105553))) (node (node (lf 774704907479523466) (lf 3408225) (lf 8781541981979301953572) (lf 774704907479523466)) (node (lf 11879686313) (lf 7822131135164449013776) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717255) (lf 9372026953419035902006) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323012656) (lf 7305541231908302716936) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 31337759285257) (lf 1134996725959720976) (lf 7748434245155675324458) (lf 31337759285257)) (node (lf 105015642841255) (lf 6420178592157042720796) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 1157506477221642248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410315284696) (lf 9224317867551502254088) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2751766533) (lf 1116985077504344104) (lf 909835983628353606) (lf 2751766533)) (node (lf 12685107373) (lf 7600833269868454576168) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1157518573728776228) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 9002902897670079692812) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3506491) (lf 9076743921558627172372) (lf 40134926082057)) (node (lf 95119232770189) (lf 1117005968225271886) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 8855364992568851546158) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 1157559257941311558) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 3482023) (lf 9224317882944665042980) (lf 5435957261)) (node (lf 102816619602099) (lf 6715398548333900709904) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 9298122885732774887482) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 666607518889443336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550643851) (lf 1080953530968047640) (lf 9002920928561263624234) (lf 12550643851)) (node (lf 3825639449) (lf 9371720694350722990108) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 1157560353292206088) (lf 14430134471) (lf 14430134471)) (node (lf 139105067163867) (lf 6567707499954620760076) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1324087980348203014) (lf 1144008874291871788) (lf 1126008766681940038) (lf 1324087980348203014)) (node (lf 4228309023) (lf 7896134297435675148328) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 1157559255659610148) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 134149814779916) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652502150) (lf 3375433) (lf 7305658340891777351716) (lf 900812294652502150)) (node (lf 61026049810471) (lf 1135026963804553306) (lf 61026049810471) (lf 61026049810471)) (node (lf 129206509478091) (lf 8043618184630142189620) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722466349) (lf 17248698450) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 3244411) (lf 93469628776486) (lf 1220629)) (node (lf 101716973740197) (lf 9371864802941729341456) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618231379) (lf 8043735292514105196622) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513849524) (lf 9224110701968642834440) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663781805736230924) (lf 1080953531236483100) (lf 9076870034442821681194) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 8043699236229295472668) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1157540562351046668) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 90169349013516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31338833174565) (lf 900818892459933748) (lf 1126010965705195594) (lf 31338833174565)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 1071947981584711718) (lf 14967070935) (lf 14967070935)) (node (lf 3326229) (lf 90169885884436) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 8781415872393642328084) (lf 1138823)) (node (lf 1342104577880981547) (lf 918836589504331834) (lf 135255903092846) (lf 1342104577880981547)) (node (lf 2105521) (lf 9371873825534146887724) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 1107978977626996778) (lf 1827037) (lf 1827037))) (node (node (lf 42334217805837) (lf 3391829) (lf 7453286336677250744356) (lf 42334217805837)) (node (lf 3288719377) (lf 7526974222785304559632) (lf 3288719377) (lf 3288719377)) (node (lf 14832738445) (lf 9371783759039157452854) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452495) (lf 141304022384748) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429659271) (lf 774708755769425936) (lf 11140956198) (lf 14429659271)) (node (lf 9002857885867424645268) (lf 6641539518842936737816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832804051) (lf 9298239996915272777818) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957162926262) (lf 8781541966586139164680) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1319065) (lf 774711505823563816) (lf 135251876560946) (lf 1319065)) (node (lf 1548349) (lf 6715398556030482104350) (lf 1548349) (lf 1548349)) (node (lf 16846135515) (lf 9932382228) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099734106334) (lf 7748434228663000907788) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 9224263830953043476500) (lf 4765048839)) (node (lf 33538124898341) (lf 927853684363739212) (lf 33538124898341) (lf 33538124898341)) (node (lf 127007486189767) (lf 7600896323561772761134) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 1157562555134066738) (lf 1990887) (lf 1990887))) (node (node (lf 918828892453732493) (lf 3539297) (lf 7748542328248197529636) (lf 918828892453732493)) (node (lf 16174686377) (lf 9297870661063897497616) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728646) (lf 7600977394952135344186) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153054011731607728) (lf 8781280757807751200776) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84628054252200188107194376) (lf 756694357796782104) (lf 9002812842170206535722) (lf 84628054252200188107194376)) (node (lf 135801968418983) (lf 8855148809891132719132) (lf 135801968418983) (lf 135801968418983)) (node (lf 65427317907539) (lf 801729253485199368) (lf 65427317907539) (lf 65427317907539)) (node (lf 1153058410180837560) (lf 135249057988616) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10773132750418941878276) (lf 810742501865848876) (lf 945864780647383110) (lf 10773132750418941878276)) (node (lf 12685058205) (lf 8043564134837543878696) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 909817295487451172) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 111060070252556) (lf 3227907) (lf 3227907)))) (node (node (node (lf 84122371432583) (lf 3408193) (lf 134150351650836) (lf 84122371432583)) (node (lf 6936768500368374268044) (lf 981901277938794580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125705) (lf 9371900848231422787630) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846282987) (lf 945866983227408458) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907429036952849055752) (lf 3252619) (lf 135250937036836) (lf 82209907429036952849055752)) (node (lf 1089973376486105250) (lf 7895990169053459496976) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 14027448525) (lf 9298239979323086733370) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 9224038644374604775432) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698143883) (lf 734173611149213724) (lf 8781596028473365381162) (lf 14698143883)) (node (lf 8120639513) (lf 9371729701549977747484) (lf 8120639513) (lf 8120639513)) (node (lf 16577716439) (lf 738678858970333196) (lf 16577716439) (lf 16577716439)) (node (lf 140204578791611) (lf 81373255860236) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 127005875314855) (lf 900815593925050414) (lf 9224480031222948347974) (lf 127005875314855)) (node (lf 8523341855) (lf 9372026945722454507560) (lf 8523341855) (lf 8523341855)) (node (lf 9298154428528259072156) (lf 765703206922960934) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195149) (lf 1098955282677858316) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2885787659) (lf 3539273) (lf 747687705345048612) (lf 2885787659)) (node (lf 97318524510375) (lf 1144046257687216240) (lf 97318524510375) (lf 97318524510375)) (node (lf 129207314800843) (lf 8043699249423435006004) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 1157555960211685458) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801155093) (lf 3416479) (lf 97867675353126) (lf 46732801155093)) (node (lf 134702859460787) (lf 9371873810140984098832) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157846519826) (lf 9298122896727891165262) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 69827109511223) (lf 91268592222216) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12684861581) (lf 756694358199435294) (lf 108863597101106) (lf 12684861581)) (node (lf 11585104751533025091626) (lf 8043735265026314502172) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885015) (lf 141296640294924) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 9076536751577721241612) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10920724719606218145800) (lf 963869287243235380) (lf 14093746258) (lf 10920724719606218145800)) (node (lf 466977) (lf 8043591158634331406380) (lf 466977) (lf 466977)) (node (lf 14967038159) (lf 1157560355305472038) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 9076536755975767752724) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 872488965) (lf 3424553) (lf 7748434233061047418900) (lf 872488965)) (node (lf 102816082665643) (lf 981886984287633466) (lf 1099009158747635820) (lf 102816082665643)) (node (lf 14228750536) (lf 9371927868729675431980) (lf 14228750536) (lf 14228750536)) (node (lf 1826977) (lf 909824992068845618) (lf 1826977) (lf 1826977))) (node (node (lf 95117487743115) (lf 3490135) (lf 8781451909986754379812) (lf 95117487743115)) (node (lf 7583703085) (lf 8043483056850111528976) (lf 7583703085) (lf 7583703085)) (node (lf 5302214727) (lf 8855364996966898057270) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017742) (lf 1157560360539963508) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429905055) (lf 837759150552727568) (lf 137450094542886) (lf 14429905055)) (node (lf 93696104730989123407855654) (lf 8855148807692109463576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319253) (lf 9372081028500401651824) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 111059801817096) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1400995) (lf 837761900606865448) (lf 1107983372787744818) (lf 1400995)) (node (lf 8389107771) (lf 7600869293167915466782) (lf 8389107771) (lf 8389107771)) (node (lf 14967070923) (lf 1098966829697499156) (lf 14967070923) (lf 14967070923)) (node (lf 2105473) (lf 9002812825677532119052) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1368199) (lf 3391797) (lf 8781559987581718446100) (lf 1368199)) (node (lf 59926403964941) (lf 1080976071694614604) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035945575865450695) (lf 9297996778346138517550) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1990819) (lf 13288874054) (lf 1990819) (lf 1990819))) (node (node (lf 5301985311) (lf 3260783) (lf 9002920925262728740900) (lf 5301985311)) (node (lf 32439284441139) (lf 8043537100045640073232) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998051014) (lf 9298077849736501100602) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 6051198663690790535176) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393353) (lf 819744752580083736) (lf 891806191956049962) (lf 12416393353)) (node (lf 16577388711) (lf 8043537106642709839900) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 945844441561317384) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 9076870015751124008968) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 98967322140834) (lf 918828892922937388) (lf 13288439878) (lf 98967322140834)) (node (lf 16980091037) (lf 7527109343968265453608) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 11007172644) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 9224281840953506480140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111943) (lf 3522881) (lf 1107966880113328148) (lf 110512261111943)) (node (lf 846771849111306380) (lf 1144030864524427348) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 9371909855430677545006) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 111061479817290) (lf 16846250155) (lf 16846250155))) (node (node (lf 792721505079361672) (lf 3408249) (lf 1125990074984267812) (lf 792721505079361672)) (node (lf 33538661834789) (lf 9371756716550672252944) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 8855365009061525962828) (lf 14027432137) (lf 14027432137)) (node (lf 134706483601589) (lf 7305649318299359805448) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119857371906186) (lf 810737553593761820) (lf 130853293113386) (lf 119857371906186)) (node (lf 16711622839) (lf 9371756723147742019612) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 765700456734605324) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134042) (lf 9076464693983683182604) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 127005875298439) (lf 963865988708352046) (lf 13556875338) (lf 127005875298439)) (node (lf 17114325179) (lf 7527055302971760164908) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 1157533967026012198) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 9076870017950147264524) (lf 3211535) (lf 3211535)))) (node (node (node (lf 5033517067) (lf 3260747) (lf 9224119724561060380708) (lf 5033517067)) (node (lf 131403384971431) (lf 5756068777307456864272) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053955576194228362) (lf 8043708256622689763380) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 69826572574767) (lf 2105452) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339658901) (lf 3539325) (lf 9076599816266155704358) (lf 99516339658901)) (node (lf 101716973625493) (lf 5829873772398985314328) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089990970954121427) (lf 9298140911126400680014) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684415537855774774) (lf 7748398197666958622728) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1288081174635479071) (lf 819744752982736926) (lf 7748542335944778924082) (lf 1288081174635479071)) (node (lf 12685107371) (lf 6862945487022662680606) (lf 12685107371) (lf 12685107371)) (node (lf 14564368537) (lf 1107974028415385612) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609204125884) (lf 91268860657676) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 92919941079177) (lf 1135006073083625524) (lf 137453047332946) (lf 92919941079177)) (node (lf 1564857) (lf 7600896322462261133356) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 1157533967294447658) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 7748380189865518874644) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 2483134469) (lf 3244331) (lf 9002812830075578630164) (lf 2483134469)) (node (lf 129204227498123) (lf 1144016570873266234) (lf 1126035154961088620) (lf 129204227498123)) (node (lf 1630279) (lf 8043591159733843034158) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 17248436274) (lf 1810593) (lf 1810593))) (node (node (lf 95118293082253) (lf 3473755) (lf 7453376408669798318116) (lf 95118293082253)) (node (lf 11879702701) (lf 6420178585559972954128) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 9298122883533751631926) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762097385646) (lf 6051162634893771505672) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117659959279768) (lf 963859940119330832) (lf 9076870032243798425638) (lf 117659959279768)) (node (lf 135802102669491) (lf 9372026936926361485336) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482325) (lf 141303619682337) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554777) (lf 945830695786921992) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 24741763391493) (lf 954855490918711336) (lf 9076897060438632464434) (lf 24741763391493)) (node (lf 4094009373) (lf 9371873817837565493278) (lf 4094009373) (lf 4094009373)) (node (lf 16846119123) (lf 747687700647411745) (lf 16846119123) (lf 16846119123)) (node (lf 1056881) (lf 7748524300655548481548) (lf 1056881) (lf 1056881)))) (node (node (node (lf 22541129293829) (lf 3424567) (lf 115458653700116) (lf 22541129293829)) (node (lf 90673421238059478307602444) (lf 954876381639639118) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575865442438) (lf 9298077843139431333934) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 958501) (lf 141300532609094) (lf 958501) (lf 958501))) (node (node (lf 9961593105864873558022) (lf 3375473) (lf 945846088949710884) (lf 9961593105864873558022)) (node (lf 1378133375436881971) (lf 7600833256674315042832) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 9298086856935755857978) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 7305577260705321746440) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969822190145161560200) (lf 927831143637172248) (lf 7748542331546732412970) (lf 7969822190145161560200)) (node (lf 3825655849) (lf 7600833263271384809500) (lf 3825655849) (lf 3825655849)) (node (lf 16577667287) (lf 1071945231127920648) (lf 16577667287) (lf 16577667287)) (node (lf 140204713140467) (lf 9224479997138087886856) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10846928735012546469894) (lf 981879287706239020) (lf 137452242026566) (lf 10846928735012546469894)) (node (lf 4228341807) (lf 7822338313941447966760) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 90170758889508) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 9076743917160580661260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 9224470996535902896148) (lf 110512261243017)) (node (lf 3288719403) (lf 1135024764781297750) (lf 3288719403) (lf 3288719403)) (node (lf 1486230763086635018) (lf 9372080992216517935150) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 7584194637) (lf 1157559258209747018) (lf 7584194637) (lf 7584194637))) (node (node (lf 7674638256168252833928) (lf 3506553) (lf 9076897052742051069988) (lf 7674638256168252833928)) (node (lf 64324987297813) (lf 8043618164838932889616) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 8855419052257054507084) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 738665112927502344) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 927831143905607708) (lf 1071950177185398826) (lf 1286173)) (node (lf 12416524441) (lf 8043618171436002656284) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 891801246301208588) (lf 5973385289) (lf 5973385289)) (node (lf 9298289549712696230074) (lf 6567779557548658819084) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8486322021408760414342) (lf 1135002774548742190) (lf 137452510462026) (lf 8486322021408760414342)) (node (lf 12819226783) (lf 8855220876281263800364) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 11141390374) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 6567779561946705330196) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1400971) (lf 3391821) (lf 7748398213060121411620) (lf 1400971)) (node (lf 8781505959783715651750) (lf 6420151563962208682000) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710733) (lf 9371900851529957670964) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648379043718479918) (lf 17248977012) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 98966516727957) (lf 3441023) (lf 891803992932794406) (lf 98966516727957)) (node (lf 134702859460773) (lf 7379400274593406222360) (lf 134702859460773) (lf 134702859460773)) (node (lf 133055538446547) (lf 9372062995410194464846) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204310421687) (lf 7748434226463977652232) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14966841503) (lf 927831144039825438) (lf 9002920932959310135346) (lf 14966841503)) (node (lf 12819325099) (lf 6420241643651337650206) (lf 12819325099) (lf 12819325099)) (node (lf 9150562459341049888920) (lf 747686058761961492) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186634616894) (lf 7305676342096147333132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6789194545579406164104) (lf 927841589735833654) (lf 9076870056433054236754) (lf 6789194545579406164104)) (node (lf 1548473) (lf 8855274919476792344620) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 11408850977) (lf 778329) (lf 778329)) (node (lf 3408159) (lf 9002758786880050085908) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p41292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7e7038d6f0462370234ec69f0c5a1a72074c7a11416189c30a80e91a3e00547238081095e397c24b8c9a81d336643d084050c3a10440b98b591bd6371c6ba8e0d00de007450586270c46103c205802326f62c7407580ed01d2318464e800d0612149c3d786c50f620b4440f8367042608ac04481b515b2014406f4deb8f42101430e841102e62d646cc8a0b0c46102c6f5937b163a03ac0768c61193a0c2429383850d8a0b429bdc6230822102c018813e9bd71e8450593809a3f1e84505861d0822101468f817316b237ac00a4dc79c1a35d43d0840f080a4dfc6e34deb9aea1e8450586270822103c2028deb00fe192c06d937b03be2b640fb8089049e2fd268fc7a10f4e329c3d18cad1416347c3cb840f080a039c9be8b590b720e8c0b187f90f8623d43b5866517ea09549c0c07f00294df60b48d7526fa1e8c3d08cad1416103c1fe801526aa37ac03f8149191e192c65281e10e6e0a0c74c864f0eb94dfe127823117e94df601a937a9bd737ac3d0840f07fa01fc706827d04ca30aa9bdc7a10c4e10442078d4301ba030c56c53798d824d9a9bbc1990d860e24168537580ea117a9b9ce4b092a3a5292cc6b924b149d60729274a6e30e340ae536f89de2226006888911721eca9b6c6410d2d4dae3d387a30f42193c34b862f0eb14da61c4815491c708ac9a94809809a20243e4c8e30f914d9e3d187a10b3e1d5a950c813254210a29b2c40f07fa00dc13e53638a8e10fa9b0c039087d4d7e2c284eca6bb1e842fa862aa6b70a9c0d881fea6b31e742ad85d30c194d5e98b81668e1f18543d0870ea6ab051c00a535380f202aa9a8c4cf08314cde30693370efd4d3e30692cd266f4c3c4524837831a170499b42e5906e0b929a6d3110f054d2e47c88fb11d54d260c683a907a2104a9a3c5c7268b172c20e53438a4a040a9a0c0f90835489e20383f7244d4cfe05a80b316194cf635a8638a6770a7c12a533990ba10a299bc5e90c554cd62b98526a647134499153058f4e4c12358c7a70d614c8e2f49333264a4c8c2b9862aa66716ec2de841ca66311942574b15962a02c458d41bf84ca06fa997c84f07e54c9626893250c554cb62bd841aa65715ec994c57708354c4698883f2a64f065400a5325889212ba991c465083910c621880148e1f12bc25a86510d311c2e385862f0e1d4c8603c80a6a63f1aec383531d86d60b1298dc7c5115d4c663df88d8a62f18343fa88ef114d4c5624484aea62723bc44748ab8f8622ac30648838c2212ba415c5b50cde08fc241882b115a220a988c84d261f23ec47c530d91de20da985c20700761152984c5790e594c1e1fc83f50cae0952982c4dd0d61353e6a88d4f08254c0e15383ad0362093a980c1b104114bfe0b382e50fee20e646d8838a5fb1aec31c52fb8cae18e297cc64b0c714bde1d682a7082537ce6f98df108254bd631d90f0a5e7373c6e88412a5e3064c17b81f5036d4bbe870863b21ad4bb6806863b20214bae45c8820a5d311f42304d8385e203fa6c0cd811b06104a92bc45f24ae084a973c875110d4b9605f92db10bd4b8e3218638a5c3196431c52cb87464b2a96fc65325ad4b7605f880d25b7233c3ec52d98cb211ea96bc6410c711eb642e87ad10e6117a96ac1990cae4b52421c8fb10854b561c38228a5a7190c86552d18c86191c8b3448188b21202967c7d90f6220340e147838f3217843c152cd8f321e0a965c79b0b720fcc0b3884f259323bc3fa52c78f3e1a9c429c3f3118a231c42952c58a2a13f2473c8cf11cd4b0e03d8247014d4b0635f8638912723ec44948b191c622c295fd25724b94af610892bba4be207295cc30303714ade320870c99f71e9c3d187a11a0219dc67d526f8d7a49ba95ad29d084d218e4518862a567118c958d25704294abe039826504294ab622a841a904b18ec73f47bb8f762092955c8230f6f00343dac7b70f694aa69258426a54f1eec40952a590264a8e21592a18f76219294fc85d08551f5e47287d6a4db49b40e3529d90c6228c408529b8882106294cc85d0f5a21cc231529789de4a56215929390ba23944424875919e21d2948c31505894a3e3618638a51b122420e4c978cf619dc64b528b8c5e1e943d1928b09de13b429485010dc24a34162882d0f5a202c938528d8f4a1e8418883150e163a5a945c62f0f4a1e8c44587b710660b0c16986e31cfd4a2618a853124e94a1e22a928580620052941c031040d4a0636686cb24ff0b0c93984eca4fb228c445527b9172222293cc039087549de01781c4a4eb13bc16292739116228c4195271805609b40e3526f8f4a1e842a48706a4db202c3d6882d058949ae916882ca4d30b6c16147cd91c61f32933c8b9106149962309263801a21d4930c8cf0f5d497e91681c298bb1bcc62e525d80ee118267fc6f119fd496e31d8e46a4b31e943d182f30dc5491692a8462a4871e9c3d192452485495e4119255914621e2929c63b1c19494624a924f88c64936215924ba47621ca924c63b1d21491e1158210a48b1e9c3d186670cde3162921cbe10cc62f7a920c63b1d2d48fe1198dc2a47b208c10a523b91ca217291cc8cf103d48de0e387b1101933ce67c867719e548d631992338a8e13fa918c1c7245f2074916c8e5101548ae3d387a104ee1a62914c02f038d489e0ca819704f94896264829b0d4d) (q (ReplayFast.packedGroup 6 0x102c64840cd8f421e9c579800f019a2c7c0c3808514de2f3c020829900624bfc9db87bf0fc2033c2608cfd0862351a9dbc0410f421e943d38d15069e15a40c387eb02594ed60c3812f019e1fac46d87e0a6ff340c07e8c86a59705a40804d478f421e9c313840f0822037457986150982131c67e931516b1033604287a30f421e9c68b87a51a2a1e5c3138411081e4ec49bd810700620434087937f01ce2e8404d870b1a1603745b8818306860f1c2ad85df0de22bcc2dc83a325964d5c0668d46a7671e8c3d087a71a2e1e9468a86cb0d9a340c07d8c86a7631e9c3d08a6f15b14ebe1348de8907b23ec41e537f8f461e843d38d170f4a34549bd80f926fe340c36587a10f4a1e9c68a810d021e026c3858d0b0de23a5a98bd31702c94eb61a78719025e4eae46f88ad0fdd4ea60c98014a74f38e472a84951cf54e9619b8708a7470e8c0b34e078d9a381a980c40f08164c023f1c7eb11b622a23e0c7c10fc522863e288a08f871dac47a87c30ff2058a9d0c13108a922fe45f939f91f61ff23e3c60d114a1f1c3fe8176a73b140420e48cd91ca23329cdc1f7036d4e66275927305814e563d287a127294e5e0cb8014a72b15443835393805e07140729391901e499c1604819881e101412c881901514e3e09881209d331e943d186370dc539ae71f8e6b0a623a3260dc7a70f461e8474c8c1b1a2d4e360418254a70b18cc37041b7832606da9bfc7a50f4603e407b86e8a6fb011469e530b81fa1b8260dc66718353a663d387a11d314bfe3d387a1163e2f3c66980471a7948ae1c681549d33198c3378c189cbf149420e4deb866e1c2a671c0411a7932ae3138411081e03740574ca7830a4bfa64ec6532455015e3138623081e102c02b930a992300ec1034bb5862a026a5acc7a10f4e338c3d18ce5163b197473b4ad980f20052435c7c111892066207840504b201ec12842e58e3a111411fc8dd01d3231c435409b8f4e1e943d187a10f2e32b46538cab01363244264856505ca2fd414b86650d52230c3df8869088a08fc04287a101d22c7404d8c910c4e1044207803d0086037c56c423f8f421e9c653809b192213243d28cab0f4632b41728bf50cca1e5c14b86a911821ef441387f510323a2c3668c61074203a458e818726fa102c202823f03360c3c07e937f16b10b963d087a7194e1e8c6568e990f4203a458e81870f4e329c1728bb5010a02940518b5915b20a7472f87df0f7a1fd49bf4bb585ca1e843d28cab0f4632b464e86cd18c203a458e834f0f4e329c04d8c910aca1324207840504b2066c0d88445176a21bc14d81f11a3f1f1440d4c9d8f421e9465580e9163a0d3c40c87a7194e026c648856509921e8c65687971d161c7433188dd19261f04435844505cb1e840748b1d0136324401e80431a3e2b62074d37d0f421e94655809b192215943d18cad0f2e103c2028c9d1bd603a407380fb01f231845ac839d06921c749c288d704b21ef40cd82e481d31e843d38ca70f4632b440c8deb1d16198c6498c9d14164dec00a809d01d137ae64e881926fa026c3d087a519561e8c6568a0b081e102c20286cd18c203ec6f583090d8a4e2c1688419013a086c12a4c9d8f421e9c65387a3193a32b29c2c0850f421e9c65387a51956026c64885650f4632b43cb8dc7270a198c56c80a319254e2e9bd801490331e843d38ca70f4632b43d28cab0136324473b8663192619945fa86c926fa159450586230822102c2928819010a028c052809d15b22d649c2834f271520663d087a7194e364c3d18cad1cee198c649866517ea282c31386230c3a1044207840b080a096412a849102e6020c5ac881927172c74942813e9033066c3d087a7194e1e94655809b192215943cb834f01d61c7463088dd03621f045da88190536011c0f8537d8136106a64ecbf50cca39da04dc7a10f4e329c3d18cad1d3210543d087a7194e1e94655809b176a0d349be803d0f4632b43cb86230822102c64e86cb0ac216c438e88d70f7a223c73b866517ea347c56c8041163a04fc07385069b2b00e400a409ba6fa00f43d08a0b0f4a1e8c31386230c3a1044207840b080a4e2c9c68e8b08aa082410384150076327437483031b2a04fc58e80ed16b2026c0b9538d8f421e9465587a3195a1b2c20a8c9ca70b1e8c3d08cad074616e40c487a519561e5c38e938511ad4e2e3d187a1195a105464e87a519561b2c3d38ca726fa00f43328bf5081e102c10481b10dd239fa9c4c7bd10fe120a9c3c4912707020400a409b813600529bfc7a30f4232b42dc83a302c94df673b938326fa4dfa9c2c7bd0fea05929c1c7a10f4e329c3d18cad0cc6324c3328bf50f4a32ac505840f081610141a6834927062ed463081b126b6096401b809d00294dfe69e87a10f4a32ac64e85610f4632b436587970e3a23743e0881911b21efc3f087a7194e39dc3318c930cca2fd4207840526fe397c12c819b1cfe07c437481b11769397e04280a315b2062472f5383869a0d3c5da805f16394dfe14d829d176a017456c537d8f421e9c65387a3195a105474ccc930cc639da72fc4cd019d391e14e84cd0d51381e1ce876a9bd71e843d28cab0f4632b4311861d0d921b2c2938c9c9b8f0e8c2dc871d0ed6370646b8d9991de23b268fc6270822103c05180de903f1adc28986e08f633a64706836b1c4d) (ReplayFast.packedGroup 6 0x189c31192ac84771e843d38627081e104406680df15e6086c0618d42843f1e843d38627081e104406680df15e6086c30e8405018a2dc40b98e5f1a86030c6ba421b880a033430e84110f421e9c0628b7102e61e8c68b87a51a2a1b2c366937e8197306c6b740c988d61062063c3a30b721d9c6e08718818b086c06580c50f7a1fd406687a70f4229bc313861d081e102c20283fd04b2124460c821f0476353c1198d5901064a1406380c9277e340a11dc21f0f421e9c0668405081e032c12c8c190c3a189c10d849114de1044044823704722bcc6d380df01064a1210fc7a10f4e0334202840f0196096460c861d0c4e086c2488a6f082235bc34f808901062bcc94280de8437032c06687a70f42103c2028b5904b2306460d808f1add058e0c280e702c5032e11d80cb018a1ef444787a30f421e9c68b85b9019a29bc3d28d150c4e187420784050436124420a8d030d96158428380ed163e017c942938d0369086e065841d16b203343d387a114de1e8c68b87a51a2a188c30e840f081610143df86c90d9a321c42780e70a4e0c2436288271ade00c43b28c1b002a35ec12a821f04361d62413c0cd0f4e1e843138411081e209a427c7a10f4e1e8c68b80c50f7a2d643fa85b9030a03343138411081e4e8c413c08b27751efe3d187a10f4e345c5ac83a3018a1ef447685b90f2e19a43b544698c4e1874207840500fe020412a849118362d6211dc0cb033603143de88270f421e9c0668a6f081e101423480e7109e07dc3df8c8701d62c7c9bd801500fe08ec12a8c18909f032c06686270822103c01880db00c91efe065819b018a1ef441387a10f4e06c40fb8c1904771e8c3d087a71a2e0e8c06686270822103c06d8af301120a546aa823b04161efa234c0c50f7a1fd4234482b86621c2a065c0c50f7a1fd43d187a10f4e345c2dc8185019a1e9468a86270822103c06f8af3018e340c5d086cd190e20ac9d18089183206c44278cd325fe03ec065484f819a1e843d38627081e104406f8af30f46345c2dc8185018a1ef43fa8ba10f4a34543668c8710564e8c0458b59018e1054681482b8f4e1e840638d030c4e103c20880cd01be2bcc43f87f50f46345c2dc86230816039c415813f163e10545ac808b098e213c2414ba18f4e1e8406287bd018e340c313840f0822033406f8af311da1fd43d18d17074616e43cb862308161dac23480e7027e2c7c0758c87105610545ac808b109f306c69181b100822f3a415c7a10f4e1044205862301ce04fc58f80eb190e189c20780cd01be2bcc66992ff019206c40448c1888d31e843d387a31a2e0e8c2dc8219830a058a065c7a10f4e189c2078411019a037c5798623081604fc6938043163d031e3d087a7111e1e8c68b85b90f4a345436585610a0e1e9c3d086230822102c07380ed018d03263d087a70c4e103c20880cd01be2bcc3d18d17074616e40c286230816059c69180e70086031e09f8b1e818b1e8c3d087a71a2e0e8c0c280cd0f4a34543138411081e1fa40628c87018e2c7c2b4834f025a04ac01e80ed01be340c579804100862f3c66980c9033606c460c8089052a10545ac84c710550326207840b0411031e46b80cd0f421e943d38d150f2e189c208840f0192342c2ad80c715e6037c02c8bcf069a35ac9de871a818f1e843d287a71a2a0324685855b114e1e8c68b85b9030a03343cb8219069a0d0c5e7809b1a2204240988ba10bbe183406580c71a45086646b87a10f4e031464387a51a2a0324685855b114e1e8c68b85b9030a03343cb8219276604c438c86f1013604245d085df0c1a4ef40658d228433213c0c287a30f421e9c68b83a30f2e08641f988a71a224dec208840b0c4604fc06087a10f4e29bc03280150f421e943d38d150ab61e8c68b85b9030a1e5c313861519a22e842ef860d098e13045ac8cfd08d2112c2574cd18f4e1e84084809b077a05346684d118822102c311813f26f61e843d287a71a2a156c45387a31a2e16e40c28a6f0f2e017c66984cb0c1a4d642ef8d111742316e0a78014843303343d387a114de0a6414a828f179e306462d930304324e2c098930081931e843d3884f0f46345c1d181850f4a34543cb810b0222043c5d0809b06860f1c1f987a10f4e031464380cd0c4e104420793bb019a1e9c3d08a6f05320a541478bcf1832316c98182190029031642787e90f461e843d38d170746061406687a51a2a1e5c3138411081e0d249db8b1f2782156c685810b02222e8404d83c707e6036c57980c50f421e9c3d28d1527821594669855b1a161fa49db8b1f0692213c3d18d17074606140668797021604445d0809b078e0fcc14c80c9179e017c69153c18f421e9c3d28d1506921e8c68b86cd11ae1e5c38e53bf882a334a9dec8a70f461e843d38d170b72061406687a51a2a1e5c3138411081e1bc404d81091742177c30680c72777036c57953b98a4a1ba29dbc349030a15a4075812aa763025c00a4d478a4a040240fc7a50f46207a648c6b70dc11fae46d87ea90a321441f940cd819a4ec23dfc7a70f42103c1fe826504fa316a066c0cd0c4e1044207803101b9033601880cc83a31e9c3d086270e1e1a72066c0cd0f4e189c207840b0f7e081c0e581d10e1e03343d087a715e633f464880b518b532463d387a1081e0ff40e5827d050a194c34b47bf881e))) (q (ReplayFast.packedGroup 6 0x35ec313861d09223a3c23f8c88995718bc31687a30f421d640a9875699132d643d387a319ae19d4600866519b1321e31686270c2a317c32184ae8fb302fc00692610fb1317e3d387a1081e0ff434e86970c8a09f2354c79f05361aa262ec2a901b530a633f845f24aa22ea60dc5eb0f2930662f8855297a330a462e8c52979f48bc1074ba389c20ac406e4b73876e1dd2590c4cf26612bd626b85bd0c551a9e3cf86a695e7137c06d48d985221a92462c18d02e5228610b933a90df0aa412a48678d7e13fa40dc3a30ed120663078613092120162b685ef09a218aa3fec1770b0e22844024167830a0e7c04481668fe31e6c2d886d30ed51fbe16d82df20251f8e30687e302551fb603e84748f7b39ec1338de08f2f189c30e840f080a095424887bc8e2f098c9634481a5420712066c5270835032e03d801480af015c73f80cb0c7e36ea065c0cb0f461e8453a84110c4e103c06680dd15ea1204061871595b235aa240cd3d019b120406642e5869a07c2066c03d019a107c06587a30f421e9468c80c50f2e103c1fe8cd509921594221886d115a232438a8af500ca0a740fb86a71bc219cc13682e48e2b1e8c3d080cb14ea1044313840f01b6106404c80148903112c066c0cd0f421e8c313840f0822120406e8af51a7a030c6b5452f891201f405440cd81960332240c4810e2a03143d187a10f2e10443138615081e38e429787170d4e133425f84c515ea3404672931501b51c5e24080571cfe1c5401e87a30f421e9468c840b080a231446588c710b2206c38b8b2100be2f441a681f1033604c46c9830f05be322238bc7ed1a3a1e8c3d087a51a320d3c2b4812c8e2b03143d187a105360a745e8805d15e9120601e87a30f421e9468c80c50f2e3354264856509022c8471c844510da22b4464852f0d4e489414e8bd100b22bd2297c7a30f42189c30a8673093a12d46804481818a1e8c3d08cd5099200f43d28d190aca061c1a7812d0fe221644378444819700c401c80ca85cb0a1462f40cb8f461e8431386151c72032c72a84af092e3402065c7a10f46189c207841101ba2bd40658d3d018610642448d6a8197189c31180310072115204ec5a90901015e02b8405013a187420880cb02e6033603c8c1880af00c43d087a3013a4dec59084110c4e103c2978cd500ae2f4467180cc819702743d187a10822189c20780cb26f62c84172852f0e2a335406f805715ea338c5e842e58f461e843d28d19013a032c9bd8b21069e2dcc36480c50f2e00f438b82e519a91c563d087a3013a032c9bd8b21001e2dcc2088627081e14bc66a87ef01ba02a2297c7a10f4602749bd8b210f4a34641a786c9018a1e5c2088627081e206417240cb8f421e8c5b98185013a1b243d28d19018a1e5c40f80cb19aa13242b28e6711b200f4172844507d20d0c1a7886710da32b459088fb115a1ff446f811102121c546868ba30a5e05da46cc7a30f4210443138623081e102c09f8d3d1642206602180cd81ba2bd2065c7a10f46032c6448b73013a29d4208862308161c5c09f8b21019a1fbc655930117a2338c9d88af48fdf207c04e87a50f461e8430e8615082a122468286e101da1ad46c68d9d1b12168c2c28d128e2f1e8c3d087a51a321c5c1a6834f17a2017c59047178f461e843d28d190e2e2c842b4803d030a1b243cb871d11be22b43f7812c8e2f112c01e881f030a1b243d187a10f4a3464062879700b62bd414e84cd1cce38e440c8e850e2e1acc46c86e111b610543f08ce50116033a40cc7a30f42188c30a86eb0a62154c68640cb8f461e845b9809d0d921e9468c80c50f2e1044311840b05a60d245798b21027e00f417280cb19a90b96264856505c9032e04e84110816188c09f87a30f4a1ba43d08b73082a016c02f8ce515ea06dc0458819015e032a579c09d01d6364a04ec09d15e602743d187a114ea4ae42088627081e00c401c80dd179d02763d287a3013a306c29286e9060600e43d187a10822189c207803101b62f3e5e78af49837149404e87a50f46103c20286e90606093c03f8c198f461e8453a8014813b1e843d18e5f01462bd404e8a751832005401c8031179d30663d287a306064ee25e7c7a30f42189c311840f0816082422a8bd126fa3352579c0cd0d922bca5d0c2331b752dc62dc93a3109e1daa579c0e7018a1e8c3d0879700f205a400a8a7512da271c0c286650f8503363d287a3019a2bcc29286e1163f18dc00a4af3819a0054476c19911d92a662a3811c8197032c5ac48ed881610140c983051d31223e225841890ff061c1a7856902564eac38e47c38b720e8c3e1484f91ea1fe645687f8904f1acc31c47f58896019a3e2c7c510091ef65ac8c1b0f791efe1a6846990a61aa210fc44b00c90336313861d0822103c2028469010201fc06d80cd02e6087c5ac87bd8f42103c2028d6f04aa08ee11d8a99011e2b1211dc08b011a2d1a10fc61d0102189c248421b9bc23a1418a8e1e819b189c30e84911cbd031620280cd0c3a10443d087a7018a2dc40b9821b1cbe29bc31393870062087a10dc21f006203343d087a7043629bc00a84691d15087e10d80cd043e08ec6ba421f819a1e843d380c516e2101430e841102e61e8c3d293b90f421e9c066861d043e29bc31387bd00724e1a3dec7a70f421014066861d082203145b8817301fa) (q (ReplayFast.packedGroup 6 0x33b464a8ceb0dde3a3261ac0b5016e2aa2415c7a50f461e846788ced19de309c7498e251cde3a543778d8882e718bc31687a50f461e840b9882b0c8233046d98c350eb20d9c68593a71a1a31542948e391bc2387c733870b005a0394188926c986b20ac3208cc11b660ff4207828502e610141c68e7b1d0e381461a8d0899831e843d2882b1b3a14a4385831102a618b41fe840f0c820a14318822906ce05cc68c8e391bc2387c733802d1981346668c882a9b3b054c31683fd081e20ac32082850c6208a41c583fd081e20ac32082850c2a189c25a81730f461e8468c8e391cf63a1c70f8e67093a03946268c4b0e6613bc442802d1b3934666f0864104da39ea415c82b0c99343e92b8e10905705cc415840f07fa09f420583390c4618542a98e8b1a79342e317862d0f461e8420283fd071a327e2d0875698a7392c7308e9a9057317c31186150aa605cc1fe840b0672327c69e869318a64dac3d18d0510563a1c10d8d0a98a70e2c6294ceb8f4e1e8c6758cef0cca301a660c0e524d9327e0a986310c5a096c114838b18a6317e71c8e991d09314e1b3817310570ff420583390c4618542a987a31a0a3a1c10d8d130e66327a0b9c1730c82314c41585290e0a3464686836718aa315e71c849d1cf531566d98cc11c0920ae0b987a50f4220aa629c3fd081e05cc32082851bc5310e1c4875882e73a1431186150aa6189c20783fd02e609f462f84b51b662f441888c431a1e495c6eb807324e2202c472881d042239ac6d6925918a2127492d4c518f4e1e8c62386651895310e5e883110c2a189c25a81530c5e18b43d387a50f461e846218c5118ae315462986751bd2390c737802b038e125c4088e5b114611ec445858109d2140436586e11d2136ce6d9826504da382a6d9d3af1ba1317e0b986230c2a154c318862d18be124c74783111a1a48dc92b8dd704ca00ac0e3880b11ca20746d681b504ca01cc9234dada4ae01cc7358211046636cc2988dac9baf375c2988ddca4af37f42988df6a46f38e46f08e8b1a053a3e20783fd04fa2f44745ce0504ca3782744c42b082348ec40e42178eca015a0b9ce890c5a054c318862f082218742028de31d16085c11382cf048e0bc400a81730226055210bc631042e0b1c0dc4e8b8c6218bc1c282d09d13054c318862d1d120e141134e899bc6096c10b8d1906223a242c08e8b1d1d3a662988e669d1f18bc3d287a31c7237847338dbb005a071c40888a3111613a428086e10c7e39fa745ce670a6238e2744c1530c6239c60ae8113002939862988e729a1f390c2988e6e99471dec6f48e251cde396c18a8d0e9917322c66987a30136322c39a8ca29a1f026c3d287a30b0a328c65087350dda49d2665c7a70f46031468787351995392623e84189c7f10ac33f88b510bd33264128e76998f00bc95a9228998b1e8c3d08cc519a633243998cc69af735ec21548b5919e22d26f1c1530c5a18c46f14c458f4e1e847498e611ce212542c28c449c47498c2314e199c86392c7248e3f1c2b1dec679c05719c719740624c4599e63112662c7a30f42338c6624de3870a08a26cec8e5253d364e95188348f6b00343da88109a0700bc6814d8d87fa102c19c87a31d2a37a47498e251cde0c54298809b193e1cd46c4c73324e92ed61fe840b0672390c7258e491bae2ed470a4d7b90be35d63bd88cf116a1a026b7c7a71add309e3d387a1184e310a6b7d26d192e026a6aacc950dde33b26a1c32d024534f65e88e849a27387c71c8e850436344c7334d2790c610aa660ce391bc200bc215885d11ca2074660820e9a47228c44584ee9a3b18bc61cc59d09fd2ed63bd8bb4986b1e943d187a11c3e37843de836b187230dc61a87331862167473380e525024a2a68cc6310c5e0b4268bc02f246e22d2619c42b185b003442e88e50f55308e1fe840b06721e9c3d187a1187230dc6198c230e6630c42328c2d0cc6323268ac8e52671344e29892749a23189c31192869a1b054c318840f08164a141034d0b8e6a327a684c6270c2a12b49d38c2f9c3e0dac6174d078ef61a025e8c7a50f422f42613ccf10cee33aa5e8cbd11a0e1bbc3768c269a0f1e843d28bd101361bc462b48b391ca22ca682c40b07fa0ce410d809a9a074a940e34d01862a386267ece97103e39c2671cd070e6a3422646cde31d1a0c547114c8b8f46026c64587331919334e39c873700ad330611586311cee08cc0da8dba997f39dc70f863b1cfe18f492c8dba997b32cc67c873519ed32ce3d187a1197a33043998cbe995b1e8c5ac8cb70e6632ca655c07724ad054e04081531ca92f7e5ef867517b1054e03f8e050f461e8420783fd08ae338c643828300f232ac0a98cd319fa1e5c66b8269195a3134625873318891e5e3d08d01181d054e20784110c4e01e406d8cab07fa01fc22b8c870506338c70287a30292054c669879719fa340466b8cad1a0609a46174d03841a1cd46254d018c4e115c30e84910f4e30046058bd90cee335267ec0790c4e115c30e8491081e0ff403f8c870506381424d8cfd19aa335c1328bd699fb126c24b8de90c96390a671c07f08ae338a672c47f046e3342671c6270c2a321c2594cd98622071a66bcd71046e3a2266acd7108fe3a22669c07900fe103c202825499a34afc1094ae18cf619e40624acb95962b8405b8aa4995b) (ReplayFast.packedGroup 6 0x37da46ac031271d205e46d881691170b14418821290af0fcc306931b10ad160e2c1884da162202e31e91d68b07202c8c4863d212508d63bc80770b02160c3b0878106ce23e410988fb046a204e42683f29017204c86491ef062a01dc0728265111623944058c9c91172074416821103520b0243cc3f310b2215a418d2eb1061204e18a863d219642f4072863b219a1ad46598c990cda204c4518811106632741069290902732cc072864f062a01dc43c888b08be16042498265042a0d9c3b08779193a204c42588d50dee14a429890a30c864d82659c31519532074651c8e5101632861328c9d8056071a64cc077192f0994108488b911621e492e8c8d89da11f49ce44b78a02160427640078a62161425b80070012118c5e8d2e709dd12de2988585096e002c94b44b78a62161492744b181ca4a22143c4b70c2612c2140c28107f20a1a0b9c17315c22f42645c6b70c71321e2448258890300bc2404c5781ca13aa62ac7a50f4237aa629c6c10c7105ce0b987a50f4233aa626c0371a853116016924e985f065c3628385065a0b425dac083272d1ece016849d252d1c3e3d9800c895b00dc091409b842e026a10dc083032e325210bc197006e4e0204dcde10136085c32c819702a6086c31c42178136054c10b87a50f4212b438786330cae1c243838e631c963a54188852926e620ae1368d028e1f085c0dd882b095a0e2c74344ad9c72085c04d870f095a18cc9d3826d185d12b6622809b02a649bc5da83670c3a185439885a30c4e085c25681970f4a1e8c70f8e551cce4e9c072858519ee33d431c92810d6639fa5dac61d0c2a1cc42d18627042e12b49d38cb319a62ed2622c15301361afc5cec7a50f422e72621c7651cfd2ed63d187a11979026e0dd82170f4e1e94313861508160ff404d86570cb238642568cbf06722ed47318e951c5e3a6c9b98d05062a325c68e4bb5997e2ed2613c77b1d09026e04d93791d0e026c0a981970c721b145dac70f1d0a06ec3bd8d048e1f085c73d409b8376085c31386230c3a18542a9870f0c66195c32c85a3095a38646218d8d176a026c6228c531cc64dcc6134c4583760ff42058339198a31146268c8a813706ec1fe840b0672189c10b86150cb212b432b86230aa60d9c10e809b18a6398c9b98c54988701fc0cb83851ce20b425dac1bb07fa103c142470f8e1e06ec10b882b832e103c1fe807f050a08a2387c1bb042e103c1fe8385050a06ec10b838b00fe0d9c415870f25b21604689470f82a61e9c313870e905706ec31186150aa62ed46c6802f07fa102c19c8627095a026c7398e2f1d360c540728d6e8137187430a85a3037636341fe840b067231146518bd101362b84626882a9847030c05e421782a632746f08e390f42054c3d386530d2e124c34c825b042e30bc10dc6b31991085e0a98c9d1bc238e431387a102a61e9c32986970c2a12bc62b8c430b3a065c31c86b718463a1c0a98c9d04363a141fe840b06721e943d1821701361bb465087331951085e64683150de6085c7134c578f461e841c585a10eb931362988d009887308c62f821b82a61e843d386530d32096c34b8493193a086c6814c239c72065c0a986530f421e9c34b84930d32096c61186c518860c4462f8d02988718540cb81530ca61e843d386970c4e12bc041838518461b1435c82c91a221854311861d083610642938b2101fa056a617c1530f4a1e843848707062214a46814c2382a618e23eec84b0fb92e7e96e81c68fb7228c3ed4b9d86621c22577d23f1c152bb64098463109621ea42ecb9f01622bba349cb9d01622bb20b9c7a50f4205cc67f809a82e71bb43798c9882a7189c30a840f080a0ff434981530c8a192c25a8283184621741c681731c0a315c6178e86984718bc31687a30f42310c0a9840f0d260ff432282830c96185431384b50c921e840b98e7b18ae3a14743877b189905ce0a986450d2638141348e7a82a71a4c0b9840f08160ff413e8cbf02a6190c32385471b660ce469e485d82e618bc316936682a7308c6d986150c4e12d420783fd04fa05cc0a9862d0f461e846aa93a710ba3132611c40f07fa09f43d387a10816190434e8c231bc23a2c71c821b0672124c681852917a12176625885d1bc1308e20783fd04fa1e9c3d086410d3a321c7088def1c5a342c68c82651d360dac611469399821a4a3d7c7af0019342624484768d2737841fe840f1a120a143208e8502e618b41fe840f1a120a1432186410d26096c0a987a5081632fc19c8e391a0a086c68e84971aaa395268ecd1d1a0532fe15a8cbe9a1b207c73f4d099a1234343238e849a1b37846c48d0902a618b40b987a30f42189c30a8d0d096a35549d38c4d189621769d381730c5a4de401587a50f42193471c8e7b1d0e3954399807508c621cc472885d101610ac938852906221c2a6c4cde11a1209b473d8d0d8c823a12684cd091a1935562ce847a9a3b1bb464c4d0d82a618b431386150f4e1e84375864d0d3a12bc0b986310b3a11e41128d0d1a3a045400a4d1d82e618bc27e81530c3a10140ab80a50a2a231268cc1730c5e18b43d187a10b361d5a686cd1d02e5234645c88d091d322e4474417382e634260a986311b2933c6225843899df00d400a4ced80660052675cd5519e105ce0b98cc182a618c464ac037002931563d287a119e2)))) (q (q (ReplayFast.packedGroup 6 0x343c11a80230ce6115c27285830d860664327928124de18f431d90a3219a4ddc6a1831105ea3f9c071928f10c649f421484eb253f1104280841aa51f20441329228a50314c49719280a5130d9c9574db986ce0c441684235a4de19cc22b84e50b06066403b863d0c76428c866802f1a862b6411a82f51ece3f9c071801d0f6d08d646988231022193c339845709ca1cc42c1926f251218f431d90cd251e428c0178db91b6a1b0c0cc807726ee2b641888f670dee1bd40e381c508fe098c12e834d046a1182947c6c310e621dc466927b26ee350c1c4831105ea2394945c0e31fcd4a2629892818c7a428a937c67308ae13942c1926d8d86066432792e2a4c31604230525b88fa495e22c841d249f1404274523f81c640723fac1e303690c6e3fa831b237214c403b923f1f8a11fc923524d90460842923c02d092e493422f523f832a2b6262bc419083a110428084292526315a18dc7f51c86192c91f831b231548fe72187f50416039431d920d1aaa48fc9cd81f7043e0bfc43781b4a47f3cac03b8d55247e3f1218dce791cf60c6c0f981dd053e06d291fc23708fe1f42912c0250f6d46ee3db88330581378e00c87b89a03191468047f59c863a643fa864f032a01dc912863b247e46ec22f8de3046e48da91fc63b08fe48de56c8fc6a377125c8dd52258a623a6e31d91ba9d331914327819526790e0e1bc83829d171ad432787610ebe1e2c3b784129c970be40fa81b69bc721cc43d88cd0f76378c72547f58c9e19140ca8d9d0fea18ec74586388feb367474d80e51b3a01dc31d92251d321f443fa8f2c9d33367474c47f58c8a07dc22587f503be044421e52259b3a18ec23f8e989d3708dc31d8e999aaa3f1a18dd3771a860c6c19382ed08253a5626d80dc87070e0c2094e918afa040a747c2fd03713a362e683b711893a2e361918c9d0b235c6cc87669ce7191413981f303b939c6247841c9cdf193c3228195251d39ae06180929c87390c731c63d219539862c08cfe9cb70bd46a14e4b8c8a07840ee83110dee1de4350869909a6391e15786b09c87193c32281950c7a389a717c31103c1389e31d86390d6a433270cc529092610fa703d2e724b937de3e988229bdf0ed43bb4deb8ad6106a6f4c0e50a060b749cc4de384b608426eec6b50eda1d7a6ebcb711f8d1f4601280c3002e1ebc3e880929ba31b0c19682d09b8f424c6d9c32d26ed36b65b88f669b3b193c3218d009b1b0e9c12a4d89826204026b7c2f31a85355601c8d1583262b62687cb1520da443c68790ef1a2a350e3618389059d34561798d0a9a1f03948878b1520da01dc68a8d0f110e223491c88351a7b084c1618d1184560b4c0dc4d0f9a1e43f403b91111a22315c280841b083a110423e802d092e1eb42144d15962a41b48878d0f21fa01dc8888d111a2a2214443923b10ea125c2118d1d88be34662208e489a2b0d9c58a906d221e343c87e807722220394688864f1bbe378422b8c5709de14042c0863b2226106c20e86b50882135c3af87610eda1e24248862b19fe114c7fc8eef00520064689cd150f5523ee01688fa9a1f44443278d0e9a23193c29890fd1a1f190c6808d0b8c76444a680c193267933fe03c816902b533ee225803500c533de23f845e994f20d443d4b7180722b6258ac63d221d23ee24b842a91df016c06e48e58dee13bc3bc85810ec11ff60c187fc8f7f0a6c3df48db830a4d5a063c79b018d23660c28b70919f0e6c65348c78f36371a45cc79d27591f0e0c287c2915f4cfc58a48ad81023552454c09b1a1d229e3cf88d890ff1e7443f48a383324a1240dc79b1035225e3ce8e0690b30d6497b471d8f3a1c7238dc79d0e3505960c2816482c306140b0477f8f321dfa3c0c7990f011df63cc877c8e331e7438c40cf8312033a351c79f0d4504be0c3812e8257061c0954129830e04a2096c18702591d9e3cd87668ed71e6c3b547698f361da2352c79f0d49212642c88488ff721643fd486d915a225a425c8ad10d9200e45688028f73212c3dc4835909620d23f3c84b0fcd1f4e45187d29103231c4404829918e20a244ac8db1129224646d889090d3236c434483f91b620fa44dc8ef113521164778844913323ec44c47e591721f923e8c8cf0fa11f2e47287ca8c1b22bc30648a59152183242ac8a70c191ea6452860c87e721541f9400d8f5200323dcc7b900191eae3d5800c99eb1e9c0a987a10d2d05de0c181768d5313243544b218bd22c8260dc7a1183533ae3d2930896e71e8c5b94c5d83223172579c19115e522861d388a08fe30e743f84cc58f3e391a660c03926c507460a981d0997f054c9ca4cbd86b24d6a659cae119f5037e0c880de81b3064406c40d78322035a06ec19101b9036e0c880da8447065c1114221832e0882357c7a70d5d1ab63d386ac993b1e7c912413f831e04fa0ecc19503b107760ca81dc8eef1e8c3bb472f8f4a1cba168c19905a1077e0ca81de83c306540f041db832a076a3cac7a10f291cb63d2872c8e571e9439547298f4a1ca2393c7a50e4d06d60c981b48367064c0d941b9832606e2166c19905990b2e0cc82ca8593066416442cf83320b3a113c197044d08a60cb8228844b065c11247938f421e4a3c8c7a10f211e3e3d0878e8eeb1e8c3ba47738f461dca3b8c7a30ee12e8e0c88ba29933020c96c48f98136) (q (ReplayFast.packedGroup 6 0x1e9c3d08c0b0cee303a9ebc03303b94f560378210a7a701bc1b5888aa7a31a543ca53cf86ae1cb29e6c00f01b603641568066a7970ecc12a53c9854a1aba9e3c03b03c14f16140828300760a840ef53c380be0d7c09f53c18892106a9dfc6c10b3e13f2616cc2d084d4ef61ec93bb86aa0ce2717c25b1c5d4ee624a845ea76f06d40db822b05a64cfa0e0c26703810c6e18d9397893619b6134866ca72b15c409f4cab81ca4e52653d2ab04250c6e653831b046a1bac360819308ae18ec906851319560be420d841d19d6135c370876d26f72b642484d018b3e23323fac22b0fe9329e18d937b194e08d40c9864f0d8218e432180771a024e5c108821504560d9c0da81b91bae4eb4348868f0cc23a6c24b8c46a72f01dc40e88232476495468e8e9a9a0308d436080770dd6144c6558d01083a11f49cb8211042a08ac1b381b50ec2078c2c0846110e648b49d8c02b03854e5e360882324aa49742c084fca6f7329c11a81930c9e1b0431c86450c861bac68590fd0d8201dc6558d01272e4dec10a539780ee2074411923b24aa3472653c2350dd618ec1328ca69957144c9cb841a994f096c0c9864f0d8218e432280772226144c20d841d260611f49cb82d31a020bcc1818cab0d3a43bc7fc820d0926038422f8ca705854e5e0db86e506c233aa655c513083a11f432786c11a021a742498cab26f70d9c2cf87609a031b0428982f9083613f467587430dc10c6e18d8d0123e1496e1d6829f082548de321843a9a03340418d937b046a064c03b923703c64df46ce91ad005e070c406880f2472499c108822b03724ae416982f3207e46040709394a46f08d4680831b26f601dc0da81b70456084440e937d245a367417991ad23020c549144dd78ec21d642df93589a030c6c11a864f26fa34048844d679ace3594209431ba6f6375c11a831b00ee18ec906923703c607046b7918aa46f06dc17993972315375e9bd8dd7063618ec01785310c9e08d40c980772762078c0e18811101a218c92a927d24724ad42158211042a110492d822b046e0d9c20d925d0372160491b93b38d6a1b7c3af53b19bae14c411a937b00ee06d41158211103a48ec47d53afa5560842418c1e310614e5618a82c09baf0c6c9bd8dd70c863a6c321823500ee4e540f181c11ade45ba0e0c0e5062a0704406880f2472499c1088d1105814e5603b81b705e60c0c812916f01c64e526ebc2350636193c9bd8193267a375c74d53ada6060abc20c93a389b21ac29cec47d111d4e5e0729395862a20c26ebc2350326193c31c86c3267a01dc6eb863b231a3f1c0728315046e20c410881e3103a48b40e0538f8c763f1a6ebc2350326193c99e80850c76375a687c553023920c60db81b505a608ac160883104210c6e18d8d0ea71b03847a6538b85a606da9c3c353036d34760168d1ca6f74dec8f882350326193c9be933d0c8a099488452b58a624ad26f1c0e31bc54dfe269843a9bc7009c6f15311a6221e029bec63b23e54dee18d82651a1d4de61ac8206a6e70bcc1665303a60a0abc15581b4a5ef0be40db4dbb81ca038c7fa475d846e024a2c8d2f710f508d611a863d1b6e36ec98185908cdb01dc3ae865f0cda19fc10887bb11794dae933870ea6cf128c92b53638ec21d5c9adc3ab0eed4d661d88776a6af0d5c39552dda5ba02a268ec4971a394cfe109933990620b0a2c8c6c10b214cc623e841c89ef13dc294841b08824ad22c8c41b083a13f427d856d0b214c0e31d8513219908d631e82352179347668e8426a5bb0ecc12845918b222bd2721c51308351ff62ec87fc9c4f18ec8614e078b1616443154dc78ebe1ddc1fa87949b5b144c20e48cd8d8213fa458ce0709dd19c626986ae846b18f411a92ff0ce201dc92390a28ce318f4721823525fe11f431d90cd2146106420e84410a0214942118fe710c2038c96e42358c7a08d40ca8671046e36b2338d339266208d43258e430c7a065431d8e27219a18cc33880e51b8d19c601d864b00ee4c0c439887110ee21ec46688b124f61eec27582110a02096c0f083110dea1bdc38986770ce21b8299cc2350076192c7218529087e124c99882690eb94cc611a863d08fe06546d652e788c64b9c2764e439c8608d298dc0191dc54c563bc86f68ce31d8c33853098c9e4cf2975c157031a05c431552d98a0613aa731d2e708c533c63ed882298532224275475d80ee30a211ac23500ee4b6431e8e6319e21d74975882324aa4c0e24d845ea5d7099c975475d84ce1d72678ccf125ff14c48514c2988be30a443d866125ef1eec1084cf184ce33c497f882325ee49f4004802709d63b7428093018896106a97fccf104ce1d74975c0770422198424d8c28a4af111c21d475d80ee11f4336865f0422207441188b324fa495c33f475b8eba18cc3ad4cf18a52099c03b803925d64bfc41192f724aa009c22f8edd092633c297fc03900ee084411b86611ece30a4249843f0c622b6297bc81d245a071c188831526ee424a975c26708fa19b432f888f04223b7440e8027245a22cc0e386f30cf94b8e1348210a5bb49ec27552d98c7a41b2211c49508454afe40183f291cb234447248479006211a918d23104214ad60178428a55b038c7a352a3883610642b585c30c554a862b7872aa51f0d9c0aa52818262019a937c3390b070d5408e42358ce6) (ReplayFast.packedGroup 6 0x1c1c33981cb081e102c1fe877b16b2188c19c827f02e6119c2328a690c71188e0e581530f42065431c846b199a0dac70f46158c2a21da30ece871c2a3a5a30ace7f0f4a054c3d08709080a0ff41c687a30dc21b8c08c811703961874202808102aa03f446288ed15b107460e5865127f1072e3de8e7703a2395420784050c2a35440e58193002618dc66f8251197e32b4056869f136e11fc6ac41cb8396074400a806b02a61e9c3d087970c46193c34c8b7115c1356672a8e770396356418d8d7895c3124c5708d5104b6395422f887b0f7639dc6b58e0519ab08dc9ea4ae19aa239dc30a8ae116b11e5e6a8840f07fa0a0c73b81d11caa10145b893ef04aa1e5c23f9243281a33526a8c1cb0c4f065c9c046158396189c30e84910196354430a4d7193522694332898e9aa3189c30e84911aa218dc6f4461583a2189c72a8e770396054c30a84b31ae210fc705855106363a4a733c5e5079e4cda724c3cf0f0135c624d8d709bd3072c56c4de18bca0f3c42b4d0d862214a46f44cf38d764bea670d30f0f0130f62cf81568f2f103c313861507fa12cc14186270c3a124473b8e5528161e5a570c40f080a0954313861d092239dc0e58e550c2a0ff423f8d59063635e4a1584b305061e5c66a8ae124861e9c5708c3c99bf1e8c3d086350c6e1d5a656c7a30f4218d431b8c5182961d62623c0b301621642606c6350c6e1d5c0a887588f7b1ef47434c0b8cae0e2c1134b59a8362d625d0c6a711cf21ac46e47bd9cee209440f87bc90ef309c67947bd8f7a38140cb887700f6302a065c197019521de30e87310c2a168c43b8e770c4e18742488e550f4e1e8c6b5847f19be197467048779caa161473347bd9caa01dc39881d10396054c73b8c0d092610fc2948de10f7a11f4a0d847f1ad6107428093ff10ee399c68684e9110e48e44738ba090ef07440a98cc08f7b39dc398861d0c2a21dc3de85a290ef39546f0807708c221ec3dd887711d2072c3d186270c3a2e846238cad0e6a31442484de19cee39542c287bd1ccd303673b8e5500ee082c39881cb0f4610141fe8c0d27d2118ca0d847f19a61ccc6b58ad903320e3450e4c0d9cee395403b87310396189c30e861510ee21ec47487bb181a168c733858517420d9c1b58ccb1c3e066456c84910cbe32b25d0ce7704161cc420283fd0e7a084c3b28ba10cca39fca018cca9a1b395473385850c3a1cc430a85a303961e8c39a8c5194ce2b62623ce7703961e84313861d14d2506c9bd8b58981b39dc3dec63b1a191c562138d1927d107460e881bb01361e9c3d086270c2a103c1fe84af04fa1a7404d81d10376103c1fe827d0c4e18542578e551c0a39dc9d387bd18a21c52605c1cb002907463138615095e07446f047159cf639dc702840f07fa0a0c1348c468c47193c67a41d19c921c5473b809b1c0a39543d387a3081e10143118251181a302c331859104b64f640e88e7a9c9338e424b8e548c471c540ca809b0396103c202862328022f7e56c82548c4738e404d8e051caa189c3118bde8e2b065473b809b1c0a072c11b87148397072c01c809b1c09072e01c81ca9897145420e4c478f4e1e8c6238c4a839739240e5822b1caa01dc105840f07fa09f40e887bd04222074411923b24aa4d92623c5910cc6311a9b2ce551a3a38e2724c20b039608ac72a86270c4600ec0198e3917bf115424b8bdf04b639242c84bdf9c72395424b8e770c4e188c22a81d11cf635c420c41cb8c4e18545ef942d007612bc9b281b5039639dc0e893a71cf609a4628542d97be2e840da840f08164a0a9b2cba117bf00e41058bdf26ca07425efcbdf1cf550ae35d8d50a7cf195c9f354298aa20ce2a13c07f02b932b61b38cd30f462d64670873519595096196811a97bf189c30a840f07fa12cc1418bdea84700ec0ef542180f205a40564ba1974239daa0fc07301794fae02b87a70f464fac625541d82d20412a0dc0c50cc6015a621cc4300ad506601b81dc973b054c5ce54178102167423c541599e202faa09c083044d504604182289a1301f46844cb78cce199465b4dc380864ed26b8c627081e0ff414186150966370c6b88c50a81f1104a044dc388fa35c42c88e049ae309a47024c898c7a370a3cbc6270c3a103c202825509221e5c6288c891ae250361348d58991311fc11b8c891c15502e207840504aa126c7058cd7157a02d45eb5409892e00b49549374a7e300ec21e4da7848e06d26a8c15325f6193c9f881530f4e1e8420783fd0c9e09f434c469f8d3e50246d382371aa1502611982391ab14c5e0459316a80f00cc0fb8066a5f7065c97d5405830a0e7c0479316a80749641c6421f806a087a958c07725624fa2a00c1f703694b060cc92c0a56701dc95953ff8c3a185427885a2a4ff039493f459180ee16429c5c1e3271516462c8845ea7fb1b1416853fb881e0ff413e53f982a61e9c3d084a70d2d4ec613693b0a7ef00d421e53f5934a26ac33b8990a7e7278433a89daa7e3065431c53ef8c4e103c06d80dd00f233ba9f6cd9910a949169228822a7d719d462c53e980ee117a9f3c07f071608a2735c06d1cd54f9607287d180da1f429f1c26d04d24bca9f0c3850451309e6138e86a7bf4c3c9664bdf8f4e1e845ef53dd90d624029edc45508314f5e0fb93d6987b19d461e4bdfa7b22f7c5f153d995c2))) (q (ReplayFast.packedGroup 6 0xbbc06253c98ae615ac21e53c78c1e186c25953a78496093406253a587ba17c43818794a703112421e537f887e1a6c34e864f10094dee982937f0d6120566cc88149bfb37f435784e100c94d9632492fca6af00dc19981e0a69314040805337855206d2991c645006607dca0093d71ce606dc13d932300ad4c962f484b4a64700cc991835b036d4c8e0308af3280d45ce3b887770c1e16fc3ca8760a2d745cc24d849d22d545ce8be849722e54bae2df87749c2b089c1148245048209d40624669848e19a2345c4d30d16089412086b08cd3089411386691c29490e2e49242a5cf0a8c06d52e18bd61d443c852d78cb20f841eb9410a54715e492dc5750835496632c83d907a25042929c3e11a0949263ad87610d6a1dda70fc0830cb2382c0dc81b5044e0e9470f52438f7a1dd41d58226a48317d474bc3dd0f213a4e04186591cf6360a745c6970d420a943584e878bce054c6f5c56d1bd539fe20285ef083615ac0a94e7b883a11e420c85730bd216ec26881529cef19646c18c99087610fc666c5e7199938561238da71c0e38540dc4e558b0a4b9a71cc07f044d38561d28e149c5b194c1124e258716056a70fc659196608941e98e1585420312708c5cb118938362e388c49c1706e41ac81b483fb07f40db4e07848e369c1ac81b897ff00ec5ff4e05818601326fec4dd0d5d37ce0fb81b5075a06da6f4c5510241373601d843e9b07020c23b4d798b0a13ba6b5c4cf0965356638487110ade1cba6a8c5f50f251f563e487d49a0b17d49e84cfd86be046a0fcc03303f2076267ac64b278d338e1da80c499bf166c4664cd784de0abc15581dd19a7003c1124ccf8ca619143504ccd8ada102a665c49b08c522de46888b6996f192c01d81dd196e08a2664c4870892054a65fc0830cb2192c01d941103ba32de11283d1196b0d4c6564cb38cb2504a656c2a7074e031264fc35301891f9e3f3888c98b306440c7803318b132260c5818f2849317e0c5818d070a055262cc1f700c131560c6818f1b051e9632387a4988701cc3dc4c3f831606340aa4c37831a063c0804c278d8a13ea345c4d30d164f225ffc64b08752e7626e86ac96b300c456c4b1f8c5a00d4225888f083610f421d848f099e2c762b58af58bde054a3e7c6410f0a1c1a049c093009a1f2c3e74aef8b3611e2570c6c3059d23e617982ca91db1bf49ab48a98a921af427d487786c21cba42cc3bd067a4cba420c5b9011e19bc41bc165109e1da2412c3490d9a1c6240fc2970d4920162f883dd0e061e423dec3b50ee91ec62be8363027d1e9e2b6857b02411e9601c8551087d1e8e11b875d1bee4f523d0c57d0e5d1e5e2cd86c109f91a7e35d92d68cd301ec11283d3044d197e2de85c309f9197605680a90552037202bc05724b518ae02b8e8a8c47015c951441380ae4baa207c0571c0d0e0e02b83828817015c57a440580ae20121fec05726450c3602b88368617015c42c41cb80ae4d220b9c0572649054e02b862a818b015c209409b861a0ffc185405780ae026c35a8cc88137072c02b86550f461e8464f40578396103c205840507fa3a1c0b986330136015c9fc8cf50926188c669865d11f200b40628e110d7e1af46f98dfd01ca4a5c04d865d02e60314708863300ae1e9c3d081530d324fec2948c54818b072c02b81730c6633d404d865d27f223e40168e771d0e188c66984930dd6197c6fe88a9252e039431d80c48cbf05cc32e809b1cee1adc929465d8c463a1c1b58e1f02e61ae46644623839605cc319805727f219743118e388cbb026c70246239cee05cc31987a70f42054c02b869904b633d424981cb27f201cc0168215103a48ec215863b1cfe1acc40f8c5e83a300b421340c5813605cc207840b080a0ff46f986b91c19015e0e88057163a031230ec581092611ea0e8ce77013605cc0e886bf080a0ff41c68e870c46187439a81cb0f4e103c202866b0cd22ffc65a848904a9188e32e861d82e6074435f809b0c3a1acc31d87b08c3b39ec20283fd013605cc0e886bf071a1e9c3d1840f199e19dc1418c368c2b200c42041d1984e39ea04dc1730c66072c20783fd0136020c0e886150c3a0a149f0461d9cee188c30e8615184e3412311c09b03a239ea30ec1730d66209230ac09b0076072c0418b1f02e7072c0a9817308cf065c970420f8fea083a0b9ce7702e6072c0a98467033218e43288c8902e6072c0a98467033218e432892592491119e0b98e8702a61e8c3d0840f080a0ff41c684670c2a18e40c982511366271c39a89c48c2b05cc0e586511cf5119e0e587a70f46119c3288e251c160dac66b8615199e122465b461583961e9c332866f018a32d4399846b1995119e0a987a70f4218e40c9819527f61a6457741739d0e054c3d387a3081e10141fe817319a6119c31c8193033209441c689b31432199450e44679d0e05cc233873319c5119e702867303961e9c3d1840f07fa09a430a827f0c3a3164233865f187d18560a987a50f424e94613805682e705cc5ce86148c3b32cc9f546159d0e05cc0a981990c7218543bd861d0c7a373230ece870c2a1dec92c92408c2b072c3d0840f080a031402b8b590cca11ac60b825124b2310a0b9c63b080a0ff41c68e8702a61e943d187a10c2a1c1c30e86e10dc614041698e0502e638b41b5927f19f905ce0a987a10f4a) (q (ReplayFast.packedGroup 6 0x347c465553985b60b64808553780da1edaa9ad391038954ce3eb80baa5cb00b49728426aa63096c0e1552fa45a49daa96c5a108f554ae16c900caa5303040325527a9860b12a92c823192d38fe134849d1c7d1de63bc8680aa47160493f5295a52a13aa93ac58124e954862988428aa3f078c03047e78fce03d2a8ec387044d546e15180c4aa331ac434d551784ee0782a8ac5310855544e1218226aa2314a46e6550f8882124c5ff550d85560ac4055550b814e3a540565509875a0942a83c307075e0402a82c35d0e5d540e13981daa9eb0ebc1d694f508020ebc1d680dd014d54061d28306a9ff0eb41d28cb2a9fb0d6c0804de183063782a7dc33126ed49ce93984eaa9f30f6402b54f78a9612caa7ac0ad09b6029aa79c3d1018953c61e883d319e953be01b8131026604440ef81e10542082257ac47b28b62bd2a76c037064233f40ef54eb87a60782a74c03315b1539e0c7818d01fd539615180dca9c70e9c05754e182de0312a6fc4af0bd217bc10254dd8f0a1c22a6dc32d0599536619782cca9af0a7c14254d58b76170c23c54d38aea1c9aa68c2db1955533e29c84fa8c3b10ac30e84ee95df166c5778b1d08f553362c08204a9970e1416754c98aa2531e01c843ca98b0e2c3b054c386ce096c11454c1854a09f2a5fc88909d9347603a8d1c9bc31e646f04093802e024a234c18908d1501e03a9406a82b01cca0a47a380de1e8a733c1831ccd50162db9404882701e420947bf8f3a1efaa4bc189292d51d603e9474a6ff190c9bf532398b24c8a42cc39110b133262238cc8996f32dc67a4e7b9cf611da3aec06f0eb9491e03a92468c57523431548d98746236245cc187117152f626794aaa93b0a44a4e421d874e0872a2ac19328a9334603b8cd09cd7005c735469f8c9e1a7a420c3a1108132fe65f8cf48f871e6c3e1409d89760272a50c6db294152662b49498a85b16e4a1654bb8a4a106a102c6c509fd080e102840704054fae01693eaa88b193ca2253f98ad24fe2a1dc07d28752bbe32a8aee8f9f1aec3e748f98d7223e2667c277199d52e601781c2a84f0e14a1353e180fe4f8240dc5b9103552be32c94aea94b00dca525469876651a2a33c57528cd2a6601c8a989b9b192c6e6545187c651429f8c64b27e1317e03f8c5ea96f15e443b54b586c61e82476c56f11d9302e03f8c0aa5c30f5c97047bd8b921ef2a08c65928214f0e2bd93c2a9671b141674b738b9a2dca95cc193257152c626a80daa95f020c23c54ad876a17143ba52f9832a4be2a55c4d1083120ae24e882aa953191401b827303c1529e45a880ca94b192419b81e0a9471afc19882cca9430ec41ae87730c321cbaa4fc29f04f9527633c86a6a9370a841ec81c904f9506e203840128351d5631684850832134423b421d8eaa08741c65499869e1c6aa4bc393052a21e2a4ac5b90ed511a614e84cd08d1524e03e8478a92314c462b548f8c9218e2682c75f0eb61aec6824ac39586022c5a2548d831606340ac4849909223daa45c641104d52264278164a90f1dec37b4bd197a211822c8c49b04d21642a42c6c90e5d39262f28e48a9073a1438e54818c4a1024a3fc6f90e59219e35f82d10e06219a41ec813107a0c62a3ec8a528f7225429954798c5210343585477865e4ddaa3ac4891cf634223d6d461005e21942134423892a106c20e844108fa1eb4211547387c21a4414286490f2951c614f82589bbb16f46ee437386e60b3a1b8c371059d325e0398c96965306140c48183150a016c594546f830a06240378090a8db0d6c07d8e298aee04fa33fc2690cfd372671482db1b9151ae03380dc9b0719646c15469814a3842a33c35d0dba1cbaa32c5190a3e054aa31c0e526dd518601787b8a8bf00a4215545d887a134421f5415a82a0852a2dc479099e11eaa2cc5bd092133960378ce4a7ef112c9fb5457804a126c7114c9f870a01fc17882c9059e18cc9f08227036e0a7c1ec8245193d51560cb8253136d514e1c28cb2a8a317e43c8544f8b7a106c26b8e86a89b0bcc35c86e6a89722b42ce94498c6613faa23c2cf06a20b42a1dc48908e950de32a936288df11bc23284711cf532d61e881b9196a06da58ec4cf0d82197c36088cd163a13f273ac50d0a7213e26b4c65108f5359e035861f031a062c30b8d6709ca35a42d18e75286e0e2c0aa4e75831a0644a1d92c31cea18f46db532780764c9aa14c40903160fec0c78039023650a408e54458f0a4db26b4c191031a01b42978d68a8870c4408f543f8236047c01c8552a873062c0c78037066e046a6b3d43f287201b46b354418882018aa1fd4352871359e2048403081a0fec2ce8d66a87b06440c680a6a87350e4a1dc07500e637e2a1cc191031a01d40368d612586395e6d7863d1cad50dea1c94369533062c0c78a98a87301dc0378d60a86f355c0388df8a86b06440c6852ea86708640bb939f0fe550c6095942f8fd62142a16c3a30ecd50ae35c82cca84b4dac162474f8e9e1e4aa0dc2c70609504e1aa81dea5cf1354973540d86b20d440ef540b82aa17062e088c484af018403384df18b9094e129840104ad501e01684971865500e03380610ada137c0a953ff853a133435353fb8ada154a9fcc34f0e314fbe0188122a7d700ac0128eeca7b3122420c53d18c6618b40f081df059a0b441e982a106b2) (ReplayFast.packedGroup 6 0x51a455588c5154a171c2e68aa709f22abc27387371ac639342c3847f113223ac3b45667806201e4b3283552cce59a40b7818101a2072c06283d90306597403c8b592cc608344b95669830625c45ac56678312060c04f890b16b159960c48183121600526a6c233046e3532b31c979002939a62738e689b3f06741328d9e98bb027c62e4e1b841a2c326dac06106a659326c7cdb51b1e0b6470d4dc19b821c72b30c4db0142172c248565f86a207f2b2ecdff2cb700c4313562389c2588ab2cc07b048e0882b2bc2412cab07ec0da5653875e0c12acbc02b2a6e565ab0fc6b905e6587ab28c8332a6f00aca9b564d87660314153964ca7970a9c9e5564f8b8e149ab26c2a900c1592e32593d6ac930b1c102963d01fa045c0ac551d875e2312453c3af1c191446288961c9053043400a423d852e20a4435823d04ce229aa79c35129e553e613381c2a5ab0d44a8e94f925a906a60d482c2863f0c7c17482ccac8f09ec9ab4257806204c412b564581ca005ca925643866e00dc0ef5641837206d416981e32a6958b635c82cea9b7536c196862f03bd0c76b1694b3036e06e418e8329195909e632b876084e309e41384cd78ca6191466b8698ac7f00dc08d4e158106196470a563d8d8a13f2b08d4d52c2158ee0418659044922a645485490662528c9f7946d023d58e643996379166341ab1ac35b023558ce358869cac630f6c168562f848a0bb40dc562183e65882463c6cd118d589e1c89626ac5b1b14166562b89c21abab14c6bf05a1334e0ed81d90c5a334ab13c3451025589635f92deac470ac406d5621848206d2b0fccb5059d587635b84fcac370f6415280c4ac3302a426a865cac2f00e429e813f0235585635b851309f5584e317862d08f213f427f85c32c2315ac57a560f8b7615ac2f38152ac1b1b841d88304abf357e420d560b947651543328a36ac131c942be8121023a581e1ed8338ac0b1b8c370870d075e0d4407e8304ac0715f41b1872cac03065487355ff871a0f540ab55fd999a121c202847aabf717c43b055f9883a333427e55f78bd2054aafac9e713d610844f755f382aa17b40ad4ced832a33b2af8c06d2b55578614f95e0a25b0994136912c98474b6c61155ef85a649faaf6c5f709695316a62952cabd70c0c0db55e980da3f32ac4c811106656240e355e780da3d72af2c865111a1872a62c6572989311603a8c449c7f00b471f44698f3e11a2733c7991ccd55de03d9576a91f0654a4752df832e4b7a9ebc03327ad2bbe32a8aeea89f513c20e48d98f362362aaec0e12ab9545e3229516a9d30654a74551380f6544aa8ec6572a39527625f949caaa70204aa9552d810254b2a64c6472991322601b8c88abc7063c0c681011afd57860ae83df0509577e65187aaabbb05a40aa55db86b60c1aaecc0bf0b02575e1b395d2abab16040ae55d382ea0572ae8c59708f5573e13b864503b94d960ca93648d171a2c34c427184e20312ae6c2a7076a0952334c07b0cd155d603d9574aadf065cab755cb862a3282abbc6572aed572617c81fcab8f049408f55c589264a52939c86110ca499c9538cab24e64a42949c02f09d64a4c21455538caa554aa96c6552a59570e3248cf2ab8314c45e784eb110a2234916883524e632aaadfd273058956f60178267041d49ce16982b7036e078c93b4bcf8a6249cc948420f979e0b4c161882d105e48b491c820f03852f3e0db81b903c608ac5e781c2ab7706dc0dc81f5274d56e615786aeab6f1944a4555b59b321daaab7c6b325bd1cf6359926711d20b0cab7873ca91f1acca4754c5a98a4f9a47cc81127611cee3bd873a86570cac47c55b3855a0372ad8c353067156be1f18794a5f71ad497d55ad80ce018c1568200ab571ed493855a9862a49c2ad3c02b188522e62b488b8aaab191caaa55a584d20852471c0c111c5509603b836b2849568e2c2836b256556864498534ab3f01dc231559d80560dac0399564ab371614a2bc07528ad56661549508ab2f20440e255958be21e4a8ffc31523fd314e3278c52aa4b01cca925593a71632aa3eec0bf0fba2232ac8c5c32b1f171c32e558d8caa11ea747c2451d1d4f5e62c93d6996f09dc3298cb6ab171f14482558384ce1edc40888232b054bf632a92fcab130b1412d836728214af618192bd2571561e0b8865caaf7124c3d25575aaea55ea95ec1b70456078c95e558584ce560e10887f50385560612381b8a95b1b94a5686e2aaff1b0c97d53d79be64f5c0fb940103be06dc14f83d9281a0312abed40d00ad55ee3298668aaf30f5c3ca55778cd255d6123943caae70bfc0dc557184565002ab7c76305a61b9aab6c22b044155ae3238cf2aad30b74854552580565492ab3c3e10d2a3542ab2d2ab255d558e1b382c4aac309b405f555f874a0c22aaec2dd0581556e1888cf4847f1c6c11f8442aab308cc108555787f20942aaac54b095610faaa9c5a108f1531692985a1298954963db9524a75f09a49d7555187b209f2a93c8111066549c0e354c3a986071aaa7c53b0879553628184eca5530d5c3974c45892e31121c0c381045122461b582148a0b2244282445fa552117a9dcc87b2771552e11b8212aa931e143b05547890e50daaa2c2df23291de63bc8710aa8701845798066aa830aac358553f85b23d52a94c4412a5154f664e81ef2a77))))) (q (q (q (ReplayFast.packedGroup 6 0x48b421592290a52510a034ce5316f618a459481930c4a2e04034822b165616046688367187d2e1e2c08156970311f45c04b2b831606340ab48af831606345a580b1165501a65bd86170c5212bc1fd949f081206440c5818d080610340c78df925e637d424b88af15062df4054847d2812491c9ba84410a5221cc916811f062249dc0f1804700d234b25c0d287083122be0c58403081a063c4578255032206340c780a908fa502422080431a5a00c40314b7d8806103412a4b7b9652100c2068d5504a92b1e6128ac701662e3a5bcc207036d2dde30b84030c3e0fec1c685a329192dd60c5818d08060fec61e922a96631024201840d07f64f8a597c6250c521152566c191031e2c6c566804117592cb69228210965310342018250964f185c0c5818d0c3e055c0aa838b0b452c8e0ca8c94962f100c2068c86962712742154b1185a6539a587c6170c5210d432084b4961b0994a5c4b0b8c4a185c0c5862908251d4e3a986250c2e062c0c6818f006e4be461e94391a1d147609a851d02012c26001800124612c1e5828e712782054a582c51b0a42054a581c0391bd104f609e8102960317344624aff86c22bf6153820695f74a8ca5b9505036d2be635c937295ef170c2934ae183ea0b9c0db4aaf836e06e40f98ce2955b4a8c3964aab8aea3a42554c62f039e0b32553ca7d03c20f7c06241fb83f64cdc0344aa58d8a0f54b184aa1836e32b40dc4a9f8c920cbc53e458b8ee21ddc2c585c52c792a0624e868094fb077c15081e08a231dc497585110ee923263ca8c1b0be20812425c5710245205635f94d88e6b00dca6d46a983060d04a1781288c1715ac2e281528c130f641e983f707ea0c3c18286b905a1110e3c992b70f21105e648830887e31d14a2843ef8bba1cd43bf934b0ecd0dd6018811a83df0dd4570414f88b216a442a889b0b11014e210844280a3014c028965d030a06240c1803d082e053c5428b2900b2588c5918b2f0c122cac9738b2703de205c4618269193907be1f883ef04ca07ba304c18903060614542820b0c1618243548b3107ba2054a4e8c9d164e19cc1518282902b2324425844308422052354c60b0c120fc433a86a90d4d0fae30583f107d6181433a86a727ba1e02470c07d002920560888b2c882f053c0288183030a253c5ac414f8212014e0288185030e060c57b8117160a24ac0c48a77006200540298af90552025c06d94b115e6136c581843915fe2c042108081029e38c422c8b0680a700c40c3818500a224ac0c18af72cba00540c48a77082e137c40a80db0546014a40ac185030e01444958b58882f00c40c3818500a224ac0c18af72cba005410580672936014e57d820d029a2bf2028c417075210044708031102a0144b2e820b030e014ca4d8a7c80a72054029954294fb050453c441780a229f401888e1102a0f6cb2e81870302050c062814103e2105c15182a100c129f6018881500a6101c1a9954294f307c420bc4170029238640a805300a20f6cb2e820b03020ecc47080312c992386203965f049d21be68f88e0902b042402840959a9a36f41188d6c80a70144084805107b6060402980d129c2597402880530286025404f8031030e07c400a9227082f24c4106893283e324e400a4053806201441ed965d0416061c0c081891b6a018453e949b14fe08340a18a8080a359741058187030206240c1841714f2014c0b7809f01a22c2c0f880332aa22c341068b1129e601440c18187161e2c2c58481b31b3d07c60c384170306014c03c892d0029014e0c48183030e105c53c965d0416014c58583b310dd014e0c48183030e105c53c892d2cba082c029805126aa2c44a4d8e1a80a708ac0da8183030e105cb2e820b102a2a845858d4d00a60ea41d78b11161e0834586949b153e2c22029d65d082e060c0c3820b102a2a845858d4d031229e44968181154a072ca79935506a62c3c0298b09033a07c45894aa5acba105c0c18187041620545508b0b1a9a062453c81811622083458685c106a20d4c5878b09033a07c45798b129547231470885c7083907c60c181871612062453c803d03e2588c58b4aa18766093a40ac1890306061c20b8a792cba0aa41518b0b161a08345888183030e105c496803126a91aa6464884b0889105e098841683e30fc41f786a92a7607c22e0c3d92a35105eb338e8d0b82016c0279667082e205408881830b8e231420083b3170e2e2c5c080db2c4652c426d8b89170a10e45c18663084238ea40ac5c100b6106a303c2a9049d105e2e0805b2cce181c1d784172a39181e11585c100b601640279667022259740c181b315420ea440a8b9517322e4c1068b8d25ce2e5c21c86069543170402d9667118a105e70885c7082d20561d4822b036635340c18815153e2dda40ac22b036635341068815153f06746de481583062de45ba8b7d25ce10e45bd8607884235741188da88b83599c08883552cba06240c1803d0062358c54f85c108020ecc1d483b7075e2a8c557818303122a8454e83d91216082c30383f107de0fb40a48aab293609f439b8a9b036606ec0ce8d4d03da20543b44149829200522e0c18303122aa40c088c51c221704b0d85c70b9a2a945558aad154e13e455786631cd1358e01896672cba060c0c481111552242c30383ed0c0a4d54551820d2cca2a7404081490766) (q (ReplayFast.packedGroup 6 0x125c294819100c601e403f841b043a13c428a948d06ce2a746928d49018630949234a9d8a5203846c982c48e8f01ac3128617031618a420d851309e2145420980811ac2361c72e801d01c24dacaae4705892e23ec925845c89eb103415a822516ea062c0c681570b3a1c142048197002a00dc01881ff15320fec0c7841b09ea13c408f833925be377c20683fb050a185c31484af171a34ec5948acc8e0b06440c686290c3e10649618490844b08947324481a59e02f220bc1910316063c0188375023a018418885291729089620b8031006e008c007874701ca0894204818b031a10340aa815706ce16046b3848129ce1c146928a9d16f235f254ed26900364daa382c2dd1701120615a8409031a100c0c782d306124d2493f4417882e1d1c5bb87050316063c08d83370316063c08d8311023a14a45ef806b00f2020403f8a9d0902578c5888d7e953b10341fd827d01ca2a746a98dd91a56005ca034a9d883e185c31484af00d203940178a9d161e34cc6908b17915e491a587c409080610341fd801b002e59046a74a9d81ca518c3db85811066558ca464747844a39f2382c417083e0ad431286170316063c3a34225882e107c15a86250c2e062c0c78747082e107c312818b031a18a4382800f006205540ab8225071616840348455287a516420c422583160634382800f02ae16040aa8367006250e420b82b50c2e187c54482250b452a160f481c2844b102420680110cb2081c312841f0c52115400786b307f618e4a458b0f050a11dc1128e65162e106c0db85012bdd1c1635982b50316063c08d811d0e0a2a145448a9d08ce2c9a542ca85031e063407080e51a8e362a542c18b031e046c1889439082e06345bd8ddb150a00bc69b8b870d3e064c0098db102ae006c0f48d672a5e1eaa5c3cddb031e062c08e852902360c444158e6c96f7062c0c7811b023a14a418894390c52187c5ef8079010201fc03484910832110420e85010a4a2e249498d7f05a60b640dc8da0965309b473c4a77893a34fa3a3cb87287d105e5cc8e65031606340c787471b0a2ca420b811f02360dd429480231a6200640ab85811ace518a20bc41716522e643a38d8514ee399407282b50316063c1888b87066e37545bd811d0a522f7a5bdc18b031a008c00880311a622dec00c87b7102249c4adb8e40970f189430b840903160fec0c785531835105e5948b990e8e361473282b50812062c1fd818f1c662e1c1888bdf082e14a460dc339006e047220bce650e8e2e646c28b291c662e1c1888337082e37525c3c18b031a063c08f811b06ea14a40118d31003201d45c39462882f1d1c7198b291732361453b8e6501ca062c0c78bdf0a52047401180311a6201d400c870f0f6e499c40882c124e20b647208dab2ade105a594c74714ee0ad431286170316063c0078a9d023604742a98705183638cc5948e3c9837004c00793829653004c97d869f1bea4e5c72047479cca0ad40c5818f007250a408d811d062214a43a38b2897bf062c0c68bde965306540c5818d15b22ca45efc15502ae0d9c93a4b298c52187c040849108391d1e0c7818b00720474294811b06220ad4a148b290c96065453b8e6501ca1894204818d0a022e2427582d3111a20d41628367291a055454e86b5267a1d1c39686e2962314045888b88973306340c781010a4a29de73280e5031606340c78a770202539c28082d31712003c5cc8529023e0c44160883324fa2e1c2764b9981ca062c0c684eb111a20d494782c2971303940c5818f023604741888529273129de6c88e6501ca0ad40c5818f17120b6416e8dc51c8a355401c94291ae6046c08e8c59003a0c442948d4114ee13ac4468835058a0d9ca4685811ace0094a314a77832206340c780ef01e2030c53b4b899cca039431286170322062c0c68629031e2e047228039023604741888529058220cc93e84ef0b02055c2098cfb00d635cc6a0801724492e060c5818d0a062ddc007815502ae0d9ca914b778316063c08d8d0d02392c969b582c2953b01fc544c18b031a100c1fd8b77071a02040aa4a858062062c0c78375023a0c4419b85290aa2376c71a84818322063c030806303c61104240441780d206d420b8641150a064c34f818b0c2e187c0c681570b46055431480690322029ca2c8bdf03720bcc1638b890e1a52dc20c4a85882e064c34f8b80882f003c20b818b031e2e6220bc1930d3e187c201864117be1dd431480690322063499086390372003c30b818b081a0fec0c78b77071a523460d827d285212bc08e8409031a100c0c784f10202105ca4094790d3922be0c8818b115e2c94542808f153a02dc55c4a858322062c0c68a89016e2a12592c18b031a0234059808b164922be612808b115d30960c8818d157e023c5484c1b8c82500460d85451b9a13ec34694670e0d306e314861f092218949ed4bdf8d7e1af435d8b76965300ec0c5818f0aa20472034c069191208723a9c49b04d2341a10ecb2900d22e040c5818d07f605540ab821d0ea51f2e3e587aa97330cc408d4b9788fa33425cac409032210340c781e3040e51042404b938712167ca464b8f84ca38225c6cb8d1c66126c7204b8d892e127472c4b8b9952325a034c0691653003c5948193080610345ef4b8989e210725c0cb7516ed2dee6b38156965700bc0c5818f2476) (ReplayFast.packedGroup 6 0x4660c8818b031a08c408c8d2b04ca2ae45bf8b390116311a08cc191023209946ef4471843a322470e446d88560c640648069043a185c2048191031618a4206818f00620dd467d811d00c212bc294949b0402322458b8e1288570c640648e56882f125c13292af1656207218cc0c900d206e40da8009291a08740c5840307f6063c18c811b058e37c41c68e172936105ca528e2b0636388220bc21d081210346e99429040e105c70943198812103401b9282844b07a46db40c98012062c0c6808102ad0026004859d044a32240c5818f019214a408f811d066200e418c8ddb1bda14c46ea4319831e062c11280c90a52047401c800f023e0cc41888009063250d42158e0f0a6237d2215c18f031614a408e80310072003c08f8331062232240c6826502aa0d9c16394e709e614c49148d451aee366c408801701c654da18ccdfb1942203491c818b031a4a240aa4119818608c455c40c9844a32240048d670b02189430b818b031e0324188811f287e046c1ba8551004650d408c8ddb1aa634ac00b831910c2219493d87b901c6493caf143199baa008c22e8b131bcd04661128009031e189430b818b01920c44a1f8375023e154408d80230d7e0b441b381191a5a34c418c842b08ba29da18cc85f24724aba08cc225191200240c786250c2e062c0648311287e0dd408f8551081a0fec13e9435032218a408c8df51abe0994061831908aa2b2218cc191081a0fec13e818f14fe10240238207156504661128009031e189430b818b01920c44a1f811b00460464215849d08ba39e208cc2250622063c3128617031650fc35f82d106ce002420683fb191209f408d943500461bac6b3819110ca4a9c18c80c30232380413294b9008e29fa18cc85f24724abc6ab411990be4b6c42d87c9043a005c061804b009a0d2c0de80b9017a178c1e381770c2a0c62064c225191200240c5818f02320cc4581837501911176328864125810326312862908aa10341fd827d08320324232864108ba2cc45c78de688bb06440c58ac6819303249604119801206440c6852f16fa0462212c023270504660c786250c2e062c112943f081a0fec644827d001206640c8818d084a354c22e846508e2005445181191a56030c54a8ac1011e2b8a22ecc89033206440c584e908da005445181191a5611740618c3515d110960c786250c2e062c112943f00120664212938289d306440c5818d115e2b2c2748bd701122d22274c0b1016a2e6a212c40d07f60894644827d001206440c5818d007200c408c84251aae34b422e80c3186a2a545608ae9011e1194571445d832206345a68acf01122f72212c191031606341328b4d17222b3c5ee80b30112340c6af4009844a32246b385810c4a185c0c5818d0c3e10341fd818f00d200242d1936926ee003c03c83110662047413e85530a52109427a850108ba14042c084090322100c20683fb031e1d1c6fd84e900561a4c4428d81245a31540e28da503d233ec69647478b0221743a38d6490bb160442e87478e8e13a242ec6931716362c1188c551b611d1e651888488bb10341fd827d1bb6373c6a984e9110e21d422e44f58b0213d46ed8dcf0e8e578a27acc37081a0fec13e869309e91d1e071933111611a4e6b3858100561a4c6fd8d5701c600749b746939ace1604650881124aa49f492e8463092622bc6b280e309dd13d66b385810812100c20683fb1b023524650881124aa117692e8463092622ba212ce4f1bf23764650881124fa13bc27480e30a0230dc6c340099ca62a6403482251912359c2c084090322062c2018629081a0fec0c780091bea4bcca6f827d092e109422e870510e614a491d922d023e04740e88311006249dc6968045008e2a0a212c191031a11f445780af1aad06fe188836727f9002620683fb044a322413e80690c2e0fec0c588a917261e443148a9929be32246b385810c4a10240c8818d031e00240aa8367037e047c08e932111460c44011842509e6125c23192b310e6099442e923b1bda1bb421386930882390c39544f39baa10a665492ae884b06446228dd51abe34c413280c3159d06fe54c818b031a18a40c78529188a375401592af04ca2074411922d038e4954188925d06ea11f4457865d1abd00260c58a991912063c007811d023614a427883110836107422085810c4a0644314818f08fa4974439887b00121154a8f81be801300040048424837f48b491d81bf08523752212d5a7280e3752112c21d044a385c0348df10322063431493211ab613cca2c81911c4208dc2128abc89e711fc71044259ace160492e887b0f76084443887cd0322062c0c78e6b188e34bc05a8b8319f62c845c242258b3a1684544421d843a089454c8e36843b089454c82b5081206440c5840307f6063c10e844109ea2a74018837500c2047418885290a920ce40ca8ced039e3164212948d06ce020403f8747071a144c27986390c9e2b34587886124ce0b1415f80e105b6365a212c2250b3a089410e8a9d0062063c0c58375023a14a415a840907f6152419c8ced18b2160403584411cae00b424b929908492c3e6e58daf1b4a08d46df4acd805a2e342124a9d844a087454c8b2e8e8f100c1fd948d09fa1b041c644f5831a063c28a8100843b089454c86170c5213d40c7818b001e047408d8311056a00b43a38457095e))) (q (ReplayFast.packedGroup 6 0xb648c64b9382c604140b186370dce413a1eac63f07a9197e0b189e913ee0e8c2d287311082206c4d788f518461fe4042816487ab0f5430d860f032a066432f8b9305b22a6c87a4b9382c616944fb895707461dac47a87f902ca02141188c23135d197e0b18637032a1b9c88d43d58c7e058c30d860f0c6e06541ea8fff09172a6c37343d582c6186c3078aef0209058e6518163195a08cc64f8fc3187e316c31b8c250cbe18d462c8c891bba0e941ea8b930dc20d742de875707ae031464f8ca3195a058c1198cb70332064c18280e706ce1b2416981950026122c05382ad01a232fc0cf8cc921e2441477880e5195201dc012936a999307a478c8f0300ee03940159564997f26a43e18950996f0654009910b1f76029c15182ad01a23c7c65ac26503d22642656cc9f1726065c6568e711f0d32b631e8ca2995303941614ca3993e2e4c0c98e711ecd327e5c98c5b0332064c31b83d518b21b841ae8c250c6a32246ee83a5060a04041b381630cbe0b4c0ca8c9f046e08c483781990326425485f80e5058620cc0988ca31dbd327e08081990326065cb008c9f20f241fc07282c3106604c47698ca3802e54da64fc1972c02066400f82392256453407296510585322661285bd18b6004c648815a82c730942de8c5b187e058c6444c95909e50b2648c0130332065c6484163987e0f544e28c5b12a60e8c612863717263164370835d0d92169431a819903261cc46ee942d074a23d418287f902c532260098199032e32244d98c91874a57fa644c01306ce056a643c16506de08dc11890d698bf004c0aa4c5b8c6e0f545c98c590dc20d740cc8193075e05b41824c598332064c04d816d0332064c5c9809b02020d6c18383a518ab004c999815a97bb06640cb8fd31f260dac7c34a1d943a286c3658a1287ab2e4c0cc8193076217341ea809b29fa0c1a1eac5bf002617345ee815707aa056a5eec5bf0eda0ec42e68bdc988f022404589b6987f2e4c0c98197186f39c41294c358326065c1559508984b2e4c20e4c238326065c12945058ba6139c2ab85051149306e009815a97bf1b242d283a329121daa5eec0130332065c1c6815a9737175425d814e973306640cb87310e6e0e344ac4b958026064c0cb80a92b3202b25c9c61b0c1e06640c98a9b15de026a5c8c63f1f9d2e3e0cc81930802101c1824b8d92d619bc4ae4b899262270c4dd8637135e1b9408186cf01de413a5c3d3c927812e167778f2f062a3c025c1c34d0e352e06200840706112dfe28a8b0496fb00dc0ca86bd066e15240918c5b09fd2dee3258dcd28ba095e2f48152812f003c0988257012e01825bcc5e90b7614240a983fd26a122a6454854909d205441024b7782ae0ea41c64b75870a0b425a6c49b2c72118a598c13102390afe18a81c724d60afa597d28d1a121404ae242df85be3b5477182dd1d6d0b7e5978f0705be3af2597c2db05b23b2a595cf2d1dba0b6c7804b29865e0b42593c6bb0c9e552258fc5ef0832133c30a4b1d86224c7258bc6b70a262c12588c56b0aa52c3e015826528292c1658284fa9617107420d847d281d0c7626884dd28890026004831c960f0024b0f4b05801257e257ac0092af9170600485c084e300241384aef80122c12557c009155d182e004860a95d30024b0d4ae380122c1a567c0092c212b360048af495970024b094ac980123852563c00925a92b06004960e957b0024a794aa180122a8255cc0092bf92a9e0048aa695670024add4ab1801232da334c0090cd12a760048aee95370024a324a99801251d2544c009193d2a0e00493a694ff0024a01446f801211ba53dc009199929de004944e9163002465a48af80124f4242ec0091639216e0048cac8f970024743474780122c7a382c0091cfd1a4e0048e1e8c530024749462580123322311c0091ced187e0048cbe8c2f002473d40578012015a30ac0090c45103e004840e870700241c1440b8012102a202c00908090ff600483fc8a8b00249ae430b80120c2a0b9c00902e5054e0048152818b002406244f5888e121420c44f3a6ee1b0c1c48311262a1d82274c3312c5111c603a8497005a30b2236c11d06aa04fa215c0090896151c21c843d0c5e10ac20d92330cbe133c28495f6885f191c383442b885e1062212c5451a01105e007806288271614230440d84621f42204ccd905a10fee32883fa88071edc91e43fb810211da18cc19708490b1e61187ae844b09944d6421d84ee38b20c8c2310421063e01687b6831b01c467b418b8d860e1c168418180ea1c12093c7cb009900260938c5f0011049e10e8e1c823300e45da40c9805e1ed4a5c406980622ed2004c21d001204640348b0b1ab501a600486250c2e062c314841300d20024a46818b031e003c08d82c729ce0c440358c8902320c642048403081a0fec6a98d571a9e352401080c91abe2a646b280e30056577a064c119019235846ab8009291a0d9c20b4069991204640648069001252341b38127287a357c6a98d61082e355a093c1991b2904662368319019201a400484090322062c0c0818d080610341fd818f08e209f40ff81191a364bcc6968da503d2030c55b8a8714f62a6c5598ab10b5a0e7c2ec828b04d650cc0bb8127257d04662068319081211b423881ff07f609f421580c900d2064408c8da11a52099406182251565) (q (ReplayFast.packedGroup 6 0x6640c981972a12094407f83ff076a07fc4938a2b0dc627dc4d4804505bd04be52384211451016e0b185c30b8a08b42e6805b0cbe28ec4e2808f0989016e0b185c50b8608b42e685c700b604bc0cc819312a62e3484a851f0a42434c16e8fe88cbf016c0978193032e1a5432f86d1210d197e34a84c500b604bc0c9865f0da2434a32fc22d0b9a18d4009816329aa170c02d812f0332064c11b89b70a4211fc32f46958a3e058a262c01302c6170c2e3822d0b9a02b409781930a3e1484262465fa11e3f8c16e90b68b9b058c2e385c3112508b600981630b8e16ec0ad41638d2a016c09781630c6e064c0cb86e7268a04142e68fed045a30dc131422d8b9a058c31b86e7025e064c869819302c618dc373812f0b9a08b411b8e711ed91736738822d02c64d14082805b0b9a1b4452a45cf85ba42522e6c05b025e064c0cb86d312d603c41298769138913167b6805b025e06640c98f4105ba3d7a116c63702c61b9c02d812f0332064c0cb9079210e0b742628fdc80b74d1c351805b045a058c4fb812f0c6e064c0cb85cd0dce27b408290871fba1d94281908b277e41fa2e6c6a30b76173202dc65f268a4ccc32f8c550e661cc40b1810512ae27b431b86e713ee04bc0098193032e27c427e85cf091e106c12989af0ed203b449a8157025e058c0ca81990326042402d89e306760d8c4fa86cb0ac2031c839831521311da67f482371e81016e09781630c32064c09f810b00b627bc48984e701123d92399c163020a27b431b86e713ee04bc0098193266627c427e8c5902ae0fd41ff87331fe2438428190c68e67058c082895713da04bc31b81930e6627e43b4893501da3fb43b28fe88ed31864307810902161cbc221465f8b76171c2e6cc1b02c627dc0b185c712ae170c4f4812f0026064c44989af015a19bc0478f688b4b213c10c45238d0e3542131c9bb01e2254a097c63d0c36183c1318aef025e148c1164263825e08b413185238332065ca95912a84c704bc11681630c6e06640cb81050b9a1b9c89582db22c108b60b18263045a13169a28104845b058c1318637098a08b434a86e6898b098c31b84c50b1a13f2262c16304c627b40cb914d0a064032131c1630026065c2e185c50b8e16ec4f489571836098c4d780ad07ab023c7c3422d832e4582097d3470326065c0978c3702c60f54116812f825e1a8c0b183d513ee004c2e185bb1836098c4d780ad04622f7c5c84263874e197a116c9ed0c6e04bc35186e713ee098c30c89af045a21dc118893513ea03b436588d8845b058c1ea8263020a4f0c4f3861906be04fc02c8913099600f44f68637025e1a8c37389f7074616944d78877046208b44fa80cf0d9656d43ef448b8326065c1d3824e87ab1a8c0b1861b0c1e18dc24586a302c6186c3078199098a2bbc15e423d8aca1daa097c263047a0f5409785bb12ca058c4ab896b073a148c15785a5032a064c100820307ee0cec1b0835f007a2e644b4892b0ed215a447887eb025904be4b582af02c6255c30c8637032a064c373896110ee1fc44b488f1069215843f5820104060d7c01e892b01de04ba291c2af032a064c291476b8692225c3668dc0847b058c4ab83d504c606540c984c50b8608f4344c4010a470ffc10044c58c6e06643738105057908f60b1895707aa25ac1ce896704c616940cc868901fe0414291835f0b76259411e8c5912b21cdc8cc82db243908f64ae84c512d618dc0ca80130c6a1cc43af87570ed20f5c11e88f28d13259c4ae84c502c6255c1ea896b073a098c2d28637032a004c31a8199057a1b2437386e30ed616ec1b088f30d121d7c3ab83d7047b216c06280ad12a60a841188955047a3de2344c5bb0d110f560b183d512ad098e35182628e2f0ed40c9819705560942351c5c50d2b172420e4689802631640ad43d58b8a04142df819907aa1a241d58c588d1316fc60d43d58eda0af615e82d92a890af680d82db20a9098e0b180130c6a0f5415e94d50b8616ec47583670d2a27dc4ab899313d227c41d1818503ca079c38b826318b2055c1d38175015a26bc1188fb108b22c3a131c16313ee1e6c2d28637032a18d40cb87310eae1da41eb88f311ee21ac43c8263139209fc33986890d4627ca38bc16312ae100432fc65f18b11a5647582bd0b76170c31a801329aa0f542d2883703ca079c0ce8893138a254c4db89bf0f360e740c287170d2a100462c87310ed223d447b87f910f20594131808b135a0a8c4874717937e271431b86350332271c3ab873323320b6416d87c28d2b0e7430d85a507ae1c5c34a89c10d12089234ac673073a066426286a3258e23041318d99135a1dac34a82db137211648bd4717832a065c357827f138226b426282670e2d224e0098193032e0e9c61180a90552094241bc9a912a20e744498b93184a0e9c62c8731106d31660098199032e57fa612c013033202b47c94b93810a08c4611898e91d70af42dd8c1a91270b6416d8cbe857b18fc1ea816317260af44c9895101e2267a15ec16303ca079c61282bd13ee03c452a42bd830a058c2d2819503321e6c1d1876b11d623dc44988790776098c62c82d901c20c4c1b489ed13c60af4076882d126a48b40888355021248a44f7833912ea177c2ab86eb0a69316631b86e70332463261fc195032e0a7c13f4c2582c618dc373819912ae) (ReplayFast.packedGroup 6 0x17e49b8472589aa1344486860580862662301c99b134a243400980ab131e02343338eac852b0b6476e41eb83d61c941ab8363052a17fe02d801102a617dc08d4295a97a07ae390872500b618dc008863106c20d741fb82950ba2054c0f5899d0bc2176c2ea89ab1342268c3c887430dce13c492b855283d71c9402d82950ba2054c30286030bfa1c843648637002218c41ae835706760fdc0f589e313d617842ed85d513f227bc4f8879125c21d0c39889e50dce27dc1de839709e21d9c2a988f7087621e426f8299122507ae1fb833b06c60d5c1ae83610d921c8462a829503d61c9402d85d102a6289450185e10bfd280e67b89ff056e348450880ff0296050c52185d912fd17fe62a835706c21c8414a872500b617440a983f706760d8c1ae86c903d6289467b86010bfe004c31a8193032e0ffc20385d51406137c26b8c9f1a5211dc14c80e7276a02141278499016a489c6688ed894070a542ea85db06ae0d84390872500b617440a983f706760d8c1ae86c918aa07ac51280110c6210ec50193431a41280e31b8a03141628043c885530e8613c43734cd989b61062512c1950332064c02380410ac627ec2f085d5193e137c6668a2d144a0adc9708a0c993f24544948921056e4b8448b49fb9442137c48e4563a12607a487741eb8c0a180c2fe85d10022004c0cc8193126e24d4497893f0bc217544a689450f224b843a1873103e2252c15b83bd072233dc3b3909311ee07ac43c42958326065c1b183ff080e0a542b189fa9913011449d456386c60a5464489070ac624f41b0892f06ba24d41ab893718aa1c8431b81950326067464f86e7082a24ec0228cd919c5327e1b08363052a24bc1ae8935033a08ac644890706ae004c1ff86d90206250464f8d2b014d34866908cf69a57067449f89370022004c0cc819321260adc0f88143016624b264fc05b03262314495865f01123d022b1c36306c224bc1ae893500b6004c0c983ff080e11f42b186d90206250464f8d2b126202ac0ce88c50cbe3d02695c193032e09422b1c9070326065c1ff84071296158c4fdc2511261158e23e8013032608ac0ce808d0cde02ac7b44295991231543908725032a06640c9819706c20d741ab836306760ffc20389fb1a5626544c9899d121a1304696824f131e0e6414a8d2f133602342b186d9135219bc7bc8f93062a3f422b1c99300b6040c4cf88c50ac603bc2d789511a96236a697c05b002218c426b815308aa105421f899f14f617cc2f88563134625bc4d585a71bc134b61b08d2b133a32244fd8c550e4a016c00886311a5a266c26b815308aa10fc2f9922712de02dc4c84d2d8026064c0cb83ff080e11f46984d2b9a5627ec6448c550e4a004c0c9819706ba0d5c1ff840707ee010448a8d2d1a5e34c612880aa9a5f247402d80110c62135c0a98455087e17cc913890b016e2442696c91300b606640c98197049e243c0ce9093056e245c1c6952d1a5a246c26b84909a5b243c0c993051246199c8644d2b86ba0d8c9a18d28942f280c4f882b7142d34a662a872106ba0d5c6944d21832634ac18a8d211dc934ae0ca81931da20b6475c49fb99123154390836106ba0d5c20d85251a5627ec4cc8d0f170934ae694804700862432694c1991e02064c6928edd05b23b12692cb8513c5348616c83151d992e160ca81991709347e2cc875e9a3726744cc84211341343e0208047123134362f8875682c30e6c0b04cf783323c02671c1990326424a66ccee5062a3b42668c991033a26b2644cc55080e3a546444ccd932a011c4fd4cc98bce055a65fc011024132266448418996f17cc2a94cad92b6258c210895e92c303bc075896099470e54a194c8998aa1c9402d86370022004c31a8199032e18c41ff83f709be054c22a843f083a179c2f985f10db2322264fc05b0326065c042824f118a24c4047892a99131d5c9b84c558e4a0d8c1b0835718a9316e49781bd1265315602d801100ce018426f8c5502a531661ca839f07362f9262ac0111836048261bc19d119d306e2f9837486d30da42f28c1a909f06540cc8353109d30960ca81992b61306e1b58bdf82ee562c3bf4b998bbe17945304b938d9e0d2438c4b918332064c07b8304971b225c2f485f70bde00440918011032a004c0cc811d06aa0ce41e8815c96ef0f449dd49bf80260572478c0130332065c1e98b76912f06540098635032e18c447885e70be617c444b8b8d0501225e318863511e217c43508897106e09944e9849b0a9a4722478c897106e18dc00886350c6210fc13289bf13a6126c8e486a10f1217ac8e784ff13b216148d9489791e2225c0cb81950502004c31a86310bce17cc2f88b8d8d2e0a9413e83d302b9225e0cb8195112e23c24dfc197032a225e14086350c62225c2fc817f12b3530434b48f1906e099424b89d291d72bbc20d48d981c20b64a9a48978022065431a81990c6204743b281230d4221de1aa884f87ba0ce241bc19722b51fc6150827c8fbf016c0088631087a48dc2f787c38946054a3b2c011032a066408e93bd02451cce31b80110c62150421f85e909fd1b460f4801b01911a8e118801f25564f5234ac195032600f402082031325197e07880ef1255098e13189ae8b9b29c452a86cf13ed131631b81990326026c1ad960c845b064c0ca820282c700440318637032a)))) (q (q (ReplayFast.packedGroup 6 0x1c442fa83d70d1a1d3a42cc391056e2164704c84506d93806149839907e52af61d28abc9bf7131c98b4df98e864c7a6fac5e9099e054a6f8c241018a0f5c1f082289bdb17bc30a4de98a9a129421c4de787ea100413e4de180e65692593c38b298a16845934ddf8bde36ba27ec00f0a2a4b14319847909fa106a286c50d299d37762ce8489090a121c04085150a12054c2a088298be617dca25454182ba055c1d48e1089fb105427e84f90c662ae2219c0810b3a2b2c41493830a82105421984f88a831214243841b0a12054c2a084a5086d20a624286370e6613fc3128614828f1ae40cc81032c5a0b34082814710511046971849d082207426edc2a103fe0fdc13e4dd9854209f41fb82069bab099c9ea4cb386a25044659925900ad374e1a8833907ea0c1a57ac32903ab0dec16441d383a6075457a4dcf8c96508a6e5c2ad01ad37160dc8e0b054234ba6e0c64324f24d84224854d02a536fe1af82069b7b382c1388e2c9b6f030c23f87a29b6b037c192870c9b631f6ca0f4daf8832106c2678aee9b5710540988cfb03f6136c04c80da9b534d5c19983df2c7d369601892809b43541c0814d9f822a05726cdc401080e0c1a227c53d089e531a6cbc0810b4238926cac4932a59364e24694209b2314549df45178a2e4efa6c5c205159e58f2185c2d1059218cc18582269b0f0cb467a4d85859e511c02b4ac78d8601fc9bb8ac729952dbe2ee8b6e9b0300c49c14d778bae1e640c283951aed35fe3c2864f0d3135f61fb83f501f223145ac813e8fc7061c2d980ed0fc535de39c93109ae70d7c0ff4d6d8b720e8c0b24d678bd212ca6b2c3e10f21358e287841c9ac3009c0f4831511b1357e18a91ba90b70f4442d4b07960e2be26aec3610189356e9f4807724c5355ea3893e704a5354e35b851709f535461d194949a9f06142dc93ed103535361a4871c9a971e4cadb87909a9315d45c9c6d90e5d2dbe376877e8e571b6439545ad8b5a2dbc5b185a716cd2dbe2d485af16dd16b62d985b70b5a336a2b0c5611725351e27385d328f9351626b81529a830ea4a714d3f883201949ec966086c715f41b1872a9a771be49504d379a7634dc89b82391efd34ee8528f61046e41ea69bc23304623e8a699c0811ad10c36267830c9a6307841ef83f514fa503469782d10d72077c08d81230ae234c418781f7027d34c617894ee9a5f0e941e980c4955306e40db82c9155253ac42d4d2d8076192c9bf81e09a5700ec32581dd284606dc0da8af587b22bd2558c07f156134a628481529a0b1964a9693e70b420e2c6824ac9ac4203141bf8ac89a1f19442448616991301dc91847b38a124cb2240c5310f650d5e20083f5044e0884329828483d71274136848081bf0d5c318863703d6037c64486110bea17bc388872699b31bcc4eb4ccd8af2327e26881529913037c02d92a3297a054a62dc1bd139129e66878c89120d037e02d801106ae0d8c06f8a7902a615bc0904a7986ae0d8c34a4a43a41a0b6c8c54a178c6a18c43c68696941b0a6c14989c09407274c5228677149524de31a801308f606645218a1722d51c8e008801314f11a56008811b0be60482127cc5b126d07c62a5843e81bf037c1ae8363049e07c449a8695008e244c26f89e6849f1c8c66c836306ba0d842ff824f244e180a391c36306ba0d842ff824f06ae18840f58011032a18d40cb8631080e0fdc26f84dd0c0609fc34b87270df20482301c91313d602d44e445ff8022018426f806683e317fc39184df06c60d5c1b080df0c0618840f58011032a004c0cc8193032e0ffc1fb87270ac60c7415b838d122e01040f847238bfe0d8c1ab836101be180c31081eb032a06640c983ff07ee1c9c2b182b70332065c39180471a1e2834270944507191c8e00880130332065c49d81f1008a0e3448384e1288917fe1b1835706c2037c3018195032e101c1fb827f0bfe44443918725140624cc49d8679008a251c27089069407011c68789cf09c219e45134725927e011c5104723832e58040ca911109be09a449980411221180e49b8ccd0082137c48a45ff98b606f40238041139e137c488424f83d6064c0cc8b2a81bf07ac06f872706ae0d8c2b78cbe81bf1c941ae836113260d8c49781eb002206640c9819706ae0cec1ff84070e46037c2ff84d509a2134c26784b900c224344cc89a50c060b7c2b3829d049e039c04293b481bf1c8c1b0805b0022004c0cc819706c60ffc1fb8c9f01be019c26f815314061c8c02d8c9f06c600441b080df00ce137c0a983570c6e18c42a7871081bf327c391872506ba0d844c981eb00b606640c9835706c6101c16f8cbf01fe34840a980df0a9602849ed4d2189b6338e26f8418993f0d84391805b06ae0d8c20383f7197e1be4671883d0be6054c62ac4d9144b137420c483d8022046a392c36106c624bc0c3835d13260d5c4ca833b07fe101c1fb8a250e4a267462a86eb193e137c26b84dd121a266c4d2829d0f3e338c37c89a10aba34844cb82b7077a0e4441e4d218332065c1c687510e622e6c4d14ce3921a26740ca8635032e4db413f80b51321327e4978999008633644864c55a54607ac3934a25a54607ac393836306ae0d84951805b02a600f449783ff080e0fdc512854b08aa266402180dd1219289602d81530c6e004c0cc81970c621c44501c7870bd6) (q (ReplayFast.packedGroup 6 0x2784494894d021202c44c641ed8f321ac415782b10512016c0a985d106221c5c00884c119a226b44eb899113aa244449983990aae0d140c48109027e25cc01e8065079e11041f9885110da205c29a81ed0166331a260c7990d620ac4144805b02a6174438b83cd062e042409f803d00a2131c1a2855f073206742608879102e24140f6826d2599157e4b880b1121d131e15882af121a02c44b7431780b6054c008817b02390b8e06f82e319d6106a170c6350c623a2c356408b81160b841718317083513063cc83cd10a10fa63cc93108737157c2b38b18862f0b847e98cea85c71b64a6942e18c821ab2165c1e91df108ee888809583d23caa045c08b0daa1a7c356408b8daa022c359809483b73f9482282db202d05960ce8f6681e33db4a9f8f968117022c04ac6b108021dc2045d4a10daa1bac36486d90d62391c31c83f90512100415582a505621b6c0d986ad16e64bac339868325be56dc34280af03b61e64045809517ae2f9c59e8ba518020f340c2839b068a4d3204ac7990b5a1bac0b285d7012a0e3415a82cd0dfa03c45a48b63151e2d845b283cd03120b2a078c185073e0b840788ab5177e022411d42e18f3230746368c6b15a231a41e682cb8aae13049a740f1873e06143cc8345033a0b8441d930d0ff24cbc10c83cd01e230ea04ac09505c505962d68b6718de2f0466d82cb15c9025604a816485c7318c5db8cb116b60b2c56d40958f320f0c39c878311fa4c3c96488450e522ccc04a8b5082cb2ef45b08c69195e0d141e18d76811702bc2d681b30dd605940458317098e11641718add18ca32ec5ae83e917710b8e22c85d70f320f0c39c92cd11fa4c3c96488450e520b8c04a8b528e530e4c64344c78a0a023c0468a8d15162a1c39c819d21750c5e263831707860f3461843178f321e0c47e831725922d7c6338cc315be03c40b344c795d62dac63b8bc919ce0fa60468af0862f4c3c18b8095156e02d45d7431795aa02d460f4095833a589c04a8da281171e64375808b168a2ff45f78ba9181206141e185e127be589a045c6eb01161bf418b8abb17ee02d45ea43178bae0f0c39c92cd11fa23fc44d883f0b1211645f48ba717b22fcc1a281bd056e0c5a045c5d70f32022c1e18739259a23f444d85890b0e116460384e71809022e5fd8abb17ca2cec5fc8557098e316404580f111b5059605785ad03661bac1c682b52c7a0b3437e83e90e521fdc2eb816516822d0c59f84e708b23eb20b2c799030a05945e98be917da2fac1e684bb0aae4d3a0b2c39b02ca08ec3f98bdb261e0f3496647f7968a30445f7839b04751ca63948ac308b22132394cb3f01162afa1f4c3e9011e02345498a95152e2a2c5438a9109ce067422c90ae87d31e642828f6707d21ca45aa8c7d19022b540c2839f0aae17746fd47298f32175c22c8b5318ea31cc5698185073e155c6fd43e987320674171823b179a11645e242e3966e116459a423b81e205943f987f7261e20e417183e9068a4b343c185dd178d076e0ed86fd09f208ea282c7291f0108ee2d6823b17e231c46428c7f19062b5c5ab8c7b0aae139c2e98189073e11647288dfa847702bc2d6823b17862da45738c0319ba0b2e1a2819d01e20224467423b84763a5428282cb17620d145a74505958a2d1c60b8c151826303c0c484c701e2139c22c8e510a090b2e165872908b22db46748bcb15e303c41a28c368e533ec41198f62859733e405a8af083b7076c16582cd07190b2e39480af05962eac6478c93194a2fd464d8c2b041a08ec22c8f80975702bc5d98bc317562eec5d8823b056e08347be4bb3815e16b45d98cb91806310415b820d033a41e25d9c33d04762d3c0de8f731eb62ecc15b819d17f92d3e5f18b4f189e067407888ce97673dd47ad8459033a303a394c0af176631c46428c61184231ec11d81bd08b23dd236acfd30e5a1ca430c86d50c721ac435684010c9e1dd27e9c4070d6133863cc83c319c2589a36dc5c90ee90d761ae86db060d3c1e1e7877e992b32546b64e95a2aa18f48404e9388ee16546664e918816165440c4e7b806e1b141968e7b05993a3620284189d0f19542394e7f803a3a8a73ec48502a539ee69793fc89fb2dfc27e8637270539e6289961c95ff0c0c95c95eb15fe1b9273bc70d0e120f5caca4d2f94fa0784a068d2e9cdb143c0a94e69a8362af2732c62f0dc907c632381f085d30fdc1ff82e90719397630d9590885700d42154e598a2a106a1bac13106e9395e22093d89ca71214577431f91aa04c418f8c1b27f6106a727d2f1006e0cb41788aa89bbf15dc0a94d0f80fa343a3e1c4ab0f852ffe9f88ddf17fd39369f88b1f17fd391629081029c83170c0a948d983d2009c46c4e3d89aa53926a6c53109d521be32794450d420a94aa842e58aca353443782e49c6f0b3471b82ce9c770bd4b1682cd1c6f0d9c18884289c6b0bc4a514e338c5e077c0db81dd03a606d2718c2f11c5b0b3c45882cc9c5716046224e259dbe18ec7714e2187a20f6c0aa4e1f82d203fa336c4970cd9387600280031c370dac99f43238c9207d419181da9c2f3c3470ac63b1e21384e03c815c9c230b9c02b48838c42220a707c86324aa3472665c07519952a7e0368025018654cc3d54087810e02f218fc6bf063e00cc40a8649065e2a7c1688d2f03c11d3e3198647087e) (ReplayFast.packedGroup 6 0xd1631886370e224c7c06f808b0306130437586350e620d143b083ab15d22ad45308a6914de155c2d3879f1a8d0d16318931f002204742be8b9903060a3426086eb00b61cc43a485e91bea054c2698ab5147a298450f8a6f0b5e155c1e0879f0f8d022e318931f0982037c008808b0ede1e82045c631263e037c31b87110dd61cc41a2808b07a2031455a89e113560ab40588928811718c498f84c1051a022c02d8637002218d43b085e9199a10f429ac5a1050d0d16318931f09820a340458535068917f602d8776811718c40458d7e8a6b2e6414684c10c624c7c375805b0022004c398841f087a15e466687330bd2055c08e8ab514c227841e581771002225429a855714ae1b641f5c0f90a4d0d16318931f09820a34045805b002618d4143834508f23a4c20c43459732060c1468199032618c498f84c105c61bac00981970e6211940ab8ab513f22784537834507961e7c0bb88031c02271c149c0a504a5022e269808a851b18c498f84c101be18dc38886eb00b6004431a8731051a1d842fd83ab023a15f40a983eb05262ad42fe429387a203144c2898312fe174c4b9829312de0ab44ad43eb832a065c574944505010a4e4bf898d12e60f3433d877f120221ac4ad82b1152e32744c3428d8c6200440cc8193263e130417186370e221bac0ca80130c6a065c398874907d60eec1fc83d90d420a4cb318983131a25fc4ba89730bba19ec44d896f051a33846ff82651bc9226e06f886f832a064c100429381be06540c98201173206640c982e3052617f65488a4a8527060c3cc8f07261e17f405b89c913222aac14d829313b61c5c4d645fd942227ac4ce89d3051a589a1f5c4c10e9206640c98631263e0b8c06f86370e221bac0ca81970e6217f41f58183173229d44b68799079e3c1c987886f0502226c15283b7018a0a2455580b71422589c4ce4aab939a589c4c8496d949625b41db8aab15d22a42555ca4b032a065ca2280b70502278253ac3eb098218c498f80df0e6229d4525896d076e03141508a91816e278253ac6eb15690fae0cc81930c624c7c26082e301be1bac00880130e62598c4c1898d129e25fc4ba83c30bba0edc3bf80c5261e0fac4b782a1055a28b64b9895b816a242a1f5c2890f320f0cb13818907d6242c15889868c0315f406f8b928bfb13043a480130bc3057c0aa44c18c624c7c31b86eb00b6004431a87310eb21d5c08e857d152237d4516814b14ea17842fe86011456297c4c58a490ab210842608f068bfb253c4b185e1195a256c7838559098117862fe85e08c0328b4318801100b618d431b8757263e04742be8a911bea1bac39885b914ea2afc2f0c6010bba17845558a22957f18c498f86350c6e1d5c00880df023a15f4548805b1bea29d42dc8185145a1e64375873112f63c1c47e8d99290a50b24bdc98312fe2aec4bd4a758b32102a516c631002218d431b8757263e1d6408e857d15221bac530898d14ea177c0c18a2c9577156421084bd152528b63cd805b1bea292c2cc814b0816054c4b68a2d097216e42ac8421152756843d44a918c6e18d43ac87570dd61cc4548814b147a2a4c55a89c712da210453a4a3d92fa28f455acb99079e2f7a337c6670cde29b22e7c19903260af47f485cf21a5280e50193f30cf619e45374aab948225fc52585591ccd2a5e06084d509be27ec4bd80b7139d2a560cc81932a012a4e4b8898b1082253a3d0c7a102392a460a588928b6f16d42db896a951f1d144df4a8d8e861d140ae4a8b8f3e1e745354a8787c20f4c3ac49558be255e246dc3d10671233e1e980568acf3b142b38fe69193259c656895512be19e48dc489b92aa02dc4af43f3831215641f948718b32054a436d4990ad204ae9d5812a90cf08dc73548558b26054a3a7c453083615dc03143318c52121424387cb0e0a3262113c07f070a4f846c2822685df00e40cc83310d7e13a4323874f0c710bae17582ef018920fe2cf93bf1a860e249bb86df27661d6c1ee864f10ce2322239c6550b3611ca078c2b501e20b7416d8f40903b37841349637103920ee35e84fe9073107420c84d115dd205e32c86688fef063400b847f018621c43e6875c8fe70e14164478d84ca325c01592ba8f0700ec32581dc8ee30cb453e8d3101891db62cb943a8e5305a499046fd8d860e1c16746dba9f248bc6ea46d5862a0712342c76d09211a0e0399558893f129424f8aef1b5e189420e44178262105a2ebc531252d16b600d92248acf07a47fc44c7a1860b7484844c191fe225429a43f3899621521bcc15f02b10d7624b95a2862f0de43ac41ed8e86056a045c08b032606640f682e387620d720f6c08b03da037c555872d1726040c356805b02a60044aaa93a108350a964f58975016e27220f6c08b03da4a8c06f805b0e5a054c3c686ac83db022c0f692a3054a049418b42a580b615bc0a985ef05c103b607580ed13d9093e092883c83db022c171805b049e15f4a5a81530a9e07b2127c08b05c6064c0ca80df055e1c5c0088199126a24c4497819d0d620a941588061049e1bf40f6872f05be15e453c424f8022018449780df00b618dc0ca81930c623564388824f0e3e3b440a98a790a961152157c2af040107b6318863705c61c4437580df0e3e1b6435882b1054a07b4489893513920424058897483db1ac415282b103da))) (q (ReplayFast.packedGroup 6 0x64c10189a105970b2c84043bb8572275c0ca838f84ca09a488842d589b2106212bc08b032a0044091819907ba04741aa83390f0a0ae44eb825704c309840ca819904ca09a487942618332065c896960084af022c008812307ba06540cc811d06aa0ce43c282b913ae2cc437d8a5d13061cc412b82d5142a065cb0083cb0332064c13089ef060a0ebc04d838f0762258c364836f14be2124a16426187961e740c1834907220dbc421826110250b5652e86370326065c3a28e6914be1b8c4f786cd2a72421a12bc9830116004409183dd032a066408e835506721e1415c89d707962cc437d8a5d03261cc416a8a150e8a1d447348a5f14b227bc2d5839d0d9a0d2412b42d593060d9c10689bd05aa031406a80b1123d0b5600983b302a90ae60ca819705010a360aa825f8c6e06640c983af060a4c2c183425d80260e945c8815684af1e6c0c18195032e1d9c47b88790512097c0628de713ad022e12e828d04ae29841e78b99011618dc00886350e621d94091811d13ae0d542628759142a08340bb89bd10061c5c4818a5b0cee1e0212ec28d04ae29841e7825d05722e640458637002218d40cb87312c020c54500811d06aa13143ac8a1505aa1e844f742d5832a06641aa833907ea131450a81931ba62e4418286df12c6039c52685b31945095e12e82b9051a2e6404586370022065431a81990326065c39885dd09ce1d9408e8355098a0ce43ac876107760fd41fc82571a021f1c1718251106e211416a89cd0f42272216ac2d513ca26bc1c9876e85ab065cb0082d505ae1dbc4d942d583060a2c13682d4908b064c0cb907b0a6241fa41bcb99143e271c4fc83990edd1f1e008811d17321ccc62f8b910a661e861c8876e8eff278437689dc8edf05dc423836e8e67287c3768a1a8bbb09740458011032a06640c981970eca048c08e8355098a0ce41fa83f904a2580c2ee87330dda287c10689e08e67286c10689dc8c031ddc3ac44c7898e0b6416d902a898f55a47f041db8332064c0ed84c70332064c16c81da8a6727e437689f486db26ac37689a68573022c12e82b906da004408e812306aa13140ca819906720fd41fc85330a62064c0cb82510bba180483c872b8c7a44aa300c1990c0234048c146018332064c1198d01212117764e386ed138514ce31a86370eb214c40cc81930afa1cac27d8507a30618f484844c18dda1bc450543cd94e61bcc503436d811618dc00881950c6a06640c981970eca048c08e8355098a0ce43b083f507f2095c892908d06da45c4128823313590db60ca819921d6065c1329124858b004416242b980220ae4162d32b02390ae6045876501160a344eb805b0c6e004431a80b70162290448f84d502a617a4283425d8022048c045825d051a1cc40ca8199002204741aa833907ea0eec2628b9900262ad40bb8155143e1ffc5c8884513f20e441b6425d811600441e1825c84af0044318825684bb022c31b825d09f61cc414682b9079a0b1215cc011002603840729047156a055450f811d057203dc4fc42c5811614cc16291e5032618f485c42c58116097431a86370ec21304146805b0022004c0c9863100ee17743008b8d02aa1ccc408883305820b14169877f0ede3fbcaae90df2a4a1b941069229215610f4666843e8edf1cc40b4876e84af10f42bd82568edf064c7b7819704a6435411b876e8eff01dc39988330582064c0cb873105b218f482b816904a63f44118876f956a271a399c02b0f6d18060458195032641d431e911c8bbb1664009819302aa18043998fef02d23dbc00b85dc8e67064c00c85dd8bba3b92300c01f0036008430081690bba3b32300ceb30bbb107420d8453081514ce31a86370b421d82260c08b106d097600881230c6a18dc26087610b021d641e68501051a022c008819503321cc43b2811d06aa15dc19c872b07762e640c1819503262ad40bb8a6113c2287c53987ff10024e7c3ce855b108a4c6444a853301ca13b4446883505820e441a4881306de1c6412e82db20e9130604584c08b8303e40ab44cd881e233216ac2d505ae0fa21e6c0110622048a12bc05b002218c4a2e8257087d0a361468981131a1e644c185dd011618dc0088195002618d40cc81970c621cc43b28123023a25cc18883550aee0f3426287590ec2598c395858113121bb42ad8b6f11fe241498c88950a66133487b913104ce08348ce89710e2e1a62266c1950332064c0cb80e509da223441a82c106920e4438c8dc905b621e483a825d21110a360458637002218d4266828d0a0f0f0c3b044e78022048a266c08b0c6e18d42608758898b06540cc88da898300441e1c19503320d145bb8122868b004408e428d9306155c4c6801100261cc43a4966307860a344c486ed16de23f447f9313263215844ba811d076214040cc8193098a0d6c07380f7060e253c36485b30a0d0a36008808b2c060472045c05b0c621bac98f828d0116260c1a28981098217a4666841a8983155c4c685dd0e6226142d384e70b0e51ec44e4345851a1304318931f00b6004400986d90aea0d1441d852702ae03e408e43458aea016c2f48df5199a1062045c28d098218c498f80df0c6e1c4437580110e62022c08e857d099a0d142e08ab514ad170600886010239133602d86370c6a1cc425c81530bd21d841d585c115d22ad453784cd1251) (q (ReplayFast.packedGroup 6 0x137c26884d71d2602a43b38535121a0b141ea4535832e064c129876f12a6257c69b866f011a14d23b7c1970326094c623876f0f4327145248d370cde14d23b7c1970326094c0ca8281108226e405a89ac8ecf065c0c980130152094c48d8a37145e28ec4ae94550cca311c69b85358a0a12547e643d5832e064c12989231222249c48b8909121e083433183d4853b0a74318801128ba0a6c3c286370c6a14d43af440b924e2424420890e853b18c431b829b0e1a037c62a86eb00220a7426d812103fe26944d0899b133a26644a8879f0bb616dc0c28aba83ff06540c982ad00b207fa14ec0110c620a6c62a81210c6e1c3406f819503261cc43b380650262102c100428f819e0a7414789da8817004403280df0c625174310801305120a9c5c7872f014e102c3648189077216943cd876b192a16e4a1680891b3226f41f9c9b50bb60fca3b5c193032e254c6568d368ecf18c431b829b0e1a037c0088621032a064c3988121027e039c101839c8b4b064c0cb8a5f138a1694515439d81be25444d4872f07461b241ce46f18c6e18c46da43ed8326065c4d0898f133a16944cc429b98aa022c1f186132b5e0a6c2038631032a18d40cb827d07d91a9e008813302420d44081460d802206540c9860c8cef05140a1875e8c1b0d7c03182028bc3270433189c48bbf13841f545dd8326065c48f890f123a24642d2c4211a6d160e5d0871c8ac3156c38e88e727fd102e0cc891f122a248c493891d122e246448789130842199415b917087e3242464a8926868727f451b8a0f068627a20f6c01307e207b21dec9f713d226bc4208956877327fc5228a1113d60d0e3cf82a3877a216214dc1950332022c1f183390c2656bc31080110026064c0cb81210536136427084dd0d560abc03280c5070604fc0b5815b01521d0c12983b928da107214dc011032a066404583e306723404310872d0c2656bc318945d0972065c3988a8b05360fac1518a0514d6248c1a186f10ab60624205925304fa527c52282a11382176c4d28561144e135c51b8b9b280a298c0a289668ac3156c2108045047d102e31a863107d90a8e1f586210e5a06540cc83390ce618d40c986310546281c49285610d36277426784d1081628a41f389a7054e08021f3c29d037a0cfc1f34561924a00440ca819724a609f4a4f82a1134e102c26b8a29025e01940228f0a8817270c4928193032e28e49a9808d0cce34dc7e885311f750fae0ca8635032e18c426a84e70d350a8e0ca8199067219cc25c86350c620a8c48a93ff11864c641f583eda97a1a6a1f5c55b032a06640c9819704fa379ca4f82a1136226541a68b830e3a1b2418389e3033a4bfc85e42a38ab606540cb83430de244548ad871b04ca237443593ff0d4e2444144827c85372a2c00881210ce606540c98a0114ba296c1a1829b1342080c10082a70262016414482a1137a2e3c48f89d713de06249ff83c50732214a14dc34314b619cc25c86350c620a6c35382a30d36275c26884d5037a288c48f83e7808a54f2151c8c11b32232c04583e3032a065c13e949f054626f448f83e7142a0ef4a4b43e781161cc43a2814314be258c332881a873b50b42dc85a4869306540cb87f0858b0a8413f425d84ba28b2146c4d708ed097605b80b31221093e127892e84af037c0ca8193055e086600884e109ba019206ac19503260aba063c0110c6a18c43c580c50d56035434d84d100c9022e2c18011058a188425c82570116016c31b81950c6a06643988123023a0f741aa83390f0a1bec14684ff151e1d7c1f3825d0f361b8c10c898514ca27c40c185df0ab620941a486cd11be031c45589650b620fac52742198c4212e40ca81970b56102c10c855b07da137c14089250162277210cc1830b56174c3cd805b0c1a22946a387fb26320e7441289ed0a4e039c07c8957074608621cec5ab00b6294c4fa8527073a039c07c821912d1102e4c489750ab60e7441286cd1d090fb62ad855914510f9e3108613097218dc31a875f14ce29c412e879d0ab61b8c1f384cf05720fb21f3c98b0306016c51d85a91a8e2954293883905720f9a146c08b0022048c0ca819907ba04741aa83390df61e142c182c504ae004c39887430ea234042ee840b0bc20a32205c6210c26102c26784d909b60ae43b38a8b07da15844c0890b0b6206244bd45618ac2288405989188ac3060c2b089d513a616c455d4561816e02c448e43ed93160f9e52480b713bd0a363b78011024604741aa84b9051a262c52a896b14e228ec0c185df0b5e097c3ce88a513ee4c642b0428d8ede0044091811d06aa19dc14685df0ece26244a7897d09a6097c4c389750cc61daa146c011024604741aa84b900260a3433b83e703060fb44c4898112ea20943658e848edf156c2ab8a528ecf177c2ed897e87cf1e6c33b860d114a22ac3e2931911ea0f9c4c4882512e90f9e0bb83e7078228743b346778b6216d451845dd8c42016c31b80130332064c318815501f258142934583811600440ca81990dd6048c43b811c89cf0a8c13e43cb8d96520a1ddc011032a064cad642c589ce00442c1808b07ba016c008819503320ce408e87872656054a12bc08b00b600440ca8199024604741ee835506721e1c12b82c502a5095e0458011024606540cc83dd023a0d5419c878504ae0eec0cb9601032a) (ReplayFast.packedGroup 6 0x8cc7e6408f87e2023c4db429b8326065c1628f44852718dc31a814502861d82146c6310c6a0a3204ac0510c6218d404a828da97a1a5a04ac08b00a218c431b8707012a0a4c0b3828d297a0ae4501428d857252f41464293832a06641ed93ba851b18c4008945d032a004c31a819722ce472488f826513ae274c2108497139e0a348f4416782ce0f3452e428f8332064c52e8a4713ea04bc263916a812b3484318863700a21c1c0458011012a053c0904167898229843778a00829f0f6c61240958c6218dc02887070022517400986350bfe053c26884d70d2e11dc04a8167135626944d0899d0dda19d48e4849723d1059e02885ff0c6218dc383828f1246059c4a3428f80a217fc0a784d1012a18d43188697088218dc383829b02ce2534149828f127d059e0208166853724a448f89fb0dda0a3e33a920e812b18d4318869714e629ac4928949134e291c02086750129053e02885ff029e29e41474293928625343768948851f18c431b80510e0e059e0cb8ef9032a3bbc7978b85011606640b38a0107b60ce4913826513ad059e318801128ba3c2c2988d011e39053e31886370e0e26ac4d3890d134224bc4cc86ed00863cba096ca79012a3c5c24a8f0a812b06540c98ee1012a3bca028c3f3011606141db863500260514a2d81431a02315414d81670df62a2c3c286eb07c618c4008945d0c4212e402d8195032e1cc41408109050e1bc4062805105520a4c153841d025a149c073834b01a6053c4a18949120e251449e855b07d9053e5458187051e297451c8a650aba176c0a7434b948e24fc4ce828f869a21b2096c41d0c6a064c0cb87310d9214949d98253010a0a3c49f891d025a2672147ca8b0332064c069828f124a246c48f89211226241c2b485db1b1e053a147c12d128625244a38933069a19e42b0412d8696010414787e126321fac9fc812d0aba2972069c9a7121a24bc4cd89a30ad20fb2028c3f3011606141db83e305361bc4062805101a6102e246935280a30fcc0458185076e0f8c14d86f1018a059c08481450df631543c286eb00b61cc446280e70c6a004ca2d8631002251741438195032e0a04545805b0eee1b24205805119c60aca205c4d7297501460ca8193040600f4028840b1286252449f89450a5624f2205c8b914ba291c2058a388a57156c5cd440b94ca15745cd429d80260a721f9c3f30326065c12983f31a42059c62a829b011618c4008945d0a56133c26b8485053634841f98c550dd6004c398829d081514ae3c283e3032a004c0cb87310832134422883250a5609fc1c1815b0e860f52295c1950326080c0cb8281056503ae4a989af01d624c2282c9a50cce263a047c3f1011e254a1eac635002611dc3b3853507a90a763a1829c87e73484009848d01510a763a2815a82cf004c0b387430e8a0a740ad43f187e602241f843f3921202344ae42c58ed208c41198f50853b18d400981670e86516c31b8199032618c414d870d05c61d1406f8c550f0a022c1f1801128ba06540cb8731076e03141448281050e24dc1f9879f058a0aa414e83b922d60a4c282852b03120d0c5cd80b513ae155c4ea452b922a0adc48b450593de244c4f489ed0aae0fb60c48b9a8527064c0cb8292858b18c414d878518aa059c31b870d011606540cb8281058a0fb414e841a877324740c483b887e70a1c0cc8a45140a28644f982b722d50b1606f83e3076e031469082b2853b037c3108b9282cf022c0b381858c6e18d433b41678c6218dc14d870d01be31543c286eb01160f8c008945d0c42004c0c981970e620a740b382c5187e094c04280a909be1354464872f030a1b2464a8a5f14da28ec5248a2b0f3e16dc2d242c58e62022c14d878518aa18c431b870d053a059ca5582c487e3023c48d43e78cde17821cec19503263de47b481e91d590b16398808b05361e1462a86310c6e1c3414e8167002602b4008945d0c6a064c0cb8477058a137c3b3839d1212254c4af8d37011a125c282439d8c6a004c23b8767015a064c0cb808f0f4218d400984770ece1cc44208635002611dc3b380ad0e6214d4487408f988e023c48742c58e62022c318863705361c343c28c55053a10640b3c1e301be18c4008945d0c4212e400984cf09ae136c032872f0d920b1450680a70bba1dac295879b0b7250b447988f51b321f043fc839d0112059c06780e7027e29e21cec9bd07e626e2162c3e30326065c61f82531192021464a83f114da29245158a0913be19e41f3429d8c6a004c14e875128b618c431b829b0e1a037c62a87850dd600443108731058a133c26b84db02420e0c20580a7054e01941ce80e7027d102e318801128ba064c0cb82530ed617740c2852b0f3616e420589bd137226d42d2c5db1575102e0c981971a6e022420585048a57065c0c982530b4a2922205c0891ada1fe447a881b092e199452242c58c6e13fc318801128ba12e40098193032e224c05682c50816246c51b8a331476257451a94550f3e199462385d31a6e3eec2958d4e8817004c05682c50c6a516c318801128ba102c1438013015a0b1431a945b0326065c27183ed133a25444c789a308b2311c28243ed802208b402f8120858b18c4008945d09be13541f6812100b2372a14ec6310c6e0a6c3868c550f0a022c1f1801128ba016c0ca80130c6a065c398875f053a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e450182250526023a112c1970326094c0ca8f89058a08947bd42b3808e18d402d84050be615b40a984dd0c6e06540cc8193032e18c415980df05c6158418283f5074a1d643028de70d35158602382b302160f560cc819305c6037c0238c0d0ac234ea1cec6df02010ace023805b0be615b40a9839d08a20aca1cec179008e042c31a801300b610142f9856d02a6135c23b84dd0972169c0ca81990326065c318873101362e3c364827d2a121a6c055951d011e0e7460683ed0bc21e541a785690dd6154438c876711ae0f9c2db9388873b18c431a869b0c6e00440cb829d0e12280c7eb8f891f660c6c7e642b3808e17cc02d856d02a6137420286310c6a065c0bc8195032606641598d9b04fa1a6c545810b0026135c23b87312a12197c9ac8185181a023c3ca855107aa1d9c0a883e704060e7406942b382f2011c02d85f30ada054c26b82fb0602145c062865f0566111c9fd42b3832e064c129804700b617cc2b6815309ba065418e828104060aca32fc169172915860cc81930dba0b8c0c2810081db15840768956853706540c985670536263a302c6f90f29034e069899c8bc3252c64a892a8b7306540cb83df04fd169e08b804687e3131c8ba87ef21190a560cc81930136250c4a489351276252c49f86cd0842131c8ba412b869e04ac9fc412f83260a5467b408b877608b2028c9ff139619ec505404780a2016c1f8815326560fc40458051025e169c25a817900b6054c0238011032a0664090833925461f3a2d3c05100b60fc40a980110c624e020c4c189030e241a2d2c3b7030904be028805b07e2054c995812e87db29c464a896885b7065c13682692c0104be0978047033201441f8819305b6026c1a6caef1b410b6e008808b0b4a04840ca804703320f8c19c86fb025e54b4318805107e218dc0c98a9b0dc20a746fc8745076e0c1467f8685083904be0ca85a5008e066404583e30022048419c86fb00a20fc431b83ed032a065c2d280470332022c1f1801102420ce43c282810df61baca968631087e3404028805b07e2054c2aa8193025e15cc0818b9d069a076c51f89d514a245ac33c816105b60b747f541db832a065c14081db148e24fc4e986cf01de0584134901083b706640c9916b03b6131c24e81610a060b6c7f5434d951627bc4fa893513da27ac4f9834f030e176c25f87e312ae05144f885a71a8d0a3e158962a825f004404585a502420654023819907c60ce437d805100b60fc40a9857f15de065402381930776080c147805314f204ba147c1950022022c2d28121008e06641f183390df618c42dc81930776080c028805b07e2054c20c843f2a5a1e14147819705021bac2aa946b01b20aa40508085053a23242ee834d0e3604bc46b88dd0e4a4b244358d6d14da52744ef45dd932635c42e745b98022022c2d28121032a011c0cc83e3067201443c286ac8b4b18c4028805b07e2054c2d292a3263d03b62b080ed12691696045805100b60fc40a980470a6a156a2c1c6af1405156e00881210f4e4ca229ac1950332581a1f8c17b0115011e028808b00b6011c1f8857b079514ae0ca911f112e47a21f8c04700a2022c02d9329079705ec0a9439f94f22434302892e85cb18fc908419d832a064c2b08567134e267c48689510d9e02247aa41618332064c82c919b05b24362097c0110c6210f40cc81931e162cacafa41299dba03a631f8f2c80a700440338199032624bc4c98999121a010c5954047880e0144358812907fe022c02d80470eee0612023c3f10022011c1a88120808f037c364812903260ffc203819704a218dc00886e502c20f2c033839f141a037c19d812f05ca067438e8a5b144e29144a388dd008e12f4074805285cb156c2b28a22825f18c4008843f14ba28a44a4812f008e3c2a0cec52b144227ac4dc8725033a0b92295c33b0e3a237443580e9080e0fdc0ca8197097e52742c1867304fe273c4eb8933008e014a1cfc0df067624bc4ce898f134e269425f82970ad20e7c2c143cb80a2022c02d857302a617e4149439f880e0fdc0ca81970ce619e413f899082c318dc06f86e500a2022c2fb8a9a82530ffc06f80510116016c31b8cbf06a214d42fb852b0a6a32fc1a883f1080e014404587310b4a04a434386708253016c2fb81530b7215cc1ff87770aaa03fc0c98407032e094406f833b025226bc4fa895713ee27b41cf83ca8253037c1ff805b0eee064c203819704a20cec00881950b9e35c42b08567007a018406d80850bba04a43f492c902c225a44b586cd10fd17764a389310cca252a2dcc3ff00b61ddc2fb81530aaa03fc0c98407032e0944008819900ce1ac42d9946b0aba29e416f45b381be0cec4d3899312a226a46b888c68b4b32fc1a880df0c6e0a7437145058a0a266a1e5c5b30795158632f89611281157600980a7135e255c4c989f313ee244c0448665073914d665f832500a2022c0bd8407032e0fdc0ca86350c6209f429a95190f2914d6028805b0116037c65f817b06a20ffc31b852b981a0fb43bb44c19536026a1f9ca9b0dc10fc6008835302410fb654d86e480a33154028423b8332064caed40958476432a028c08b00a230341f68621012a037c5c9841c84c73d4c162826287db022c0288621012a037c26b8c0d1726106a1e6c193032e0d2e1fa9556858b064c0cb8f6b1f12) (q (ReplayFast.packedGroup 6 0x64c318849d09360a3c13182b3087608f484f428f808602c43a2828f14050a2e4d6805b07420e644ef93590549062602189730bc6060c023805b0e620fa44f085f112aa1d143a886f90566277c4ec89dd139e1e6c2d584bd0aca215a02cc043068202c4a9680a3008e016c00881950326065c318873105b60f141a1805912fe25c4145818912de06f419f96011bca441c8388497093208bc88083e9087626342f882b28313028c02189710162011c39882ad07060cec06f835f06b2262449682a50f3a061c2b48399102621449879319031226344aa87450dd620944c5405985b6010c1a080b1032a064c05b83650406004402c811a86cb06544ce81bd22210d0e4bc80b714210ace2b684df02a5031e02386370c6a179cafd40a38086011c02d80131846031c04f80a30ada137c159434192ee27fc05b89ca8147308c06380a3083109860cc8260856733240a94261a2d609844e9429b85b602544ce80b712dd09761328ef8818f011c6f580c6847b18fc8d441ed80ee2cb2063c3cd018e30fc0ce804301610676023805b080a17bc097d35102a5031e0638717032a18d40cb8631079a527c0978698831339243be89890dde25da063cc2300b6004c0c9819704c6054c06384d92a1a4b720c2c195032e0a040ce8094818f016c1318153008606540cb83cd018e07b4a4f84cf0c6218d434d819503260a6c153860d0401031e6118263079a010c02380130326065c05483b304a2101c153829f018e0a4c302825f0c6e1b8c02d825d030a067416d84051392276c4ef89d113ba273c2da86630479061602d8185080a0622063c0430022004c0c98c2304c6065c05483b304a20a7c1538407079a016c0a981950c6a066431886991afe031c19c811b054704fc14ec0f9083907b6023856d03d90a6e0ce8184852718dc31a8c510ead098e02386370c6a179c68641ed808e016c31b863509ae29ec6868152825306540c98203073e04a20edc04318bd02c612e897f123a02c44e9419d84ba0b6c4e941898332064c4f58a43219502560ca8193012901160088199032601940c293f505b627244e78911008a2caa0c2c01100ca06540c9809512de24340588990825f010c0098a8c825b0514056412b9bd6011a04ec195032e139a044c56d0111010e02380430ada17cc044c6210c29010e02180470be6016c69081528087011c0858043011202740cc819301fa026c36f8184813b027420d408980860274023805b0c6e02241db829302564efc09686e50eed04b61f185f30ade181437c87df196d04ae0218089076e17f402380130c6a010c0a28acf0be60224305829307c6050c1db809d0b4e016c36c812b29762312095c3b70022018c0c481950026064c318873102d2067405584d9099e2a2c21d820306ca031414483b9025629e42b3812d0f0a04bc692419d8022018c0c481950326065c38b8251053e2a2c14482a7025629e42b3812f1dde316c4f1412b932a264c151899681130614021c09d008e17cc31b8013008602a4044812b033a1b9c07680ff00a50676023805b0ad6058e2468152825702240098043014e02a4042809d0b4e011c2f98193032e1c5c1da825105120a9c095848d0c1504ae07f801100c606540c980ed0ace24bc4ca89a5133224341cd83410992370a044c0130086029c054809d00b606640c980890ec60b8c0b18def073a2e3a044cc35010a011c2f9805b032a18d40cc8193032e18c43988089181a0f8c0b2856b02a6133ca84949f1b362e3c34d86c901ce56bc2f083ed0dd615a409541658c6e06640c981010dc2026a078c4d309b211da075c19d1325014e0088063032a064c116856700a5034e31e8ec68113011c2b780df0be606640c983d501360b8c18286dd181a0fd49df86f90c0a1f7c2a94043813a065400880630326080c0cb825301a62664497898f121a254402180891d55034e0c9801100c629e4794863d1db902760bc82b3008e042c22c80ff013a098c31a801300b610142f9856d02a6135c23b84dd0c6e06640c981970c621cc4129808f01a61a6c1128a03053a1e5437183bd0a9215440ed80f10a4e45ac51f40d388b2011c2f9805b0ada054c26b809d032e064c129808f02f20acc08580ff068613741318a8b080a00440ca86350c621cc4140827d288a1a5c15081ed14fe0a6c069855d02ca03aa22cc04702160acc04e845900b616940c28b010a4a1dda22cc05b02061694462434384c60acc023810b00b617cc2b6815309ae18dc1a187430dc6051402d80ff083a13c499a4343813a098c15980470be6016c2b6815309ba10142d386370c6a18c43848697181a1d242b083f9080245cc37284f1088e32da04ec013008e17cc02d856d02a6135c05580a907660214159810b0312137420285a70c6a064c0cb86310e620f341288289053e1a6c149814502861e541a183b90aa224dc2ea84590b5202742c4889910f9098e31a801300b6011c20285f30ada054c26b84dd0326065c3188263015202ac1d983cd04a20a7c34d86050525098e1598047021618d402d84050be615b40a984d709ba06540c981970c62094c2db84010b721a5c606877705261b6404780ff04c60a045014263832e064c12982628b73037c023856d28fd16de06f80470ada51fc2b0c1970326094c02385f300b615b40a984d709ba101431a86310d2e) (ReplayFast.packedGroup 6 0x18c40ce8613025618d434b804300260a3c0aa40eb987a014c02d80ea847b36b49fd40f1833a184c09594450c62014c023801101e1076e5c880f90dc904ae044808b0146010c02d8011032a065c0a9812b09ae136c032818505022642095c635002611dc0088195032e18c414089ad13a627444ed866724ae076a078c43b1c86154a046c3d32981022612d8043008e016c31a8631011a02cc0a98089016f18d4318869b09c202c2059c5ef0be21a82046c2db0146011c02d8011032a004c31a808d04ca02cc2f785e7159a441c07891190a960c6c29540b3811a099406782db0146010c02d819502a6446411989710abe02dc26a89b8811b065c16d91568117028c02180470a52016c00880130c6a065c318808b011a096c05986130bde179c2f88acd2b72280c05882ad01ba017421d80f1228a457c89c8497148a26e4333924681e3033c0ca82652232441c8808233092e26e2067c2db032a064c0cb823c8167016c0a980470112010c046825b00b6011c05982b3016102ce021808d04b6016c0a9812b083102360518043008e016c00986350166033c566859502a6023407889da811b016c0a980130c6a2b344d6826313a637d426a89d1122202ac333808d1f85098e02d8153002618d424984770257136c05840cf808602cc4b980a3135a022c02387310256184c2e885ef0be2274c4f083cf2b72276c5018297097e1e0448087c110d6033c40f866713a1033e0ca8193040600f4131861300a61a1404280cf12220284149412b814602cc4d6808b0086016c008863102a604ac26f84db09c213544e889db13a610ec33381db8306470424d91a68307127424b91e0825704ac6b580b0825706540c9841908a2080a059c08b032a064c0cb82a1051609fa045c04700b6065431a81930c62022c05985ef02a6134c34c82a1244e0802059c08b0c6a18c434b86a1032a064c059408b8f160d2402d80470be2054c0ca8635032618c4045869b09ba138430682ae8117010c02d80470be2054c3c2884f0f16004400984d5099e128c60c811b06be022c0628c3d00a60ea42cf862a8117028c00980ab00a6016c200808b01d7145c462408b8086004c61e4089880a4d4202cc9af126203bc4dd40538112022c075805900a6016c095818305121ddc131408b80b2014c02180110f0a213c67e804700a601642f880890146076c2b8856d0115033606685cd0d9627d20edc05b032a004c31a81930c62054c43786ab0406100415082ad0d36101426783bb015604c446240898086004c0ed8089051f1d440ab428b87ee0802044c059008e014c0ed829301120a2602d86350c62054c19d8195032e0f4c3f8418986a608020c1c059032a064c34483168167489c1574059808606640c9805901660c1c54a83af18bd02ce02c828900860044b1a405980b6062402380590ada016c20280530146010c0ca86350332065c3188153056612e426b84dd063a1a5c34d878b1bce489c3bb833925420a2c059828f12fa26dc4fe8a39146e28ec4cd8183078e0e6433287be851f18dc1f38b7f0b9d02ce4ba8913016627aa145c05b008e01642b6815300a60c74008863126ce4fea066c6d30b990166023805b019a100402c877704c61852094c5ef0be21a5a02cc0cd080e0fe402c80530086011c31b80110c26188410c87df0e5e046c15c813f16fe154a066c28f05160334023857100a604a43ef8059296a0ae42a980430b3e26fa147c0cd07fe0e0a10cc01100ca08641f540cd808e0a2c2b8805300b618d431880cd018a1e2c19e81530bde0a3a19ec0530f1618d4318831707a60cee34c84d30d41033602c828b00a6011c2b887df0086016c00980df02660ae406681530aa64efc2788419091a150218bc05b0c6e18d430040cd80b6150c06642b98c6e18c4a6e42938086011c0098cc8851f031c1e986a085170164021883c8253098c1d580c681d70edc1494059808e03ac0888103008e15ac075811101fe011c029805900b618dc5bf81290e060a4c1db87768253011c31a86310aa6306430985ef1d1503ae023805b00220444033841b0ad6149c20c854302a6136c09440598a7a1f7a029c0a3008e016c31b8011032a18d40c9805905124e94029840706a60d54075828b04c60a4c3ab8a7f02a603fc560855501da159c35785b28517014c1ff85fc81d7014c1ff805b0eee010c0298407032a011c02c88ed06a60d542ff8621274a0a24051805b0026064c14980ff2a16035c61e852701da2e242b380ea80a7011c02c93a50512016c0ca819905160fe420083390a9e044429f854902a61ddc14980ff0a4e03b4029841c8517016402d86370c6a0a2c06283d10c010a2e021801305160eac1db8154851718dc31a831680a7136c26b80528513011c31b81950c6a06640c98d9b06a2374c55e83070e060ec43ac423da10a09948384239847208c48af405980b6011c02c84050832011c02c805b080a133c6f640598572016211dc777150d0166a9680430022011c02d863101620164130843b05660626131935b018d016602183410162004c0088199032601641b382b702aa0a9404d8d9b075e08ec183816906b2550c06b405980860d0405880a300b225cc4e989cd078e08f4144828b03120cec19e8a9505490a2605189ad05120a5cb1589da847b010c4e989cd016254b4023805b0022))) (q (ReplayFast.packedGroup 6 0xffc3b980ef05960cec148818706da2682165c0cd0b9a1b3452942918c6218dc38386e502060b2c19d818705221dfc4eb433b8c6218dc38386e50206285439989390f7a4172165c1990326065c808912f05b2421a148c19503320a4413290f48523010c0c9836b034a43820c3c0430332065c8cf922306d645a2077c9ef13ca27b44e4853313f227dc06683bf0b620cea02cc5730af6155454580ef0ae615ec08181950026064c1fe8453083a056c2b382cb28d20162077c997133e2694497899113260a440c38347077e0e4407794308597064c0cb82cb2c011f8e22985668fc3496c0a94723802617a42fb815c87cf0f9cb05405980b21c8c4ea80ef13911f7e0218199032e0fdc1ff838c82cb0ec41d781648f9f00440ca819924dd1f1e01792a524ed1f160d58b8a808f00440ca8635032e18c4140804712b11f06402811a8f7f065431a81970c620a046f3922715d21a5a106d59d035626ca02cc05904b6083439187bd942603bc4f247a1802206540cc819300c6080c1cf8f008f3f274c4eb8421139d15b602d841b083a15b46a242618c6a18c435082608f0b09a42014781805a54523bec2310f191de638392a90e210f0601c8547198210e41e0862f088e17b473684fa8edf151c01c846c8ed7146494647698faa02f23b3d449282d0fb625083ec8ec7143c2ce82051d1a50ea3a4c419083a4f5c2b984548e8b167491a94168e87183c30885268e4b360c1fe94ae8e3b0c549e9471b8c5e18cc34d446d88da048a38cc71909ae1054224885509f11be63178e650df21b8238cc5bd0b8613e238bc205184e164c694470989b65392381c03508711bfe3de8775076206e237cc3b10ee91bbe5c083ad04a91bb60cb92d71a951b660dc8e0b2abd1b4e0ba94148d971224040828f0a811b2601880668d5b0a9c6c646ab806e00c410146a9880a4f62352c81908391a8e28a93008d3f19dc0a94689891a106233cc3f7050519de2878e708ceb0d0430a423384661e32338d36312aa371a337c45102a511ce333850f08e6327c20c4667890e39f22ecc80528a2046a214c4510831103e3608153081e150c27f43c1a466151c3179360872700ac03a8265191232842148b9f072620441e092550f6e567c9f485d90b5205dc3fe87ff01ca3822332d2a70f7616ca331c0810b3a2b2a32fc44b297518ae0368f848c1b007400f80171d6d14ee37f8e96894f0b441d282cc886f1e4413e86a087f7129c69983fb0c1a129c32186510b7a165c27a862502a63a2c21b853b1aca1e4434d83f927450fee25383fa8c1b129ca964605a4f24d842a68d4484b30f641e883f907ea0964110460183e607d406245fd83e607d455982ff0189178e19688ae83d701b406181ea8127030c01280928bc3106c57b84188bab18f48f745d1854e35722e7c3152b1116ee29888fa8b7301cc0c7429780760a5a2dbc0fd1c1916d60418d8a8b1701d43db4141826200c420b8067055a08041ac814101fd0bd636182d10ebe1d6c32793a483df162c1d881ee828f0bd40a345b3a55e36e465045ab900a490421f45a7ac7a4ff4a59815b2c92229a2d2c02d093a3a246f045038032038c29885031851162624b80068ad30c542b2c36b0851158607285528abf16a43fe455d81022a722a9c5312bc914de28a8b0a8a57585473c85291c55145e021869e872f0e5c16644fd93220052124c24900f60d5a1dac3b528e1015e1ad805689cf136c06c44e180f25772264c07304ca497c3d544bf814e02a41158b968973126c13492b2895b00a40178ed08947195499e449988fe116611b87d0889b112429b843c8823006476843ef80323b821f6c4a902a50fae678941e87d3006c00f8ea487ab1124aa743d386be504a1e6c3f704110f162449552877b01b400e870e8773398caa643a1aab64c721ced27104da0c443bc439b80ee22421ccc6e30dce15d49e743979a5e0b421c1c00f02410d9619b84ac852f16ec9e48296869300ec3258343a7ee112c1a08ded08750d06a5e9256867f01bc351433d878e1aa219dc39707dd0c7601595f084c30a1c1304317802e2a7a170c2451be107ae01781ea857301d45a642b3801e5862066c50101990abe0398410832301c40c841478a4a051a14bc03b16f504f617b813c85270394160428f8b3a13f2145c0391bd10a2603992e284ff01dc108426f8c864d9a131c26f19ad08f61a9885a83b71914b23419d8bf256ba095c0e52b8104a60728bce81e31c342f8870881d701dc71140c784a60a9c96e405d89be0174ad940b780522024a5c40b3806a2ed2051c01500c601f49e6408d8cb23422044c47f00e2161493240538412080c1a98cf4808f0f7c1ec811a8087011c6f5805301122894029819d0086011c02d86350c62054c063808b016602c415886ae811706540cb808c8113014c0ce804700b613640a985f105c1014e0ce80890116028c021804700b606540098635032e18c4398805302a6179c2f88129159a0a044c889ad12e6274c4ed80b11406278450684bf1c92240443586a50cce2744b30815680a706740518043008e06540098635032e18c4309812b016e511434b8de70f160fac07884d70156014c22680eb27f5014e07884d7032a0674309812b288a066402180b7244e18d431886970f160ce40cb8de700a6011c31b801119d608f4b0b811b03b6) (q (ReplayFast.packedGroup 6 0x3beace905e81ab03940709044813b0ac40bd805b02a604440cc81930ae613041a680470dd6016c158817b02a6155402280110c62045c21f83db0222028431b81990326065c371829501aa0274a4d8063073e0b7c07740d5808a18c41a682b1022e044405086370dc6010c1ed817b008e1c1c3c986350332064c34d80d50d9204a45d18a7905be180a06ac34d008e0c9406a40ef808a57d44f589f513ce0d3c25e823e808f016c158817b02a60d3408b81110142011402186370c6a18c4a28814f0a6a011c20387df06a21a8437180ef0ae61b2409486af14060252077c6370dc6011431886350d42004400980ef019a0a440b0899d135619ec27e434d8562016c008817b0242054c2b5856c813f064c0cb83b3013e181a158c0430022004c0cc8197068a055c0ae83a905610d161a28ac114ed0d1e0ca8199032e58041b590f4861b1ef449c425f81c2059616c8b248253064c0cc809b008a0044318843f1326346c1f84111814218dc008819903260594088814502521b840818da106a2046a094c16502220514560834482230c34009815d00860444a2885f900b6054c29f81990c6e064c31880a102ca5814378834c82230c34009815d04be05940b4805b0c6e00440bd81530a1a0d1c1c88111022e101c353954301b614042b98128868f016c0a9801102421e9c30a425f82ca028402d83f702fa097c0a9851b02050c360b2816b008600440cc819702860ac61c683d102350596021805b01fe05940a9828d067632440be85e706890a3600995f282cb146c080413b8332064c0b2830481430a342008043008a18d415880a102761e4c0ca81970c6209f4a8c413b8bf217ac18640a1868e04ec05085f30ad90286050834700b605ec2ad8152827702841a3805b00220eac0bd8ddf024102861a382b10142010c02d801107220ffc1a9835506ba1dcc28083ab02f6054c2b9850b0d9204ec094c39f02510eae2f9860a872318dc0ca81990c620ce408b870686bb010c02d863707fe0d443728772868f0ac4050835d068e182c2b683478c6e0044318834686bb0ac418680a10c6e004431885e7068f1c1c3e78122861b010c0098199032e055c0ae83b707190b2e1e886948563016c02183f50ee90a96008801301ee05540ab8abd0bce048a050c0a1051b016c021877484bb01140ca8197054a097416c8cd1201e09947fe425d8086064c0cb90b5019e429c86e90c106ba4212097c045002618d4ae840a1825e066402d8011032a004c1db83ab02aa056c2f680a102a504be021805b00261dcc1db83ab02aa056c096c5ed2546054a050c56f0e3e582202cd5410d310116097812d01420164022805b0fc104be02c9350825b016458f8059025a011402d8011002618d408e817b028a04bca2d87e0825f011406f8059025a004408e81210a6a1bec0bd8631087a12bc14384d305190166022805b080a0164666412d963e01142be805b26a2054c02cc72300b20ea4050c01302f617a40ab4059808600440cc819702f61c8c09183d10719011605080590562011431086b0819b033416589ec822318dc31881170e0e053a02cc12d01420114308862100b218dc0088631087a0444031811d024215fc44184b50a021a1c383814f073e30e4094c6310c6e1c1c008843d008606540cc81971dde3cc47808f0b1e5e3be478e836b025104460228059265102860228059265204b405080590926004408e8175022104b602c8b1e81430114021801104ba02842b8853f0bb1028612e80450c22010c00880a11d2e514409140a18c62004402c843d008604bc02286210c6e004c0cc81970e1a0cd4441932900ce51ac08e80d908020aa41c6812d164202840ad412d802618d4096847884bb011431b863104ba14fc383425d808a18443108059002218d4318825d0ae204e421e8e3d0d3212d212ec01100b20114097813b0c62184431081950c6a06641dd946b1c7a0fe434c8339096a14f4090413b8c42101c09d946a825f18c402c80450c2218840218011032a18d40c982030272113c1dd922706a6046c090853f096a514434c404580b2016c022817b025d04460218011032a065c03187a1045a0e7c7778f311df209741b5802b2829011602c8013008a1f7c088404580b2004c022811182aa05741868418808b0164021805b002206540cc8193032e0d1c2f7815309a6133c26a811102360114100836d87f210041c640458c62010c31b80110c6a06640cb8065027e0db41d480f7029603e41c688f10dca0f5c34c804486db010c0098199032e02a41b683a709160fe41c6436d802602a40ca8193011e3aac7bb8f671f8607a42824111808600440cc819702220f44031838d045a0ea41d38d41073e023c755434780b2016c31b80110c62048c262870726a2151202cc05b0c6e0044318840509a201642a281530e0e05ec1e1872280b30164229822c80b3016c20280110af604740bc87a70ae6010c31b81950332064c318805906a20ce40b28305060e04045b996048677010c0cc8197030f0e941c6405980b6101400887a70af604740bc81870ae6010c31b81950332064c0cb863102061b9402c87df02860e3426280ed074e0eac38385230fc617720c3c0430c6e06540cc86312ace489c383833880b315cc31b86e500b61014008857b023a05e43d380430c62016429187070a6a) (ReplayFast.packedGroup 6 0x14402d81310c26010c0cb841b090a12342a085a309e2048ca4d80b081170184214804680cf019c8ec84972371019e24e849b2349018602880470026019c26b841b090a123403085c10a81019e02880470c420114009863508ee01840ae81570fbe0a8a030c04700c2184c021805b0c6e168c2788b0480c3014402386210c260114021805b0c6e00440ca80130c6a065c318812308da018426b84dd08ee022c34d955100ce05745bf85a28117011c26f8197032a0a0402280b080c3018416a804680c301440088123008e188423680450c6206540098635032e018434d955100ce4d040aa406180a200440918355008e188423680450c26010c0ca81970502018419a87931406011405881ff053602544c84061832e06540228281098a1f3c27083f901ae02c2028c0470c4201140218011032a065c3188175021205e4085843f00c20144200840700ce315409f809d28a2022c1408a03013e029c88f9167239209943cf409f832e06541408045002218c421f80470086004c31a84d708ee02840b38363045a354c04f91012242441c2c4910c8143004c0228635008e135c23b8441032a065c88f9167239247a41328073092e4b9204ec0470c260114021805b0c6e065431a81970c621c4438687930bbe1a6c12d949f0e52027426b877507ce18d4009804508ee1ca40088631087e010c0cb829d02b6023c2c08fb11f462f747c384972565014603080450c62042c0bc8109008e184c0218637032a18d40cb827d00a21c4438687930f621a6c26e809da97652d2028c1970212042c0308195032635cc0bc827d0086514404e809f2c0201140088631087e06649f5805100e6447c8798ef3220241c40508167003604cc1b180c51aa60c040b5910d020a039429885011851027e0cc819700a2027c056912d04ca033c18a8efb03d22652056c9e119b2272a04fc193032e3cdc8b38cb521b5014602280110c6210fc02380130c6a280c02882db09ba13644f089d313ae1e7c23b849b0de646aa030c10b02f204240988061013d029eb0181668143010c0ca81990326065cb0090f31ffa4404838912100e60384010802d05b20dac592409f8c6e18c43888047008a010c0ca86350332064c0cb8c550d2e0a04501960302ce416c88f9221233a459c86d80e100425672030c0450c62011c30980430c6e065431a819708861e4c12b869b04fa0a842288218808f016c0238061014e027c9f781390795027e02286310c6a02b43df86a101420fe42c18013008e042405083d102aa0d5405381310332064c1fa8305008a02b43df80110c62018421f805b0272054c09782610bf6164c31a86a10162027c0ff825c814302b43188061014e011c09c810902620d540508637032a004c0cc833901b2055406680df0332064cb2940cd8026011c08480d902aa02b402287bf019a317405840cd80b6029c0238131008a02b4084801301b205543df80cd0802231406880b0819b18c40308637015a06640ca804706aa0ce4383805b014e04e40a98045021217ec2c981310e861b743df8011087e04bc13086350d42064c06640d98c6201840568199032a011c1aa80450f7e004421f805b014e04e40a9812f04c204242fd8593026218d435080430326065c0338abd071a0e9c066c2011bfa280c12e40ad808e0d54053805b002604e408481530bd605740ab80670395029e053863100c2011c050805b0c6e004c37880ad019a03640a9813f02f60a340ae80f70bd6037e373877881b302b49968046819b02b4023805b019a4cb40a940cd80ce02b403080a70de2011c008861102f604fc09182a503960412056c061014e1bc40228011008e016c0ca81970aee38a40a980f902f60a3409180672aa2037405840a780c2011c02d8011014e15dc0a9817b024611b41aa84c501f20a32053c061008e011402d8011083615ec0a9817b0eca048c2368355098a138406c80b0813b011402181950c6a065c318817b02f210da045c045008618d4318869b0d2e51443b24061808a016c023857102a6179c2f980430026057447880b100b6011c2b881530bce17cc009815d002201843ef815700ce037406d81ff1a7d018602d80470ae2054c2f385f30086004c0ae88f100ce011447780b0808f06540c9804701be0274030820100cf010c0cc819706d90186023805b00c21f8402380df0c221cb40bd801100c2019c04e8045014e022c5d180b0814f05ec097801100c2019c04e80450086004c0cc8197142e02b41c6840107520e9c06e80a710321062056c01100c2019c04e804507f20f4406e8185049d0186023806100b615e40a980df008a004439681f108a9018602d80470af2054c04e80df01420044030872f0596010c31b80130332065c1c6833b08020ea41d386e715e61054056409d802602740ae805b07964a8c023409d808e016c0968344808f0d3418882b102220284022805b0c6e00440098635032618c40bd811702a610fc0238325013a1b8427d857f02761104066812901de03b40a2814308f60c340b0814f00424c6a0b0c043032a0d1c891414f81de01140cc814f01aa058416c88d913d63c4424b8f1a82c3010c0c9819721c25674843414fa2ea45fc8c380e308e103be02181950332064c0cb901f1d9640447ff8fed01aa006c0774129813a0d3402d82b102f6054c08b84530afd)))) (q (q (ReplayFast.packedGroup 6 0x167c41f838903de0bd2271c6430255137624d937485ab0b5478b44d38b02332a234d2a7106a11a2053c7ab245a0c5405386d489a314a4b0a44cf8a2e46e2264ce0f102109fe70783b8833f0994707881110462c340cf827e83db125c13281ec898b06ac0d3878c8983217c91c828883db07b4acf819f10e648b458642c5858a0ee21c0c2710702031225ec88d106a221491680010daa068e0d18caa895f1d642df8776894718fc8c6448ba40a08d4907447b8056162c1dc445fa40a117c321814e88f349b490244778c7a18fc8f14469862a530c948445fa312481ca68851724110b3e6eb82ce882f07a478e41a18aba06821dbc02b076d068620b81a12179105e0d085a12a5a554c42e85d483430f140d040a5aaa6365c0528c0a878f0ff49ec422f84ce00ac0399525086e569c26487ab013a08bc1e388bd03ce1f5c33f8469283d06860d08f672aa611f4a968493086202042d0845f0342105c23b4445888a21a44004417802e020420b447780de11e4072847688f3099484a87a30186058476a447784ca00ac20195d7086d117e0d083b52101068622f80e5034210c41aa43b7893a349c1dc41a188be039404083b508621cac0d083b688bf0eac1da801f06863a52218c08108610ed62d0838b27ce302c1da844f9a0a0f843ad44438072005221fc039032910de039802b04ca1f62218c5a126ee0e2400a811302b910a63db83b8884701cc3c2441782c23b72204c3d70b9d0f9e7b5801d1fd50f8e3068e9f00323d021ebd27d10c614c430e43cb9eba005c76943c3802e3dba10cc2670432100a1dfc517212d0eee7b0801d1fc10ee640888230b650ede0b08f00876700bc94d8c2c875718f47e143a980423d5a1cfc63d23110e5e0ba811e872318f4904436390c649f4063435d8c7e4562063c0c71a990d5631e8f92834307a43be40c9834203221a9c5f1286d06860d0952480a3459c7eb8051243106163238184869f007c1a1434d84ca1a0a1a3c4890e4a4f621a2c63f0c7a470a1a1c2312a490cee015952503421322192c02b09910c3631e91b6860b18fc8f943018b2a3262177c7b70b9d0b7e3c4943685b700d403142d583d216b447c42cd8c7e46c2165c26d05710b1692a959e856318bc316927b11c90a96298882a854701ec0b0429d84da341a116c22d28ce106c20e84d70af21152029c03b00a6545a14dc3d304110a5629294bb083a110423e845e8523125494a850108450a3601b80f884fb0cb401b839684c7038c1dc42618052140a12ec5851c4503be01280751c4603bc9b7425781de35e2127c36b00ee50947178402808f1b0c01b832d008e374211fc653025d08e6359812f263e1e1c3a083f2822f045c47d422d8d7e39dc168422580ee22249af421986ce1022106d461277100460088c5283ff004464541f18022128a051c0110145072e0089308834b00446c04199802235f20cbc0112b6d05260088148832b00449c14193802233ba0c4c0112915061600892fc82d70044413416780222d620b0c0112509053e008933c828700445b8414180222b6209dc011086100560088014825f004431c412d84621b6a003c495000d04ae01a8342814f06948dd40a1802202840538cee825335d440641178b0214a410241118056162a029c2770c8a00ec1a485ab0f06098c0294109806e178a07cc6bf065e0e5a077c4932a21017e18194bb00be4d0a076c6b30a4a2bfa06fc647089600d421e83410a96185206cc55105dd035e008888f260236ac94240d18c421242067c03108964c0444785e10a7a1d3c2bb8703013207eca5840cda4e604ac063d29f256902de614929f1a2502c629483350e1902b618a91bb0f6e0b4c40881b703c61b52053c4171b4a0ab40c440a1802233bc0a08374813f07dc0199401119e076204ec02b2b5502561968af8811f0bdc0fe408b81c64b62031c01111c10186071954c80b7114c337405184ca3352023cd2f059901161c284e8808738649b74013899e3902008c04718aa011c690805b00c201440228195032e0a045018043032e065414080450022004c0c9808b00c6023a045c197032a0a0402280110026064c045808f84060254486899d016a13f2045c013008e135c0c98197018e17fa021c04500b6065c0ca828100c2280c028804700860044045822d00c6135c9a98225011e2dcc1f3920480c3011c30980430f260f8c030408b80b6065c0ca80450502014402386130086022c1cf809f09ae4d4c05881790f26280c16282390186033c488408b80a2011c2ff805b032e06540228281011605e4058408b832e065414080470c260114021819903261e4c5018ef31dc23c1477d8f3906d609944e68cd10676272202dc051008e184c022804300b6065431a81970c621a5c34d825b1aca0f843d2808b0bbe379c13e949f09c60a849a984410bfe1dd41f3809c813f24c44878041131d02768db819503263ca47e1910f2192006c06181e9016d022e0228043008e18d4318869b00a200440ca8193032e135c26d80631bb60e7c045812106221e847778f310aca3be2045c04709b6014426b8197008a064c31886350d36065400880631bb60e7c34b83e10332010c6f3838d293e184c6b285490f423c7476e8eef1e623be4072836b04190186028804300221f0408e40518022011c04584d700c2136c03280450026) (q (ReplayFast.packedGroup 6 0x117e284847288b700ac5cf444d8d7238ea222cae11551033607280cc81db017c0764437890a1072219c5c90dfd10962ce86ca8333171c0cc40f98c9203e202fc05f2bd5105e2ce876687d3121c20e42978c960a5a1eac6590b690e4e32383d486df10cc3a2428d8c920a321aec3af0b6d0d36324964280af066c02b4343806e1dc218fc32d063d0b3e2a39361059e531a189c643047d0c3e18783ad06ad089e5ba822707b24f8217ac35d210106fe24d82f5037e207217ad487116e1d4a171c25b24ce0e82167c0390a8e10ac226871918961dbc2fb82ce85af18fc88942d582ea384a167cd6302e50aee563907a856f0e240e342198072189a0f6c3110725071e36182ce838b039405b419181c6034a0bcc02700ee1edc411881103d208c40bc81910425067e24a82671a05064615b81c482f308c43db91bb100e0cfc0de81ae822b038c80a41138c7e3b2a069c7b50431032631e901a80af03240d0805701a6044c0bc8191022a07b48e84191803600840cf81671d8105e60d080c900ae034c089801b02f204540b38f1c82f306840898079003600840b08ec305ea3aea089c01b0042007c08981791b22067c7d641798042007c0cf8f4a8227044c6c88f832cb63aa2089cf4d05ea3d12069c0570192006c08980d300f206440bc81150a3505e600d802102f2059c7618ebf084a3b320c8c1130192015c06981410036071c01c8190838f044c064805702ce034e00d8021003e034c0bc81c71b223e7c7df80df1d51071e7a48f4d084a3d5a069c01b0042007c16a80d31b223aa2069c0d300fe0bd40c98f9e81a744d43518f8280af015c26280c880af032400280030002068402b81c705ae125c171838b27ce302c12d81670576006c01080d285c703240e3801b02ce3be216bc1c7003612da0e3c01b003e3e1403f81611d55015e08980c9003600140dd81c702820b5c32b838b27ce302ca8982e302ce138402b803907be12f4789851705090b8e00d8021061a00d406942d7838e006c0a08ef9006a0c320e3c01b003e071c16b807f002a0b8c01c8ea685c700d47d042d79efe3a8c06f8f8c838f007c00083151f0a4f9c12d81c7101e499c0d68caa85ab3d247a285451d390aee270805702ea1f72117cebf1b223c220c8cef505ea3c220bcc265062a06ac584412da4ee1f1c408845b1a45032608981a10e6204b40bc84370192064407091d10d822dfc819419180e609941a185331f5d05e6096841f0056044c0d08179032201d424b822f01c20b5418a82bb05c601fc1c582f505ae145c00a8161050e1aac20b8bb885c7038413542d58342064424b826b27ce0bd412d903f198e1104a5d830484d7452c6c8900a845f00ac0c880750376157c2c5940728c22044294887b1a0209ac28b914b0a0a134c8f84191a3a20bd48a04179825a00ac08980e5032205e403a849708e2162ca0387ab0ab2204429687d705aa456c28b822f04da455a16ac02b0f561f5c9f3825b045d05e60d0802b022604b40c891dd0d76039420f82b50376145c8a0865700fe4f9c6058cf30a0a0a7c8ec80670b0216641428161252e51cc1fb8179066a2a1c16a85290e16047c03682e31a921ec4a0e8fae85af411c31f8295240509ae8a9807f0a060584792422f80561b440e380bf017a0c4c0bb84cb08890646072853106c60c54072802b0e62204441988d30daa071c65592910dee079412d826b05ae1e649f3836f1bfe1572096c113034211e426783e9034208bc0c8802b23ea145c06f8417069a04b48f8419184ca572c40692390a9606441f4834d8a7e3ee2117c07300560ad407287b7104620cc1a691d7045e117c3279204899f155426780e501c2142c35d85651a022dfc29a456581ca46b2267d1a5237a08bc267455584ca01cc01595cb102220343db923901ca03842aa81911f4246b408a90248aab468c6c890208a1746cc6c8902c845f00ac03987b710460d3424d822e88f3044c2aa850b08f201fc17a8443235911e623c913522b610942ea44798abe038423c8d912295157e03a8111102220cc2af450b8aaa01d4015811301ca044440888330abe3a5432b85030aca0e4435d850a8acb01fc0b08f0a8abf00ac39883151abe1b5494881c705ae079412d826b27ce0dbc6ff8e030abb210cb13455b8a264efa2aac1a11015152e1f491d08a8b01fc0c9443784ca125c0648393062610dc15d92b12566157c5874437805603ac21b855f1ab514fe0a191ac8a6b152481645338da212de0b38f16822b05a403c8d010282045461e405799fe138425b858107be13b402b8501259512dea0e84b719fd148e0ba95d48193099403980e501910bd61c5807f0b3e0bd4680451b9e3a064c8d642798d2209e2281c1e92a624f9a23cd00520120fa62a38d0086ab502c0ae4113834211e4089801b00420fa480c917906aa05040f6916f006a3c020f6c16900f20994000849703da16042818cfe86ab007c1aa43e980360fa4286c1671e010fa600f83e92cb63df2281c15706ce1b4a089d377062211e4010801f0f8a0e249bb8ac720163e140a0811309c111e623c839e89d3038c80c447983424ddc188880b0e621434281863d09d211e48db450d958e3a52285c647025d141603f838b27ce57846054503892e0e4a27ec035028113c631e863f242d13a624d839285eb367c00a41ef9a02) (ReplayFast.packedGroup 6 0x4aac66a4621805e12741368d7a853b127414e460d856a115c2d2857c8c0f12743c04603810212240b4852f19c619722edc023032916963318e7a899b1424266457da14615f485890930c721694328845d219e14c42ed8fe7219218ec0a390cc8bb700bc0718b2f1ece01b42d7c0e3003a02da2d3c01d2a6d169684986510b9218da2bed0b10aaf18e484990a30aae420432c82270adf1ae42f54557810205848658edd04ce00bc0d090d1093a15b445d83b91a0e155a2b6c8630fb6109ca0f844101864f647b345578d7e433a1e3c65928a64f8414f828507ea0f7ca389427078e02321ead0b1217a424c85180810b3a081429483d50402169c1b390cb0b4a4202100c4890ec64a32028c38f08ae0ad4028864700760802291c0c126a5138e03c848f2b0d12de19b8b02871f0e3c3378457056a014429184b700463cbc03a801b00ae03943dc888d10f6485425dd35f0b0a122e280848a896f148c1c7866f097601c425b44bb80ae039420f84e30036009c3dc888d10f63a0474192150b0a35e49af8e2308c2155c2ed84bb0b5e2a4a291c66f071e039403a802b014d138e22b82b500a23cba1c7c039071e18e2245d2e908390e3e1c784e30c7e122c16c864b003619bc0728457056a014403a802508021ebc8dd858525b60c446e781e114fa0504104825b1f9653b406181750171122e325838f09c6006c33780e5004a122c1279053242614940a0841d1f9611f4206448b8c7a189c8aa438f962a138c245863d0a6619bc0728141071d122e31e864b22aa4bec299438f8c96072c7e1838f0915138e22b82b500a210e631e8f28880301d401280438086388a1c7c269004a0cfa14dce27217d087e012858a814f069c0534201866e0d3453e829b1605070601d8140833301dc665849b04d257646f0410b80e2009418b85231c45035e06b9179014300d400a806b014204ac321844b083211f408580d7033218348c5419981ae00d4313912881430b3c06b810b0a0e0ce4095865f0c8613a4050410b81ae112c72690ee81af014406f91dd00a204dc01a8627021606640a080d7002a01ac10f40d781ca04ac32180df229245147c08315063a007406b900683330b3c8e8413986d615f209bc0512162042c0288137006a0b3c0a091d101ca0d3c7d7413780a2058403f91408217014431040cf84ce03940e04051840201dc10580cf01ca042c09586430896106423e841b0a02037c1c781bb006a059c04c8139026e06646b584390a5213ac44392390802014410fc0e50741080606780e5021604ac321844b0836106423e8501071e06ec01a8627013204e409b81991ad610e429484eb110e223443a802b09ba181c96840cf871e042c10080d70256190c225841908fa0b3c06f841b037600d40b081670132033c09c813703322a6c26d821f03c610043018fbd208615b40709596880301dc306420181ae04ac32182cf01be00d40b086270ade01ac8a791532012007418a80e10139070618a88310381042e1c7866f01ca138c050c67b02c201ac0b381bb0896028401a82cf0836223c04c850108fa04e409b85e103322a6c6b584db0872087c294810b040213ac5e88401110e160470692392512056233dc16100fe3a52337c2cf0c6d0666a6481988c6f175485e438f889618dc0728e4d0836106409585010c8619bc0b3847d006a20646b584390a5213ac443923910ea19ec33f838f19a919fe26e91188cf73dec9cb8f788cdf112c726816100fe439a0ccc54d02f610e409185e9033118e658a906c8c6f112c1678e4d221115be01a82cf002a050403f8f828acf0c0c2b343a18056572c2b787b48737208c41983a1073518d62c282b88c633d749cb8f6a8c4b035c06746218692440a30ec02b2b2e4e2c8dd460d89ba00ac92a842e8c17015c85e4607906a4a9cac986d48c0747fc88645ff8a663f9a2fdc25b2ad917e62fc863b1f8e007482745f99f86007482545f18a6617ae864863b2199179e685910e8bc714cc977436f8a064552167c36f059d15f6015857c86bb0d742aa45dfa3b618ec8eb45dd880620cc1d0c25b074117669f88dcd094a18922e6cb1708ed17262ce80811b15170601d81948b7f0dac21143cd94fa373c1e693c48b6f4cec6ec81b48b5716ac00c801d1d5d16d634481528b67111c34445b18b62006400e8ea48b633af400b8f468b573d4c00b8ec88b073d0c00b8eb887c70f8c306801b00423a722bfd2f521e915f6132820e8adf0c542b6c00500022e2c11596408ad7151c759801d1d99151e00b80191ead069e0028001062a069c0d693910da913fe7b880171dcd133e18a9640885f20444119584885706dc57e81b8813300d4225888f19f6005426d809927990f06267842e859f00e42a3842b059e18bc27f83c11609159e2aa81048acb357c9c586d48abf54942aec7f5064915560db93cb0371152e8c485458c76463229fc0750056126cab04129893609b409495a887a3038482743398946424a0ccc33907a206640ac4535a19e14ce31e863f240d14b61c2807f1512509cb17940a8a37194c113450b8c5e2dfa1e0cb7f16f214241e0846c816b063423f8cd5016a1d72281c63b22b1133e2fa868d0965132e01d8626897b18ec90944b782823f2204bc097036911ce419882308e506fe0df82690a52533415c447986d612e2239c36b1a79))) (q (ReplayFast.packedGroup 6 0x427c24d84dd0d1a507c23e85231ec105beaa984891a6d026e04d8007063a596c16790ad211a3f84070907b06d63784410926705862c5c263410b80fe0b3c1b2409b863a0b3c0038ed7004a155c25690ad211a3f84070807f0dce427c14394570936087c2c088331cf2026c1f882c306ce1cdc085815b18f23d840b8816f0ee51b9e167859d058d155e003831d059e42348568fe101c23b5c256855720f51b8e00c8fe68bb3069406b431d8bb2596c18e429d866e0a722ecc4ed0bb219ae0a183e28bb3176427686891dba19bcacd90d08a7b00ec32583d30a7a0c840904621804a1a322ecc4ed063a0464858456d8bb214f4333453f84b6124c34644ed800e428a1dec08d297a12d21dac007004a0b1c2c08659077a49ec47484ed00c21404854948f086e42ac25a873b1b0611f4852866b0fa10b1ea578c9908fa12242498f6100da1f441da82c6863b001c18e86210ada14fa357cfdd00323b4a310c4570142188229fc31d0d121abc29f9091213a566c76a453f8cde43442c2853f28ae3b4a200c58508011ac603b8ee7004a126c134821f0f560b1c6ad88230fae3dc423e828911c602f2357c31d000e188684690ad214241ec29fc36b0dcd0c76003831d0a7e06942b6c3e3028612b229fd09f1fc6035c00c8ed8895b3f8400c8ed6863b1a2400385ef034a001c34484ad0c420c7483c8ed520ca158c192431d8a7e3b4c831802b063a1abc7ae431d84da01b4163831d09260c543d290888a7f15b429f86af8072018a310d08d215a41ecace90668bdf427c83e908f2176035c2df80251db112b60408689000e12b41a4803b00c61a2429f9093210215b676e8557804a16fa29fd08b1fe23b9c7b88269004a19ec86b44ada11a42b483d85bf004a33b476b42e385c61c3a240c6af1dcd0c3e03f83852996511c187441188223f6a212c41b09ae5162003c00707ab2c5c2f543658cb21674456941728b612d44148424853b192401b836502420f4c55340a58c2217bc2fb846c800f432c05280070ada2b1c0529092800f001c84883d5215e431c2b6821720d60a7402290c4853b0a7416583d7917616043ed942702ea14fa1eac457000e107c1ea4007800e15b40229092800f0f5c240856d0aae01fc0b086b1095a001c85c90e320ea435424a858500ea332c31d887b21be378c14a8fee800f058425686b10ada14c4371800b01c60e1424e945f10be21d400390bb1fe21c947309250800f14c400386208e4b42ec86b818d1ee11b8e2988161095a1b8c03a87248aaf427484d8007211d120624085568e471ae411347198a02395218cc0171ec5029605283190ada1c6432b87330c161c8a399c0e50e651d7603f8cec8e6715b4ae1802d093a15b4858871f0cae1aec60593e70a0a090c2c08285252e0fdc1f08335150e14a45858d490e151c7e60593e7053e0a141fa8d568e3342f4072849d21a242c403a87448d0f01c400b8e2288cb186430885a2814b1194052856c88cb42f418c84810ada0394016808302c21274232841f0e321ccc343863b1dbe1c7c7b44733a0e63db4771871f84da1a3603682c688cb196454c841f0d1a165c38f84650c511c7e32c80831b061cac242924307e51a3604181610cb252bc64c945b096a18440bd8455297615021f9c6b30e3e0fca240c21b0ad90c6618c83d70ada029424090c520d642bc18a84950a0a49c42c0807515d912062b68c0b27ce0a7c1c5807f01ca120485c81611dca1414142858107be515c1e1801909c23fba240c0e50ada14142c08480876b096c115963a814b02941da4409805e102218cc56d0632000400180050d1a01fc00a80370e661b8c87190b9092a1d1672a87418a022c2a371c5310dc61c9685d86218c4241a2346c3190ada2ed401b856d083e069438c83c30d1a1c94863471989120234a5794bd26491a36002800300020f0c29884091da21a347ad43198ada0c6403f81610d6200a41eb87190e67431c39290c48e3315b403f816101ca1c648718ee52b3642e238cc1c500ea42ec38c9068838b14c40e243d7842e15b218cc56d06320f5c86390c50d561c9638c906a87af0f5c392440981ca1964041840887af1ccc2b6865907ae2a643a043d781ca15b432c808307ae173c31c474180da3dba399c03700c601b47b3472b9b0632642cb86668e4b03942b6865901061ee4af28531219d1c8e9b2906a822f19941628865022d155e20f85568e3356a4a53829c8e230ad42be470daba602fa383c03301f11c0e68b8d0685d70baca1546ff805a127461946b19db61ac477346898d1242440718fde8df7125c365456d8ada432a2a4c54910750c7e196803301f204c418f88d518362c42379c86510f634720ccd23910ea0662378d0c703da4dda1e1c3c31dc91b9e2c284b88dc714c414846db893a09a46bd419180320642369cb1d03c10b1e00b82c68adb42042b6866d219115b62b690b08d9b4b6c3eb885f10e63472365c0771ab6346461646c99c1e208c6f046b19db2001c77246af80323fc22b6c56d0d5700dc0ca46a7806e0502351c03303291a36014868c8d4301bcaa54697802e1a5629880b68adb15b4865468d802e02da2b6c56d0c711a2607080e51fc919ee037801d0cf515b60d090d10102107c22b857d1d2a0dac0b08267005e127495788230ada3b72343c63b20dd19fe2ce8e788cf7) (q (ReplayFast.packedGroup 6 0xef418c80170b0a11e47ae43bdab3617ba171ced91da601d4127839a84af01b41b582e3080502d6167805102e200ec32590c71ee23b9c072806d002e00943dc87b7001a21ec41187cd04ae43741fd80b52175095e03682cf218e039400b80250f6e208c265908b04d2335486b424f8b0a495493e825708c502d6558908b016a093a185d2cb2bb650720d4c7b7194e20cc0d442b389164d7a11ec65304ee573ca8b821d047a08a209bc51325190236244859d082e19dc354943a80c7196403e8489011a33b40319493056617a40a583bd04ee5042028c051061904262bd845480a30e7c2e082cf00a2474408481710b820c2c1b5807301ca04dc00d80250b5a177209bc5c1026e1202185c05123bd0a4e072959a824f0094036812682130a4c265810885270b3c2ea864b0c7a04ac072864b0076018c79480251d2a3f0c30f853f0c4505c6269830b212a134c185843b041642340b8908f00760a4c9cb83be89a70c2c1cf44b98f863702185c30b21460c2c18644ada83a15dc70f41278186049a185c66f08760d240b8830b0c96072c2f580510c96072c23b430b861612b4072803b2196050413490b1093618847b344ad9dc2131c76c448180a23c5a1f7c04307de0fc221dc2171d290c76012831c86330c6476c43f180863faa1ebc0e50cdd0d1658b8344879b03840729022816702cc06b424fa1ae093c84143bb861a0d921dacb1706710ea631f863d24390e2600390a686cb010c85340118c8a0042185c05110150a4e83c8293211d0b5600f83a88597160427942c78bd63a6400342b99a6a34e43d44293a12a0c6c84d4235808643720f6c01f00423d220c8c63d241505be31f905e821301448a040d98c7a4812069c0e32025030616c8292813740fc0729018808719cc04d804303de010c1678673000e034c833826d0182026c362816f16ea427c1888075093649c422d881102ea4954269942681a703040218673185e026a060c043059e19cc003907b215a026c45490ab037e183484f40438086034c835860b0086064485790c701a641ac06086730212026c136849b01b2431416583d71a0d06460698673018205bc04d40d38ce6026c08482750181010e339809b01822b1c3398042818342043398109057203040f682350136034c0c882c70d860ee492a939d09b90b1e15c90b08323064483441ed889600d432393f7068253dc21d4191806a0b1a060c235057219cc0698731013603047f2907f20d642bc76d849b00321bc2060d0810ce608d404d82b901a61b0c3988109032203043359377093607b2060cfdb1da2038c06042c7a0ea0c6c83741918ce6026c8348fe31db201cc0158190846b19cc11a42bb8c96011a15cc673013610c4069416f870a514c0b794108087026c06982270572042409590d105761614015803901b219ac03a804301c60b2c7f742bb8572026c06981bb078e42c2113c62d0c5e089a15cd06d01a6026c084827580fe0e141968d871b9e099e13a830a81a742f411a810901a6099c7ee908b20c6038c2c28075093600ac1658e232112037c357426781360424133858505720aec24d82cb058a1afc7f742bb8136042413382b90b0a01dc24d82cb058a098c35f86b921bd0ae62c282690572036483a42679fe241dc0718267003a120427e8f7084cf00ac24d86b1273a356a069ce95046a0424836826701a63f8c071802b007205047b1867b2165034e04d8109034a00ac335928b00e615bc06942358212026c325832d1b0e4f14a7886090591087e01d864b065a0f346c34109813604245638007046a419c10f809b0212428483d909f00ee099c3618fe101c64ddc1c4831109360274162845b0776160416a4235800e042404d82bb000e087c84f81090136001ca3b90ab046a429210fc1090862026a084c007214242b4084821f0b0a001c8338fe101c6026c1b2907b00fe058416343658b0a126c16582c50d7e42aa10fc1090e22026a0b7c29f050a496430487f28213001c85090ad1fc2026c0b7909f0b0a01d424d826321521ae410f810920f50b1e76b84ad28ad042635c8109044d087e6658873116612e43a98367165242aa0b7c007215a026c0b7875d000e42847f080e31dae00941638597000e3b5c8508fe101c60ef41da8f6082df42b483d86a300e609a48508fe101c63b5c25680250846310c3db836710460a240b790ab0d7e2ca20b7c8bd0ef619f433090a48137001c04d82cf2145026e04d816f09da035c0d0834920d905be1b2821f0d12026c0b78edd0dc6515c2c0850482df05bc1b2866f0136087c32b86890c96053c71286e3004a126c03a86570c96053c07787b90f56160443d87d707164f9c26e825b08fa02fc0ba815908321074224964e818319ac01280770f6e1ee43d5882310f61f5c24d8269272e0a2426e941f045611f406083f0843f3a541b28689043e131e9cb8ede843f087c00c93971fd1129699a841c843f01dc24d821f04d20094411868d0f56356c14487d708fa08aca0f80c107e24d4c31843f1804a09a434693531ed10d960b7809b06ca42c40d0906c86cb192c85881f10bd505c6a969553094a15b20b7c6890136001c76b8025095a05bc9f3825b00fe0e2c0b8909f063b01d424d94570f5616043eb870c82e31684163416fa0f601cc62187b70f5621ec41187d7051208ac83d826902de) (ReplayFast.packedGroup 6 0x1f5c01b832d03b652a40a081e105d63dbc12d90df017a02fc13180c302ea3fbc1ba8ee480a7011c0a8806300a2014c737827301de00cc0a0821f063e428c0a680e31fc616247f8414d805a05c412e40ef8c8a00dc19694a903be08241ac94ed029a0b22029c15100c6014411685ea808f18dc028806302a2014c1a48047007609bc19694a91b9e2ffc104844906b20d7c077424f9dba005c7b340478076050410f864507c6011c74a928b07f642c419694a91b0e373c12d820906b20b241b382150806208c012824f1dcd089e86885852161087e03995e682a3018c003805102a20d2418f836482a3054403184ec82a3014413a821e829b053400a406380a2018c0a881778c8a39ea0a8c27d00a2018c1138e7b02a2198c29481770c7e483429591d882ef09a424e833f10be4b6c91c88b50d0605da113c05100c609f42d2822705e9054619693fd040a054462642f585ea14ac8a0433f805a2c4a13ec06304cf0b3c1a242178cb21c8a031c06300a200841de40638baa018c10b827d00a21c1c133427d842e018c13e80510e0e00b4351841f00a20cfc03383d322b614d48ee81470d96038c82843d3805a107c0288ced00d61a54071831f20661624829433f9b660142197c0e3067d0b96071869484fb1d7410bc2c700c6085c133c26704fa3a641c8880b0b12064213ec0511cde0b9423b85890751099e0288533045b1ae41cd421780c6085c3248051065e107ca3b822d1029085e10b806304fa099c1c843cf805a1b6a15dc6ff228905de039802d04d238fc05e80bf0d0233142f283cf117e05da133c02d04ce002c071863d101614cc1c18183052909f61c8821700c6014413e862d15320aec07183bd8a66051c1c142bb805a1a54039862a84fb014429986b904f9099e2988e9501b201cc37f4227870a089c03f8037065a077c13381e081f3051c299406380c603e402882bb29d20aec18f81ec8577006c78540f98692018c00d843880a703e4737805280c7018c186427384ee194c9f0406380c61752077ce450971018e15d8063077a161432280510c7e04ac6c3832d04e6373c1048645007650341e98d8704e6076c196826f05d63cb429e80ef0972038c722904e877b0aec1fd880a80c7018c0c842c7851a014215dc30d057609d613a80508577192c028812b043d03e601d80f880c70c3415d805180c6014484941ff802e3d7a079c02d07d5014603181ff01e60144858852b0bd50a6e03a82c6847b125c3a240f380c60a6c0ff80f31d2a1a9c11e42c79616039424b8718847b42c485e90c921a23d9c2c2836b19c903ce03180f3006608f20ffc05100c6001c0ff81a501e5097685790b904ba1a5214dc05100c60b1a12ecf63003a3f8a11ec3bd00a107fe0ff85ea82e3125c016817081e71a9c07980631ece005c0318edc82e314c43a0929481e70144031800701e6125c0b8825d1db63d9401b823d20fe1fdc85f425d80a2125c03a802d00c6039412e90d082e3014403180071d3205c4072829a82e3018c85e8051005a03cc03a87ab2476018c0038e990b76001c28b853481e701440168063083e03cc35590bb215e039422f907d006e05c222fc03700a2018c1dec23d000d03ce028802d00c6001c35590af1ec601b40e285172171018e03194e901e50e0e31e904a81e70e0c0794389835a06ac70e81908707007c1d54199a5b606621bcc49703190d4e9568f8e8573143c2cd8cdf06a6117a079c39f00a20de415c8b1701e50de615c880b0cfe14ca15cc05105720de424b8075005a0e0c070847906090de603a802d01ca100215cc80b0d46018a074c02d0d29018e031801b003e014407484970c7e1a9c001800107c60a5475840e980c6007c010801b01d218f41de8f18847b01fc11e411590ca22341c440eba47e4612031c063073d024608a917680c714cc58b853300a2018c240848b0122038426540918c7a125c039802d001a356c07581a908e2501c3e685810b520d9c1b585590986174c2c3889f1132220415c84830462030c18b809102ea0de2265c49700e600b423c448b805a039437d44818902039431b448180a2018c2998637005a310c03983690c7a06a41b584812436479c04081970ca2158490f4481805a3a648f0808103e219542a986492431018e299805100c603840728217201200dc2928b0b032a44fa23cc295207d018e74a863700a2018c1c1c02d0845018e028853300fe202c31e841f0cb2018ca47838300da3f0a1c1c659005a1ee42b0839081eb01b47c040f38c7e03cc29b904e81e7125c03a802d01c20b642c5870f1c46501c8dd88330fca16042948311058613e41b3850101ea03cc0af81250706056a21dcfb51f66145c7db442380ea10063d587af247621d468e43eb80ea125c12e43bf805a127413483eb05110ef6756928d0a4a3b1a1cdc6450ca204ba0ffc6450ca207fa1c4d521253e35321b4c02d01ca01cc3d587d7188622f4432849d04d2108c303868106d202fa171c62d153102d624e862080a3014405a90a284af1a846fb886682e30dac03985bf08061c3c1c4825b24ce191436940b580a2424c0e085d900a202d40b883fb0cde039455882e304ae000c18c8017049e0e6c7ae4257804a039401d864b08023d8c12b907c82e30f5c05a805102e200ec32584cb0b8219bc17183bd1ed642d400b8400877b))))) (q (q (q (ReplayFast.packedGroup 6 0x495438a427d8272477a0aac58508e6495493e82b2816f039403680b681ef05540ae80fd01ee29dc08f40b7802e187400680b681db06ec07f827d037603b207ac07501e90bae00b861c8597161492e426f8072190c1378b87097109f690591ef06de152c072813884f318ec906420f837206dc2aa86ad02b504a61b595bc81ff017c13e40ed84f2228c03c80fe816700fc07680b3041e04a214ac4a904e21a72107c29500be2a2410741318c7604c214aca89037609f4107c63b0a8a04c69be8e9b019a4842094c03f041e0a5402f836e81ff0bc42aa813101fd02ce076803f05962a24059811902510b6e3e88f2c825306ec13e85df03762a2413e86c7062612f416d863b241a04a490842db837609f45448544859700fc10782950cbe0dba14ac1bb007e083c1b7827da57257ac0c082a71b7d09e617881b9036e10ac153835f07fe387c12a40ed807e09f414a81bb01da38d413c8e8f0596595c04780c50bbe18a4198925925ae0b1438586110e5d0b2e2ef86290d2611f4244822b0c7615148f98fc727ca3cb2163c2c508321074290805a858b121c242805b11d50a560dd80ed097a06ec0768e350a8a4df414d8e9a84fb00fc10c8279837603b4107850284eb020c2cb837f02b908a6138865300fe36f4114824106fe0312127c0170111083e015807304ca4af412482f1097a15141b582650056093c10742638ca2185a0e1c26500561bcc95387bb03861fd464b424f81ca4df2124c1b9036e08ac0f1878c846b005c6db41bd8cae06f20c8c19121a1049e00b8126845b186c27141ff8c220fca0c9c19b071d060618193428143115c05041798a1e0fa20a7c01f02f104b6005812c822f19d421e404b81ca11a201fc3d5217a011c01f8638808714949e081fe807f045c8518193007e010c865403f829e064c2f5803f028608b201fc1a11cb6035c025802b1cbe11f4865826d2162126c26e818110e61f5c91680bd276200fc2638ed28303068472f847d1cb6012c01584dd10f6050c3dd87b901ca0602101c07504e507fe24f872a829f08640c985eb07aa011c0ff82030492010c11a8689210a425c0a7856901be433a124ce5f0cbe098c8408249216212241274249a1a25674124832484c7039421f908e8407051c0218feb216a421407180430d72080c1f782db07cd080e039802b085107fe0c985eb04ea080c131814308ae035c0ff83cb09fe09942b495a32af60f0a131c45704c5080e22b85eb032609d406b804705020f540728689213a3b5489690971cbe52ec2c285630936135c1018baf1ace2eb213ac6b9028e010c22b865b25a604ba0c9c219032509ce3dc887b111a12ea113c6b90625064e32185eb039617ac11383fb20fa42ec0258193211e035c072959d02860c620c9c26507f600ac35c90b3089a3f8c071867b1ec601e40c98ed9003210a2131c04b005609ca113c22707f6012c321814304c604ac1f14263805604ac13c858504ea038c3dc888d10f6098a13acfdd1e823adc13a8fe884f3422c7b88ee721ae09d61328db684e71ee4446887b04c616148684263991a1182113c5eb044e00141fd814701ae050c0ff83cb09fe0dac2b492af0a4a16141e1873d1041089e1fd85eb028e035c025802b008e397ca5d847d09ae11240a184e704c61ee443d822708c1098e1fd80d70406039484e8ed504923d7c25c858501864ccc55b41ff83fe3b52124c5631da908b6023871e80c3378c4468060813304c404c421f89361a1a0e3c07b088506067af909520f244b466a414f80860fbcace9084822f0f5485e8117029b011c31c41178bd60f540e38117029a08b40a780e3030214c42dd886111a2001c3278075092e00b414a8c4505961a220c0d09b1cb63fba0a7c22d029e1ad40b8909b04fe42220a7c6b5000e193c24b802d029e087c12485310bae060423e8ac71cbe1a22124cac7213508b60728171219d087e2c0838b04f24f9a0a6c3d50bd6071c08b80070c9e06242f541178492053408b86b9043e098c0718273045a422a139c4970b121614162908884c705c4131421f822e1ae428d8006829b087c0a6422d889a3fc20a6c6b300ea125c0168295045a038c3448fdd029a3fc2131c075092e1d14871425d80fe549a11ec07504790926072822d80ea08f4868421faade001a0e3c1c7034242c2104c3770491071e20f80470afa08242f581c7219e43442b48e948413011c20f857d000e194c2f581c7005a039410490b900fe0132104c5eb068e10240038653010603940168f6f00da08242498c990b0208b47f785a7003a549c10f9462845b3dbc03680070ca600b4a5d816108820f0c7728d13031e0034a93420988123dbc03680070ca6020c072802d04123fbc2d3801d2a4e30cc10fc00d034a3b92104d4bb02c211041e187ac838f001c0cb90b0837b0e1c0e3404d88d20452025c07300ea41f2006c529062200b400687c90f5e4b6c06180490842012c02641258c2212a439540b98c52394c20d404b809606f4092839701710126188806d002e00343e480c30c420c5c0de81752b8e01220a8c497029b16141624117a13a162484d40ef8d7a190409740638cae0e02029c4970d8a045a028c6510b91011e02882c7008d014603183d4808f18dc02381510c8a018c0288053215600b4139908900e61aac85c84971cde438c2c2959f10e6) (q (ReplayFast.packedGroup 6 0x1041678318854f0afc1539129057e0bec153c2a71f0a01b47c2802700820b14056915b0093009c3d2855109260124175431f8936188215fc041057e2c5c13a826306330394070903e84c701040698265038602441a9800501860c64071901b010208dc3d183bf08fa098c80e4319800a460c04082370f460efc23e826323090c5e28b918a857f0afc89482bf05f701042d8855e857f0bec58b91351f0a009c15f42fb8082157c17bc019002e3d3a17ac761033a0562162c019002e3d1215fc0b7229504ce0dc8133036d0a9e020855f0032005c15340d381a645b2067c5ab0a8e033c7a642a782723d62150c36b052b0a545924271962e09c214cc0e527190a566888ca6850f03940718ebc84eb09c480180e3224d09c607280e1201109766c1963309b21a72126c0c3077d08ee07280ac844309040da82a10441087e03f824506ee0d5a0eac16900f257fc67f415d85fa09340dc4133854e09541ff820682631e2c02140f5950606d2076c07301e9010e25787608083010c6c8804300ae010401f405581860994217849b1b6101060218055008206ec076854a808304c410c8040825f482431d9210808304c40218041093e54b2020c13102860104072812f00850106020815d00e60e82020c13102ba010c02a80d7008204cc07291f4826747d479781331f91057602180410262015406b80f5029f456c18a814f01ca452a0a7cef905d63e12098c1bb0262010a0a3cf7f1dea01b4175413d8c763e9a099c0170aba5912081d1cd0c764712020c0410376010c0768103030a03ea098c0ed008203ea097c1bb01da04669be91ee8207010c35d81bb01da010407d80fd8c8e04bca6487a50aa22bec22383c081f73a6c8db404d805e013207cc63b1f0d01060218041078a06ec02b803f2aee03b41b780f78386177a020c1bb0086015c01f80ed008201542a540ed8d6a03da020c1bb0086015c01f80411d1e302c12080bf00fe0584076841f026247ba076c0cd005e3f2405b8f2e817f4f9c32b86bb0a2e1414142933304750106020804306de01cc13280bf0b421954aa984852a5a121c249870501da12a43338daf0af6110466392e506220e5a076c2650086015c01f802f083e12d412485f502620b4c17e924924120d9c15f40bf86de01040218057007e107c2ef81310de6482495395ca8083010c28b841f0082554c24280ed096a54b2020c1bb0502010c02b803f005e107c073828706de092403982650bbe2c2c37984970d9a519c07e80fb254e1eec62480bf017a2d2c58d8ca1161a4abc3ce8299072a010419e40f78a4a017c57f40ed8d76183c2ca8787286d02ce8e880cd23b9023e78b8faf00ce4764136862080ab1b0c71840438086312c04785150836135c28a81412596015402c4099897a482a047c0430a2a106c62584d7059e023c14784550c321242047c0430a2a106c62584d7013214540474099851e010a047c4910b96362202cc2cf02123962021c1bb008603fc021819b016647bc07680431512026402c808f0086066c05980ed0bbe03dc90581030056161407c91b7038e3f0a081c07f020503e6902821f1e51026602c80d70086066c05985df01ee46da047c099008603b4aba808f151201640cd80b30056475c03a807f020603e4905410381ca110c8b840f99f8609cc00b8f288133010c0768a8900b2066c059809901ef482c11e80e50a9502668bd80e523ae08f4905408f81da010c747808f04510166021819b016647bc0dd804301da18a4244869301322a24115847d033602cc02c8fc30172039408c917081731f44794405981da010c314869301f20904242808306623a3c20f8059017212d43338aef0af6326409e8103020203140a5814524b203da02cc0831d1e01642cb817b018a057417b81331162047a07cc629090a3a3c09282290cce2bbc09e40998c52121434995410482020c19886591d1e023c04c82c505c203143089259052a053c17881d480b305f413a40438c6e03e4076803f0be219640418e5f2486121ca5d8ab90a4a10dc021814708aa18442bd85790dda1be437494ff05f6016425a8c990202052c0a28cb3023d016632c827100b258ea0a3c0431cbe121ca5d84410a4a051c041845300b6189c39585970046015424985f702060574169836704ba109c186425d90c2499c654839e829f1cbc38586c70c9a119a07cc14f0be203e401f80ed2cb608648ec94bb088200ac8d28f1700ce07a4213929d2761053e07c80ed007e17c4b2d80d90432397c23e94bb08821374a048873245a4ec40f48f0a81f303e48e880ed007e03e40a7814722f255bc8ee831501ca194c01582f5234a0d8c12e42f5a9761104321812b038e3c5c7d781e9024d053e07c8477007d03e607c814f0a4a2c2a0a7c03f060a03e401f814f07520a6c19c414f81f203b42f196250b1214d207cc03f061a17c4076803f2ade064c0a3839e81db03e40cd80b301d903e674a82f501f2053c01f91ef0be21494946918906323f0a0a7ce95029e00fc07c8191073e0c3431b880b071203941b5802f00ee06a20a7ce9501f2053c01f83170be2397c32f847d0baa18f41cf83ab1e520394206431981ca0d3a18bc4891cbe14ca0a7ce95007e17540a180f901ae00fc17a839f10160eac79480e5029d0bd631e803e81f303e401f42b380ee00bc217849510c6) (ReplayFast.packedGroup 6 0xa2c19ecaa305710bae9fd8b1108350ae61c2807f02b503de33486330571036e583836f160e03dc175800900820b8c06d812b06790bae583804106320bac071822f0abd0d4e01780271d7d0d3e23593330683129420c40c78f72219444680fb018e04ba19fc6190aea1dd4a26433d80fa4a3427a848927b2563c99a40db801201049468d0f27b21d0c99a861b266612d4a1d4035806a13d422593010bc21d3c2bb81fb01b50896024801d1d5107f617381fc81ef2c1c1b78b070bbe03dc00482251146189407d422585d60c9404c822505f50c960208318844b009c1124319a09618ec82742fb9e5a18ec79442eb960e0afa07bcb0706de2c1c07b42cba95a0d84215422581c601dc00c8de304490afe0048118846b08d481c42bb83721ab40db42a78aaa0ebc551428ba666168a102c7430d4900263628009057608141c2807f0a5a511c5528221018909be0378f9c840b2c1c13786c5160a143c145859d010237741028419080a11d2145c2a7160e0a2a15dc2ed06e509c600c8eaa8493016c2da400980120b9c17686c5160a142433b824904e10ae603c83852c5e381c5ba965904420f6406242a7960e0dba145c0530bbd09c60628a83036a0ab4205869f0a861c5a124c37d049109be16780fa84d70314541965484930ca49fe414f800a053c7c88041003a40620a7c00b034a053a112c22510f6140499882ca847302248c8414f800a01542af40ed89d24602002c00b0bb20012045c28b153500160028f85000a022c020801d2015035620e841b08a6199a045c00b034a0014020808b01c209c4976408b81da44d4a3086f32281001600585d90016069406a808b000a053a117c01d019d00160028003074201041178239003a070c81d423983863ed2117c7310082145c117801d04720acc819422f845e0acc7d742398082070c81b422f838610ea106cb1701f5053e00280030082083428b83a1029d0836106801d204240a49cb9026841b3e747d193971f49053e7d4801d2059051e070855e81ab035407cc1a5001503560458041028e03540a7801d01f1053e0e18fb6828f010406a902f003a3eaa06ac0050271022e00580410abe0394070814708ae0354045414781c201040a381c32065051e0709024811700c40ca90308017002c780800b01163be207ec31500da1872045c08b0016083458b8147029e0b3c272804101c203f4117420d80160104048814f9d56157c00e80411d89035633f820e8117002c77c800b00820354167808b01c22c5c75f823901fb070c76040d5801601040458091850e0384761408b8abe022c00e81391d69022e02081391d9d012600c80171e990036038811680170034005854a801b012421f800c80930034167800b00820354167804901da022c0a786bb01f9022e02082c5004e03b4167914122ba09cc8a5400d801600342a54055808202440e180d2801b022c0058041001a051c02a80d581ca038412480d4828f1b0415c8796813b08ac5c5400d8116003407280e104d6010481981c300824092006c0ed0116009c020826f058a1edc40888330aca00348dd95bf028d0036076809d22663e048a48517001a0aea04ec20d227a02747c6420d8a2e0a9c89a8117892a045c10642a7a27202747c4426f8082098c2af80171e96070c7a442638032157a04ec00d280d022e00580410116027411c826f0082083c1314239808208e4137c275041f05e42ce8081041d08e602080e101ca020411c826f02f21674107c20f0dde547436c815a84df0104124c63b208108e607080d520be16742b4854920b90276045800b013a44a402080e125d9027604e9179038645bc04ec08b0016038404e8041204a070c11ac63b206903e60e1903c813b010481c81c32055022e02a912905f6015600580550116027403680f8813b01b47c5408b80aa002c0458041058a009c3dc8865047218ec11a8f45200a02748074235804e1edc419955d004e1ee4432915f1f0e08d489b4239858a009c3dc886522ca44ec7c5809d813a08d6006833e822f11f41d9408b80aa002c08b865100820b1401387b71022159441987b9111a08d431d8f87201a44dc8b1955d01de4534006808a846b009c8b4913b1f1603bc05b9150822f010402a82c5004e1ee40059135022e18ec3799142822f21ec4328d1d228d033e9c78fc280ab002c024c0410abe006400b8f550c763d42005c041057e0b3c08b8d9d0092002c13a80cf01d6015421f809080ab009c02a93971f25033e02082cf0016009c07280e10532410c21f80552061012606780492251033e17d8049857e045c067804900d603b40f8952d086a0052024c02700820b14056915b004e010416287b710221ee445e8d9d0d6a191c02487a50aa23e24249839c819f01cc02080cf030a157c1d08546819f36741678041046a157c00c8017019d08d60dd86471b3a00e43d28551068208e4390842b28ce107440c8d6a822f0afc1538039002a020402082cf04ea0bac132800b004e06ec048824905fe0be418c8aad046a045c07580551f3618d47c741178072190c137860f0c32147c08b813f083a16dc98184330dc24e1438d8699085a14ec09042358082099418c8027046a09bc7cc805523390c6601c8393027e0c6211ac2650c3204fc18c8f99046a465a18cc03916061e942a88311092611b40ba845a85d7))) (q (ReplayFast.packedGroup 6 0x2cc8bc400d80aa469400680ad2aee01548a0800d00aa03dc07880db02ce01548ec91d11e2e00641b440f1806a156c056c055234a02b40708055001a03c48a0866900f6381c6d3862d02ce04e60dd820707f202f2047c6b30372023c21540f7801a55d402a9141006a19040e580f180aa02b4070827c81a35724541957304d502f601a81bb0d660b2c17c82ff005e2a0c07a80c52c820ab418880ab081610cc24781ff08aa054c20d946701e102b606d8055817a00340569577226a03440068055017a01dc0b380e123723c2c01380f681a3003405680bd2aee44d401a80ad0c9e062402a80bd01c201dc1d091bc817b00340b3800d017a015407080ad2aee034409c85171df2455c00c8075022d04e6abb8111a2b603348a540bd817a02b402a80d101c2098c159819f019a3c72068c55b0069031e00c8f00817f01dc70d40ad815a015400680c72cb601ec6d3958105a606ec070937904420d9c1618833017e0442063c0ad00aa038489a8139237d02fe00c8f0a815b003402a80ad0376059cac082d31b4e01ec070937904420d9c1618e0f106502b605680bd82ce0032056c06100aa02b48ae829b229502b60c581c31dfa0a6c77b4055801245bc00680552aea369c0f180091c1e20449d8918a80ab00240208061015a015413a40ad844a003400480190a1902760049180811f1c84a56400d801a023c8eb400d815a027400680e3011e3e8c00e80bf238200ac03887af25b6596c78680c3093609b405e40bf811e02b47d18071003a00340049171013a00d4ab791c5005608ea056c00d01c6023c7e18071003a088a04ec009000a0034272808f029e44aa006c08f017e02740068035162e46ba006c02f01c200d4063801d00e202b4006946110ca03448fd956f23f1034601a86b71b5a144c21284f6818f2c5c7dd40bf8012001404e40b78012001204ec0350012027458b916c813b023c01a80090a56460a047c09d011e469204ec09d011e038405b8fa1003a00ac03880350f72031c43d956f017d031e05691bc817f019c0c6408f813a02dc03080bf01c24744063965b011d031e06680352ade477205fc0bf005e02740708071003a1ebc43a8378817f018404e80b72cb6038405f827100ea045c7e240bf806a55bc7dc80cd1f91027606380b900c200248bc801d005e0024038918101c608e434a800d013902e60048f90816f0024002800900c2053c894409d862e463a030cb17006b0c9406880610cb219a405c809d01a2018402082cf0c521a4c01a847d04563f1c8f980e305b5027607d80b9019e02fc04e806101a2020c0178161016e3cb205cc0d100c21a4c115862908fa02fc06780e3010618ec0b080b882630d7c0d940ef8b4e173a05fc11900c20344050c3310c5202262ce8ddd09f1018603080d1001201040dd820880c3177c07780d100120184044854b01c2033c038801d017e470c05082fb004e02b409794c90f4a01fc09d40bf819e01c4004854b01a203ec05082fb0232009c12780ad097a55ac908408981de01840178009037a00bc8c38f97232a038c038801d0d2a0034044919f2336145c8d040618376010400480d101de07f42a580e10bf2033c038811901f6028417d8131004e01840568585025e026410f80be8207086406940ef8bbe034403f809d01c20b3c004804103760054011820903fa03bc7d391c300e2007423f80ad0f5e040c43a92610a9103be06882cf03760104004807f002a08240fe809d0046038416e80ef045e18ec8e08fa300e22c941b380311c2e09b418e422f803a3e82077c0d1059e06ec020800900fe005410481fd013a008c070865301de08bc081863b015a01c47d14209ab02381c1048308844b01d4111d4610de507f604e80d100fe005401181bd81c208bc21140d1837a002404e800501a201f40208489251a343c30b83410e860d3c30d85c7287612d43a3865c837b002404e8005011a0346068836e833f3cbc28b8f2a81a303440b380410632027417d818b81c2098a098c407170210aa068c00901a2001489440d18012034400280db801245e2068c00901a2028400540d1801200140e180c7801245ba04ec0090a95010e1628ebb003239fa004c0090862036a004c0db00120e1c02182f32c59010e06d86c30012195c0688387008604c404e80c70f2a45cc68f40c781b60024063957e813b0274abf413187ba062a04ec657070e1b0c06880430d221bf411182e704820272068c2ed06e1027604e80c4818f06f4380818a8013036c6b780db0012350a04ec64f0261002606d82e703fa0bb4004826b06524dda004c36f013a0afc0fe80db29f6177c06d93770622002402080d10632038c03b812f033e3e8400e80c7004608920cfc0e300ee00bc29880c7033e481431d801d1fa9027604e836e844b0c6c8db409d81b60bb4173864f03fa4ddc15b83110f16031404e965483fb010418c82fb057e0064071855f06dd03de00c9582809301241128ec281b7036c07b835905e61ae4b2b81fd03720914a5680c5067e0dec195872c86b303dc17986b903760b2e0dc82cb036d0ae630785ed118a0ae2102c3851c710346225888f260217842e180d081ef036c07b82052c5e1964296945327c209041ef80c51c224e1c3f9420581b603dc06d800900820814145835903720bb419e435981b609140048041040a) (q (ReplayFast.packedGroup 6 0x1d5c3b086df0575028e095868f1d0e5634242841515ee003c2bb80a2825718bc687812b0c5a04cc163813708de4ccc1a08527266a12142bb81fb2c6604e43ac88a11b8a06d209ccdef26b206e209bc62f0c5a1d5c2e294368267183c2ca94368257106c20e80d508a63a4424382de8167128425480b2824b191488140fd8c8a047c88140f7823e191488180f70c8a343c7bb40f7886218bc3228113024a03dc07e820b1a1e18b404085a12a5a04ac3aa849309521a3c0998a9b0ec20b4c20d83670882074442f88612472499c35082c321e104ae31785a12a5a554c347954681fb03942188dbb01fe152a07bc12502261904322862f0256038c07280fd1fe603dc872412b805a01b4a6290e90d2e3ba2094c07701ca055208fc113023e039432286410c8644540b890fc824b190c32290fc823f190c32290fd0c5e191408f8e3101fe15fa08fc113023e19140928dbb02e104963228116823f191432090f7022f2c1c2f341138c8a02c48844111800a141a081c0052146015c8df40fd8c5e2c9a07bc2f101ed03e62b4801e81ef18bc71640f1ac761a74155825c81df113ca0840db80e64eba05ec64702d502e631e90fe816f498c26e401f803e02ae1cf807a803f01440a180ab00f6014405c80410256223c317864308fa02dc00f81a506761994071887b209a137481940b7898a02dc7a740b98c7a3ca40f4877d075502ae05580508163001431b40ab800a19ba03dc005007d014e1438efe80a3001401f80ad008201440298b1701d9014e03d805180a60144002803f015a18f402091ef01c6412a028c005007e0d140bc86c504ca0104002803f00ae082c0dd8665077238dc45e87d3098a18f431f805104020a04129951d015608c43be946f17162ce40f381e50622129c2888be11aa20e8c47b80b10f3621e2058c3c9150219fc27840ab8d8a3f347e784d1076d014e02980ab016102de071833a8163001401f80b100824094002803f00420cec07181671e1207a411991ae816309940158041016240847ce832f234502c60209025008207b405886b90676038c16640b1808207b423d80e3235902ae0028345007d014e0298073000a00fc05580ad0082015c05880e3207a09fc35c816e8163015c8fb40ab800a00fc056804101561afc35c830501c618fc82e8589207102b6262833a8157131402083b9031e02ac0568151206502b6020827f206102ae071827f23a1014e002803f00a6173204ec07704dd01ee002833880ab006c0108112806b2c5c005c0050be1002603e848927b201740554005806a00140058817001201ec8948055026e0444030913480f70274002800b078a01ec02a8005006a002c40b807d037602b4140848927b21dac30b84550c66184ca5e84df08160b2c3c787ed0a5e08ac0d882f90296051407a83e506222e2a056c0051a1e002a02ac07b013a01040028035032e002c40b805506a6402c826902500e6127421788631cae074202ac005006a002c0308054813b00d4002800b00c301f494693d909ea04ec3b68a9a80ab001400583c5005601540708005006a065c030809d0032051c8a59135037600d40058005011e1acc03e82e309124a3405e8c570dba02c204ecf0b1df23cac0948f3080ab001400583c5000a00d403080550032002c0dd808f05f202b417f80c505a601f4244928d27b21dac280946d08aa52f426f87ed015205140af8335023e14a404e80e30fce13aa056c005001601f41fc824b01ea0ab424480aa801b0394823400b80160864006400b806a0034056800b0012010458b9019000a010481f902508124142005c005087e002c01a80b9016e2c5c06d801d01c203bc07e91bc81df00143148693045611f432c808301c203bc02687d1034a3cba077c00501c200bc07791f480c71ad43498245048218a424384850106018c17c92f706c21b9428c8a9b07da0c0206dc005016e00d432c8b17010602e400580e11f423ee40268fc8819b2a6c37c40b9806a001405b80410c521a4ca348485032e03c400280cd016f02dc005c0db0012010401a80050116002c3148693045611f4167841f020602e43e88f00811713d4980844b0115036e004916f006a2c5c004802f015a3e448c0801d01c601b434a918e815b00340028693008218a4a348485015a036c078c38b2a5a1684af6815881b7003400280cd8d26091412080410c5251a42428035037610cc0ff8667019a5724062859702fa0dfc0ac40cd8c52121421981ff0d26091412083310cb2020c047845505f2106c17080c50dba496438540ad801a001401a8197015a1ad4a6240ad806a00143148433015902ce54d80d4815b1a4c1228629090a08a409283f705f24bdc54d85d10dd101ee0d28004801b001400480f8800b0034020903300f6050c002407b800a059c03080b3001a010403d80e5207d01ee00280b300c202b403d8e070376369c103822106ce078cac082d30cd218b4aba9577048e010400680cd195220b491693b1209903360208353099e408c09c9046815b00340209025001a01040e1900a800b02b40068041204a02cc004800500c2596c0048005001a00d402080db019a03947a78ec520a201c400b956f022e413206dc041207d02ce006804100124062006c00d1aaa0034056c00901ae0864005405580123c02006c055234a015400680610012) (ReplayFast.packedGroup 6 0xc8419980c480c701a4031807f006e4ea2038c0cf002e0bea034c04700c705342f380632aee445c0aa818701fe36ec0ce406380c6440c03480711eed01a62f380ff00d20684077406982aa061c2f380ff1b76042c016806322061ee4034887b0a02107420d847d09ae104ca2c8169222d06860aa81870bce03fc6dd807f2cae57240ce9117043e0e2c9f380c507be0d520cfc33527dd06760aa810b00c608f488141878bce2c1c31c4155821a4422034c07f0216018c881802d297e16042c2911718160e2c12280688217086487e40f7807200543128b0701ad03560998d0a80d32a8c0ad406381aa01a403186590cd2061c01f40d581ee035404186590b3a505c45685410bee199c29c808881ef0a3c06ac0692212018e041810b01ee018c06a839a8217042c02381551c960462034c21b00d106361fd83c680d301a487782170bcd062e58390ee80d301a423e862880d301a40a680e50d2608ac32c86691eee1f4477741878c7a179c58b910a8173011c05c40638ca2018a02dc12b00b503ae07880ea81a70f340694091856a02420bed59d003d05061fb814081ef194c07b4133962e04ca08fc11f008d05ee002910282f3011c187416f808e419a0b5c0ff0bcd05a632b838b2aee1ad4342875e82cf07dc9db4165859e08320b1c1b103be074c0ee415f8bee17cc6e64157804205920aac693048a2b220a8c04d047d053e58b82d6820f0a0c0ec40ef8b0603bc083414b822a15aa0a2c025002e38120a0c3f507b62a9a09ac14b05e9043e0028ff8821b2c5c2f34107803a3a8206ec3ad074a0d5a054c02100363ae2027c10f0152387c027872902aa364c0a2810d020e13841b680dc821f043c08380a91b265084394810d028a04d42de81530bda13840c383f90282013c06e4141820e051408681350152364c08794210b7a054c2f684e102be0ba41d283070a4a4b2a087c4ad021e04d6083810d028a33fc1d281d4821f043c05481072842122423241078152364ca1081070b7a166409a410780f205a40ab8041028205ac0a840a982be04341a5807902ce053c05494f5020d02a60af810d02de057c0b38179029e05ec0a28169060e031428e80a9045a058a0bcc14f02ab01e4083ce1f020e00520a7c14302ce04340af8047293e08ac0a2816900f213840ab8367074e0e342c085a10ea2163c2cc812b220601d40aa84ad02a6053c873415589c20e9c086815f02aa05be203825082ab057c0a284e1074e04341c6807902d2055c2cc858f060e031428e8154826b2bbc0a981352595057e002816f283a0c0c0af416f800a05ae292815e821b0434292804102bf1a9c2f3410d82824b2c08392cb283a0d6c0a0804102be0514270837706fe0314054824308fa1234394804f2b661c2408681b519a6071c01f8307220652ec22094090171057e1518602821f1454965814102d201e408787292842041c26d81570b2616343d98152821f1a9c0a2941d075a4b2c0a0810f1aa60c2c00285e6829f12fc1098ba309aa208c34e92550276118a0a2c1450082053c31c415582a61234054c16900f202a4154942082a3041c965414f828a011a027c0790e52013c00a414ba66621c2044c089082d051e134831e828b01e40b482f1036e387c0dc835f15060df471082c8827704ec87c849b220104ee24e8497220d04e66dd90ed01c23fda056c0e50159027e01981f71c662b841968735013e0b4209bc605014a054a099c04d039504c617e811e811b2c5c147808d041d02ce0a086c1160a143c0598613162e36440088d010b3e07bc09881b90db2382ca8e8159061206741d8875a826319c498381390dde1e5415d875a8257001402b803e8167103c29c80b28227044c09f411b8236048c9ca835b0261047e01b8e7303b60314190811e824b003c425811a823f19140ed860103bd044e1ad835f036d03be01e80190b05018e03180ee81eb392c2fe80f481fb008412f40f7808e09dc322868b199d03be04180470c8a087413b80ef25ae0b84191879081e30384072904281df020c34580f081ab1d343a5873f01dd03369eb804681671b0426684fa81470ad400f405b800a0642028c04120910136089805b019a013402880a3016619041c840b385b2038c65583631065014602d807b00b6001432180b300a23a52059c62f0a360e7a026c05b0c860134028805b0c5e0134020900b0a364062026c04d05c6016c00281a1019a01040898641014602cc06a840920150356320805b00824142059d05101ca414c0598f4e809b033402d8041000a044c3218641009a035401f900b2066015c072802f00ee03dc053906081ef16141b584b120a1035602080512015013608980cd0c82016c0268041000a18bc06a851b1fbd03560208382809b010482880e5005e0104002862d01aa013408a806b106a1ee40d1803e81ab0c5429880e5005e18bc36a93931022203c169927d24ce23446a684ef25221bd437b850106ce1c4c367873905621b9482f40cd80b6001401f8643061902ce118871d003d028e03d805b80b6191431c405b823e049402d86450c5a020403187550c2e199c24392a3019a179a031c4a90102165c6b4405b8c8a03dc07e80632666165406a805b0832121454d85e680c7018c06a84a92a59018e317862d00c604ac0518789058d018e68780630166146474386670f12)))) (q (q (ReplayFast.packedGroup 6 0x55454d815f0a9a047201ac64b0062044a00bcd2b03ea07cc01d864b29e2058c6978aa080230354840800502ee00dc00883f7080e0ffc0fa8321023e041a008c0d5210200140bb8037002a01ac04a801707ea00d48ad804322522c1c008814d013e456480583431df20984325809c812b0354840800502ee00b4012809d06923be2021c0e501aa42040028177006e005c01a915b03b6455c1fc83f5002a01ac04a864b013a12742988171038a4a548a0850100fa0dbc12a85672802010a04ac0d5210200140bb81db22ae0ccc01b8015019a4d5c6d481411df2096c0928123027e14a404a809d0062053c7c24095893a05c43108d7b22823e141e2915c806b0354840800502ee076c8ab83f5006e00540358649051a0a740668da9225214a42a8854f1df2039404e8035004a0a4462b84852281005e06a9081000a05dc01b801500d6005c3258649013a456c0168531012a3e1407d85af2015025607a836e802f0dbc06a9081000a05dc0668ef9004a00dc00a806b012a03d489491551f0a039400b87b910f606548a08401049e11fc0d0915d09ba36748ab40fb82260dba073c02b040503560cd8e9481a700940d940bf8b22346415740b9835606b499f409d833244d40078101013a02e40b7409d813a2c1c07d409d801e02fc8b891af01ca040c7d1800521fe039c8d381a1013a0664069847d08321074094857306ba471c06a91c1028e3c3401981f727ae059c2288e330c5a19241b3813481ab003c00280bf21fe039c8d381031f4645c48d781a10252471c07280d481a7003c05f9171235e03940818fa3000a43fc07391a7034204a48e380d32382035609993231e1a068c00b8c430215034e0818fa3000a43fc07391a70342051c2c895711e1902fe05f80e7234902fe00791ad017e068400280d5017e45bc08680e501a60422086c1a100664f5c18d8649237904260d093971e1e04cc70a40d3817e034c23f84590341034e08181a1272e3e94099813c817f003c8b781030342039c08480e7234a003c0d0823722de040c23f815b021a05940fb8ced26464e6c04b82d301a602fc2c891ca82b7003c0d0800502b643ea086c00f08fe068411b93e5021a46d20b2c00f03423c240948f1482071a9c081405f8302397ca5d805f0af6123422a4103800a43f206ad39701aa4402073c199226a039c07d8b0722dd039e0de81c301c6039c22b8103000a066404086ab1dda00640398153802a008c0028165052a445c1b383c502a5070e81280fb037f013c08941bd801e46b20d9c0e30032310a0d1c0251e19040e0cc81a3226a003c080c005003e46b4851810301ca04020d1d1a50d4643f20d0d13503330c3403d418d813e011a0bec12b23d905de03190e682db53241a693c3096d05962ed82a082bb0fec6ce910302b704a488b40a9807a00640548411200202647fe41538b42054a006c00f01c200320a9c2a702b502ce13d80b2829f373c0f18cf504b61884a87812682934ce410a4131808e184c40c87488227010403185250acd04361b5825682133e747cf81291f55041602384b302a62bbc0b68131020903167778499221d026609480798a2e445a01ac1090c2900c60ae803b1a5616cc3008ae302821534199812280230bc40a6400f806a00dc0238d1500f24c8c0238d15001e2c5c038400f82ca0314023801500d62c5c2a5800f00f2004458b803101320dbc01682a0818b05dc03c40b3808e19143009503018901e6167820d006a01e4023803116fa00dc05940b5877e54a41574079806a2df458b8078811309a405a4079822601e40978099079e043429480890bbd043636481bf06d6152a01ac0350219044e58b82792409043e00f90f2820313140be408d8ae2044a00ec01d04e23d3a00ec01d002e3b1203cc031162e0dba02cc0790331003e080800f00b202340bd8537021d01660808059001d043e080800f021e01660a4803700b1043e0808005059e43f2007c0e1059e409404680e1162e08d40808b17000a179c24b803101c204040878079001e2c5c97693231d8a3d3c3fb904a801f0384018900b02020014086808d01c240cc0878b7d0202003c01880b301c241340c6836b0d91043e08080e11646043a046c2b5020200c404641498a164f5a080c0470202053c01f4101807e038458b863f014101661678c4b0a2a106c26b845500b239d40a48100831b038482940a18082413a018c1a3162e06cc03d8063008201fc050801b004200540188eca8143018c02081a103660f4403180a1044a06320d9c63f00f506c6329816883471b14031800500822c5c0bc41a180c600141da40a181422c5c0cec47700f701ec031418d80c60014133803e817b009c54240ab81c203b2003c0070156018c00281bb0319001e0038063000a0eea055c19d00c6001401f8169000e02ac6b0830d017a0e420cec00700c6001401f863d033a128c781808b22e106760b4800700c6001401f863d068e06740d0830d017b19640318005017a17c20d0c1a51e690676031802b000a00fc16c863d0042038418a82ef2bd24e44ad440d98c7a18fc1a38fce800f018c00280070106061c31e80d902c23ca40f481ea830f0d1c1d5416980c600141c183f082c72af445841558dc21ba43178162816f3c9c8fe8fc124024754012847f016d053619384448217177c37980fa80d3) (q (ReplayFast.packedGroup 6 0x3934220964b002a464c782917d08fe024a00ac00b000200ec0238d2b03e6192c9bd93270b8201ac0e481e31c9a111c2248441002e592c696849307fa12ac08282a702b205d47808025018605143ea80ba8007001c00780470002170469581c903e6078c72684470892110401d964b0c964dec7c882371e06460c8c981271a5a038c2558105203500060078047013a000400193d7006607dc6f9939b280201341a8822b031a0ccc0348a83055201942208043034a0052021c01b28123e5423f9192802b006c8be4003865a000402380030086152a001c037002a01ac19b800300020274009c00f00724604074918e80070004001832d0a95000e0008047160e014c06390188003011c02b8001066603d2000c05700a6011c02a809d0622004c0db82d3058220cc41792390092019c02381b705a60c441608833106a06d411581d30002000c08a94190c92075c031801b1c1e003c02686490b5606948f44049800e003c02381b50456383c144806700924c8c0d291d280cf16e4003405f801e001c06d91f0802707340e78013008e1064220801500d607dc02b805300aa027402f806d03e23a640168067185901b6003800f008e106422081cd002a01ac0fb81e3005a0a840368fc1024e3c9a036c007008e106422082a129220cdc7ec81271e7d017e00780010092524419b856a8027002c0e781cd008e015402b806d0372065409895cd00a6027400986b5066e0e62009c00b000e003c02381cd002a01ac18881b90456222c1b593ad2b9a073c0e481f7005a0cdc02f839902aa18cc28c80130d3601d490a81c5016d01d60078011809215ac00885aa80c7003c031406d808e07cc02b82ff00d1018e16091bb106a052c024405780aa0274023805705a6018c1998ab280c7027402a805705a6011c0db81cd002a01ac0318337273600b40388695025d018e007811880af0c441608835005a003c08c8115066e04ba02ac055001e039408c4055856a00e4029c043008d012e007809100a501160038073031e493201cc00f0156026a011c3f51b52023414e4021813e37cc184939a803702d40034011800e1304303400b8416001e01180070c7a002c8c44007802200e400d80450046001cab7965b0c7a018c02081690042015c0028f2903220a4c90240078022018c020801b2ade001c405802280730114072801100c600e404e802f0082008c00580050096020c31f863d0bfe036415e802100da058459280a11e65012e0228039013a0044031802300ae001423b829b0bc500e60088063000a19bc0058023073e00e400880630082001400d802307ae012c359831302d2016c01080e68097004403180750056004403180410016001407d83d701ae012c02b83a88097015413940398022018c02080fb0016008c00d80d70072194c0c484768073018c02080fb29921e9401c80a5278e05ca00dc01100c60104005804b0036463a025c01100c6008c02b807b013a006c006804b010a0b54b2d80bd00fe02c40799060817b027416a8063005e003431e838323ca3f4479a82d9010601b40ab80a186ce0282042c01100c6015c042863d017a061c8f240bd8c7a0a6c90f40b180420b640318057005e01d40ab8367014203cc79f40a180c600bc3db880703d21b442fd81ae80f700440318005007e004407d801b03264772025c01b001e47d200dc01b0096003c00580110222018a025c01b0096003c81f404b8022018c011801b1ac218f4025965b0021012e0078f1e8037004403180050036012c0d3803e8097002c01180210191006e00d80230096004407d809d001640640088063005e038c34a806d030d012e00d80230016012c8bc801100c600ac02b820300164642025c00f001603b2011c07b0021006e0088063000a00fc00880a101ca018c18a800b0036029c035802301ae027408a8835009603040d840238022018c07280a701420c5401181e91ac218f481a8193013a14c40964023802202840118f168143018c07d84090139008e03180e500ea029a00dc0110056018a005c01b002201140058063008205a407180fb000a00fc02d80210142032c011820300c6001442640a1801e018c02080fb025606ec03f80d501420a2c06e833c8143018c0dd807f070a035406e82b906a9002e008801b00c6089c00540458142004200dc01100361ae410b8103008a028600780b100c501160318005007e018c020816901c6008404e812b014203cca0385310c7a011490f40a180c602740958b75062202848f582a502010286031863d23c2060c1368703008a479200dc011013a006c0318005007e028423b802100c60104003845d0211028619280628037006c008809d001e018c002803f0c7e0104095807f02f21afc0b08f231e76162479e401b8022018c020801b00c600140dd81790c6608149f0829f050a182457a401b8022006c0318005007e0274329806327c2096c26480bc803702740838063000a00fc00d863f2c4a06740508109801e018c017800501b20c1429a806d05c9041e0318005007e010400384768207003c0a8410180c601140be40fb87f6001a06ac07f00c600140dd87f329960964319820529ae4f8204ac0350139004600780112295017e55692a31c961c9a021c05f022500d66958e4d006a4f0c0fa84470076192c0b68da9155a180417f81b9155e) (ReplayFast.packedGroup 5 0xb4009817b003a14c487794910912179c7bb80ff0b5e3fe200ec001000a4452009c013000a00040b891148037003c00bc001000a4422001c0050005004e00280010026004400ac00f0271004e002800102d5004600380010146045a001c5e70003005c0078013008e00440da800303720bfc30080212802392c00a8001006e046c090817f05d5005e0238011036a000c0dc82ff0c02500401086490045004e01d80471c9a111c00b80031c96000400881b905fe192c553801d0dbe004c2e0801b0839007600585c10006011c00881b905fe392c0008cf5016606d430083e11c9a111c00b801d0a3e1b5c97c865b0eb61f2c14b401d808e000400880031c964c9c0dc82ff0076192c5538017083a004c04080471c9a111c01d801b9a2a1242009c41d2666172c0ac40118006011c04a800f045600840238003160e00d402680110036012c00980ea8037002c353804700020074003800f005a00cc0378011006a0134353822b0042006c0188f210b561a52019c00f00161a9c02380350022013411580210002006c757801d806607dc6f9933b03b1006e003802d008e036c00e8013806607dc00d4011800e00d43248011007201cc010804700062c1c0094039801e001c01a804d0456008401c803d049a03c201ec007007201bc023802900220a841158035007a1a540078007005201bc3dc88650f5e21d4324804d01b61f4468e922108fa554c8f4403d801e00441158029006a013402f4039800e003c1158029002200d402686a700420a6401c80db1f7900e60078007002200a401a8649009a1a9c115807301b61a547eb4011801e00f401a8649009a1a9c1158021002100d63538021006a0bdc1158021008e000c5838001006e078412d8039008900d600380cd00e608ac000803703c2096c10881951046383c78b4031801e01343248f368043000c0df80468007011c0108ced03ee025c0014021801e001c01082fb02320c6406980310d56042a018c00f0232008418c80e305f600040a78143019d008602380371a2a003c00380471c9e152c08c80e505f6009401b93a90002033c038814f188602040854015a78638a420d4003801e002c000804727ae4e6c0c6802103f201345c0867880030cb40078003008e000469581f303c6393402e84412c9600d41998069002a0bec08c80cf01ca049a00ac0471a5607d47268447089200ecb25864b00622acc54183af015e123c09b4003800217048bc8007002a000400181c104d2011c993806b1a56078c726844109363e4401280c30ed2051200ac0470002592c78040038002011c01d8d151f22000c00085c1008e4c9c0358d2b03c6))) (q (q (ReplayFast.packedGroup 4 0x240bd80050016004404c818b0005004601f8001000a179c01f8001000a2c1c07f80150036005c003841f002600fc000800902f601dc002800b0dd64fac20086f31dde02a43368010803700fc5838001000a03fc00a841f002600240bd800b01a204ec0168b0b0a02146428f9295049214a40bf819e802f001c009803f000200240bd8077000a002c00a8eeb1fea00a400c86cb0f721254446887b021e12ec03c4013801e005c01f4009800e000401f8005001600240c2911700e6037c1fd8003160e03fc00e808f002a0dac169911104d20522001c003007d00260d2803f000a000400485e68023003c003803f000a0004778910b01a63fea004c0070012027401f8005000200b4039800b160e03fc0cb80ef002a00441509117007e00140008eef00424442008c007007e0014000810f1ee602247754009801e001c01f800500020274005807d078a12249ec928d1a1e110472e804f0682023c00481b504560abc8884009800232f4004400b807e004400d80030016001c002809d0026000407f806101de2c1c00a8073003a02040a94021800e09a47bb8d950c41007600280010315006e008809d000205ec001800f000e2c1c0028001221243bc0ae9111272e443a009c00f01ee0014000808b0bcd00460038001007e0014008801b00e6) (ReplayFast.packedGroup 3 0x460008003000a02b4003400b80560002004c12b00010016000801f000d00060008b15000700fc0008005022e000c01f8001000a05ac00a40038022001c005803f01be000c000800902f600140628f76802302740038013007e0004004817b00ee0014005802d047a100488b85172222001c01f8001001205ec3668497005a000c03b8005272e09a405f80871ef1000e01f80050002179c003803f160e000400280ff002a000c04e800b01be00240bd807700224e5c7788ffb004a006402c87ae802300fc00580050002004488b851722210046003803f160e00040028013001205ec09490ee8007001c01f80010026)) (q (ReplayFast.packedGroup 2 0x1c1b580048003000c0088001000a0104007800c8007001400b80070006002c05c81a8801f000c0058017000a002400780070002029c07280e101f20142008c003000a0004003800f00820054008863d002e004c1b580fd2081005e0398006802b0004017809d01be0004001863d004e3ca2009c05b0001) (ReplayFast.packedGroup 0 0x1e002400892150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41292 : (runProg 6 (evenMask 217) (s41292,get4 s41292 0) p41292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h7 h50 h52 h66 h75 h77 h98 h116 h118
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7225,(R u1 Z3 1)⟩,⟨(R Z1037 u116 116),Z4490,Z7829,(R Z1037 u116 116)⟩,⟨(R u96 Z1649 96),Z5473,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),(R (R Z6470 u52 52) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z3675,(R (R Z7506 u52 52) u116 116),(R u77 (R u65 Z238 65) 77)⟩,⟨(R Z1197 u71 71),Z4740,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R Z1946 u34 34),Z5638,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6665 u52 52) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3884,Z7601,(R (R Z507 u66 66) u73 73)⟩,⟨Z1352,Z4912,Z1352,Z1352⟩,⟨Z2136,Z5837,Z2136,Z2136⟩,⟨Z3043,(R (R Z6833 u52 52) u116 116),Z3043,Z3043⟩⟩,⟨⟨Z777,Z4226,(R (R Z7712 u52 52) u116 116),Z777⟩,⟨Z1507,Z5212,Z1507,Z1507⟩,⟨Z2295,Z6186,Z2295,Z2295⟩,⟨Z3235,Z6974,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7257,(R u1 Z43 1)⟩,⟨Z1089,Z4558,Z7851,Z1089⟩,⟨Z1770,Z5520,Z1770,Z1770⟩,⟨(R u112 Z2481 112),(R Z6514 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z288,Z3741,Z7532,Z288⟩,⟨(R u96 Z1232 96),Z4771,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2006,Z5699,Z2006,Z2006⟩,⟨Z2839,Z6718,Z2839,Z2839⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4030,Z7629,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u75 Z1394 75),Z5056,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u98 Z2180 98),Z5954,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3082,Z6865,Z3082,Z3082⟩⟩,⟨⟨(R u50 Z896 50),Z4290,Z7731,(R u50 Z896 50)⟩,⟨(R u32 Z1534 32),Z5309,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2341 77),Z6350,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7003 u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3578,(R Z7273 u118 118),Z158⟩,⟨Z1122,Z4626,Z1122,Z1122⟩,⟨Z1818,Z5558,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6586,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z3827,Z7548,Z353⟩,⟨(R (R Z1278 u17 17) u57 57),Z4807,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5731,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),Z6756,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u77 Z646 77),Z4094,(R (R Z7661 u52 52) u116 116),(R u77 Z646 77)⟩,⟨(R u32 Z1419 32),Z5095,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,Z6018,Z2226,Z2226⟩,⟨Z3133,Z6903,Z3133,Z3133⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4354,(R Z7787 u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1575 32),Z5385,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),(R Z6384 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,Z7021,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3647,Z7292,(R Z188 u66 66)⟩,⟨(R u7 Z1154 7),Z4690,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5597,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u50 Z2747 50),Z6624,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,Z7565,(R u1 Z414 1)⟩,⟨Z1329,Z4868,Z1329,Z1329⟩,⟨(R u112 Z2076 112),Z5809,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),Z6802,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z692 u13 13),Z4162,(R Z7679 u118 118),(R Z692 u13 13)⟩,⟨(R u96 Z1457 96),Z5157,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z6070,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,Z6950,Z3157,Z3157⟩⟩,⟨⟨Z988,Z4418,(R Z7808 u118 118),Z988⟩,⟨(R u96 Z1607 96),Z5429,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R (R Z6428 u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,Z7206,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7231,(R u1 Z9 1)⟩,⟨(R Z1041 u116 116),Z4506,(R (R (R Z7835 u52 52) u116 116) u118 118),(R Z1041 u116 116)⟩,⟨(R u96 Z1653 96),Z5483,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),Z6478,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z261,Z3703,Z7510,Z261⟩,⟨Z1201,Z4754,Z1201,Z1201⟩,⟨(R u98 Z1957 98),Z5652,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2822,(R Z6676 u118 118),Z2822,Z2822⟩⟩,⟨⟨(R u75 Z544 75),Z3978,(R (R Z7612 u52 52) u116 116),(R u75 Z544 75)⟩,⟨Z1356,Z4921,Z1356,Z1356⟩,⟨(R u98 Z2164 98),Z5856,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3047,Z6849,Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4242,(R (R (R Z7718 u52 52) u116 116) u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u77 Z1511 77),Z5218,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R Z2319 u13 13),Z6204,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3251,Z6978,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,Z7261,(R u1 Z92 1)⟩,⟨Z1094,Z4578,Z1094,Z1094⟩,⟨(R (R Z1789 u33 33) u51 51),Z5529,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6525,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3760,Z7536,(R Z295 u66 66)⟩,⟨(R u96 Z1241 96),Z4778,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2017,Z5705,Z2017,Z2017⟩,⟨(R Z2866 u52 52),Z6724,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z586 u11 11),Z4046,(R (R Z7637 u52 52) u116 116),(R Z586 u11 11)⟩,⟨(R u75 Z1398 75),Z5063,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R Z3100 u116 116),(R (R (R Z6869 u52 52) u116 116) u118 118),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u50 Z901 50),Z4306,Z7773,(R u50 Z901 50)⟩,⟨(R u96 Z1548 96),Z5322,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z6365,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,Z7007,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3596,Z7277,Z162⟩,⟨Z1129,Z4642,Z1129,Z1129⟩,⟨(R u98 Z1846 98),Z5563,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u7 Z359 7),Z3831,(R (R (R Z7552 u52 52) u116 116) u118 118),(R u7 Z359 7)⟩,⟨(R Z1301 u73 73),Z4816,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u48 Z2047 48),Z5742,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z6760,Z2946,Z2946⟩⟩,⟨⟨(R u77 Z653 77),Z4110,Z7665,(R u77 Z653 77)⟩,⟨(R u32 Z1426 32),Z5106,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2231 75),Z6034,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3141,Z6908,Z3141,Z3141⟩⟩,⟨⟨Z967,Z4370,Z7792,Z967⟩,⟨(R u32 Z1579 32),Z5392,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),Z6393,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3351,(R (R Z7025 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3654,Z7493,(R Z193 u66 66)⟩,⟨(R u7 Z1164 7),Z4706,(R u7 Z1164 7),(R u7 Z1164 7)⟩,⟨Z1901,Z5617,Z1901,Z1901⟩,⟨(R u50 Z2751 50),(R Z6633 u118 118),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z460,Z3870,Z7576,Z460⟩,⟨Z1336,Z4877,Z1336,Z1336⟩,⟨(R (R Z2104 u33 33) u57 57),Z5822,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2998 u114 114),Z6806,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u77 Z702 77),Z4178,Z7685,(R u77 Z702 77)⟩,⟨Z1477,Z5164,Z1477,Z1477⟩,⟨(R u48 Z2261 48),(R (R Z6078 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,(R Z6954 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z992,Z4434,Z7813,Z992⟩,⟨(R u32 Z1628 32),Z5435,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),Z6436,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,(R Z7210 u118 118),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z7235,(R u65 Z26 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4522,(R (R Z7840 u52 52) u116 116),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1657 96),Z5489,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z6488,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z268,Z3710,Z7515,Z268⟩,⟨(R u32 Z1210 32),Z4760,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1974 u118 118),Z5671,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2831,Z6692,Z2831,Z2831⟩⟩,⟨⟨(R u75 Z548 75),Z3994,(R (R Z7619 u52 52) u116 116),(R u75 Z548 75)⟩,⟨Z1360,Z4926,Z1360,Z1360⟩,⟨Z2168,Z5865,Z2168,Z2168⟩,⟨Z3051,Z6853,Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4258,(R (R Z7722 u52 52) u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1520 32),Z5229,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,(R (R Z6210 u52 52) u116 116),Z2333,Z2333⟩,⟨Z3260,(R (R Z6986 u52 52) u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3559,Z7265,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1101,Z4594,Z1101,Z1101⟩,⟨Z1798,Z5537,Z1798,Z1798⟩,⟨(R u113 Z2514 113),Z6569,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u7 Z308 7),Z3810,(R (R Z7540 u52 52) u116 116),(R u7 Z308 7)⟩,⟨(R u96 Z1247 96),Z4784,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2026 u71 71),Z5718,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨(R (R Z2892 u116 116) u118 118),Z6728,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R u75 Z593 75),Z4062,Z7641,(R u75 Z593 75)⟩,⟨(R u75 Z1402 75),Z5072,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2203,Z5994,Z2203,Z2203⟩,⟨Z3105,(R (R Z6873 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z920,Z4322,Z7779,Z920⟩,⟨(R u96 Z1558 96),Z5339,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6374,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3322,(R Z7011 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z173,Z3616,(R (R Z7281 u52 52) u116 116),Z173⟩,⟨(R Z1143 u118 118),Z4658,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u98 Z1857 98),Z5573,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2719 113),Z6603,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z391,Z3855,(R (R Z7556 u52 52) u116 116),Z391⟩,⟨(R Z1306 u73 73),Z4829,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u112 Z2061 112),Z5749,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2964 50),Z6793,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u77 Z660 77),Z4126,Z7670,(R u77 Z660 77)⟩,⟨(R u96 Z1440 96),Z5118,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2235 75),Z6048,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3147,(R Z6912 u118 118),Z3147,Z3147⟩⟩,⟨⟨Z972,Z4386,(R (R Z7797 u52 52) u116 116),Z972⟩,⟨(R u96 Z1599 96),Z5417,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3375,(R Z7029 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3661,Z7497,(R u1 Z201 1)⟩,⟨Z1178,Z4722,Z1178,Z1178⟩,⟨Z1912,Z5624,Z1912,Z1912⟩,⟨(R Z2758 u53 53),Z6648,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z478,Z3876,(R Z7583 u118 118),Z478⟩,⟨Z1341,Z4897,Z1341,Z1341⟩,⟨Z2110,Z5827,Z2110,Z2110⟩,⟨Z3009,(R Z6813 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u77 Z706 77),Z4194,(R Z7700 u118 118),(R u77 Z706 77)⟩,⟨Z1497,Z5189,Z1497,Z1497⟩,⟨(R u112 Z2275 112),Z6088,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3206 u118 118),Z6958,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z1015 u52 52),Z4450,(R (R Z7819 u52 52) u116 116),(R Z1015 u52 52)⟩,⟨(R u32 Z1639 32),Z5442,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2433 112),Z6450,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3439,Z7214,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3512,(R (R Z7242 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z1071,Z4538,(R Z7844 u118 118),Z1071⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5505,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2477 112),Z6508,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z277,Z3733,Z7519,Z277⟩,⟨(R u32 Z1218 32),Z4767,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u7 Z1992 7),Z5684,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2835,Z6708,Z2835,Z2835⟩⟩,⟨⟨(R u75 Z558 75),Z4010,(R Z7623 u118 118),(R u75 Z558 75)⟩,⟨(R Z1383 u11 11),Z4945,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u98 Z2176 98),Z5872,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3075,(R Z6858 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4274,(R Z7726 u118 118),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1530 32),Z5241,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u77 Z2337 77),Z6224,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6990,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3566,Z7269,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1114,Z4610,Z1114,Z1114⟩,⟨(R Z1813 u97 97),Z5541,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R Z6580 u52 52) u116 116),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨(R u7 Z321 7),Z3823,Z7544,(R u7 Z321 7)⟩,⟨Z1260,Z4799,Z1260,Z1260⟩,⟨Z2030,Z5724,Z2030,Z2030⟩,⟨(R u113 Z2928 113),Z6751,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 Z600 75),Z4078,Z7656,(R u75 Z600 75)⟩,⟨Z1408,Z5088,Z1408,Z1408⟩,⟨(R u75 Z2219 75),Z6003,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3121,Z6880,Z3121,Z3121⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4338,(R (R Z7783 u52 52) u116 116),(R (R Z934 u66 66) u114 114)⟩,⟨Z1570,Z5365,Z1570,Z1570⟩,⟨(R u48 Z2364 48),(R (R Z6379 u52 52) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3327,(R (R Z7016 u52 52) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z184,Z3620,Z7287,Z184⟩,⟨(R Z1147 u118 118),Z4674,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1873,Z5582,Z1873,Z1873⟩,⟨(R u113 Z2726 113),Z6614,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z401 u71 71),Z3860,Z7561,(R Z401 u71 71)⟩,⟨Z1315,Z4848,Z1315,Z1315⟩,⟨(R u112 Z2070 112),Z5794,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z6798,Z2984,Z2984⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4146,(R (R Z7675 u52 52) u116 116),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1450 96),Z5137,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6056,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3153,Z6916,Z3153,Z3153⟩⟩,⟨⟨Z983,Z4402,(R (R Z7804 u52 52) u116 116),Z983⟩,⟨(R u96 Z1603 96),Z5423,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),Z6418,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3385,Z7036,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3668,Z7501,(R u77 (R u65 Z225 65) 77)⟩,⟨Z1189,Z4734,Z1189,Z1189⟩,⟨(R Z1922 u97 97),Z5630,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2797,(R (R Z6658 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z498,Z3880,Z7597,Z498⟩,⟨Z1348,Z4906,Z1348,Z1348⟩,⟨(R (R Z2131 u73 73) u97 97),Z5831,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3031,(R (R Z6823 u52 52) u116 116),Z3031,Z3031⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4210,(R (R Z7706 u52 52) u116 116),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u77 Z1502 77),Z5198,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2285 112),Z6096,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,(R Z6966 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z1023,Z4466,(R Z7823 u118 118),Z1023⟩,⟨(R u96 Z1645 96),Z5457,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z6462,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,(R (R Z7221 u52 52) u116 116),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7227,(R u1 Z4 1)⟩,⟨(R Z1038 u116 116),Z4494,Z7830,(R Z1038 u116 116)⟩,⟨(R u96 Z1650 96),Z5480,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2459 48),(R (R Z6471 u52 52) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u65 Z239 65),Z3677,(R Z7507 u118 118),(R u65 Z239 65)⟩,⟨(R Z1198 u71 71),Z4743,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R Z1950 u34 34),Z5642,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2815,(R (R Z6667 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3885,(R (R Z7606 u52 52) u116 116),(R (R Z509 u66 66) u73 73)⟩,⟨Z1353,Z4913,Z1353,Z1353⟩,⟨Z2146,Z5849,Z2146,Z2146⟩,⟨Z3044,(R Z6834 u118 118),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4230,(R Z7713 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u77 Z1508 77),Z5213,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2306,Z6188,Z2306,Z2306⟩,⟨Z3236,Z6975,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z7258,Z88⟩,⟨Z1090,Z4566,Z7852,Z1090⟩,⟨(R (R Z1786 u33 33) u51 51),Z5521,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6516 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z289,Z3756,(R (R Z7533 u52 52) u116 116),Z289⟩,⟨(R u96 Z1235 96),Z4773,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2009,Z5700,Z2009,Z2009⟩,⟨(R Z2862 u52 52),Z6719,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4034,Z7631,(R u75 (R Z564 u73 73) 75)⟩,⟨Z1395,Z5057,Z1395,Z1395⟩,⟨Z2181,Z5956,Z2181,Z2181⟩,⟨Z3088,Z6866,Z3088,Z3088⟩⟩,⟨⟨Z897,Z4294,Z7769,Z897⟩,⟨(R u32 Z1535 32),Z5312,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,Z6353,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7004 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3589,Z7274,Z159⟩,⟨Z1124,Z4630,Z1124,Z1124⟩,⟨(R Z1843 u52 52),Z5560,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2613 113),Z6588,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u7 Z354 7),Z3828,Z7549,(R u7 Z354 7)⟩,⟨(R (R Z1279 u17 17) u57 57),Z4808,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z5733,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2937 113),Z6757,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u77 Z647 77),Z4098,(R Z7662 u118 118),(R u77 Z647 77)⟩,⟨(R u32 Z1420 32),Z5096,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2228 75),Z6020,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3134,Z6904,Z3134,Z3134⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4358,(R Z7788 u118 118),(R (R Z959 u17 17) u51 51)⟩,⟨(R u32 Z1576 32),Z5389,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),Z6388,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,(R (R (R Z7022 u52 52) u116 116) u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3649,Z7489,(R Z189 u66 66)⟩,⟨Z1159,Z4694,Z1159,Z1159⟩,⟨(R (R Z1897 u33 33) u53 53),Z5599,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2748,Z6628,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z415 1),Z3866,Z7566,(R u1 Z415 1)⟩,⟨Z1330,Z4870,Z1330,Z1330⟩,⟨Z2079,Z5813,Z2079,Z2079⟩,⟨(R Z2994 u114 114),Z6803,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z694 u13 13),Z4166,(R Z7680 u118 118),(R Z694 u13 13)⟩,⟨(R u96 Z1458 96),Z5158,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6073,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,Z6951,Z3158,Z3158⟩⟩,⟨⟨Z989,Z4422,(R Z7809 u118 118),Z989⟩,⟨(R u96 Z1608 96),Z5430,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R Z6432 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,Z7207,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R (R Z7232 u52 52) u116 116),(R u1 Z12 1)⟩,⟨Z1042,Z4510,(R (R (R Z7836 u52 52) u116 116) u118 118),Z1042⟩,⟨(R u96 Z1654 96),Z5484,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2469 48),Z6480,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z262,Z3704,Z7511,Z262⟩,⟨(R u32 Z1203 32),Z4755,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1959,Z5658,Z1959,Z1959⟩,⟨Z2823,(R Z6680 u118 118),Z2823,Z2823⟩⟩,⟨⟨(R u75 Z545 75),Z3982,(R Z7613 u118 118),(R u75 Z545 75)⟩,⟨Z1357,Z4922,Z1357,Z1357⟩,⟨Z2165,Z5859,Z2165,Z2165⟩,⟨Z3048,(R (R Z6850 u52 52) u116 116),Z3048,Z3048⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4246,(R (R Z7719 u52 52) u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u77 Z1512 77),Z5220,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2327,Z6206,Z2327,Z2327⟩,⟨Z3252,Z6979,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3533,Z7262,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1095,Z4582,Z1095,Z1095⟩,⟨(R (R Z1791 u33 33) u51 51),Z5531,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z6526,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3762,Z7537,(R Z296 u66 66)⟩,⟨(R u96 Z1242 96),Z4779,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2020,Z5706,Z2020,Z2020⟩,⟨Z2876,(R (R Z6725 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R Z588 u11 11),Z4050,(R Z7638 u118 118),(R Z588 u11 11)⟩,⟨Z1399,Z5065,Z1399,Z1399⟩,⟨Z2191,Z5978,Z2191,Z2191⟩,⟨Z3101,(R (R Z6870 u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u50 Z902 50),Z4310,Z7774,(R u50 Z902 50)⟩,⟨(R u96 Z1549 96),Z5326,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),Z6366,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3319,Z7008,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z163,Z3613,(R (R (R Z7278 u52 52) u116 116) u118 118),Z163⟩,⟨Z1133,Z4646,Z1133,Z1133⟩,⟨(R u98 Z1848 98),Z5564,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2617 113),Z6600,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u7 Z360 7),Z3832,(R (R Z7553 u52 52) u116 116),(R u7 Z360 7)⟩,⟨Z1302,Z4817,Z1302,Z1302⟩,⟨(R u48 Z2048 48),Z5743,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z6761,Z2958,Z2958⟩⟩,⟨⟨(R u77 Z654 77),Z4114,(R (R Z7667 u52 52) u116 116),(R u77 Z654 77)⟩,⟨(R u32 Z1430 32),Z5107,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,Z6035,Z2232,Z2232⟩,⟨Z3143,Z6909,Z3143,Z3143⟩⟩,⟨⟨Z968,Z4374,Z7793,Z968⟩,⟨(R u32 Z1580 32),Z5396,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),Z6394,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3352,(R (R Z7026 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z194,Z3656,Z7494,Z194⟩,⟨(R u7 Z1165 7),Z4710,(R u7 Z1165 7),(R u7 Z1165 7)⟩,⟨Z1905,Z5618,Z1905,Z1905⟩,⟨(R u50 Z2752 50),(R Z6636 u118 118),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z471,Z3873,Z7579,Z471⟩,⟨Z1337,Z4878,Z1337,Z1337⟩,⟨(R (R Z2107 u33 33) u57 57),Z5824,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2999,Z6807,Z2999,Z2999⟩⟩,⟨⟨(R u77 Z703 77),Z4182,Z7697,(R u77 Z703 77)⟩,⟨Z1484,Z5167,Z1484,Z1484⟩,⟨(R u112 Z2269 112),(R (R Z6080 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3184,Z6955,Z3184,Z3184⟩⟩,⟨⟨Z1001,Z4438,Z7814,Z1001⟩,⟨(R u32 Z1630 32),Z5436,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2430 112),Z6440,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,Z7211,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,Z7239,(R u65 Z29 65)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4526,(R (R Z7841 u52 52) u116 116),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u96 Z1658 96),Z5493,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z6498,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z270,Z3716,(R (R Z7516 u52 52) u116 116),Z270⟩,⟨(R u32 Z1212 32),Z4761,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,Z5679,Z1977,Z1977⟩,⟨Z2832,Z6696,Z2832,Z2832⟩⟩,⟨⟨(R u75 Z555 75),Z3998,(R (R Z7620 u52 52) u116 116),(R u75 Z555 75)⟩,⟨Z1371,Z4927,Z1371,Z1371⟩,⟨(R u98 Z2170 98),Z5868,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3052,Z6854,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4262,(R Z7723 u118 118),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1521 32),Z5236,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u77 Z2334 77),(R (R Z6212 u52 52) u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3261,(R Z6987 u118 118),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3560,(R (R Z7266 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z1102,Z4598,Z1102,Z1102⟩,⟨Z1800,Z5538,Z1800,Z1800⟩,⟨(R u113 Z2515 113),Z6570,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u7 Z309 7),Z3820,(R Z7541 u118 118),(R u7 Z309 7)⟩,⟨Z1250,Z4785,Z1250,Z1250⟩,⟨(R Z2027 u71 71),Z5720,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u113 Z2921 113),Z6729,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z594 75),Z4066,Z7652,(R u75 Z594 75)⟩,⟨(R u75 Z1403 75),Z5079,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2212 u11 11),Z5998,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3108,(R Z6875 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z931 u114 114),Z4326,Z7780,(R Z931 u114 114)⟩,⟨(R u96 Z1559 96),Z5351,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z6376,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3323,Z7012,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z174,Z3617,(R (R Z7282 u52 52) u116 116),Z174⟩,⟨(R Z1144 u118 118),Z4662,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u98 Z1859 98),Z5574,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2720 113),(R (R Z6606 u52 52) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,Z3856,(R Z7558 u118 118),Z395⟩,⟨Z1307,Z4830,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z5785,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z6794,Z2965,Z2965⟩⟩,⟨⟨(R u77 Z664 77),Z4130,Z7671,(R u77 Z664 77)⟩,⟨(R u96 Z1444 96),Z5119,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z6050,Z2236,Z2236⟩,⟨Z3150,Z6913,Z3150,Z3150⟩⟩,⟨⟨Z979,Z4390,Z7799,Z979⟩,⟨(R u96 Z1600 96),Z5418,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z6406,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3378,(R Z7030 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3663,Z7498,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1181,Z4726,Z1181,Z1181⟩,⟨(R Z1918 u97 97),Z5625,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2787,Z6652,Z2787,Z2787⟩⟩,⟨⟨Z483,Z3877,Z7584,Z483⟩,⟨Z1342,Z4900,Z1342,Z1342⟩,⟨Z2112,Z5828,Z2112,Z2112⟩,⟨Z3018,Z6814,Z3018,Z3018⟩⟩,⟨⟨Z723,Z4198,Z7701,Z723⟩,⟨(R u77 Z1498 77),Z5192,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2279 112),Z6090,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,Z6960,Z3207,Z3207⟩⟩,⟨⟨Z1016,Z4454,(R (R Z7820 u52 52) u116 116),Z1016⟩,⟨(R u32 Z1642 32),Z5446,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6452,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3451,Z7215,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3515,(R Z7243 u118 118),(R u1 Z38 1)⟩,⟨Z1076,Z4542,(R Z7845 u118 118),Z1076⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5508,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2478 112),(R (R Z6509 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z282,Z3735,Z7520,Z282⟩,⟨(R u32 Z1219 32),Z4768,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u7 Z1993 7),Z5686,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2836,Z6712,Z2836,Z2836⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4014,(R Z7624 u118 118),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1388,Z4971,Z1388,Z1388⟩,⟨(R u98 Z2177 98),Z5907,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z3077 u52 52),Z6860,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z883,Z4278,Z7727,Z883⟩,⟨(R u32 Z1531 32),Z5277,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z6226,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6991,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z7270,(R u65 Z130 65)⟩,⟨Z1116,Z4614,Z1116,Z1116⟩,⟨(R Z1814 u97 97),Z5552,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6581 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R u7 Z322 7),Z3824,Z7545,(R u7 Z322 7)⟩,⟨Z1266,Z4802,Z1266,Z1266⟩,⟨(R u48 Z2032 48),Z5725,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),Z6752,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z601 75),Z4082,Z7657,(R u75 Z601 75)⟩,⟨Z1413,Z5091,Z1413,Z1413⟩,⟨Z2223,(R (R Z6006 u52 52) u116 116),Z2223,Z2223⟩,⟨(R (R Z3126 u53 53) u57 57),Z6881,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z936,Z4342,(R (R Z7784 u52 52) u116 116),Z936⟩,⟨Z1572,Z5372,Z1572,Z1572⟩,⟨(R u112 Z2375 112),(R (R Z6380 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3328,(R Z7017 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z185,Z3642,Z7288,Z185⟩,⟨Z1148,Z4678,Z1148,Z1148⟩,⟨Z1886,Z5583,Z1886,Z1886⟩,⟨(R Z2731 u118 118),Z6616,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z403 u71 71),Z3861,Z7562,(R Z403 u71 71)⟩,⟨Z1316,Z4850,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z5797,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,Z6799,Z2985,Z2985⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4150,(R (R Z7676 u52 52) u116 116),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1451 96),Z5139,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6058,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3154,Z6946,Z3154,Z3154⟩⟩,⟨⟨Z984,Z4406,(R (R Z7805 u52 52) u116 116),Z984⟩,⟨(R u96 Z1604 96),Z5424,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),Z6422,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3388,Z7202,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3670,Z7503,(R u65 Z226 65)⟩,⟨Z1192,Z4735,Z1192,Z1192⟩,⟨(R Z1923 u97 97),Z5631,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2807,(R (R Z6660 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z501,Z3881,Z7598,Z501⟩,⟨Z1349,Z4907,Z1349,Z1349⟩,⟨(R (R Z2133 u73 73) u97 97),Z5833,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3032,Z6825,Z3032,Z3032⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4214,(R Z7707 u118 118),(R u77 (R u75 Z763 75) 77)⟩,⟨Z1503,Z5200,Z1503,Z1503⟩,⟨(R u112 Z2286 112),Z6100,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,Z6967,Z3222,Z3222⟩⟩,⟨⟨Z1027,Z4474,(R Z7825 u118 118),Z1027⟩,⟨(R u96 Z1646 96),Z5458,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2453,Z6466,Z2453,Z2453⟩,⟨Z3458,(R Z7222 u118 118),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z7229,(R u1 Z5 1)⟩,⟨(R Z1039 u116 116),Z4498,(R (R (R Z7833 u52 52) u116 116) u118 118),(R Z1039 u116 116)⟩,⟨(R u96 Z1651 96),Z5481,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2460 48),(R (R Z6472 u52 52) u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z247,Z3699,Z7508,Z247⟩,⟨(R Z1199 u71 71),Z4751,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u98 Z1951 98),Z5646,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2816,(R (R Z6668 u52 52) u116 116),Z2816,Z2816⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3886,(R Z7607 u118 118),(R (R Z510 u66 66) u73 73)⟩,⟨Z1354,Z4915,Z1354,Z1354⟩,⟨Z2159,Z5852,Z2159,Z2159⟩,⟨Z3045,Z6835,Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4234,Z7714,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u77 Z1509 77),Z5214,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2312,Z6198,Z2312,Z2312⟩,⟨Z3248,(R (R Z6976 u52 52) u116 116),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3525,(R (R Z7259 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1091,Z4570,Z1091,Z1091⟩,⟨(R Z1787 u33 33),Z5524,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2483 112),Z6520,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z293,Z3758,(R Z7534 u118 118),Z293⟩,⟨(R u96 Z1236 96),Z4775,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2014,Z5701,Z2014,Z2014⟩,⟨Z2864,Z6720,Z2864,Z2864⟩⟩,⟨⟨Z565,Z4038,Z7634,Z565⟩,⟨(R u75 Z1396 75),Z5058,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u98 Z2182 98),Z5962,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3094,Z6867,Z3094,Z3094⟩⟩,⟨⟨(R u50 Z898 50),Z4298,(R (R Z7770 u52 52) u116 116),(R u50 Z898 50)⟩,⟨(R u96 Z1546 96),Z5318,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,Z6354,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7005,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3591,Z7275,Z160⟩,⟨Z1126,Z4634,Z1126,Z1126⟩,⟨(R (R Z1844 u34 34) u52 52),Z5561,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2614 113),Z6590,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u7 Z356 7),Z3829,Z7550,(R u7 Z356 7)⟩,⟨(R (R Z1280 u17 17) u57 57),Z4812,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z5738,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2939 113),(R (R Z6758 u52 52) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u77 Z648 77),Z4102,Z7663,(R u77 Z648 77)⟩,⟨(R u32 Z1424 32),Z5097,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,Z6022,Z2229,Z2229⟩,⟨Z3135,Z6905,Z3135,Z3135⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4362,(R Z7789 u118 118),(R (R Z960 u17 17) u51 51)⟩,⟨(R u32 Z1577 32),Z5390,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),Z6390,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,(R (R Z7023 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3651,Z7490,(R Z190 u66 66)⟩,⟨(R u7 Z1160 7),Z4698,(R u7 Z1160 7),(R u7 Z1160 7)⟩,⟨Z1899,Z5600,Z1899,Z1899⟩,⟨Z2749,(R (R Z6630 u52 52) u116 116),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z426 1),Z3868,Z7567,(R u1 Z426 1)⟩,⟨Z1333,Z4871,Z1333,Z1333⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨(R Z2996 u114 114),Z6804,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z695 u13 13),Z4170,Z7682,(R Z695 u13 13)⟩,⟨Z1463,Z5159,Z1463,Z1463⟩,⟨(R u48 Z2259 48),Z6074,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,Z6952,Z3163,Z3163⟩⟩,⟨⟨Z990,Z4426,(R Z7810 u118 118),Z990⟩,⟨Z1624,Z5432,Z1624,Z1624⟩,⟨(R u48 Z2411 48),Z6433,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3417,Z7208,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3501,(R Z7233 u118 118),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1044,Z4514,(R (R Z7837 u52 52) u116 116),Z1044⟩,⟨(R u96 Z1655 96),Z5486,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),Z6484,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z263,Z3706,Z7513,Z263⟩,⟨(R u32 Z1206 32),Z4757,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u98 Z1963 98),Z5661,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2827,(R Z6684 u118 118),Z2827,Z2827⟩⟩,⟨⟨(R u75 Z546 75),Z3986,Z7614,(R u75 Z546 75)⟩,⟨Z1358,Z4923,Z1358,Z1358⟩,⟨Z2166,Z5862,Z2166,Z2166⟩,⟨Z3049,(R Z6851 u118 118),Z3049,Z3049⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4250,(R (R Z7720 u52 52) u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1514,Z5222,Z1514,Z1514⟩,⟨(R u77 Z2328 77),Z6208,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3254,Z6980,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3555,Z7263,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1096,Z4586,Z1096,Z1096⟩,⟨Z1796,Z5533,Z1796,Z1796⟩,⟨(R u113 Z2511 113),Z6528,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3763,Z7538,(R Z298 u66 66)⟩,⟨(R u96 Z1244 96),Z4780,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2024,Z5707,Z2024,Z2024⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z6726 u118 118),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨(R Z590 u11 11),Z4054,Z7639,(R Z590 u11 11)⟩,⟨(R u75 Z1400 75),Z5067,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2200,Z5982,Z2200,Z2200⟩,⟨(R Z3103 u116 116),(R (R Z6871 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u50 Z903 50),Z4314,(R (R Z7776 u52 52) u116 116),(R u50 Z903 50)⟩,⟨(R u96 Z1556 96),Z5332,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z6368,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,Z7009,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z164,Z3614,(R (R Z7279 u52 52) u116 116),Z164⟩,⟨Z1138,Z4650,Z1138,Z1138⟩,⟨Z1851,Z5565,Z1851,Z1851⟩,⟨(R Z2626 u116 116),Z6601,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z372,Z3852,(R (R Z7554 u52 52) u116 116),Z372⟩,⟨(R Z1304 u73 73),Z4818,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2050 48),Z5746,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,Z6762,Z2959,Z2959⟩⟩,⟨⟨(R u77 Z658 77),Z4118,(R Z7668 u118 118),(R u77 Z658 77)⟩,⟨(R u32 Z1431 32),Z5109,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2233 75),Z6045,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3144,Z6910,Z3144,Z3144⟩⟩,⟨⟨Z970,Z4378,Z7794,Z970⟩,⟨(R u32 Z1581 32),Z5398,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),Z6396,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,(R Z7027 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3658,(R (R Z7495 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1167 7),Z4714,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z1906,Z5619,Z1906,Z1906⟩,⟨(R u50 Z2753 50),Z6638,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z472,Z3874,Z7581,Z472⟩,⟨Z1338,Z4880,Z1338,Z1338⟩,⟨(R (R Z2108 u33 33) u57 57),Z5825,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3005,Z6809,Z3005,Z3005⟩⟩,⟨⟨(R u77 Z704 77),Z4186,Z7698,(R u77 Z704 77)⟩,⟨(R Z1489 u13 13),Z5171,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2273 112),(R Z6081 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3190,Z6956,Z3190,Z3190⟩⟩,⟨⟨Z1010,Z4442,Z7817,Z1010⟩,⟨(R u32 Z1634 32),Z5437,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2431 112),Z6442,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,Z7212,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3509,Z7240,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4530,(R (R Z7842 u52 52) u116 116),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u98 Z1749 98),Z5498,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2475 112),Z6500,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z275,Z3719,(R Z7517 u118 118),Z275⟩,⟨(R u32 Z1215 32),Z4762,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1989,Z5681,Z1989,Z1989⟩,⟨Z2833,Z6700,Z2833,Z2833⟩⟩,⟨⟨(R u75 Z556 75),Z4002,(R (R Z7621 u52 52) u116 116),(R u75 Z556 75)⟩,⟨Z1375,Z4929,Z1375,Z1375⟩,⟨(R u98 Z2171 98),Z5870,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3073 u52 52),Z6855,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4266,(R Z7724 u118 118),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1522 32),Z5237,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,(R Z6216 u118 118),Z2335,Z2335⟩,⟨Z3262,Z6988,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,(R Z7267 u118 118),(R u65 Z118 65)⟩,⟨Z1104,Z4602,Z1104,Z1104⟩,⟨Z1810,Z5539,Z1810,Z1810⟩,⟨(R u113 Z2517 113),Z6574,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u7 Z310 7),Z3821,Z7542,(R u7 Z310 7)⟩,⟨Z1254,Z4790,Z1254,Z1254⟩,⟨(R Z2028 u71 71),Z5721,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R u113 Z2924 113),Z6730,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z595 75),Z4070,(R (R Z7654 u52 52) u116 116),(R u75 Z595 75)⟩,⟨(R u75 Z1405 75),Z5080,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2214 u11 11),Z6001,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3109,(R Z6876 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4330,Z7781,(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1560 96),Z5362,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R (R Z6377 u52 52) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3325,Z7014,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z176,Z3618,(R Z7284 u118 118),Z176⟩,⟨(R Z1145 u118 118),Z4666,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1869 u116 116),Z5575,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2724 113),(R (R Z6608 u52 52) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z398,Z3857,(R Z7559 u118 118),Z398⟩,⟨Z1309,Z4833,Z1309,Z1309⟩,⟨(R u112 Z2065 112),Z5788,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2973,Z6795,Z2973,Z2973⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4134,(R (R (R Z7673 u52 52) u116 116) u118 118),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1445 96),Z5122,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨Z3151,Z6914,Z3151,Z3151⟩⟩,⟨⟨Z980,Z4394,Z7802,Z980⟩,⟨(R u96 Z1601 96),Z5420,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),Z6414,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3382,Z7031,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3665,Z7499,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1185,Z4730,Z1185,Z1185⟩,⟨(R Z1919 u97 97),Z5626,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2795,(R (R (R Z6654 u52 52) u116 116) u118 118),Z2795,Z2795⟩⟩,⟨⟨Z484,Z3878,Z7585,Z484⟩,⟨Z1343,Z4903,Z1343,Z1343⟩,⟨Z2115,Z5829,Z2115,Z2115⟩,⟨(R (R Z3023 u51 51) u57 57),Z6820,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z4202,Z7702,Z724⟩,⟨Z1499,Z5194,Z1499,Z1499⟩,⟨(R u112 Z2280 112),Z6092,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3208 u118 118),Z6963,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1017,Z4458,(R (R Z7821 u52 52) u116 116),Z1017⟩,⟨(R u96 Z1643 96),Z5453,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6458,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,Z7216,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3519,Z7244,(R u1 Z40 1)⟩,⟨Z1077,Z4546,(R Z7847 u118 118),Z1077⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5512,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2479 112),(R (R Z6510 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z283,Z3737,Z7521,Z283⟩,⟨(R u32 Z1221 32),Z4769,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u7 Z1996 7),Z5692,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2837,Z6714,Z2837,Z2837⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4018,(R Z7625 u118 118),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u75 Z1389 75),Z5001,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2178,(R (R Z5930 u52 52) u116 116),Z2178,Z2178⟩,⟨(R Z3078 u52 52),(R (R Z6863 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z894,Z4282,Z7728,Z894⟩,⟨(R u32 Z1532 32),Z5289,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2339 77),Z6232,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7001,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z7271,Z141⟩,⟨Z1119,Z4618,Z1119,Z1119⟩,⟨(R Z1815 u97 97),Z5555,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6582 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨(R u7 Z323 7),Z3825,(R (R Z7546 u52 52) u116 116),(R u7 Z323 7)⟩,⟨(R Z1275 u17 17),Z4804,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u48 Z2035 48),Z5727,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),Z6753,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z607,Z4086,Z7658,Z607⟩,⟨(R u32 Z1414 32),Z5093,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2224 75),(R (R Z6008 u52 52) u116 116),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6882,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z941,Z4346,(R (R Z7785 u52 52) u116 116),Z941⟩,⟨(R u32 Z1573 32),Z5382,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R Z6381 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3331,Z7018,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z186,Z3644,Z7290,Z186⟩,⟨Z1149,Z4682,Z1149,Z1149⟩,⟨(R Z1893 u33 33),Z5585,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u50 Z2745 50),Z6618,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R Z404 u71 71),Z3862,Z7563,(R Z404 u71 71)⟩,⟨Z1317,Z4851,Z1317,Z1317⟩,⟨(R u112 Z2073 112),Z5801,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,(R (R Z6800 u52 52) u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4154,(R (R Z7677 u52 52) u116 116),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1452 96),Z5140,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6065,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3155,Z6947,Z3155,Z3155⟩⟩,⟨⟨Z985,Z4410,(R (R Z7806 u52 52) u116 116),Z985⟩,⟨(R u96 Z1605 96),Z5425,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),Z6424,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3390,Z7203,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3671,Z7504,(R u65 Z227 65)⟩,⟨(R Z1195 u71 71),Z4736,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z1924,Z5633,Z1924,Z1924⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6662 u52 52) u116 116),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z504,Z3882,(R (R Z7599 u52 52) u116 116),Z504⟩,⟨Z1350,Z4910,Z1350,Z1350⟩,⟨(R (R Z2134 u73 73) u97 97),Z5834,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3035,Z6828,Z3035,Z3035⟩⟩,⟨⟨(R u77 Z766 77),Z4218,Z7708,(R u77 Z766 77)⟩,⟨(R u77 Z1504 77),Z5202,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2287 112),Z6178,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3233,Z6971,Z3233,Z3233⟩⟩,⟨⟨Z1029,Z4478,(R Z7826 u118 118),Z1029⟩,⟨(R u96 Z1647 96),Z5459,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),Z6468,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3460,Z7223,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7230,(R u1 Z8 1)⟩,⟨(R Z1040 u116 116),Z4502,(R (R (R Z7834 u52 52) u116 116) u118 118),(R Z1040 u116 116)⟩,⟨(R u96 Z1652 96),Z5482,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2464 48),(R Z6476 u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z259,Z3701,Z7509,Z259⟩,⟨(R Z1200 u71 71),Z4752,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u98 Z1955 98),Z5649,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2821,(R (R Z6672 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u75 Z543 75),Z3974,Z7608,(R u75 Z543 75)⟩,⟨Z1355,Z4916,Z1355,Z1355⟩,⟨(R Z2162 u34 34),Z5855,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3046,Z6836,Z3046,Z3046⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4238,Z7715,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1510,Z5216,Z1510,Z1510⟩,⟨(R Z2318 u13 13),Z6202,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3249,(R Z6977 u118 118),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,(R Z7260 u118 118),(R u1 Z91 1)⟩,⟨Z1093,Z4574,Z1093,Z1093⟩,⟨(R (R Z1788 u33 33) u51 51),Z5526,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6524,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3759,Z7535,(R Z294 u66 66)⟩,⟨(R u96 Z1238 96),Z4777,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2015,Z5704,Z2015,Z2015⟩,⟨(R Z2865 u52 52),Z6722,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z579,Z4042,Z7636,Z579⟩,⟨Z1397,Z5059,Z1397,Z1397⟩,⟨Z2185,Z5964,Z2185,Z2185⟩,⟨(R Z3099 u116 116),Z6868,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u50 Z899 50),Z4302,(R Z7771 u118 118),(R u50 Z899 50)⟩,⟨(R u96 Z1547 96),Z5319,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6356,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7006,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3595,Z7276,Z161⟩,⟨Z1127,Z4638,Z1127,Z1127⟩,⟨(R u98 Z1845 98),Z5562,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2615 113),Z6592,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u7 Z357 7),Z3830,Z7551,(R u7 Z357 7)⟩,⟨Z1281,Z4814,Z1281,Z1281⟩,⟨(R u48 Z2045 48),Z5741,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2942,(R Z6759 u118 118),Z2942,Z2942⟩⟩,⟨⟨(R u77 Z652 77),Z4106,Z7664,(R u77 Z652 77)⟩,⟨(R u32 Z1425 32),Z5101,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2230 75),Z6024,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3139,Z6906,Z3139,Z3139⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4366,(R Z7790 u118 118),(R (R Z962 u17 17) u51 51)⟩,⟨(R u32 Z1578 32),Z5391,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),Z6392,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3341,(R (R Z7024 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3652,Z7492,(R Z191 u66 66)⟩,⟨Z1161,Z4702,Z1161,Z1161⟩,⟨Z1900,Z5603,Z1900,Z1900⟩,⟨Z2750,(R (R Z6632 u52 52) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z459,Z3869,(R (R Z7572 u52 52) u116 116),Z459⟩,⟨Z1335,Z4875,Z1335,Z1335⟩,⟨Z2084,Z5818,Z2084,Z2084⟩,⟨(R Z2997 u114 114),Z6805,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z697,Z4174,Z7683,Z697⟩,⟨Z1466,Z5160,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6076,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,(R (R Z6953 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z991,Z4430,(R Z7811 u118 118),Z991⟩,⟨(R u32 Z1627 32),Z5434,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),Z6434,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3420,(R (R Z7209 u52 52) u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,Z7234,(R u65 Z24 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4518,(R (R Z7838 u52 52) u116 116),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1656 96),Z5487,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),Z6486,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z267,Z3708,Z7514,Z267⟩,⟨(R u32 Z1209 32),Z4759,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u98 Z1968 98),Z5662,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2830,(R Z6688 u118 118),Z2830,Z2830⟩⟩,⟨⟨(R u75 Z547 75),Z3990,(R (R (R Z7618 u52 52) u116 116) u118 118),(R u75 Z547 75)⟩,⟨Z1359,Z4924,Z1359,Z1359⟩,⟨(R u98 Z2167 98),Z5864,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3050,Z6852,Z3050,Z3050⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4254,(R (R Z7721 u52 52) u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1519,Z5223,Z1519,Z1519⟩,⟨(R u77 Z2331 77),(R (R Z6209 u52 52) u116 116),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3258,Z6985,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,Z7264,(R u1 Z104 1)⟩,⟨Z1100,Z4590,Z1100,Z1100⟩,⟨Z1797,Z5534,Z1797,Z1797⟩,⟨(R u113 Z2512 113),Z6532,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3764,Z7539,(R Z299 u66 66)⟩,⟨(R u96 Z1245 96),Z4782,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2025 u71 71),Z5717,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R Z2890 u118 118),Z6727,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z591,Z4058,Z7640,Z591⟩,⟨Z1401,Z5069,Z1401,Z1401⟩,⟨Z2201,Z5986,Z2201,Z2201⟩,⟨(R Z3104 u116 116),(R (R Z6872 u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z904 u17 17),Z4318,(R Z7777 u118 118),(R Z904 u17 17)⟩,⟨(R u96 Z1557 96),Z5335,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6370,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3321,(R (R Z7010 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z172,Z3615,(R (R Z7280 u52 52) u116 116),Z172⟩,⟨Z1142,Z4654,Z1142,Z1142⟩,⟨Z1853,Z5571,Z1853,Z1853⟩,⟨(R u113 Z2718 113),Z6602,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z379,Z3854,(R (R Z7555 u52 52) u116 116),Z379⟩,⟨(R Z1305 u73 73),Z4820,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u112 Z2058 112),Z5748,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z6763,Z2962,Z2962⟩⟩,⟨⟨(R u77 Z659 77),Z4122,Z7669,(R u77 Z659 77)⟩,⟨(R u32 Z1432 32),Z5114,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2234 75),Z6046,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3146,(R (R Z6911 u52 52) u116 116),Z3146,Z3146⟩⟩,⟨⟨Z971,Z4382,Z7796,Z971⟩,⟨(R u32 Z1582 32),Z5414,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2399,Z6402,Z2399,Z2399⟩,⟨Z3373,(R Z7028 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3660,(R Z7496 u118 118),(R u1 Z200 1)⟩,⟨Z1175,Z4718,Z1175,Z1175⟩,⟨Z1911,Z5620,Z1911,Z1911⟩,⟨Z2754,Z6640,Z2754,Z2754⟩⟩,⟨⟨Z475,Z3875,(R (R Z7582 u52 52) u116 116),Z475⟩,⟨Z1340,Z4882,Z1340,Z1340⟩,⟨(R (R Z2109 u33 33) u57 57),Z5826,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3006,(R (R Z6812 u52 52) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u77 Z705 77),Z4190,(R (R Z7699 u52 52) u116 116),(R u77 Z705 77)⟩,⟨(R Z1490 u13 13),Z5173,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2274 112),(R Z6084 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,Z6957,Z3191,Z3191⟩⟩,⟨⟨(R Z1014 u52 52),Z4446,(R (R (R Z7818 u52 52) u116 116) u118 118),(R Z1014 u52 52)⟩,⟨(R u32 Z1637 32),Z5438,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2432 112),Z6444,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,Z7213,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3510,Z7241,(R u1 Z36 1)⟩,⟨Z1070,Z4534,(R Z7843 u118 118),Z1070⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5502,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),Z6502,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z276,Z3722,Z7518,Z276⟩,⟨(R u32 Z1216 32),Z4763,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u7 Z1990 7),Z5683,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2834,Z6704,Z2834,Z2834⟩⟩,⟨⟨(R u75 Z557 75),Z4006,(R (R Z7622 u52 52) u116 116),(R u75 Z557 75)⟩,⟨Z1382,Z4933,Z1382,Z1382⟩,⟨Z2172,Z5871,Z2172,Z2172⟩,⟨(R Z3074 u52 52),(R (R Z6857 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4270,(R Z7725 u118 118),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1523 32),Z5239,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2336 77),Z6222,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3264,Z6989,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3564,Z7268,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1105,Z4606,Z1105,Z1105⟩,⟨(R Z1812 u97 97),Z5540,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2519 113),(R (R Z6578 u52 52) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u7 Z320 7),Z3822,Z7543,(R u7 Z320 7)⟩,⟨Z1255,Z4794,Z1255,Z1255⟩,⟨(R Z2029 u71 71),Z5723,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R u113 Z2927 113),Z6750,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z599 75),Z4074,(R Z7655 u118 118),(R u75 Z599 75)⟩,⟨(R u75 Z1406 75),Z5083,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2217,Z6002,Z2217,Z2217⟩,⟨Z3115,Z6879,Z3115,Z3115⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4334,(R (R (R Z7782 u52 52) u116 116) u118 118),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1561 96),Z5364,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R (R Z6378 u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,Z7015,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z177,Z3619,(R Z7285 u118 118),Z177⟩,⟨(R Z1146 u118 118),Z4670,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨(R u113 Z2725 113),(R Z6610 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z400 u71 71),Z3859,(R Z7560 u118 118),(R Z400 u71 71)⟩,⟨Z1312,Z4837,Z1312,Z1312⟩,⟨(R u112 Z2067 112),Z5792,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2982,Z6797,Z2982,Z2982⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4138,(R (R Z7674 u52 52) u116 116),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1446 96),Z5126,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6054,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3152,Z6915,Z3152,Z3152⟩⟩,⟨⟨Z982,Z4398,(R (R (R Z7803 u52 52) u116 116) u118 118),Z982⟩,⟨(R u96 Z1602 96),Z5422,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),Z6416,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,Z7032,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3666,Z7500,(R u1 Z213 1)⟩,⟨Z1187,Z4733,Z1187,Z1187⟩,⟨(R Z1920 u97 97),Z5627,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2796,(R (R (R Z6656 u52 52) u116 116) u118 118),Z2796,Z2796⟩⟩,⟨⟨Z497,Z3879,Z7586,Z497⟩,⟨Z1347,Z4904,Z1347,Z1347⟩,⟨(R Z2130 u97 97),Z5830,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6822,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4206,Z7705,(R (R Z747 u11 11) u13 13)⟩,⟨(R u77 Z1500 77),Z5197,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2281 112),Z6094,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3210 u118 118),(R (R Z6965 u52 52) u116 116),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1018,Z4462,(R (R Z7822 u52 52) u116 116),Z1018⟩,⟨(R u96 Z1644 96),Z5456,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6460,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,Z7220,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3521,Z7245,(R u1 Z41 1)⟩,⟨Z1078,Z4550,(R Z7848 u118 118),Z1078⟩,⟨Z1765,Z5516,Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R (R Z6512 u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z287,Z3738,Z7531,Z287⟩,⟨(R u96 Z1229 96),Z4770,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,Z5696,Z2004,Z2004⟩,⟨Z2838,Z6717,Z2838,Z2838⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4026,Z7628,(R u75 (R Z561 u73 73) 75)⟩,⟨Z1390,Z5053,Z1390,Z1390⟩,⟨(R u98 Z2179 98),Z5942,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3081,(R Z6864 u118 118),Z3081,Z3081⟩⟩,⟨⟨Z895,Z4286,Z7730,Z895⟩,⟨(R u32 Z1533 32),Z5291,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2340 77),Z6349,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7002,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z153,Z3575,(R (R Z7272 u52 52) u116 116),Z153⟩,⟨Z1121,Z4622,Z1121,Z1121⟩,⟨(R Z1817 u97 97),Z5557,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6584 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R u7 Z326 7),Z3826,(R Z7547 u118 118),(R u7 Z326 7)⟩,⟨(R (R Z1276 u17 17) u57 57),Z4805,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5730,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2934 113),Z6755,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z617,Z4090,Z7660,Z617⟩,⟨(R u32 Z1418 32),Z5094,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2225 75),Z6014,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3132,Z6883,Z3132,Z3132⟩⟩,⟨⟨(R Z957 u17 17),Z4350,(R (R Z7786 u52 52) u116 116),(R Z957 u17 17)⟩,⟨(R u32 Z1574 32),Z5383,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),(R Z6382 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,Z7020,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z187,Z3645,Z7291,Z187⟩,⟨(R u7 Z1151 7),Z4686,(R u7 Z1151 7),(R u7 Z1151 7)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5586,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u50 Z2746 50),Z6620,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z405,Z3863,Z7564,Z405⟩,⟨Z1327,Z4854,Z1327,Z1327⟩,⟨(R u112 Z2074 112),Z5807,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,(R Z6801 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z671,Z4158,(R Z7678 u118 118),Z671⟩,⟨(R u96 Z1456 96),Z5143,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6066,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3156,Z6948,Z3156,Z3156⟩⟩,⟨⟨Z986,Z4414,(R (R Z7807 u52 52) u116 116),Z986⟩,⟨(R u96 Z1606 96),Z5427,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R (R Z6426 u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,Z7204,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3672,Z7505,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1196,Z4737,Z1196,Z1196⟩,⟨Z1934,Z5637,Z1934,Z1934⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6664 u52 52) u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3883,(R Z7600 u118 118),(R (R Z506 u66 66) u73 73)⟩,⟨Z1351,Z4911,Z1351,Z1351⟩,⟨(R (R Z2135 u73 73) u97 97),Z5836,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3038,Z6832,Z3038,Z3038⟩⟩,⟨⟨(R u75 Z769 75),Z4222,Z7709,(R u75 Z769 75)⟩,⟨(R u77 Z1506 77),Z5208,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2292,Z6182,Z2292,Z2292⟩,⟨Z3234,Z6973,Z3234,Z3234⟩⟩,⟨⟨Z1036,Z4482,Z7828,Z1036⟩,⟨(R u96 Z1648 96),Z5460,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R (R Z6469 u52 52) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3462,Z7224,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41292 ok41292)
