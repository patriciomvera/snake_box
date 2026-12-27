import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s32902 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 8043618169236979400728) (lf 22541666230281) (lf 22541666230281)) (node (lf 133053122248883) (lf 801734195516096545) (lf 133053122248883) (lf 133053122248883)) (node (lf 1695947) (lf 107760058925070) (lf 1695947) (lf 1695947)) (node (lf 16174932143) (lf 9002893906963499352106) (lf 16174932143) (lf 16174932143))) (node (node (lf 47832447000599) (lf 8043600158137004769310) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 134148203331592) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 7748542319452104507412) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979483) (lf 9003074072938827055186) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122056529404058) (lf 88521021014024) (lf 122056529404058) (lf 122056529404058)) (node (lf 4228341807) (lf 76968364195852) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 115456640434198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457297)) (node (node (lf 59927477723173) (lf 945837291111456788) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166948361) (lf 8707773006888699510796) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 7453367401470543560740) (lf 1941733) (lf 1941733)) (lf 3408249))) (node (node (node (lf 41784394874893) (lf 9297870667660967264284) (lf 41784394874893) (lf 41784394874893)) (node (lf 101716973740181) (lf 882803394304573490) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 81366410772500) (lf 16174948497) (lf 16174948497)) (node (lf 16175177937) (lf 9224471008630530801706) (lf 16175177937) (lf 16175177937))) (node (node (lf 118759605141657) (lf 8043735266125826129950) (lf 118759605141657) (lf 118759605141657)) (node (lf 67623924949019) (lf 909811792090447880) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 882790193923571734) (lf 14564384981) (lf 14564384981)) (lf 138004481663163)) (node (node (lf 3489988645) (lf 725160913262510092) (lf 3489988645) (lf 3489988645)) (node (lf 17114325151) (lf 666609718583787532) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 909811792090546202) (lf 16980353237) (lf 16980353237)) (lf 3506473)) (node (node (lf 130304007577741) (lf 738678859909857306) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416455883) (lf 801722100888010766) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081577) (lf 9224471005331995918372) (lf 16712081577) (lf 16712081577)) (lf 3506559))) (node (node (node (lf 9346855575561) (lf 8043591149838238384156) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 945866983227408458) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369477) (lf 7231862348601457147924) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 9224317890641246437426) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 119859250954395) (lf 9298077842039919706156) (lf 119859250954395) (lf 119859250954395)) (node (lf 102816351084699) (lf 137447141064712) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626206978075) (lf 107756703236118) (lf 67626206978075) (lf 67626206978075)) (lf 114852675792886373586534460)) (node (node (lf 22542605918217) (lf 1062938032141598732) (lf 22542605918217) (lf 22542605918217)) (node (lf 1548473) (lf 738667312621846540) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 882790197279359002) (lf 17114587355) (lf 17114587355)) (lf 3522881)) (node (node (lf 11142112670088899641358) (lf 90162503909409) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51132458639373) (lf 909817289648668686) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 1125997771565187110) (lf 16846250155) (lf 16846250155)) (lf 6862900443329807499280))) (node (node (node (lf 46731190542357) (lf 8043735265026314502172) (lf 46731190542357) (lf 46731190542357)) (node (lf 12752183474) (lf 1126034055919255668) (lf 12752183474) (lf 12752183474)) (node (lf 121510330785941) (lf 7748398204264028389396) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523817079) (lf 9003074065242245660740) (lf 8523817079) (lf 8523817079))) (node (node (lf 103914386137229) (lf 8043735281518988918842) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107765) (lf 107760058925064) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139035) (lf 945853783786012694) (lf 138003542139035) (lf 138003542139035)) (lf 17114816703)) (node (node (lf 102266259734699) (lf 129753177489422) (lf 102266259734699) (lf 102266259734699)) (node (lf 5637767237) (lf 765688910386118668) (lf 5637767237) (lf 5637767237)) (node (lf 1827033) (lf 1062939679260983332) (lf 1827033) (lf 1827033)) (lf 3391835)) (node (node (lf 11879686289) (lf 97859890626593) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629901) (lf 909820588183601166) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 1099008059235991590) (lf 139104396091597) (lf 139104396091597)) (lf 6862891440528599253016)))) (node (node (node (node (lf 21991843299337) (lf 6198817663272125448220) (lf 21991843299337) (lf 21991843299337)) (node (lf 31339638579237) (lf 882798996258062378) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 111058593857550) (lf 5436465169) (lf 5436465169)) (node (lf 139654084772014) (lf 8707773023381373927466) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 47282624069655) (lf 7600896314765679738910) (lf 47282624069655) (lf 47282624069655)) (node (lf 9150418326558640242840) (lf 882786895388639240) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12618104422856315822162) (lf 9224281845351552991252) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69277555056698) (lf 9224471030620763357266) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 270367) (lf 93469293232136) (lf 270367) (lf 270367)) (node (lf 4228309023) (lf 945832893064790028) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 134148338384918) (lf 6241869853) (lf 6241869853)) (lf 3408153)) (node (node (lf 90673421238059478307602444) (lf 88520619114516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399365) (lf 8707809035685718540300) (lf 14027399365) (lf 14027399365)) (node (lf 16443613413) (lf 9224254832549881741348) (lf 16443613413) (lf 16443613413)) (lf 3539321))) (node (node (node (lf 112160656195725) (lf 8043537106642709839900) (lf 112160656195725) (lf 112160656195725)) (node (lf 134702322573477) (lf 945853789087875122) (lf 134702322573477) (lf 134702322573477)) (node (lf 49483795300435) (lf 945837291111366676) (lf 49483795300435) (lf 49483795300435)) (node (lf 16846315731) (lf 8707746006181656166450) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029859676187) (lf 9371927861033094037534) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399648939) (lf 90162503909384) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368585) (lf 84670314397718) (lf 14564368585) (lf 14564368585)) (lf 9372081034554964132026)) (node (node (lf 1026919682631073957) (lf 76968364351500) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 516145) (lf 765688905285681164) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 84670314496026) (lf 1826911) (lf 1826911)) (lf 3359023)) (node (node (lf 130304812884109) (lf 765700457674129434) (lf 130304812884109) (lf 130304812884109)) (node (lf 128656686547147) (lf 1062930883167813646) (lf 128656686547147) (lf 128656686547147)) (node (lf 136355549839528) (lf 909820588183601190) (lf 136355549839528) (lf 136355549839528)) (lf 6346364587667236257808))) (node (node (node (lf 82208726765350394861289480) (lf 7379535384781250838556) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 34638307680295) (lf 141300801126474) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158293) (lf 9224110708565712601108) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706483601589) (lf 1098976173533069362) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 33537051025429) (lf 9371783754641110941742) (lf 33537051025429) (lf 33537051025429)) (node (lf 7010609527555859234970) (lf 1062942977795899400) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 52232909840411) (lf 134148203528214) (lf 52232909840411) (lf 52232909840411)) (lf 139105067180221)) (node (node (lf 11879653541) (lf 88520082243596) (lf 11879653541) (lf 11879653541)) (node (lf 1515697) (lf 882782497342275596) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 8707809043382299934746) (lf 14967038111) (lf 14967038111)) (lf 3424585)) (node (node (lf 3288719405) (lf 765702107411333156) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 90167872618510) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 1098986069003108390) (lf 68727060930605) (lf 68727060930605)) (lf 6715389541134645952528))) (node (node (node (lf 46181367611413) (lf 9298140883638609985564) (lf 46181367611413) (lf 46181367611413)) (node (lf 3825639465) (lf 76968364179464) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 9224137730163476873236) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 9224471022924181962820) (lf 8523800631) (lf 8523800631))) (node (node (lf 8117414157133615939732) (lf 9371927876426256826426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107381) (lf 1098989367538040840) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 945863679390810134) (lf 138003676356811) (lf 138003676356811)) (lf 1056889)) (node (node (lf 128655344124075) (lf 725164212334313492) (lf 128655344124075) (lf 128655344124075)) (node (lf 1026937276964864197) (lf 7748434228663000907788) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810641) (lf 6567806592340562624548) (lf 1810641) (lf 1810641)) (lf 3473761)) (node (node (lf 16174686353) (lf 107762944606246) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898132620) (lf 93466407550990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 1126034055449444390) (lf 139104127590573) (lf 139104127590573)) (lf 6198817661073102192664)))) (node (node (node (node (lf 1155085) (lf 6862900449926877265948) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 945849385739436065) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965201) (lf 115456640434190) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 8707809052178392956970) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301653) (lf 8855274911780210950174) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232283) (lf 2550317064) (lf 67624059232283) (lf 67624059232283)) (node (lf 122060287959250) (lf 9224317874148572020756) (lf 122060287959250) (lf 122060287959250)) (node (lf 140204713140459) (lf 1126029657402949740) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1319071) (lf 115459526115336) (lf 1319071) (lf 1319071)) (node (lf 12819325111) (lf 1125976880843964428) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 7231862351899992031258) (lf 8389369933) (lf 8389369933)) (lf 3522841)) (node (node (lf 103915460059301) (lf 2550407190) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777865) (lf 9003074034455920082956) (lf 1777865) (lf 1777865)) (node (lf 16443547813) (lf 9224281854147646013476) (lf 16443547813) (lf 16443547813)) (lf 3441021))) (node (node (node (lf 25840603766799) (lf 7822194192156302082076) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 909834887673495620) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410953392339) (lf 693635709025861652) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 7748542335944778924082) (lf 2007157) (lf 2007157))) (node (node (lf 49480036745243) (lf 7822230227550390878248) (lf 49480036745243) (lf 49480036745243)) (node (lf 138001394393259) (lf 93461307244552) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 909817289648668694) (lf 14564270233) (lf 14564270233)) (lf 68727732084845)) (node (node (lf 30239724216359) (lf 801729253753634828) (lf 30239724216359) (lf 30239724216359)) (node (lf 1056825) (lf 1125976880844029964) (lf 1056825) (lf 1056825)) (node (lf 6376087583) (lf 765696606967513114) (lf 6376087583) (lf 6376087583)) (lf 3359035)) (node (node (lf 8707709976289488486540) (lf 945844442769276954) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 93461307113486) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941739) (lf 93466407551014) (lf 1941739) (lf 1941739)) (lf 8043465042451602014224))) (node (node (node (lf 82209907429036952849055752) (lf 8043618171436002656284) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 1098993766457311314) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995510293) (lf 909808493555662868) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 8707773037675025088580) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85835946946058649289785356) (lf 8043618184630142189620) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224218816401005428890) (lf 909824986230177800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 67626072694811) (lf 882798990016725014) (lf 67626072694811) (lf 67626072694811)) (lf 9445872513900345000124)) (node (node (lf 32438747504683) (lf 88521021014030) (lf 32438747504683) (lf 32438747504683)) (node (lf 2105521) (lf 1098955282677284876) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 1098962979393536026) (lf 778333) (lf 778333)) (lf 3539277)) (node (node (lf 3288702993) (lf 945846092506480676) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 111055640772622) (lf 112713566560397) (lf 112713566560397)) (node (lf 61579966644268) (lf 1062960569982205990) (lf 61579966644268) (lf 61579966644268)) (lf 7527055287578597376016))) (node (node (node (lf 117110136348821) (lf 6862963501421172195358) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 1098955282677071880) (lf 8120639529) (lf 8120639529)) (node (lf 134704470204565) (lf 9002812830075578630164) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393785) (lf 945866980341727306) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 17044242358287) (lf 93469293944874) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 1098993765584617480) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1126007667169984534) (lf 120410684874907) (lf 120410684874907)) (lf 2105593)) (node (node (lf 59926672416811) (lf 141297176592404) (lf 59926672416811) (lf 59926672416811)) (node (lf 125358554316997) (lf 9224173754562449391628) (lf 125358554316997) (lf 125358554316997)) (node (lf 1777825) (lf 9002776810074652622884) (lf 1777825) (lf 1777825)) (lf 3359079)) (node (node (lf 3624304691) (lf 115459526115366) (lf 3624304691) (lf 3624304691)) (node (lf 44535523139599) (lf 1062947375842476046) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007368016167084) (lf 7748434245155675324458) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 8043492068447412797464)))) (node (node (node (node (lf 42334217805837) (lf 7822131141761518780444) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299813) (lf 1098971776224755754) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 1126029657402867726) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132188794928) (lf 9003074050948594499626) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 84628054252200188107194376) (lf 8043681222930297585694) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638576050203) (lf 129749620015112) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 1098959680858652692) (lf 5973385289) (lf 5973385289)) (lf 139105067032763)) (node (node (lf 1351717) (lf 7919116296) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 7453151215494289850380) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 9224110711864247484442) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 130304812884139) (lf 107762944606230) (lf 130304812884139) (lf 130304812884139)) (node (lf 50033081294923) (lf 9224470992137856385036) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175112393) (lf 9003074047650059616292) (lf 16175112393) (lf 16175112393)) (lf 3359103))) (node (node (node (lf 25290780835855) (lf 7527055294175667142684) (lf 25290780835855) (lf 25290780835855)) (node (lf 9002857885867424759972) (lf 1098986072023400516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133055269994707) (lf 693635714394570772) (lf 133055269994707) (lf 133055269994707)) (node (lf 68177774944340) (lf 9224281861844227407922) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 120409073901723) (lf 7822230229749414133804) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610995) (lf 115454224154632) (lf 138001528610995) (lf 138001528610995)) (node (lf 51133398278219) (lf 90167872618518) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658419804)) (node (node (lf 29689901285415) (lf 945832893064945676) (lf 29689901285415) (lf 29689901285415)) (node (lf 1564857) (lf 6272631652368769122316) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 801725403986542618) (lf 6375989279) (lf 6375989279)) (lf 3408193)) (node (node (lf 26941189349391) (lf 84670314455066) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 7919026190) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056427) (lf 945853783786012710) (lf 2056427) (lf 2056427)) (lf 7600761199080276983824))) (node (node (node (lf 936845490254913676) (lf 9371783744745506291740) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 104465954169010) (lf 1126015364221583442) (lf 104465954169010) (lf 104465954169010)) (node (lf 119311307530437) (lf 81371779612692) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040563618382004) (lf 8707809066472044118084) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 86322065875085) (lf 9298122883533751631926) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124061) (lf 1125997771565187080) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 1098971775351734294) (lf 138003542139091) (lf 138003542139091)) (lf 115457138711704186634616894)) (node (node (lf 3892690987) (lf 97867339808782) (lf 3892690987) (lf 3892690987)) (node (lf 46734412161093) (lf 7231889365801174908940) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 801730896981180452) (lf 1056857) (lf 1056857)) (lf 3391829)) (node (node (lf 11879702701) (lf 1125990077601628196) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 7919157262) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 1062964968028782630) (lf 139104127639757) (lf 139104127639757)) (lf 7600977371862391160848))) (node (node (node (lf 116560313417877) (lf 8043564129339985739806) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416639129) (lf 107756703039496) (lf 12416639129) (lf 12416639129)) (node (lf 9002984002601856041108) (lf 7748515297854340235284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114393) (lf 9224434997425697816650) (lf 16712114393) (lf 16712114393))) (node (node (lf 52228882915343) (lf 88520081375240) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091053) (lf 129750291808264) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 111058593857558) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3514795)) (node (node (lf 59927477723179) (lf 801729254290505748) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761487) (lf 9002893890470824935436) (lf 1761487) (lf 1761487)) (node (lf 1925349) (lf 7748434241857140441124) (lf 1925349) (lf 1925349)) (lf 3457393)) (node (node (lf 133602945179827) (lf 7919157281) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448523) (lf 909834881834975246) (lf 14027448523) (lf 14027448523)) (node (lf 16175161551) (lf 9224173771055123808298) (lf 16175161551) (lf 16175161551)) (lf 7527046284777389129752))))) (node (node (node (node (node (lf 40133852274697) (lf 8043699234030272217112) (lf 40133852274697) (lf 40133852274697)) (node (lf 133053390684339) (lf 801734202965245994) (lf 133053390684339) (lf 133053390684339)) (node (lf 1827023) (lf 1126007667169984526) (lf 1827023) (lf 1827023)) (node (lf 17114685615) (lf 882798993372381226) (lf 17114685615) (lf 17114685615))) (node (node (lf 47832447049751) (lf 9297978755151535980574) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416524441) (lf 7918960648) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907539) (lf 8707773011286746021908) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979451) (lf 1062964968700084306) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 999903581619609754) (lf 90170758299656) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228341791) (lf 765688905285615628) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 1126015363751493654) (lf 6241869909) (lf 6241869909)) (lf 3490065)) (node (node (lf 59926403915789) (lf 945844442366623764) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477229061658452036) (lf 9002920912068589207564) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2007269) (lf 7748515306650433257508) (lf 2007269) (lf 2007269)) (lf 3424633))) (node (node (node (lf 112711552868493) (lf 9371657643955939688476) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996995749) (lf 882803392157089842) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855378520966094717072) (lf 801722100888027156) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846332147) (lf 1125993373519233066) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878685320454292) (lf 8855419026968287068190) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 67623924883483) (lf 945840589646282760) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384969) (lf 945840589646282774) (lf 14564384969) (lf 14564384969)) (lf 9372081034555501134042)) (node (node (lf 3490021413) (lf 725164211797442572) (lf 3490021413) (lf 3490021413)) (node (lf 9371806279240076607646) (lf 9224038646573628030988) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 945840589646381082) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 103915460010125) (lf 84664945745946) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314784459) (lf 882786895388639246) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174882985) (lf 1125990074984349732) (lf 16174882985) (lf 16174882985)) (lf 3539327))) (node (node (node (lf 26939175854089) (lf 9297969746852769595420) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 1062960573539254346) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 7748371182666264117268) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320629) (lf 9003074055346641010738) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 119859250970779) (lf 9297978763947629002798) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001260109995) (lf 882798990016725000) (lf 138001260109995) (lf 138001260109995)) (node (lf 52232909905995) (lf 111055640772630) (lf 52232909905995) (lf 52232909905995)) (lf 139105067245805)) (node (node (lf 26940786647049) (lf 1157554856002420748) (lf 26940786647049) (lf 26940786647049)) (node (lf 1548465) (lf 9224110704167666089996) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 9224254827052323602458) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 11879702699) (lf 90170758316068) (lf 11879702699) (lf 11879702699)) (node (lf 59928551661581) (lf 945846087204503566) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 909834881834975270) (lf 15772246187) (lf 15772246187)) (lf 7526983229984559317008))) (node (node (node (lf 46732801155093) (lf 8043744272225569259548) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 137447141720097) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 8707628896098669903892) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 1062957272118689860) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572181645) (lf 8855419042361449857082) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 1126007667169984520) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 1098976173398310934) (lf 122610245066955) (lf 122610245066955)) (lf 1153061709118423230)) (node (node (lf 1053944579064430763) (lf 134151224066062) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 117111747322053) (lf 9224137725765430362124) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 1098968476816818212) (lf 1827025) (lf 1827025)) (lf 3375457)) (node (node (lf 16174686381) (lf 97867339808806) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 945849385739436046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 129750291808294) (lf 139104396091565) (lf 139104396091565)) (lf 7526974227183351070744)))) (node (node (node (node (lf 39584029343753) (lf 6346391615862070296604) (lf 39584029343753) (lf 39584029343753)) (node (lf 64325255864371) (lf 882798994110578730) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 1126010965704917006) (lf 5436448841) (lf 5436448841)) (node (lf 131957100495022) (lf 9002920928561263624234) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 47282624118807) (lf 7822257243650597011486) (lf 47282624118807) (lf 47282624118807)) (node (lf 1531963) (lf 945837291111350280) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822102) (lf 8707809040083765051412) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 68177976049722) (lf 1126015363751788626) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 270365) (lf 97867339808776) (lf 270365) (lf 270365)) (node (lf 4228243487) (lf 1062926485121253388) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 1126034055449444374) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 97318390292645) (lf 1125988427461771284) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 9002956940865608237068) (lf 14564270277) (lf 14564270277)) (node (lf 15906676933) (lf 7748542328248197529636) (lf 15906676933) (lf 15906676933)) (lf 3375485))) (node (node (node (lf 112161729937549) (lf 6641602571436743295004) (lf 112161729937549) (lf 112161729937549)) (node (lf 134702322573461) (lf 1098976176418750514) (lf 134702322573461) (lf 134702322573461)) (node (lf 5772050515) (lf 1062930883167830036) (lf 5772050515) (lf 5772050515)) (node (lf 16846315699) (lf 9002893911361545863218) (lf 16846315699) (lf 16846315699))) (node (node (lf 50031738724379) (lf 9298275992726942973982) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648923) (lf 882795691481792520) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885013) (lf 90162503909398) (lf 16711885013) (lf 16711885013)) (lf 9298289549712696230074)) (node (node (lf 125355869667493) (lf 88520081588236) (lf 125355869667493) (lf 125355869667493)) (node (lf 499769) (lf 909804095509020684) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 1125984577425555482) (lf 6376087639) (lf 6376087639)) (lf 3457327)) (node (node (lf 6936768500368374268044) (lf 801729254693158938) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128657491853515) (lf 1098959680723648526) (lf 128657491853515) (lf 128657491853515)) (node (lf 131956697792680) (lf 945849385739436070) (lf 131956697792680) (lf 131956697792680)) (lf 7526956208386795044880))) (node (node (node (lf 82209907356971112272592904) (lf 7527109337371195686940) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 34638307680279) (lf 1126010968322555978) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327403610181) (lf 765693303332323348) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028053) (lf 9224471013028577312818) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 51129237069845) (lf 9298113871936450363438) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029098) (lf 1098971775351734280) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626341195803) (lf 7919157270) (lf 67626341195803) (lf 67626341195803)) (lf 139104664527069)) (node (node (lf 12416524453) (lf 1125988426924900364) (lf 12416524453) (lf 12416524453)) (node (lf 1515681) (lf 909804095509151756) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 945840592062660634) (lf 17114587343) (lf 17114587343)) (lf 3457353)) (node (node (lf 3288719401) (lf 801730904430362660) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082829) (lf 93461307244558) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 107760058925094) (lf 68726792233005) (lf 68726792233005)) (lf 6862963493724590800912))) (node (node (node (lf 46182978224149) (lf 9371927859933582409756) (lf 46182978224149) (lf 46182978224149)) (node (lf 3825639449) (lf 882782497342062600) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 7231925398996240449556) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 1126007667170394180) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939724) (lf 9298122895628379537484) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 111058593857544) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1062957271447273494) (lf 122610245001371) (lf 122610245001371)) (lf 1056881)) (node (node (lf 1417261) (lf 738678859507204116) (lf 1417261) (lf 1417261)) (node (lf 116561924391109) (lf 8707664920497642422284) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105565) (lf 7231889378995314442276) (lf 2105565) (lf 2105565)) (lf 3490145)) (node (node (lf 1466419) (lf 111061479538726) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 882803388063301646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 137447141720102) (lf 130307497500845) (lf 130307497500845)) (lf 6862900447727854010392)))) (node (node (node (node (lf 24740957921293) (lf 7379409283991684235292) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140480991253) (lf 945849391041364010) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448525) (lf 1126015363751493646) (lf 14027448525) (lf 14027448525)) (node (lf 1657395039200706640) (lf 9002956957358282653738) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 48929945346057) (lf 9150422816960100646942) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576115755) (lf 107756703105032) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401685) (lf 9003074038853966594068) (lf 5973401685) (lf 5973401685)) (node (lf 139105067229403) (lf 1126034055449460852) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1319069) (lf 129753177489416) (lf 1319069) (lf 1319069)) (node (lf 12819325103) (lf 666609713215078412) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 7453223280784909303834) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 95119232770189) (lf 10804838422) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 1062926485793112076) (lf 14027399365) (lf 14027399365)) (node (lf 15369543845) (lf 9002956954059747770404) (lf 15369543845) (lf 15369543845)) (lf 3473789))) (node (node (node (lf 43432789811215) (lf 8043555121041219354652) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996881045) (lf 945863684692525124) (lf 103915996881045) (lf 103915996881045)) (node (lf 133605361361107) (lf 7231817312605183361044) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 8707773027779420438578) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 49481915793435) (lf 7822239234749645635624) (lf 49481915793435) (lf 49481915793435)) (node (lf 138001394393243) (lf 97859890626568) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 945846087204503574) (lf 16711884953) (lf 16711884953)) (lf 68727732084797)) (node (node (lf 3154452519) (lf 882794047046451212) (lf 3154452519) (lf 3154452519)) (node (lf 1056817) (lf 693631310979350540) (lf 1056817) (lf 1056817)) (node (lf 6376054863) (lf 9224137733462011756570) (lf 6376054863) (lf 6376054863)) (lf 3391803)) (node (node (lf 8707709974640019669132) (lf 1062934181702803482) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162635) (lf 107756703105038) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846266603) (lf 1125993373518610470) (lf 16846266603) (lf 16846266603)) (lf 5829873768000938803216))) (node (node (node (lf 114910844559501) (lf 8855274910680699322396) (lf 114910844559501) (lf 114910844559501)) (node (lf 65425170161687) (lf 115459526410322) (lf 65425170161687) (lf 65425170161687)) (node (lf 64327135043605) (lf 945837291111497748) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 9002920942854914785348) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663781805736280084) (lf 8043618185729653817398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 945853783786012680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072629275) (lf 909820588183601174) (lf 67626072629275) (lf 67626072629275)) (lf 9445872513899808129212)) (node (node (lf 31888924573739) (lf 90170758299662) (lf 31888924573739) (lf 31888924573739)) (node (lf 2105505) (lf 76973733101580) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 9224470999834437779482) (lf 778321) (lf 778321)) (lf 3359055)) (node (node (lf 7583703085) (lf 1062939682818326564) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629963) (lf 115454224154638) (lf 130306960629963) (lf 130306960629963)) (node (lf 68177036410924) (lf 1098989367538040870) (lf 68177036410924) (lf 68177036410924)) (lf 8043600150440423374864))) (node (node (node (lf 98966516727957) (lf 7527046288075924013086) (lf 98966516727957) (lf 98966516727957)) (node (lf 8120639513) (lf 76973732888584) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 801722105451659284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950812216) (lf 9224317903835385970762) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696870935) (lf 111061479989322) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058205) (lf 115456640434184) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 945866977925742614) (lf 138003407855771) (lf 138003407855771)) (lf 2105585)) (node (node (lf 33538124898341) (lf 765693303332282388) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430101705) (lf 7453367388276404027404) (lf 14430101705) (lf 14430101705)) (node (lf 2105553) (lf 765702104525652004) (lf 2105553) (lf 2105553)) (lf 3424615)) (node (node (lf 3892740147) (lf 129749620146209) (lf 3892740147) (lf 3892740147)) (node (lf 52232104534031) (lf 1098976173398310926) (lf 52232104534031) (lf 52232104534031)) (node (lf 8855504637150434525356) (lf 8707664936990316838954) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 6641584554839210524696)))) (node (node (node (node (lf 24191134990349) (lf 8043492070646436053020) (lf 24191134990349) (lf 24191134990349)) (node (lf 64324987297813) (lf 93469293854762) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 134148338384910) (lf 16174948557) (lf 16174948557)) (node (lf 1974509) (lf 1062942978467528746) (lf 1974509) (lf 1974509))) (node (node (lf 119309428007061) (lf 7600977379558972555294) (lf 119309428007061) (lf 119309428007061)) (node (lf 67624193450011) (lf 7919026184) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 9224470996535902896148) (lf 5973385241) (lf 5973385241)) (lf 140204578857179)) (node (node (lf 29140078370853) (lf 8658010120) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 7748299120674179547148) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 765696601867206682) (lf 16980353243) (lf 16980353243)) (lf 3490079)) (node (node (lf 130303739125901) (lf 111055640731670) (lf 130303739125901) (lf 130303739125901)) (node (lf 5235114059) (lf 1125976880844816396) (lf 5235114059) (lf 5235114059)) (node (lf 16711983305) (lf 1062939679932645412) (lf 16711983305) (lf 16711983305)) (lf 3383707))) (node (node (node (lf 42882966880271) (lf 7600842270470639566876) (lf 42882966880271) (lf 42882966880271)) (node (lf 9002857885867424759956) (lf 1098986069875916868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 133055538430163) (lf 738671705299648532) (lf 133055538430163) (lf 133055538430163)) (node (lf 68177774944308) (lf 8707809056576439468082) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 102265185861787) (lf 7527109346167288709164) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911211163) (lf 129749620146184) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626206978131) (lf 1125990074983677974) (lf 67626206978131) (lf 67626206978131)) (lf 114852675792889672658419772)) (node (node (lf 1384489) (lf 945844441829752844) (lf 1384489) (lf 1384489)) (node (lf 1564849) (lf 7231862344203410636812) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 7453367395972985421850) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 26941189316623) (lf 88521021767706) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625469003) (lf 945840589646282766) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925323) (lf 1062947375842476070) (lf 1925323) (lf 1925323)) (lf 7822122127965194256400))) (node (node (node (lf 114361021759633) (lf 8043681221830785957916) (lf 114361021759633) (lf 114361021759633)) (node (lf 104465954169010) (lf 1099008062255956076) (lf 104465954169010) (lf 104465954169010)) (node (lf 119311307530389) (lf 1125981278890672148) (lf 119311307530389) (lf 119311307530389)) (node (lf 9150688575524852891828) (lf 9002956971651933814852) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 103914386186389) (lf 8043681238323460374586) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107771) (lf 945863679390810120) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 93466407550998) (lf 121510733439131) (lf 121510733439131)) (lf 14093889002893577273406)) (node (node (lf 102816082665643) (lf 107762944606222) (lf 102816082665643) (lf 102816082665643)) (node (lf 46184589230149) (lf 7453250294686092181516) (lf 46184589230149) (lf 46184589230149)) (node (lf 1056849) (lf 882795691481808932) (lf 1056849) (lf 1056849)) (lf 3424597)) (node (node (lf 11879702697) (lf 93461307244577) (lf 11879702697) (lf 11879702697)) (node (lf 130306155323533) (lf 137447141064718) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 1098993765584617510) (lf 139104127639725) (lf 139104127639725)) (lf 7822338300747308433424))) (node (node (node (lf 954862087519273109) (lf 6862999530218191224862) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622839) (lf 111055640576008) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 8707745989688981749780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114361) (lf 1098989367672602698) (lf 16712114361) (lf 16712114361))) (node (node (lf 52231030431771) (lf 10804641800) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091037) (lf 134148338384904) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 1126010965704917014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 59926403964941) (lf 882794047583322132) (lf 59926403964941) (lf 59926403964941)) (node (lf 14362984648) (lf 882782500697964556) (lf 14362984648) (lf 14362984648)) (node (lf 1990885) (lf 8707664933691781955620) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 133603213615283) (lf 10805493798) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448523) (lf 945863679390810126) (lf 14027448523) (lf 14027448523)) (node (lf 16175161519) (lf 7453367404769078444074) (lf 16175161519) (lf 16175161519)) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 40134926016521) (lf 7896134288639582126104) (lf 40134926016521) (lf 40134926016521)) (node (lf 133053390700723) (lf 801734200817762346) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436465225) (lf 1062960569982205966) (lf 5436465225) (lf 5436465225)) (node (lf 17114456239) (lf 9224254835848416624682) (lf 17114456239) (lf 17114456239))) (node (node (lf 29688827412503) (lf 7379535385880762466334) (lf 29688827412503) (lf 29688827412503)) (node (lf 16711622825) (lf 81365337014280) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470487) (lf 9002920916466635718676) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 9224435001823744327762) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 122058542678175) (lf 10804838408) (lf 122058542678175) (lf 122058542678175)) (node (lf 8523341883) (lf 882782497342078988) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 1099008059235991574) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 59927477723149) (lf 1062938032678469652) (lf 59927477723149) (lf 59927477723149)) (node (lf 1477229061658451976) (lf 909804098462236684) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1876165) (lf 9002893903664964468772) (lf 1876165) (lf 1876165)) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 6641584557038233780252) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996995733) (lf 909824986230177825) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 882786895388655636) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7453367409167124955186) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 9150566932148176764958) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 84670314397704) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 1062934181702746134) (lf 16711885015) (lf 16711885015)) (lf 9372081034555501134010)) (node (node (lf 99517413531813) (lf 738678858970333196) (lf 99517413531813) (lf 99517413531813)) (node (lf 516157) (lf 738667307118805004) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1062934181702844442) (lf 16980353229) (lf 16980353229)) (lf 3506477)) (node (node (lf 130304812884133) (lf 88521021112346) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053962173398221003) (lf 909808493555515406) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16711753897) (lf 801734195516096550) (lf 16711753897) (lf 16711753897)) (lf 5756068777307456864272))) (node (node (node (lf 44531361898505) (lf 6863008536317934354460) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772796967) (lf 1098989370558283850) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 9002749779680795328532) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 1062947376514039858) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286173) (lf 8043618181331607306286) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 909820588183601160) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626341195859) (lf 115454224154646) (lf 67626341195859) (lf 67626341195859)) (lf 139105067245789)) (node (node (lf 10920724719606218145800) (lf 1098966829160628236) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1548449) (lf 765688905285812236) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 8707773014585280905242) (lf 14967038159) (lf 14967038159)) (lf 3375433)) (node (node (lf 12819226795) (lf 90168610832420) (lf 12819226795) (lf 12819226795)) (node (lf 100344827939109294114947084) (lf 1062939679260966926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 945863679390810150) (lf 1941613) (lf 1941613)) (lf 8043492064049366286352))) (node (node (node (lf 46732801187861) (lf 8855419025868775440412) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 137449758998646) (lf 3825655861) (lf 3825655861)) (node (lf 117112149942421) (lf 9002776801278559600660) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 9224434994127162933316) (lf 8121147447) (lf 8121147447))) (node (node (lf 121508719730829) (lf 9150566947541339553850) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107757) (lf 945866977925742600) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 97864454127638) (lf 138003676356819) (lf 138003676356819)) (lf 1056895)) (node (node (lf 128654538801323) (lf 10805493774) (lf 128654538801323) (lf 128654538801323)) (node (lf 125907840344261) (lf 7231925394598193938444) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 90167872634916) (lf 1826977) (lf 1826977)) (lf 3408225)) (node (node (lf 11879653521) (lf 97865192325158) (lf 11879653521) (lf 11879653521)) (node (lf 8117504253868195217548) (lf 1062942977795899406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 1126029657402867750) (lf 132507057627309) (lf 132507057627309)) (lf 7895909108658213191704)))) (node (node (node (node (lf 39585103085577) (lf 6420178592157042720796) (lf 39585103085577) (lf 39585103085577)) (node (lf 33538661834789) (lf 909820594022334506) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 1062964968028782606) (lf 5436448785) (lf 5436448785)) (node (lf 139654084542638) (lf 909820591136653354) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1253401) (lf 7896044219945569435678) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 81371779465224) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384979) (lf 9002956945263654748180) (lf 14564384979) (lf 14564384979)) (node (lf 69277487677498) (lf 1099008059370274924) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 270361) (lf 107762944606216) (lf 270361) (lf 270361)) (node (lf 8523341871) (lf 1098955282677088268) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 137447141720086) (lf 8389369941) (lf 8389369941)) (lf 3473689)) (node (node (lf 97318390292621) (lf 90170758299670) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646789) (lf 945832895481266188) (lf 1646789) (lf 1646789)) (node (lf 15906676901) (lf 8707773020082839044132) (lf 15906676901) (lf 15906676901)) (lf 3391869))) (node (node (node (lf 112161730035853) (lf 6862963500321660567580) (lf 112161730035853) (lf 112161730035853)) (node (lf 101716973625493) (lf 97867340365874) (lf 101716973625493) (lf 101716973625493)) (node (lf 6040485971) (lf 1098959680723664916) (lf 6040485971) (lf 6040485971)) (node (lf 16309182643) (lf 882803391418892338) (lf 16309182643) (lf 16309182643))) (node (node (lf 50031738740763) (lf 9372062969021915398174) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393267) (lf 909817289648668680) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 765702099425329174) (lf 14564368537) (lf 14564368537)) (lf 9372076526007534436538)) (node (node (lf 125356406538405) (lf 76974471299084) (lf 125356406538405) (lf 125356406538405)) (node (lf 499761) (lf 945832893064855564) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 7231889373497756303386) (lf 6376087631) (lf 6376087631)) (lf 3391797)) (node (node (lf 8707709976289488486564) (lf 882794047985975322) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128657491869899) (lf 81371779465230) (lf 128657491869899) (lf 128657491869899)) (node (lf 136354744303784) (lf 1062942977795899430) (lf 136354744303784) (lf 136354744303784)) (lf 7822104113566684741648))) (node (node (node (lf 82209907429036952849072140) (lf 7600896313666168111132) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 1062964971585765458) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 801722100888158228) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 1125997771565744178) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537051025421) (lf 9297978767246163886132) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 93466407550984) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694859) (lf 137447141064726) (lf 67626072694859) (lf 67626072694859)) (lf 9445872513900345131228)) (node (node (lf 101166882300068) (lf 88520618311694) (lf 101166882300068) (lf 101166882300068)) (node (lf 2105529) (lf 945832893064986636) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 9224317877447106904090) (lf 14966972575) (lf 14966972575)) (lf 3457357)) (node (node (lf 3288719377) (lf 882795697723179044) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 97859890626574) (lf 121509793849541) (lf 121509793849541)) (node (lf 68177238007884) (lf 1126007667169984550) (lf 68177238007884) (lf 68177238007884)) (lf 7600833256674315042832))) (node (node (node (lf 46182978256917) (lf 6862945487022662680606) (lf 46182978256917) (lf 46182978256917)) (node (lf 8120639541) (lf 909804095508938760) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771093) (lf 7453286327881157722132) (lf 134704738771093) (lf 134704738771093)) (node (lf 2039929) (lf 8707809069770579001418) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615890572) (lf 88520082333708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 1126010965704917000) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356763) (lf 1098986069003108374) (lf 138003676356763) (lf 138003676356763)) (lf 2105599)) (node (node (lf 26941055131685) (lf 1157515274120101908) (lf 26941055131685) (lf 26941055131685)) (node (lf 125358017413317) (lf 9002812825677532119052) (lf 125358017413317) (lf 125358017413317)) (node (lf 1810593) (lf 7453250307880231714852) (lf 1810593) (lf 1810593)) (lf 3514795)) (node (node (lf 32439284441139) (lf 141300800765990) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898083468) (lf 909824986230177806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 7231925411090868355114) (lf 139104127393965) (lf 139104127393965)) (lf 7526983234382605828120)))) (node (node (node (node (lf 42333143965709) (lf 7526983236581629083676) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 1062942981353209898) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 1099008059235991566) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132188794928) (lf 945849388155682858) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 84628054252200188107210772) (lf 9297996769550045495326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638576115739) (lf 111055640641544) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401673) (lf 1062930883839623188) (lf 5973401673) (lf 5973401673)) (lf 139105067229371)) (node (node (lf 1319065) (lf 129751030005768) (lf 1319065) (lf 1319065)) (node (lf 12819325087) (lf 6272559594774731063308) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 7748371185964799000602) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 130303739125925) (lf 8657354774) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564270277) (lf 9224434963340837355532) (lf 14564270277) (lf 14564270277)) (node (lf 974887) (lf 945846089620799524) (lf 974887) (lf 974887)) (lf 3506557))) (node (node (node (lf 43433863553039) (lf 9297933718055750565916) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322458773) (lf 1062957275004371012) (lf 134702322458773) (lf 134702322458773)) (node (lf 133605361377491) (lf 7748326146669990330388) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 9002920932959310135346) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 49481915809819) (lf 8043618178033072422952) (lf 49481915809819) (lf 49481915809819)) (node (lf 105015911276715) (lf 107756703236104) (lf 105015911276715) (lf 105015911276715)) (node (lf 9150562459341049888920) (lf 1062939679260966934) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 68727329366109)) (node (node (lf 3691323431) (lf 1157532865769537548) (lf 3691323431) (lf 3691323431)) (node (lf 96718788214909369626001440) (lf 7231817308207136849932) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 7231925402294775332890) (lf 6376054815) (lf 6376054815)) (lf 3440955)) (node (node (lf 8707709976289488437388) (lf 1062938033081122842) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132458688581) (lf 111055640641550) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 882803388063301670) (lf 15906726091) (lf 15906726091)) (lf 6420169578360718196752))) (node (node (node (lf 96767761850508) (lf 9150422815860589019164) (lf 96767761850508) (lf 96767761850508)) (node (lf 65424633159703) (lf 1126015363751493665) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 1062930883167961108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 909834884787814468) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280076) (lf 9298077847537477845046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 1062947375842476040) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 945849385739436054) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872510601273245884)) (node (node (lf 3087368235) (lf 10804838414) (lf 3087368235) (lf 3087368235)) (node (lf 9445588753034933305504) (lf 1125976880844161036) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 1125984577426210842) (lf 761945) (lf 761945)) (lf 3457359)) (node (node (lf 3288670225) (lf 1098968479837356068) (lf 3288670225) (lf 3288670225)) (node (lf 121509793849485) (lf 129749620146190) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057873101) (lf 111058593857574) (lf 132507057873101) (lf 132507057873101)) (lf 9297978747454954586128))) (node (node (node (lf 116558702772373) (lf 8043555122140730982430) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416639157) (lf 93461307047944) (lf 12416639157) (lf 12416639157)) (node (lf 8117540287063797563540) (lf 9224173758960495902740) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710259286072) (lf 9003074068540780544074) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 52228882915351) (lf 134151224172660) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091061) (lf 1126015363751493640) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1062960569982205974) (lf 138003407790235) (lf 138003407790235)) (lf 3449251)) (node (node (lf 24741897609229) (lf 765700457271476244) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695945) (lf 7748515293456293724172) (lf 1695945) (lf 1695945)) (node (lf 1712289) (lf 9224137738959569895460) (lf 1712289) (lf 1712289)) (lf 3375473)) (node (node (lf 3892756531) (lf 129751030005798) (lf 3892756531) (lf 3892756531)) (node (lf 12322848423588720623630) (lf 97864454127630) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 9298226494919463764140) (lf 9002812842170206535722) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 6641602569237720039448)))) (node (node (node (node (lf 41783321034765) (lf 8855148809891132719132) (lf 41783321034765) (lf 41783321034765)) (node (lf 93091568025198314593337364) (lf 1125993376136511530) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432081) (lf 1126034055449444366) (lf 14027432081) (lf 14027432081)) (node (lf 1974481) (lf 9224434979833511772202) (lf 1974481) (lf 1974481))) (node (node (lf 101165808427156) (lf 8043699237328807100446) (lf 101165808427156) (lf 101165808427156)) (node (lf 32439015923739) (lf 84664945688584) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 1125981278891327508) (lf 5973286937) (lf 5973286937)) (lf 140204578857147)) (node (node (lf 28590255439909) (lf 137449758998536) (lf 28590255439909) (lf 28590255439909)) (node (lf 12819226783) (lf 8707529812508821061644) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 801725399423041562) (lf 14832853149) (lf 14832853149)) (lf 3424553)) (node (node (lf 97318390243469) (lf 7919116310) (lf 97318390243469) (lf 97318390243469)) (node (lf 6040420427) (lf 81366410756110) (lf 6040420427) (lf 6040420427)) (node (lf 15369576617) (lf 9224434976534976888868) (lf 15369576617) (lf 15369576617)) (lf 3441023))) (node (node (node (lf 42884040622095) (lf 8043564128240474112028) (lf 42884040622095) (lf 42884040622095)) (node (lf 9002839869819446395028) (lf 107762945015876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 133055538446547) (lf 6272631656766815633428) (lf 133055538446547) (lf 133055538446547)) (node (lf 65978550091828) (lf 9002956961756329164850) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 119857371906203) (lf 8043618180232095678508) (lf 119857371906203) (lf 119857371906203)) (node (lf 138001528610987) (lf 134148203528200) (lf 138001528610987) (lf 138001528610987)) (node (lf 51133398278171) (lf 93461307244566) (lf 51133398278171) (lf 51133398278171)) (lf 114852675792889672658288700)) (node (node (lf 26940786663461) (lf 945832896219463692) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564833) (lf 7453223273088327909388) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 7748515301152875118618) (lf 14967070935) (lf 14967070935)) (lf 3473729)) (node (node (lf 25841409253391) (lf 84671053348890) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710733) (lf 84670314397710) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925291) (lf 1098976173398310950) (lf 1925291) (lf 1925291)) (lf 8043483056850111528976))) (node (node (node (lf 1220629) (lf 8043699236229295472668) (lf 1220629) (lf 1220629)) (node (lf 12349530290) (lf 1126029660020228204) (lf 12349530290) (lf 12349530290)) (node (lf 121510330785989) (lf 7231889370199221420052) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298262528114529304756) (lf 945863681806843972) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 121506572230805) (lf 8043699252721969889338) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094074925) (lf 1062957271447273480) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 1125993373518610454) (lf 138003542139083) (lf 138003542139083)) (lf 14093889002893308837950)) (node (node (lf 129205167038635) (lf 111061479538702) (lf 129205167038635) (lf 129205167038635)) (node (lf 5100863557) (lf 7748398199865981878284) (lf 5100863557) (lf 5100863557)) (node (lf 106390194915959185433296928) (lf 909817289648685092) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539285)) (node (node (lf 11879702673) (lf 93469293232166) (lf 11879702673) (lf 11879702673)) (node (lf 121509793800333) (lf 801734195516096526) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 115456640434214) (lf 130307900154029) (lf 130307900154029)) (lf 9298077826646756917264))) (node (node (node (lf 30238650343447) (lf 8043591150937750011934) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 115454223958024) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834291348) (lf 882786898744475668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410180837560) (lf 9224471026222716846154) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 86441664369572614550765582) (lf 88520618311688) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9298010295745849426076) (lf 1126034055449444360) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224371956933029609626) (lf 1062964968028782614) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408145)) (node (node (lf 59926672416805) (lf 909808493555621908) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 9224254819355742208012) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 801730901544681508) (lf 1990891) (lf 1990891)) (lf 3506545)) (node (node (lf 102266796671155) (lf 8658010150) (lf 102266796671155) (lf 102266796671155)) (node (lf 1712335) (lf 1062957271447273486) (lf 1712335) (lf 1712335)) (node (lf 17114734799) (lf 7748515309948968140842) (lf 17114734799) (lf 17114734799)) (lf 8043555118842196099096))))) (node (node (node (node (node (lf 40134926082057) (lf 8855392002071987912728) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 882798990016725025) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1098989367538040846) (lf 7583965263) (lf 7583965263)) (node (lf 139654084772046) (lf 7748542331546732412970) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 47281013456919) (lf 7527109338470707314718) (lf 47281013456919) (lf 47281013456919)) (node (lf 16711622809) (lf 81366410756104) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 909808496508747796) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243499579) (lf 1098993765719113810) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1318945) (lf 93461307203592) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 909804095508955148) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 129750291808278) (lf 8389369947) (lf 8389369947)) (lf 3375385)) (node (node (lf 90673421238059478307651596) (lf 1098966829697499156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101460473106039078920) (lf 9224281840953506480140) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876133) (lf 882795694837497892) (lf 1876133) (lf 1876133)) (lf 3506553))) (node (node (node (lf 94568470151309) (lf 6862945485923151052828) (lf 94568470151309) (lf 94568470151309)) (node (lf 99517816152213) (lf 909824992068845618) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033618231379) (lf 909808493555531796) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 7748515314347014651954) (lf 16443662515) (lf 16443662515))) (node (node (lf 32437673631771) (lf 9298140884738121613342) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 1125984577425457160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 1098962979258581014) (lf 14564384921) (lf 14564384921)) (lf 9372081034555501002938)) (node (node (lf 125906229502117) (lf 1157515273583230988) (lf 125906229502117) (lf 125906229502117)) (node (lf 516153) (lf 76968364261388) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 1098962979258679322) (lf 14832738461) (lf 14832738461)) (lf 3522861)) (node (node (lf 130303739076749) (lf 84671052693530) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860593524939) (lf 945837291111350286) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355549839560) (lf 882798990016725030) (lf 136355549839560) (lf 136355549839560)) (lf 5829855753602429288464))) (node (node (node (lf 44531361882121) (lf 8043600157037493141532) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796951) (lf 111061479899210) (lf 31339772796951) (lf 31339772796951)) (node (lf 46734814781461) (lf 738671710668357652) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 9224434984231558283314) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944730714125) (lf 9297996778346138517550) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260044443) (lf 945849385739436040) (lf 138001260044443) (lf 138001260044443)) (node (lf 52232909905947) (lf 129749620146198) (lf 52232909905947) (lf 52232909905947)) (lf 139105067180253)) (node (node (lf 10920724719606218129416) (lf 76973733060620) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 2105533) (lf 801717702841647116) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 909811795043631130) (lf 17114587351) (lf 17114587351)) (lf 3408201)) (node (node (lf 104465417232554) (lf 765702099425329185) (lf 104465417232554) (lf 104465417232554)) (node (lf 100344827939109294114897932) (lf 1098968476816801806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 1062957271447273510) (lf 68727060930637) (lf 68727060930637)) (lf 6420241635954756255760))) (node (node (node (lf 28589181566997) (lf 9150566931048665137180) (lf 28589181566997) (lf 28589181566997)) (node (lf 3825655833) (lf 137447611514998) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319253) (lf 765693308432629780) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440148023) (lf 1098986069137719364) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8117288054694580748428) (lf 9298140900131284402234) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 1062960569982205960) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066907) (lf 909834881834975254) (lf 122610245066907) (lf 122610245066907)) (lf 1056893)) (node (node (lf 128655344107691) (lf 137449758998542) (lf 128655344107691) (lf 128655344107691)) (node (lf 125908377247941) (lf 7453286323483111211020) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810649) (lf 1125990074983694372) (lf 1810649) (lf 1810649)) (lf 3440993)) (node (node (lf 16174686377) (lf 107756703236129) (lf 16174686377) (lf 16174686377)) (node (lf 8707800064226900869260) (lf 1098971775351734286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 134148338384934) (lf 139104127590605) (lf 139104127590605)) (lf 8043483061248158040088)))) (node (node (node (node (lf 39585103151113) (lf 6641539521041959993372) (lf 39585103151113) (lf 39585103151113)) (node (lf 33538661834773) (lf 909820591874850858) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436416017) (lf 1098993765584617486) (lf 5436416017) (lf 5436416017)) (node (lf 139653681889454) (lf 9224281857446180896810) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 13745439023113) (lf 8043618172535514284062) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487963) (lf 1125981278890524680) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967038163) (lf 945837293527777300) (lf 14967038163) (lf 14967038163)) (node (lf 140204713140467) (lf 9224471044914414518380) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 270353) (lf 111061479538696) (lf 270353) (lf 270353)) (node (lf 8523341855) (lf 76973732904972) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 738675003834531866) (lf 6241820701) (lf 6241820701)) (lf 3490073)) (node (node (lf 130304007577771) (lf 90168610816022) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712329) (lf 9224317869750525509644) (lf 1712329) (lf 1712329)) (node (lf 16443547845) (lf 909817292601770020) (lf 16443547845) (lf 16443547845)) (lf 3416479))) (node (node (node (lf 918828892453732493) (lf 7527046286976412385308) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702591025317) (lf 1125997774183022642) (lf 134702591025317) (lf 134702591025317)) (node (lf 6040502355) (lf 81371779481620) (lf 6040502355) (lf 6040502355)) (node (lf 1126034063570387122) (lf 9224254840246463135794) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 31887850700827) (lf 9297942731852075089960) (lf 31887850700827) (lf 31887850700827)) (node (lf 103916399583387) (lf 90167872618504) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 882795691481792534) (lf 16711885001) (lf 16711885001)) (lf 2072701)) (node (node (lf 125356406571173) (lf 765700456734605324) (lf 125356406571173) (lf 125356406571173)) (node (lf 466993) (lf 1062926485121318924) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 7748398207562563272730) (lf 8523604059) (lf 8523604059)) (lf 3473717)) (node (node (lf 8707655931444491223180) (lf 909815645750247450) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 2550317070) (lf 1679437) (lf 1679437)) (node (lf 136355549610152) (lf 1098971775351734310) (lf 136355549610152) (lf 136355549610152)) (lf 7895891089861657165840))) (node (node (node (lf 82209907429036952849072136) (lf 7822257242551085383708) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 1098993768604794962) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 882786895388786708) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641074869) (lf 7748542345840383574084) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 51129237069837) (lf 7822257255745224917044) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 882803388063301640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 801734195516096534) (lf 50033349713947) (lf 50033349713947)) (lf 9445872513900345131196)) (node (node (lf 1400875) (lf 10804707342) (lf 1400875) (lf 1400875)) (node (lf 1450145) (lf 1062926485121449996) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 1062934182374506522) (lf 17114587295) (lf 17114587295)) (lf 3490125)) (node (node (lf 7583703087) (lf 909817295487451172) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 107756703236110) (lf 130305886871749) (lf 130305886871749)) (node (lf 68177238007852) (lf 945866977925742630) (lf 68177238007852) (lf 68177238007852)) (lf 8043555114444149587984))) (node (node (node (lf 117110136316053) (lf 8043537107742221467678) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 945832893064773640) (lf 3825541145) (lf 3825541145)) (node (lf 121510330671253) (lf 7748434233061047418900) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393817) (lf 9002956974950468698186) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1302559) (lf 10805583886) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 1062964968028782600) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 107760058925078) (lf 138003407855819) (lf 138003407855819)) (lf 2105597)) (node (node (lf 26941055131661) (lf 88520618459156) (lf 26941055131661) (lf 26941055131661)) (node (lf 125358554284229) (lf 801717707405148172) (lf 125358554284229) (lf 125358554284229)) (node (lf 1777873) (lf 7748398213060121411620) (lf 1777873) (lf 1777873)) (lf 3539297)) (node (node (lf 31889461510195) (lf 115454224154657) (lf 31889461510195) (lf 31889461510195)) (node (lf 1695823) (lf 945853783786012686) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 7453286339975785627690) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 7895918115857467949080)))) (node (node (node (node (lf 42334217707533) (lf 7600770212876601507868) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 1098971778372239402) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 129750291808270) (lf 14027448465) (lf 14027448465)) (node (lf 1657395039200477232) (lf 9224317886243199926314) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 84628054252200188107210760) (lf 9371783745845017919518) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67624193450035) (lf 115454224023560) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401625) (lf 9224434967738883866644) (lf 5973401625) (lf 5973401625)) (lf 139105067163835)) (node (node (lf 1319057) (lf 134151224066056) (lf 1319057) (lf 1319057)) (node (lf 12819292335) (lf 7231790286609372577804) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 738675009203240986) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 103915460059277) (lf 93461307203606) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 1098955282812141580) (lf 1663051) (lf 1663051)) (node (lf 24025940006) (lf 9224317882944665042980) (lf 24025940006) (lf 24025940006)) (lf 3539325))) (node (node (node (lf 43433863667727) (lf 6862972507520915324956) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 1157554859760517188) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119861130461395) (lf 9002704743684521541652) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329169461) (lf 909824989183164466) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073885339) (lf 7527055302971760164908) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 111055640772616) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1098968476816801814) (lf 1794139) (lf 1794139)) (lf 68727329366077)) (node (node (lf 3691372583) (lf 909815644810723340) (lf 3691372583) (lf 3691372583)) (node (lf 1564861) (lf 738667307253137420) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 7748434236359582302234) (lf 8523604047) (lf 8523604047)) (lf 3375425)) (node (node (lf 1433647) (lf 1098966830100152346) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 115454224023566) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 909824986230177830) (lf 15906726059) (lf 15906726059)) (lf 6862891436130552741904))) (node (node (node (lf 114359947894924) (lf 9297996768450533867548) (lf 114359947894924) (lf 114359947894924)) (node (lf 104465954169010) (lf 1126015366369067090) (lf 104465954169010) (lf 104465954169010)) (node (lf 102762974726248130400518164) (lf 1098959680723795988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040563618513076) (lf 9224281871739832057924) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663781805736230924) (lf 9298086854736732602422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124077) (lf 97864454127624) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 1062942977795899414) (lf 121510733439179) (lf 121510733439179)) (lf 2089087)) (node (node (lf 3892674603) (lf 93469293232142) (lf 3892674603) (lf 3892674603)) (node (lf 1613893) (lf 6567806579146423091212) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 765702099425345572) (lf 761937) (lf 761937)) (lf 3539279)) (node (node (lf 7583703057) (lf 90167872618529) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871693) (lf 134148203528206) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 1126010965704917030) (lf 132507057873069) (lf 132507057873069)) (lf 8043618164838932889616))) (node (node (node (lf 116560313385109) (lf 6862972508620426952734) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416639145) (lf 97859890429960) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406036) (lf 7453367392674450538516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528070710125068344) (lf 1062960570653573194) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 34636696870927) (lf 137449759055994) (lf 34636696870927) (lf 34636696870927)) (node (lf 12684992669) (lf 1099008059235991560) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 1098989367538040854) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3482023)) (node (node (lf 59926403964965) (lf 1157518572655034388) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761481) (lf 8707745985290935238668) (lf 1761481) (lf 1761481)) (node (lf 9445732885817342951584) (lf 7231925407792333471780) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408241)) (node (node (lf 102816619602099) (lf 134151224066086) (lf 102816619602099) (lf 102816619602099)) (node (lf 1504253957957607438) (lf 1125997771565187086) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 17114734827) (lf 801734200079564842) (lf 17114734827) (lf 17114734827)) (lf 6862963498122637312024)))) (node (node (node (node (lf 41784394776589) (lf 9150296715071022415900) (lf 41784394776589) (lf 41784394776589)) (node (lf 101716973740197) (lf 1125993373989027882) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 137447141720078) (lf 14027399313) (lf 14027399313)) (node (lf 1974449) (lf 1098971775486558250) (lf 1974449) (lf 1974449))) (node (node (lf 118757994471572) (lf 8043708244528061857822) (lf 118757994471572) (lf 118757994471572)) (node (lf 67623924949035) (lf 882790193923571720) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901657) (lf 84664945688598) (lf 8120901657) (lf 8120901657)) (lf 138005018534075)) (node (node (lf 2953117733) (lf 88520081391628) (lf 2953117733) (lf 2953117733)) (node (lf 17114325167) (lf 9002677717688710758412) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 882790193923670042) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 130304007577765) (lf 10805493782) (lf 130304007577765) (lf 130304007577765)) (node (lf 6040436811) (lf 765693303332175886) (lf 6040436811) (lf 6040436811)) (node (lf 16712081609) (lf 1098968476951674916) (lf 16712081609) (lf 16712081609)) (lf 3473791))) (node (node (node (lf 42884040736783) (lf 6862999529118679597084) (lf 42884040736783) (lf 42884040736783)) (node (lf 9002857884217955877012) (lf 1126007669787672644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 6567779561946705330196) (lf 1744981) (lf 1744981)) (node (lf 68177573347380) (lf 945853786202193970) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 981886983952629915) (lf 8043699245025388494892) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528610971) (lf 7919157256) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398212635) (lf 97859890626582) (lf 51133398212635) (lf 51133398212635)) (lf 114852675792889672121417788)) (node (node (lf 31338833174565) (lf 1157540562351046668) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105535) (lf 9002749775282748817420) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 9002893898167406329882) (lf 14967070927) (lf 14967070927)) (lf 3506497)) (node (node (lf 34637770743823) (lf 1125988427864424474) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388872717) (lf 90162503909390) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250187) (lf 97864454127654) (lf 16846250187) (lf 16846250187)) (lf 6346391609265000529936))) (node (node (node (lf 29139004497941) (lf 8043708243428550230044) (lf 29139004497941) (lf 29139004497941)) (node (lf 12752191671) (lf 1126034055449444385) (lf 12752191671) (lf 12752191671)) (node (lf 134705007206611) (lf 7453250299084138692628) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040562678857908) (lf 9224317900536851087428) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572230797) (lf 8043708259921224646714) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074909) (lf 1098986069003108360) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 909824986230177814) (lf 121510733373595) (lf 121510733373595)) (lf 17114816735)) (node (node (lf 129205167055019) (lf 115459526115342) (lf 129205167055019) (lf 129205167055019)) (node (lf 5637734469) (lf 9002776796880513089548) (lf 5637734469) (lf 5637734469)) (node (lf 1827037) (lf 945846087204519972) (lf 1827037) (lf 1827037)) (lf 3359063)) (node (node (lf 11879686313) (lf 141298653020198) (lf 11879686313) (lf 11879686313)) (node (lf 130305886822541) (lf 882798990016725006) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 1126015363751493670) (lf 132507057823917) (lf 132507057823917)) (lf 5829873772398985314328))) (node (node (node (lf 47830836387863) (lf 6863008537417445982238) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 129749619949576) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 9224254823753788719124) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 1126010965705277514) (lf 2056315) (lf 2056315))) (node (node (lf 104464343359642) (lf 10804707336) (lf 104464343359642) (lf 104464343359642)) (node (lf 4228341815) (lf 137447141720072) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 1098993765584617494) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440913)) (node (node (lf 33538124849165) (lf 909815645347594260) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 7748542315054057996300) (lf 44535120437257) (lf 44535120437257)) (node (lf 16242262244) (lf 9224173767756588924964) (lf 16242262244) (lf 16242262244)) (lf 3539313)) (node (node (lf 1089973376620331187) (lf 137449758998566) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14966972619) (lf 1098986069003108366) (lf 14966972619) (lf 14966972619)) (node (lf 17114734767) (lf 8707746001783609655338) (lf 17114734767) (lf 17114734767)) (lf 9297942723055982067736))))))
set_option maxRecDepth 524288 in
private def p32902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc624d8f8681430a0c050476f8dce3dea3b6c6e91e711d0e0858f4284af09dc12b46778dd219da33ac6e90ce9035608580d481a7042c06940d78216035a36cc6e50db11b6e37286da8093043c024404b821e012a339c6e90ce51aee37386ba80a3043c028404d821e0132309c6eb0c2502660868098812b043404a4097821a025a35ec6e70d791b0637386c08d731b9c35c46bf8dce1afa30ac6eb0c291c9e3a187268e371db438d47558ef61d523a6c77b0e991cae3bd872a8ed31e143b447498f0a1d223b0c78f0ec11cce3c787328b2f1e6c3b885968ed31dcc2cb455d8ede15723b3c7690ab91d963b3855c8ec71d942ae473f8ec6157219ac73f06691cf639e8334809f043c02740fd821203f27bfc6ef1efd016608b80589ecf043c7b346198dd6186241ac27d10693c5620c8f149dd709f47754057822e015a02ac11700a9016e08b805a81d3044c07440e78226039a075c11301d50416088810481470454051409f822a027a36ac6ef0da919f6378867c8203044408041038222040a371c6ed0dc51b4e37786d28da31bbc36846cf8dde1b3a366c6ef0d993bfe08b8f828e770bdc77f4145828a0cd439d871d8f0a1c727cdc6af0d553e663088f0587de182a3a0c3350aba3c143a04737866a0a9c39887369f2f1cdc19a4f95866a1d0c3a047298f361ca27c9c5b70336059a7c8c6b10b993e3e020803c9f1b13c41d64f8b82b617c23ecc8bb0f9720b400a87ca8fa31f443ec80370f853e26019803510f100fe078803e9f0f042c030826f01313e1600181d100263d22328c6450ca215fa02cc1e100b13e0e21081e900b53e0620c85190aed185e37586169eff195429086d09efb1bbc140864d0cf903b608980ec9ef70b9c35f4f798b160db27b8c55f0ac60fa239cc5b10c1d099617086e70392172c13287391ee13dde2f68f3e9eeb043c00a851301ad3dce08582e30026035a7b8c6e70a1a18dc3604f6f8c4a119c21d470184e6127c2ae870101293db637986f11e970e347a5427184e2051a7b5c3d100513da6030850f1e791c0e3b687029ecf075c208804c9ecb05ac0164f6388e20dba7b0c5830afd3aae2c88eaa9eb314547a186c111d31e5438cc76d0e3121ae313857e8e731e3439c48598b1e15fa411c8e910d62164056882291d33d6444b80a911d13d7e2c8858903693d761b183ec9eb716242f84f598156029c4544f578546055a218c43109213d562c983709ea7164c1b74f51821a145402f8f428e3f1dec38f4f3d821a3cf27a7c335012e1cec385c7850e150d4e2b9835306a2016a7a6c73b06693d2e2c285a6860f183437986ed06a20cfc18381c69e93043404c80511e8f1c2c3c286fe8e1f1db43874f318b1a3cc27a2c5b10c0d3d0e17380d69e7318d479c4f338aba1c0638587850ecd1bde37b87008eb73ccc3ad4f418b62182279fc58b06e13cf604c871301ad3c06266842e8f071644096477988e23c02382c37d06b91bee37d87048deb0cd439d86f50f0619da389c7130f1e1c223a5c6f70ef1197e3bd874a8cb3197c2bd86589e77017423e461983ae104430c4f3985c21b023c6c78f0f193cde316857e9e6b18942bf4f338f0a1e42388c6fb0e213cc62d885f09e5f18b41024f2d8c560b141024f2b858a02ea794c08f001d3c9e1a8833f038d3c9610d81229e47133421643078b7a181a132c30704ca0cd241ac1df024a0532172c2e505b60b5c41a42e5905a0b9442b4f21866a19d4781873a93bf277c06b476b8aba1dac22b4f1f8aba1b743cc87629e1b3c3427c4f1d8b2604b278dc58702593c6631582009e2f12a423b4f0f8a7e25b47874935926624d41aa4f1586c6147c1f2496d8a2e14641b8496b92da25ac1aa4f138e720cd2788c1a3025d3c3e20a838b0aed3c3621b84390c5213f277dcefb06693c2e2ca8c7c9e1316dc1f44f07853e07d2782c6fb0edd3c0e37a878293bf1574389878f0ec903464ef80d08e471e3c3914f018b060dc277fc1130a4e0094075476b8eca1d663c787588df31be43b5855c9dfb0b9428885cb03120f1c392874f8eda1d3a77dc7370f331e6c3cc4d979b2e133c6c8472d8f1e1cb277cc2a11bd93bde2c2836e9deb16cc2fa42bd857a05a2779c5b30be5249e2c9812e924b249c49283549de3077c178812503553bbe1ef81ac9ddb188c7694eeb824a0bc411c4edb8b663b6a774c5b31dcf16042bf4ee58b1a164c1f1409d822a02724efc719066a1be439f497192de25c41aa47e9822204543f449dd93ba277c1aa4ee38b7e15fa76fc0731dbe01e2770c2831dbf12b476a4edd844e01ca4bbc97512ee0d5276dc58b0afd3b66315857e9daf045425880a09dab045405040ff82220c5407f4ed38b8215fa768c5c30afd3af61738ebc9d9f16f42bf4ecd8b860eb2765c5bf07593b263158ec08e631e6c3984ec58b863b12763c5bb07593b1620083ac9d8716f416181689d8316e42bf4ebf875e0e7236ec6e50db93af63738515066a035c39c8ebb8f1e1c4a75cc6eb0c2e3ade19a87790ef61cf275ac6e70dd6173a759c38d06f53ac60c980269d5f189c5cb4ead8b2215fa3afc79b0ebd1d4e3ba879b0ea53aae11a812e9d5306f40ac4ea781e202d2752c4cf073d3a8e314857e9d43031c0594e9f818e01b274ec24f03e93a6e10a81f29d330edc1ce4e9783060ef474ac0c70041) (ReplayFast.packedGroup 6 0xbd42bf85b90da542a627783aaa14f0f7c1b650a582ca0c4c0b350a38c36428418f8606a143186c305509f8a32147c21d509d805a00a40f0805aa137159c071909388c241f603c807504fe3b52820c5810b620f8480ec61b0be53fee2dd83d507510c1e18390409f530c1c7d44f81860e3fea787c3072039139618384e48aef0c1c7c04355860e3c3a169c3070aed0b461838354847f0b4419b82d2847b08fc1a0823ca0df0d4c45348c98152215a463c8c711921a044624f278c5a10f2772c17b02a9292618786da946f18a476949ed8f321b6a4a1c85d113a029c46e493589e602f243ac8bb105e029c439435186a220ba379c80b10ea02ac43846f18b820b1c0b346ef8a2a035a048c0910e811bb63168202867f0a8c0ac4307867e1bcc37886ed0b4e0dd41834573849a07c22b5c5c120dd0d4e47380a710d10cfe83e833f149241f419f859513d90cfe19f86ef20fa15e42b9856b126a3b940c9835302cd24d62bc86f30dda181c3788375212616ba1a9c33f0dde15e437986ed0c12056c1a9802a8ddf15e437986ed1e4e18221a8c0a910e50cfe1a88585067d0d462bc86f30dda0d36303834787de0e6a19fc351069a0d1c19f86ef077a24d41db86ef8dde28dc1dc8942a133133c2165097888a0d7a84ac0d90059424e1a8834d029941f62bc907ca1231344217488d911a21fc04087ea912f1a0444b508f87a20ea2846c6b70e81422e0c9812aa11305ac1d94f6d896e0e7a377cf6d0ddd41fe10d81209e8313341ce46ef9e823c9c83f86f30dde15cc2b585b70b0217c42f7908783360f92842c2c71f25420e2d8857ea0cf419c30a5081853e056283fc5b520fb1bcc37684010c0d41ee0b5811ea0f3111421450778b6e066c0b250758b1a15fa839c78d0ec541c61d7839aa0df0b1c0b4506d874213da835c2c102d141a60fb812ea0cf1d2c3cf50658b663ab2831c5b507ae0ea27a0c6f30dda3d02830c5b50751417e08787670eca1bdc385804f065e0262073c0e701d60bcc03b505d8a2e13f2824c62b2091416e17b81b0a0b312a4250837aa0af0e2c1b750558c5213cc21d505386fa16aa828c4871fb9413e3c68f12a09b121c2155011876e4042825c5a50cb541261138202a08f161c2bf504589e6400a821c05b0055410617881d906a940fe35686a50a36406249fc93f12760d5281ec3f70ea6185a81dc6230caa1aaa81cc4450c7d40de12781f0a06b111462b5033877a0edc5a450319ffe04b2817c16b02ad07fe12181fe8d53121c3544efb9df61b6a816c16b1f9940ae1148200845f052c1178782a05310fc813c4b70859016620e8058a04b121c80f502388a6406a810c17b003d1a5e34b865ca03f09447ee501d8c5210ec21c848d09c9406e1db8360a0330bd436a501784f619f2804d0090051098612881f484bb098419c825ca02b0a7474e500985ee06b2049c59501253e662c2838d06d9024e7cc80931abe40246ad9013876e18a4808c39d201f12dc21d900d887e0d82805c461087540262dc80931abe18a47f44f99a0120edc7cc5009a01216540bb8629201616e40918fed1b9208547de8db4a01718a42dc8fe8a013024c2ca8dc5198a16e47fa88591b72401e7dc8ddaa00b0a1433e44e589b213942bb50038c5210f27d4c0d91ed202f403a807905660afc0888fa8a00316e47f64fff840e07c27fec2c51ed134fe2dc8858986734fc2248c329ff702f408980df0aed3fb63118f609f3316e40bb8f989f7309447d549e786e210fc21646a984aa022a353c6a90afa1a9a1d9c141023d0a9e209836c812716547f685b90b8a0e5c0498ffb1ab63ebc7a18c3b1a1e3ee40b5817b166e0364013802d083a0f8c2af84e1018202f415f8104812716e40bb8fff1ffa3e64091811f02ae055475a8f43085e0eec1db83b304d20c0416a81cb0986279c55a82a70e82024c0444ffd82ee16e47fe4fff890e05dc7fecfb919813fb62ca8fec9ff312dc2174fed9ff23fb47fdc48719553fe62dc88591fea3fe47f6c38d1fd93fe6243866b19923eac65f4ff78e360cd27fac62b1fd1278610a81228e670ebc21f8370854f090c180867f0246047c16a81ed03960a9c4f087329fe716ac2d382851fe3129433e4fef8cca18f2399c7331e253fb677b843f08553fae0bb8fbc9fd316142bf4fe78516090c1024fe5896e0e727f1c17702453f860de81549fbf133c1ce842d075e10fc7aa4fdd811e02227edc25103e13f663a586169faf085c0f84fd5883a016a7e9c233025d3f46347857e9f9f1b7c3034fcd8516055a3c0c7810f1a1af27e5c3dd06e13f2618c81049f8f081c0f94fc5896e3da27e1c22b1ef53f061db8fbf888e0d827dec15702463eee1458f389f730edc7ccc155073617440db8f989f6f0be436a4fb5842607c27d9c44908553ec60db81548d8b188c36286aa9f5f111c2154fad8082007a7d5c21503e13ea613f83549f4f0a740fa48598c4621627d2c21302453e8e14e8fa183e6055c1038f9f82d604ba7cec5b91d593e1e222842a9f0b1be43d04f8384523dea395c1c10e561cf27bdc62b058a080a756c6231d593da606c80c09eb30ef41cd49e193c23cb44d14f43899e10ba79cc20704053af606c807893bf18543a587668f37042c4ef40d1821603423c7c40f1f091c0608687008f0b042c7ac477b89363da23b9c10b1d79)) (q (ReplayFast.packedGroup 6 0xd141a787f1114e1dbc35e86350b9218c443e86f31dd604940f581ad029e0a928c9c003081e463e04c912d818e0142463c1110dd61ba445185a11149167608886b5014e0d142b6859d0dce42b4453459d8d6a044405386dd022e1f14001889900be081c16c804b0ae2041c08985750ada0cd438c8f751286231c450835b06c628fc1f1859d0b7e15fc7f6862908e5231e7ba8113022a10fc287807b1ee6035c7d6894c90d300040ea912d01311ad608986b510ce21a236cc6610db1219e2b6834521591d5e2b2833d22e51ad6088811310360c0c08b87bd0dba1abc16d918f10ce09cc24f86b50d4e1d5c0e681d7107a17fc43247578d5e1a9c13986e70226045c3de81111036041c7ca87570efe231c75c88650bfa217c29c803307ed1ad608981110096159419e8a5d0dc6208c0888113103614ec37381170f7a041c8c9886503ae10447ca87410f121ad433b51938222044c40d853b0dce045c3de81070db61e743d087a31e063e5433b81cd0d6a20f437c86010812217a8c7c6af0dba463c3539192a32b193c43051938096044c08b87bd123a000c000885b0b4a20a28c8c0011239463e35785710aca0d2c19e86e30cfa16e431186aa8097159419e867f0dc6012a8c6c11702221f040eb889090ab0444089889301522152464c111022623228c5c111022604543f080a90fd546267b380c70129417e43380a71149231e08b81130f7a447420488650bfa217a3f8c0a70a2a229a36ec111022604543f880a70fcd012e2b683450cfe1b4c08b8111020e044c08a88230dca46148c1888f0fae239c42888010a76145436e81d703aa073447188b5118e16842d1860111ca236c46f849f0006103c019876720be1bdc063804a8dbb044c428856d068a19fc36988e70a2a0b9c088888f0a760c3c08a8801022e1f5c372810723123e543d186dd2316238c33088e50b3e236c207849d0e81462e0838f950efe045c88e87d6a3130444447853b022a200408b87d70dca041c1378273116a23942d088e30822169430b88db0efa127437c5187809e1bdc39e4ff780fa099c7fb80fca30b044408986870d0641ba8c1c11102261a04464c8c91129460601481b4a2ff09d412f517d83b206d2622c47f085531066208c45088e3612620c445089231028bdc2ab040545e61548202a2ef05d408f517582160424058401b8216043c00d40a384fe01bc25680a28a3b14740755173a0021b8a8b8c5c3075145be01290e8a2db12b4239516b82ee055a8b4c5b30c461b0c3555167877a0e72860c1a70b1a447c1ef85f3218217d28b2c62520e9458e03680ab03e5432e160822703fa080c2be857b20d6059c09681d9062e06448655161887e01e28afc2c1219d457611486270cb9456e101827504094566109812303e6455e0b5828b02cd45562db858d21d9435e188812f21ae1e0a85dc4130c52427c3149003217610ea8a9c4591ded4546223842ca29f418429f83aaa29b0e342c285aaa29715d42b683e32269452616380ba9057060c08f47f5822604543fa80611055451e14581f2a28b16544c95143890e10ba8a0c345069e06b489b513f822604441a2833d218944f62ba856d1fd215fc2c083eca2770a2c05d51398d62114c10d863ea26f045c0898026a26b045c0898028a267084c0f951319d3a267a897c34b068a0d3c19e893f088e24ca896c70b1e991c4e19283270e26035a895c2e70d7944a63138200a24f000447c512580c20d7a891c43f040e01ea890c57b0afa0bc417a85f4a23f069c09746438176147407641b38b5216ac25782810c8619f20d7c1af068606ca88ec1d70822185a7a3c273093e025c7a3804ea2370ec41da87648ce709cc33950d58a9e0412081c62d020603fc10241038c5a0c6486a81030a8610f288cc4d10859445e1d583f907fe427428e84fa833f06940cf82d0833b06740d182d0a22b07740154f7f85ea3dfa889c6c30d493dde7bb8658a22310fc03a510f8326059a886c51b0da544260c99108a21706542c685f2a21305940b390a521d543fe29290fea20f11141b05105832606541f65103895e12ac7a951018d4e1ab431186d4a1ff42c436990fd85de059a87dc54b216543e62e183a90b263d541d5836d095214fc28b841505a5128e29e84a2a1ef0ee41ae50eb8326422c87190eb025d43d6358863ea1e741cc35e50ed82ce0594095812f21ca0ba487650eb85d243aa878c5bd02c943be16380c0a1db0c4c875c1db05a143a629380eca1cf148c07650e5825e09f409550e38326422c13e812ea1c318946de50df80820032412c51f05a50fae119882487cf0fac2b483e6a1bb13341cf50db8b7a059a251c4a30aed43661588166987f111c61f43cd879a0e2c16950d784ee433286ac31921a7152408250d18a9a153c30750cf8b86059a866c1df05d60b42865c27705a14326229835ea18f044408982c101753b7608981151db9431616580ba900b044c08a80748fdf045c0888115100a1ebc01987eea18718b421c50c185ea17847bf8f54a17f17c42f982f5217b149436850bb8942151416950b98c56080a85bc3b7073510c62508430a16b14543c68ebb0e461afc06a82a3030d42ce18d86e2a0c30f3c83050b185f217b436950af8b3a15fa856c6d30b7222c67f686d4904b038403947138e2602523f9c7f31162018441250ab8c8e) (ReplayFast.packedGroup 6 0x208a35ac1110612044c1a2856d0dca1b9c41188c711290d4e08883090192462c24d849d11162214338859f231a04444488603022e1f042d2886d0002014438183528ce3044408b87c1022620442ba856d002200547ae88868c07044408b87c108af104420788910b3e22120a3c0c90222044c18488110a12045c3e0918b020e1be43b1855d0f2a1c8475d87590df61c440a388910b42167c436888503aa09bc8c941478192044408983091022142408b87c12316012c1a285750ada18440eb84570c621b54464876f0b8e172444386f3028e222c29b887b04d63d448c980111eba221229bc1110226204417381170f820d2c1a2853700221bbc028805d00020904092886c8a6f0d142ba856d069e06d41f68587024a0d8c2d541478222045c3e0811310220d141a780610c6e1d0c43d8011036a0464092886d000209bc0a344578222045c3e0811310220d142b6912b112a1b54325864d111621ec13582df2326115a184c1170226032405487b70c06214c20881d7022214dc41183090a62012c337c6db1fb21e7a301c111022614dc41186e50612045c06480a90f6e14c48c5804b10ce1b6c46486a70f3a1e843d1850714ba3c0c30188550b4246444134603822e044c3db810704e6127c33b86f90d6e10247ca884d039a180441b45378612045c08980c901521edc298804b0ae20d2c083853710a617fc2fe85f710ce20dc426860311920734018840912c2259c373900112ca19f44b188550cde19c48464537819215c42b2834b067a14dc38f88548a6f045c08980a90f6e10440eb86eb0a62462c083849f0a6e044c1a2856d0a0e215c36986910c07044c1a2856d0a0e140c42b884f0ca21b5229bc6f906a71df430b4309822603240548111061e0c2c1848823106e180c42240c98222044c29b888f0192238c1a98539861e0c2c41185ff11890d4e089853710a2044444780c911c6219c1a982e70a2a045440086b511ca127c139871d022e1f5c02581070a72208c29d86db0f421e8c37c8f95081207343c0c8df0c02231229cc1170fae044444781070bfe17f446288df039a14e420487408eaf14ec524470f8f0219da064c1150a6e200435a88e5093e09cc38e811310a2045c3eb8111111e041c1a2856d069e075c208877106a61b4c36a86230e1e032c16f82e30192033446888bd1e92194c00088b5024a3b4c0d6470f8222223c089830f0eae208a065c8a50822075c3a083350196033c381870f1ece03c404a48a583ae22923b8c1d7093e09cc1738771114b03ec07c80f5066a1c0c38791888ee30b9c28a841103ae127c13987410aba03dc07986fb1ece031c38046b58e3a14dc08a88010226045c3eb8111111e012c2b8834b230e1ad4137826704d622d446988d10b423e144718823082214ec33e81151002044c4288111111e041c318864f0c9a23841a9850f093643ca38ec5370222223c0258113068a15b437286e711ee208c1a9869111611ad629b9197230e1ad408a88010226214408b87d70222223c0258107068a15b41a783351e263d34381870f225a1e3438e88db22e622d4000877111c2229436a83530b3e14543b7814711c6046420885c900a222f400881b4a2e714dc8cb91870d6a45ca8cbc111111e044c187830910463e144695187822614dc4288111111e0d142b682df05ce23448cb8352a2e70454400811310a2045c3eb8107066a44b42d288daa25b1c3c381849d23252296318864b06a6145435e46b5822e1f5c0ea81d7116a168447145378096045c08881070dba1ad405382d90f8a14dc2ac85550936127424f88a11132229417f865511de3e540ea81d710de168c45148ef822209bc2d2886e8cab15c41a581110f2e19f4318864b0ca921a62b8856506960cf438fd1730cf90bfe088811305fe0c1444086ff9f0a208a29bc1110d6a029c08b87c505b21b74025834b020e044c1a2853710de00040ea826f2332208c47788a30dd6104443482ff11023e14452871f1e92014402e805f0dfe21f4781871d0cee09c4318811904811c7e13781d5000204440898345069e004400980c70de602640da870d02321c7c138486984de0754000833510d21c0c89648ef822e04443e281070bfa17fc44f887908123e2418088ef230d466636e826f022e044405387c503aa000416c81070dca0c144348f95066a031c3d1870300a2154c36d453782221ad405386dd009614dc133827304d62204452887d0b42167445151978c9a1b522cec111014e045c3e282d90ae23df480b87f1114e18c435e859d0f253e162b88565067a45cc80b45378d6a029c08881130a6e0c0417f830510f2220441186039f0a180c2b2834b067a1b8c12c862b0d553e161a2856d118f1d5c36a47318b821aaa2cec74b223914de35a80a7118e045c08887c50096041c08983450ada16740e681d710f2228c2fd85a30c0217fc44c889f1046440420785370da61b6c3f88f848b3b1ad405388c7022e04443e282d90dba041c7a683350e161c0c8c988990b3a169445246558d7a229a2cec6b5014e04442ce887d0dba045c3e28107118e0b647a6870b066a1c0c8c988990b46228c38c8f970e623e543ae8797068a15b48cb86d50c621954450850f08ad167608386b5014e231c16c8f4d0e161b7402f859d0131115e0308f7506ba115a8cbc6b505b2029c02581110226))) (q (q (ReplayFast.packedGroup 6 0x45c3eb80d7117a074444a88e300260454400811311ba00bc07d88450b42449c45a40fb822e1f5c20680d7117a004c0e8863105be04544008111111e1d0c2b8834b068a15b431a8633093e09cc46888e101f60174120847d02320d5c77e40fb8a2a1b9c3b980fb0f35035e31882df022e1f5c08a88010222223c3a1804b06960d14407887f0dce145438b832f03aa075c45a88e30b42179442288dd0c6a127c206801511a20494120805d01ae1e6c38a80f50e16025238bc80f10fe045c3eb8111111e012c44a88e30bca237420680150e2e1bdc026803100661e0238bc1170fae012c407887f112a238c2f288dd002a175c2ef82df022a20042b8834b068a15b438b8f751ea2017403088d10476238479b8476912b145437382df022e1f5c08a88010222223c3a1804b0b8a041c0898771082221148cb86190efa1dfc3a587031f2a225413388b5102616947c288db1046127429d8766901f0b7c08b87d7022a200402583450ada178c2ed85ed0da217a447188dd002a144c407871701ae017444b805f11a1225e1a583451db208ea407c1170fae10440eb804b0b8a1e2e3a5861485bf1d0c08b87d7022a200402583450ada0cb417180cd05be0b9c45e88d111ce178c2ed88e3101e0004001878b116a236c3188eeb0da218ac857480f822e1f5c208804b0b8a0144381877d0c291e2e45e804b0bb6234408b87d7022a20040008003116a236c092811d215e191c4ea475d8d82103483947598226045c3de88510e86012c0e881d71066178c4324645822a044c3f386270c8a191c430884100f6018c4bc46b98bc2460a023c11102261d0c0259169101e171c0548309104614bc37281170f8214248c58631020e0454325864d00f6222c43d849b00c209ac02345c78e86203c8c5804b22d218c42e281170222041c08981150f6e2044184853110461b9435c864b0c9a01ec427883f0a06126c1358063008f262c26984d112fe11542da85c70eba1d6449087110ec6011c04c46b98222044c408830f0a6223248c185070f161ae2407c04b22d218c43a185c50222044c05580ad0612208c343852f060a203c41082db0d761e2e4f6878a901f044408a81130fbe192c326807b1032203c031898a8e5b04440898743009645a4184882310360c0c36e8631020e0a448c282a10c961934430884104d6018c789872d04392196088811310ca029c4514895800209bc02880cd1f2921163a1884511c921fe3a18111022641ba42bc57106960d142b6805d00c2017c11d8477119d2116088811320bd204e3a181110226234c43f80a91089202633e87a38b02186c2d347a18b160e3485345e78b66179c7e8479f8b0216cc30d8ee70e1e1e7634785ee8e87044408980bf134a044408980bf0b2a26ea390c5b71dcd1c7e2db81688e3b1b8c387c5b10c361822377c1d708223adc34846b78c36012a35ac5b11dcd1a460eb86148ce3075c20889de8cdf162484146038b6a171e1eb83aa870f16d42bf43098aca0cf4371427182d6059a0a3c273093e3c82025c111022602fc02589bb0b2a2692064c0c90d0a1a0c45440c9912e223a025c1170222044c02580c9028e02b405587b304e220740eb841106120e1c41183050cdd0e1e18481130192051c0568117022202ac3d98271103a10443758107068a15b41c3911d0efa1be428385031042206436986d50d22194229bc78d0d7d0e1e0898111022a1f7c24f8869103d0c2608980c9028e02ac0568111068a15b418482db05aa208440786d506a7194c8554309828e032405680ab0222044c29788230a5a205c302880d060204543ef8869103e09cc08b87b304e2207420881d7020e3ae2138c0c9028e02ac0568111022609c4297852d104617f440b42718192051c05680ab06a60c24088811310ce208416d85070dce045c3d981150fbe012c2b8834b020e1be42ae87650f2a1c8438887490d7a18c4138881300060e1c1ab85370cfa207a29bc6310222045408987df0ae215b4139863301323cec40c42718c620d4c088811310ce208408b87b3022a1f7c1a583450b3e168c40f880904e618d400081d504e2203c04c811900ba09021a9c111022a044c3ef849d093e204c2cf881e8613051c08880c9015a02ac089886710420b6c37381170f6604543ef804b020e154c204840f102e204c2fe86010b3e208c406881f060a07341398efa828f032402581170222041c08983450ada462c18488110f821ad40a3885504e60d4c2a984110812224444485fd0c0242b4411887711920c340e682e71df50d4e064918b028e215424f82730d6a044408983091022142408b87c10096041c29b88230a5e1be42ae87a10df61c441a986db0652464c2e488850002168c43645378d6a03248c5814710aa127c08881130612204428481070b8e157438886fb0df21e1c13981170f8214dc44486030bfe219c43b86771192073401a86332326013444586711109180e08883090d6a03248c5814710aa127c08988110a12041c2e386f90efa22448c686168b931c4437d918e8b8f0c2408880c90a5a222429bc5fd06a70c248c68111112203248c5814710aa127c13981131022142408b87c10096219c88e88c90efa1ddc17387030e321e34387876f0c6218cc31a85c70b92222c43d88870a6e1bca0a3c6b502220c2406481130c060d4c0a3852f10d2) (ReplayFast.packedGroup 6 0x181441e40fd8092044c026885f10fe032c088855110a20b6c37380a710360c0c08a87e7022e1ef40838ff7108e3e1442282730e7a0cd437b871b009e03f4001807f10b60dcc431404d8226012443f80cb0a1a218408887430a22250c2a8885105b61b9c053881b060604543f381170f7a041c0198ff7108e3e1442282730e7a1bdc3aa804f009a000c008885b1e2a0e5c1fa40cb90fe032c07dc67f0aca0cf408881130e8621fc02488510d061b8c41140cb8226012442882db0dce029c088881b060604543f38743009617142b8834b020e1afc3ca87971f2a099c139826b108e21144208f85104614ec37c849b232a19f2053c11300922144088881b060604543f381170f7a1d0c02585c5020e156c2ab840d082210244a1886510be17942f0887f05ca029c35f87971f2a09bc13988290193168442240a78e860444089868300c317f441140498e86012c2e281170222018436e80a70f8a032407d80cb064e0a6c18082ff108a127c0c4887f0fe21dbc3c887930f2e1c2c37b82df0132172404b80c7081200fc02442df8e8601840538111022e1f1436e80c901f6032c193804b0b8a0a6c0c487f110fe1dbc3ca912d11321e4c3a5800110de168c30c886483131d0c03086dd014e032407d80cb05fe211424f811102260c14411830110f20a6408b87c505b2012c2e281070bfe219420881890de617b444e80150a260b7c3be87030e9e1be402683c507e6181444f42df822e044430c87c48313104400981870e461ddc30a40fb822e04443a18061014e1f1402581130dd61b9c43288a70bc2178c44e802f002a23b2064c11702221d0c03080a70f8a07340eb887910ca17fc08b81110e86018405387c503ae2194025811303a21bcc2f2889d002a178c3f8887f0bbe175c16c86dd0b8a0d2c1a286a701921dbc4a587951f26069c38c8a1d1eea3d4414e857f00ba21f451786270481032e088874300c2029c16c86dd020e044c1a2856d0196155424d849f093a2284422889910d223bc4118f950caa19fc8c2864b0da1032e088874300c2029c36e81130196099c139826b1102211443e8f851046035c8c286b70b3a219206bc5711ef9032e08b81110e86018405387c505b21b7402585c5020e044c39e8f951e260cd43a6874b0f2e3aec89680cb01ae03ec3a087f10a26250c2f086ef10c903ee3a18061014e044408b87c505b2012c2e285510c2a219407d887f0d7e03242fe85ff1f12227a07dc11702221d0c03080a70f8a1b7402585c50226178c2f086f3113a004c7b99125078d035e083806105b23c4c065873d0e961bdc08b81110e86029c3e2804b0b8a044c0268013002a1bcc4a185e50d222192065c11702221d0c03080a70f8a0b6402585c502261034208894310ca17842f2887f0de6004c85a40618e86012c1a581170222041c089833d022a223c40087d705be018407d88450dd2127c0c4858922d20c24411830f0a76032c47185b101ae237c30088c50afe073401886271fee096440940d7820e1d0c088888f022e1f5c08a880101f62114374849f00c20b7c089804b031245a41848823061e032c471853b01ae171420480330662074445e85e310fe145437c87950d810cc639e87410dee033c0264189822a200407d8845093e1ba403082df022e1f5c088888f0e86012c0838113068a15b40c488e30ee2075c20880cb11ce0c3c07b80f30da2208c7a385b30d1e000400188b5215e236a0c4c111111e1d0c089853901f62114374806101ae0b7c08b87d700961714083811303123e5438b8797117a004c4a2802f0bc221fc28a86c08313045440080fb108a127c37480d705be045c3eb8111111e1d0c02585c5020e044c0e881cd117a231440785e50bfe21fc46e88230a2a1b04206853b20e503ee03080d705be045c3eb811510021d0c02585c5020e465c07d88f50dde238c2d088b50002245a07dc743232e018406b82df022e1f5c08a88010222223c02585c5020e044c8b4830910461b9435b88e303ae032c7ca855509361e5c47086c10c96239a030c0d705be045c3eb81151002044444787430096171408381130662099c139826b102621144688f85104614ec07d864d0c9e21fc47085150936018436087850f2a004c00a86f9117a250c20885e511c503ee08a880104e6211413388130ae2405a06bc115100215c431880d704ce09cc40990171089035e02583450ada18c407d88e70da216cc08a88010ae2035c02e806111c211f423b858b1d45035e08b87d701ae22f40e882df022a20043a18107031215642aa849f1ee6211438c91970669062602583450ada18c407d88e70da216cc08b87d701ae22f400981d1022a20043a185710222044c3c788db0312155c289850f1e92250c470800106c622d42398629215d062608b87d7022a200406b88bd0f1e236c00981d105be04444478743020e3dcc79e87150e32000438588b5012a169407988450dd20cd207dc1170fae035c45e801303a204544008111111e1d0c28a8781108a127c13980fb00ba1dcc079871281f71e04422863311c218d44688115100209cc07d81170fae035c45e801303a218c416f8743009617142b8834b068a15b4120847d02320d8c0c488db225a1c923c0c1170fae035c45e81d1112a238c37382df022a20043a18107232e16842cf88b511b609bc896833481f7)) (q (ReplayFast.packedGroup 6 0x12c3a18049009a02a408981170f6e0144429841103ae011c8c58273093e171402780f1012e1e2c38640998226212c08b87b7000621241ae90af06c618a4519404f822e044c3db841103ae013c381877d0c31018608b811300921d0c02680a90f6e01444298531008e462c24f86e900961714083867080a3045c08980490e86013405487b70a62011c8c58273093e1ba40258111020e0624030882701ae157437c86fb0e221e5404c882d03a2014442585e101fa232417286810e82208c18585ff106d02660c4811702261edc8c58273093e17141a583450bc623243b6883f024a090402e81d50131014608b81130f6e074400b805103ab000c2d1884881fb06242e281130bca178417286bf1191035e0248743009a02a408981170f6e011c8c582730dd2012c088840d0812212c42685e5105a17f40e88823061e035c07d406180961d0c02480a90312045c08987b70a62011c8c58273093e1ba4088810701fa1034204884b109a178446481d50d0201820eac0a90226045c3db8107231614c40c480fd081a212c2f088c90bca0b9400081d50b8a03ec35f80f30f221c2c04b41898226141c28288c90bc2212a07ec00103aa029e053855d0df6013a07dc11702261edc2e281070aae103442585e50bc20b944648f950f2e1afa026c111022e1f043a1804b022601348c681d1039a1bcc43b85e5110e10342ff80fa809b012408881131022142408b87c1008e1d0c8c582730dd2012c2e28107009a208c06b80fb081a10442048887112222242f285e10c021bcc464887705c61afc186904e81f71d0c02481110226208c06b852f10221424023918b093e1ba402585c50ae215941a58107068a15b419e81150df21e543b788c90da216cc356862b0c52215c380825b0922223206bc3450ada19fc3689182812b044408b87c1020e168c04a40cb8006103c064c5c90ab9013602481110226204428481170f82011c3a1918b093e1ba402585c5020e013430d80958ce22242026c7430092012c08885530b8a013430a861b11210136088852d1112132c08988110a1217141a2856d0eee1e343b788c90da2179c302879e808f01243a1804b0b8a045c08881070226045402680a90a1202ac3e087eb1126011c2d285a1110a115c448918d093a1bac30c877d225a1be4133852f0dfe204a023c0490e86013405481110156224c08a87eb022e1f04025811310da000404a91690612011c4119183123902563a18049009a02ac08880a9112615c41a5867c809b01243a1804d0222044c42a80ad103d013602485710696171c33e40498e86045c089804910a21ef402681d503ae20a443280c90096012402687430226214408b87bd03ae219404a875910fe074441985e510ba144420685df0bae0754414832f0666044440d81150fce1714083833d093e032c04b807d01ea211c37c82570f2a1db407e884081970124026875910fe044c08b87bd03a220cc025874310a2075c43285e510ba144419685c50e121e3407d86be814f03c407c8f33012d025608981170f7a075441481150fce000c2d1885a809b04440898049103604543f381170f7a21443a1804b06960d1402680a701e2032c19582d7051e0b5441988410bb6035c422849f0312025c04a800100060174414885b024a090432290ae8313044c02480a70222206c08b87bd006220f4019885f0c0a21443a1882303f203e418189ed0e0d032e08881130e86012402680a71036045c3de8031107a00cc42f860510461b940788851060604543f385710696041c0c4826b108a032c7a6870b012e126c33e864b10c109ae24f82731e9d06260fc81130092044440d81170f7a029c3a180f9009a214418181150fce012c0838001000620a442d85a5108a1ba41398f971e9a1e6478181890b661b6c135882283f3044c024811110361d0c0268851060604543f38107068a15b40fc40a7809a044c02488510e86044440d8303022a1f9c08383450ada029c0fcc67f05221b44318830910461b943968845093e09cc37a40a78226012442881150fce045c3de80a7000220a40fc82d705aa20cc41a884083f3045408980490fce013408b87bd014e0004414800310b6169442282730dd22144088881b0606012c0838f4d1e0606242d981f904d71a3c85741f9809616cc089804910a2044440d8303022a1f9c3a1834b020e0cf441186ad0a7618ac7fb825b108d062608a811300921f9c414885b0b4a2114139849f068a15b436886310ced029e02680a702260124428811110360c0c08b87bd009615c41a58107009e1c0c0c488450cfa032c7be9169108223dc16a83348313044c08b80490f7a029c0278703009a2144088881b060604543f3804b0696041c19e86e904e63d1c19a807d05ae0b5442388331082096c2ed85e901fb07e42bf40cb822a044c02487e704d6035c420404d814e044c02487430222045c3de887f01961444286894310c203ec02686a701fa0b7c0c4804e85bf045408987e7022e1ef4001885b06ba09be1b18a3e831303ec089804910a221fc16d86e70222206c18181150fce012c2e285710696041c37e87030f1a0cd435d82730c6219f442240fd8092044c088881b022e1ef4019885f006220f43a1804d104603ec053885100961714300875720ce2192026c1130222012440d81170f7a013442f80fd0062) (q (ReplayFast.packedGroup 6 0x115e29885510b2a2f442c084568aa330242c0901b182d14ee2158c108a63104429885950a7514462bc8510879b10fc4b18453079914ee21f857907f615ec4aa8bd7088a10045e98ffb075a10e4271853a8a6315e41fd8965183614c4222840118223fec247853b891a0b4a29cc215206d14c62bc83fb12ca14be2008ffb0a270eb41bd85118722166416985410c0d10462bc84108a13023403b43fb87f60f2c1d4450585861bb2280cbbf09ff16545e4425b89de096c85d83ac8997133c1ce44c1842a15ca23dc2c1040511e623d856708f1127e222849b97a2115e80d8bd488630a7c8b5441188020ea4206c3af06c10fd614e8e9a879b0454089807b129902660cb8098878f0f5416943c589f600021b9c21506a70a840f94335974e114c6074333a0b211ca198ced51dae0cbe253837a865b15e45e383298802111481383ac864f11142238baa864b0dec187c3af0e090c2e0c681c302c9051e086814686130d4c80c43058b22435a181c31321d50bfe1c483cc808f0bac02342e5879e453a171c51522550b7e2c8915c85b7163c7b142d7872a454a14cc19522a909ce2d890a084df14f4218426b8b62428a12dc5bf215107e616080c28143045405041d78a2a1dba0eac5c30755013e2c6804e839f0bdc8b741898b1a447a0c3c32121a903f62c590a681f7149485840d78b8605a2065c59306d9032625b847f087902ae313902a8153065409740a78c3616a204cc5c121b10256280855f09fd0186313865a80bf07640e3405185de1a54368404f834e04aa026c1cf0c2d012e0ed8049862e071a023c6a102ba0b2a000c1110226012c2e287430092000405580ad009e208c028804d0aa2154c2968817008e208416d86bf0f261d2c089811702221ecc2fe86911039011e08881130e86013c4118049000202b4055804b00a2013426485530aa2011c08a87df04e6045c3d986e90b8a041c18485b30d1e179c2bf88150bd21bcc0178017126e0f148678751125e0a6402f40518cfe0c22026c11102261d0c0278823008e012400080ab022a02b43ef849f022e1ecc374804b0b8a041c02883250602203404a804d10421afc3ca86f9082217fc40e404d8096011c37487430092000405580ad0222045408987df093e0144192804f1046025404c872705320ca408b87b30b8a041c02687670e96029c40a80a900c21bca054c017030d029e02685c50222044c05340958222044c1a2856d0a0e14142818821102a20642ec85e70ca21b42028c11102261d0c0238049000202ac08a80ad0fbe127c08b87b30dd2012c2e280510efe025437982d703a202642ab85070a0a208440a80a78bc2185440e40998f2e171408881070226157435f804d10410256089811702221ecc08380950aba103420888150bca207204ac11102260252028c0470e86012400080ab0222045408980ad0fbe09cc08b87b30dd2012c083805f0de6014404ac5070a0a20842f6881480a31d0c0898111009200040568107008e1ba405581170f6604543ef827300be1bcc24f804b0b8a014441080618bc619c440e405f85ae07447ca4051808e1d0c02480010156044408a8113015a1f7c139849f022e1ecc374804b0b8a041c16d86bf1f2a1e540eb81d10df22074379840d0bca2052027c0470e86012400080ab0222045408980ad0fbe09cc24f81170f661ba402585c5020e1a1c2978305009e208428382db0d7e1e543cb86f91f2a103420881d1102a20742f286f2809f000418280490a5e1a1c02387430156044408a8113015a1f7c13981170f661ba40258107009e141440a85e10bda207437981d705ae3bea027c04b0e86012400080ab015a0134182852f0d0e011c088811502261f7c24f86e9020e1cfc3cc86d8809b044c08b81110f66103420888150bc22072000c0470dd201243a1804b0b8a045c08881070226462c24f8273009a18c48b4804f015214243e08309104614bc0008003081e032c02886f9065a07443ca86c10de6178c4644001809204440898743009601348b4804f01520c24411852f022e1f042848631008e462c24f86e9020e000420686f90f0e0182000c0490e86013c05481110226012c026858922d20c24411852f022e1f042848047231609cc24f86e90b8a221c00080510bca175437982e300263cf402f887b0ef615fc324888a80a3044408b87c1020e22448c68411019100060888885022e1f0424f86e900020254436404f809601348b487430092462c08b81130f6e013c001884900a2141428184c110960d74137884e80a301243a181110226204408b87b72316012c02691690612208c18785310c62011c139849f0dd2041c02880990f0e1e2437c8f95081a104442588530bca17841724099893e0186330867280a3044c08b87b70e8601248c5804f00062124000882703ae168c429404f8222044c3a1804b009a45a418488230092204429881170f6e18c4023918b04e6127c37485c5020e013c028885300c20cb40e8882d0bca178c425875d1191018608981072316045c3db8111102214c40288853061e029c20680fb0d72212a028c1d70822029a027c1130e86012c02691690092141428184bf0982212c52583cf06c228fa026c117022601243a1804d01521edc8c5804b068a15b403085070a0a140c25e88c91096213c36885d9009e000404c8826809f) (ReplayFast.packedGroup 6 0x69c82043d3875600041e982d28107020c217484b87621d02424c3b90739211e0d390bf0311211635785f489171d7c2454841826e07d241ec29f1d510f1619e856d068a0b341e24837899e375a419c4cd105b0fbc1cf4829895611d2413c5951bed208e2ca8e7a904316546e9481f854209823bbc2510eed20762ca8d1a903716e47514819849a09446ee481381e2022a408ce0f0c46382a407ca47170a4424706480d888611043a0480185423a9a3f8c1911fa50e9e2b48563083213ec1d347eb896e07523efc1bd206204ec09c47d781be42723e0c1931d551ef67d68bac8f5b023c02087ac8eff05ac2e9477b8ef61dfa3dbc5951c6d1e6e2ca8e0c8f33111435b4797832604ba3c9c5c102d11e46269839c8f1f16546ca478b8b7e3b623c4c62b1da51e1e2ca8c868f0b16546db47818b823ab23bfc5bd22111df6884877b832644da38bc5bf0e2d1dde654824d1a511dce14e82a11ae91dc60b586f08edf0a2c0fa476d84aa31ca3aec29d0eb309340fa4757837a00fa1edc37d087e0d7a071c3db01c51d5610d84531d3d1d466ed85891bb11d3e2298c608e9b114c3a1c08f00d51c563a487148dfb160437e473d8b02160c60a460389ea180a16cc2d90f351cb619d81ac8e4f05ac7d8472589ea0eaa391c0c500f51c6e04680868e3304541a28113069608e403d46538ca61a9238bc68109d213740724083816a020c0fa4681875a1a041d5408180d6020421547138b0636ba388c47f085d1c361e1870983063eb2383c45306c103fe2bd857901fd0ac62bd85790d5a1a8c15886d48e07158408240ff820203fc0c386ac8df7160437d46f78b021bda380c10b021a019a37fc5810dfd1bee2c386fa8dff160c6f046fd8b06386237dc5831b311bde2c18d048deb16042c18e748de7160c64246ef842e07ca375c5830b0e364a36ec1771e491b6e2c085831c851b660ba81228d9b060c09146c18786060c01041458396051235dc1751e491ae610d8e9e8d6f0f0c1b046a185ee059a341c3c306b9185e22386168cc3111c2228c928ca3111c2228b1e8c9708541098c648a0f1e3428386be8c6736b40c18b448c2f111463245ff89ea0eb22e5c4b70b3b3e6c31f459b9c0a350c14e8e2e8aaf084c7f145538d6240e22a8c29f02ad14ee10b806a8a63458c216452f888e0d7a289c4531d01135e1618166896b111484c43e1889210b21eac48721210cb62bd917881d3009c015852701d1038e1f082d2816f14fc82e40a18142160405b80e3087e0cb41ea85008937036403a43d5840e0f542ca8a830823050409043d58af610fc21d84b717aa3a645e8432d8af610e4246848f087615e426b866101ca0d14089834b00ea0902072c33505a60fe41d440e38822038c2ca855681c7104424d40b7878e039405b834904fa0a040d6832c816f02dc07284b50aa6144c1ea833b040e0d841d785ff024604840b5802d00e2038c80c852f0266050446585cb14fd14be3258bd48a27039405b83570a6212d41e381ad029a19dc071832d0b360dec289841307c5144e0d685510c2d12d607291410a6215e41fd852e865b12d401583af07aa0d82072c0b706ae14c410380e506920d2c13e8281065a1404091816b0cee038c25a802b0b920f8a25aceff00b60e3c2d743d58d061654319432d8af20cb4091816b0cee038c1fd84010a2503961ab80b7078e08e4072914b0d6d039605b83c704721a4407290c70b3a457a072c691078e0d5c2bc80e5058619441ea86a10ae2127e239880481cb1a442bd825f040902de1ab8531040e15ec23c8327047a1ae429d834906820d2c13f828104ea06b410280b701ca3cb424f8595182e306c87a8c1e816f06b435d85790cee02dc1d683ab06ea12d434046bb835a039235cc23d064e15ec2bc82f1048209d410282c305821ae424f8595182230247918c1e8d730c9c2bc840d0ca3445c1d445ff80be44522a9c5530ca1039633b85ff0ad2039229dc3c7048114c623f8531093e165429d86338c66304235bc57904421a44350c30b05a11a462bd8579056a081418b8168893f2f5c24f8bd285e30aa41788166865b0cb45e14687875a0ea429e851909f51a0e5eb844517a51a061ff83348cef009c7ea802c8ce70bc40d642f384720bcc03a46719dfe00aa330c27f094e3b5232ac0c501650f1e17982f1078e0d0c17982f100b6009a328cbc120362f122aac19b0aa9193616081668c9705dc5e54649862e0c1a322c29d02ad18d61db84ca8c67111460d4619853a45aa072c0e50a4e185e0d690428c2b0f8c84e43c7805a1074013433587960f1a193c327066917fe17680e88bd3157c2b0847c8bcf15e40828187063a183a080c5430201175e21c85d70879178e18e81048bc3118407180788bb7045408980728bb3077402d45998b322eac1098bf28baf145c23e45c98c3a10642d7451b8a361b322e3c0bb09f906a60d481a105a1168e0b581228b430a7c74d459d831a0b422ccc21504362e822adc28b1f25156614e81f28aaf305c80d8c088aab03140164553978e11145e14551882e00aa22bc4ad00e50f3628b851f075502862bd84570aa216541e6843f0af62f5c222845317a62e7421c807700f2123c24680e305a60e3c30e80a11daa0a1c2d74551887e306c5ec844508a630445d6843900ee11fc0468bb90112090c126820117e9))))) (q (q (q (ReplayFast.packedGroup 6 0xf941f385250be11d8615690b889ab1d8c3b084d49b2f0c4412f4d438b2604aa69dc4cf016134660c981609a2b077c82d48ed83ee299403880c088bf117c476464984ea135c3248ec29a271b0c2d991690d4a150428b84f8865b15e4178832c992710fc03b4c6580e601dc29180ea978f189c1014bc58b2a39fa5e1c62d1fba090c10082070e850f560e283d497832f045e184cf09a2395a5e1ce5f09a6393a5e0cd431a7a133469d4bab9756346468a84cd1a252eae6cb84d309a2362a5d0c195032644141f384131d992bf66e88dc307862d2a41bc8371bbe348c2698dce906f20dc26884cd1a4120de41b8d2a94cb18b421d4a618b8605924f6c9ed0129297e797917f0dd91a8635080ba94bb29246e28dc90892313a524ca49206a314a524c453088e376a50cc6ed2172277c4f6c4fb0a3245c24efc6ed217202524eac0bb12870c6410242238322088c0b38579025d23de16a88f6923b18b4100471f8e3e06d247bc2691f2d23d615a82c30dc50c16313822904020c1410148ef8c4a10e42c784a291db189421d48e588063f3a20bc029082e4272471c5810c3623862f985ef05f2148436844a18a2e128429e82d28947128c1b748df85960c5405e48dd81b202f2251c371094610ea412c36f06da1284412474f888a1d3a46dc4d11d4d21ae2c1886a91a7090c09c48c982ea3f82462c29f03e522f62c3877a8f0708d43c146578b12195a258c5bb096104a60de8fe1027205ac09d8128917305ac7f048b1840e15ca454c0d90ced22262b7841909220dea410c24d10410e9e20a83a6836715ec0d946818b1222a212dc5bf04b5135e2e084d6809b101c02640a78b02029a172c5b505c90fee2dd83fa88af036422b8ebc81cb0394275868089631004425432f89620cba431c47f06fa0dea42bc141049a1d641d981510271212e1d683a9096e0ebc217847f118d20862b981bd0272046c7f047118e220dea2bbc3910aed1e4e06c80ba8ee709fc11c46a3896e030a072c68109be0392284c089015a07c21eac1c305a10dce17582c8864b1b0c35142959ac216246b1428f832a3aaa138c0c5117907261458271024502b610385088153160c77640838152072405682951b620a740418dd5099e0a3a041c29d010613441b98dea852b160c3ae83251c1a0a5421f85730eb2081c15086351c46218c70d43258eba0c9471183738b7e3fb2192c75d09a20a847538be88393160c77681c9090e094484888130b2a2f6a0e4c5831dda07246f584d105420a3e7538bd88393160c77681c9051e1d641508da31cfe42642238c9d0c6a3aac0ca8e90851f0a3c1268141105239fc267863502720e7c74881b707de09ca0e4c24d0b063bb40f5825d014a170c0e4828f064a1fac21f8447084e1d6414582a1219e299460f8c9d1b4606440c58235221201e402a8b9b0a3a01043e9432583ea0a2c84490ce851f20a457f41c9a122204c60f40a9815211140e49099051e0c94130829d10ad0c966ea82958eba4264706428f888a23120e4c0a9051e1704056844503921fac0a790991b1e161c4079099148e1adc14c8e76839311143f584c121323752054c28f052a072419280ad1bce39ec6cf85870ae6081c31a80a91d190c960568de71836093407887eb1112204c2b9843f1932109c10380b1018a01e20e4c1c9052b02b419241c9852a07242438f43104107266f38e7b03922bea14ac295090e0944409859517ad0a566f387590516433c8448afa851f10940f5862f052a0a3c25a837307aa161c2bf85bb1172375c3ae8e0e87ab1dcc1308d730eba35921b9c4b5088a10940f5862f0fd60dcc2c38ece86e7363c40f8d90851f0a54464828e852b0a5422284b506e63ee46f58e7f0eba1fac711429590960a3e1478294864b379c3ae8e1e852b39ec1ea8e7c851f22c419241c9899e020c14e828f052a0a2c7a1848522ea4264126857302820ecc1048139039206dc26583b10f26286440648d1836e1e4a464c0a52132232421f84471bd2368464d875d0ae6161c71082070fe201dc03c812d025e0a0c0c988cb9daa159c075484ba132110c22088c914c2297c6f4824d0eb215cc7a18295051e08242428afd02820ecc09c81c91096132a464c4cf0542020a45ec20700f10c962008425014a16ec4628445117a45c43438324918f1c141bd48c5880210b425b8ec6917b37a43ae8e2091730a8488c84450eb2374a45ac445223122c615084d101051cd63618ef48e171c2c39a48a98b821b0c0cd85f4914f081c09148a58b821df232bc5bf0c46195a34dc3ad0d36181a431c62310c51c962df87248bff16fc2ff471b81e21c6a451c28b04c12286085810d00d1227e2de8da89133042408680848d131b943738688912f133474c4895840e01b2449cd731c3606245b048918cd607d2447c251090e204a445c5b10be9222622387ea910f165468747eb86c20ebc3f5842c910b16dc0cc82af02cd22060d38eaa90ff08a4097487d83ca016a43dc4cd22a121e630d85aa90ef19a434646578d86195a3fac7f5117121be2ca8e8290db165470a482985421d6232bc65d0cae0f3441440ad890e0944217808b015a0982434c6231dd121961d684b722a1218e361865c90c3111470f485f8b2a39da42ec29f04c1216e1dc8b4e90af16546d4485589f20002429c29f0eb121460cd9040909b) (ReplayFast.packedGroup 6 0x19f411b83450ada0d3c239849f04760ac42bd869f0b5a05343e88ba1075611d42fe89ab1456288451484b5144d17f63ac913085630d2c2b885c11fda19f41bd85650ada0d3c7698ee9208e053420085af1e1a17f4158423793ee17047f689c30af6161c2c085850ae215940888113092224d47628f5d04de08da38cc9ad12b63a9c4cc42378e3215d42b683e3022608dc84e89a50f8e40442ca8a3c9ebb15942b8849113ee270c2c2857b0bb610ea762c4ef1d8927de2b8856505863d4400084ef0921270e2b885651eb926964fb89e9138624ac4b7875513493d7651b84909ea317042ba856d0c563fd43c48ee907c6161c08b8113068a0d3c8c084d693f709444fd4f4f8c560b0c1024f4d85863cba7a4c9210082253279ec9d11dba260a45bc5bd1fd1226e0ba81569073161c76447d18b0e04ba2eec1170222044c2ee87d1113622dc0098838913700c401a889a9e6712dc1ce839f07de1772784c4f109ea1f32093d137024e44d24ffc345067a13bc4ff800094b7084c74f4a2d836600ba2edc5c10ae20d2c1a2856d1da63fb42c382390bb611f24ffca19059123fe08881130179057e0af815d13fd1fce089811508ca01d211bc34f069605341a28237022604544f5897f139e243c47f81410fe527fe08b81130aea15b40138f0902c927c610a84108edf10bc25b876f000126861c68ef6893f15c42b6849e8f9b44fc1e2c56507891f1e521898514b6250451a87b987721c1a3daca4512fe1c1c51845dd822e04442ee87b90f6a00643df80370f8d1ed608b811102261ed401b87b28f73044408980170066005440545dd8f7200542ee47b9822e044c3e680190f71253e2b28111022615b444748ff944e25fc10b8a44911f13dc05e483b921e023c4bf4817929e23ec7ee894c8f4f093412a8a2c8c130b1427980008bbb0444089883b0062205a0d9c7a70bba0d141a78609036206cc2e3914b0b263b222eec1b30b8e177431485b911fd18260d985c70f4e18242ee88338c522632304c7a70366264c2e3c565068a15b419e89a0836706cc3d385710aca045c0888113068a15d41a7833d00be18244f58833036200a42e38f8090670cf42b2858d1e423b2431686e313fe27c441987388c130cf402f81b30aca0d2c12f8f2d0dc61824387888e8c13159419e8f2d0dc61e9c76e85710ada164c79985b11e42182431686270bca11dc1b84f338ae2159408b811102260d142ba834f036200a47c083af096e0e742ca8a469e4316c483a488f868a0d3c44745c7875e3f920d9ca191e4216e447f833d1e66017c0b58345069e3cf448285c7036206cc1d7879e9e7b05ac2ca8fe114353cce4aa859512c93c862b283450ada0cf416584f7000117762b283450ada0cf42ee4a198222044c1a2833d126a43124d0c2cf09fa00024c9c62b131b16cc83a48ff8f4e0d141a790750afe06c42c9914a911f452c0d848558aca044408983450ada0cf4316862b09ee000405e82ce9097258c229894c8fd315942b684fd13b91e9e1a78345035a06ac2e386b48bdb159408881130ada02f405d82c709ed1776164885487a70d2c1a2834f067a0f4a258c0c7015d06ce4aa8fad1255001e21f8fc700f5001644785ed074206cc2e183570aea15b4882816b075e001400389011f1a12c44884007800e170c1d989a51f1a212c4f840078b8626847c684b113a100161a7834b029a12dc2ee800712a6263475380f105160d740b481b70072000c00287e8800f045c088811506ba0ecc08f89551326001400380f10f4d177605284b70aca240c47d88ff0bba3a9c485828b0246081c50c45dd8246081c10985dc9e2b081c2ed488f83660d5c32bc5750ada421c1f145ed9d8a06ca2eec5db11f911d64aa8993134a278c4f8888f13f50f4e4af8fad127d0b7e11a85da83670ebc093856d0aea0d5c1f28345069e06c42ee85eb0bda17940d987050ae20d2c33e85a683670d3c1a281ab03620d5c16f81b302590b7e2b8856d024a176c8b284750cae0b7c2b885650222044c1a285750ada0cf416583d312e302ec27d41b3836641d2093cf1506ae069c8a58f3302d60ebc0888113068a0cf44b88127075a00044ee893505920de479349dd800215c42b28111068a15d419e8f20824f0d5c0d3914b02d60d1419e84f109de0b3c4ee862d0dda049c2bf49dd86ae452c27784f106960d141a7833d1e7a27742ca8a1a9e7b3cf43228551137d3cf64d58f57145d25c61ab8f3d1e9225c44f88fe112bd25c67df834b068a0d3c19e894d1fc225c27a4c34b068a0d3c19e8a131f7e25da79ec571022615b408a85db00ea08d42394f338ae2159408883450aea0cf41d185bf1e653c561d78345069e06b42f585e51e293cee25b828b0001171e79d85650222044c1a2856d067a3cf47a386290596171a7a3c5650222044c2b684f909ee1a7c05d4f3d8ae2159408883450aea0cf40008f8105913cee2b8856502220d142ba856d067a18ac31684f71e670004790cf81059d3c561a5834f029a414c1ae4efd9df63f2c82b82d29df711ac23782d29deb346c7968db2813f12b404f4eeb8a3e11da76cced902593b9e2c285ac9d73161c75c4ed98af60802761c2290b22018275dc3b906c1250e316831512853ae678d90cd025d3ade25790168a431b3c36a84d90a422992751c6cf221a117c3694d998826)) (q (ReplayFast.packedGroup 6 0x40ba817b05921f444e94091836621fc0888107022604544788a0d12ea28541dc80c70d6e20bc40a801d0fc61134228839b03a2061407a80f30812024234fc1b3070e15c42b6873508fa20042b8856d08fa045c089897f148a1ed406384530d3e1eea400c0a5068a0cf41dc8849096e133c00082c914ca260c3838a4e8e6b20141c3803d0ae215b421f84730d6e18a439a836107722834522817507ea3ef4513473586c20ee44e7898d148517d631586b48b8f162439a4387a26a24ac2ca8948824f18a4774403d870e17d44018871007a17f443f894b126e134c44e403d900200f42e385f5100621c4052887f024e075425b8387113b3a9c48f48018bfa17d2093c801022e044c1a2833d125e0b3c01781270dda05ac45389c890e3200c2e3803d10e2431c89a892e90e3200c42285f490ab045c0898a2d125d21162fe8922900715942b6884510e213f42fa803d100626bc4df83b9073a133442a89b090072114438803d070e17d408885650ada13f443f8115119e227442a879114ae133c401489d807a0e1c2fa884510e215942b684fd119e292c44e8a4114ca22ec21f86b71485227643f8111022a1344401c42f113a01fc40148cf90fe045c08a83b90786292c52188bb1482134421780b3016a005403f87b0917718b435a487389a63a9a438c03d0b8e21144a790c7141a17d41dc8855096e171c422803d218e283442485f490ab403453248018aca0d142b6833d133117d62e38387007a282486385f503aa12dc359d0c70e3117d64d68a3f1462134c38c45c78b8e1acc2e385f5146200f451f887f100218b451e8a33109f13348a148018b8e0e1c400480b822e04440898873101600543df480182ae05d40bd89cd1e4228d201bc03702b117d62e3838712b605640db8401109d171e400884510aa25740a785f50b8d2156422814f036620041c38159036e06f42ee83ef13d60ee41cd484fa05e1772400c801108b16ec41fc401075120060a7803d022e044c0d985c7005e24dc302839d076e250442a86b48fef26b451f82a314111fae09189cc870f0e1c01e46af81e202c21c3c28b03620cf452f41b18002159408881130ada25c201ec111022600f489d803d0d5e06c4278887f144e098452341b1836200f41c388ff096e1cac3fb87eb22a225e23f5c5ed0226045488887ea8fef1fdc003c113022a001c21647f790fe450c3f0d15113111cae43f8a2904c2294a357c6af0e5644d40fa89308e5744d443f893104a22522357c03d070e17d61dc860507390e1e01e887f144227a42ed828b0eb100f619e8345059a06c42b2856d000213f406b81b722e20fbc43f803d135600fc4ac430d868a0d3c7af403d867a0d1416681b10aca15b400084fd22e200f4186913512950c3600084b7226a21fc4918801123d00f619e8345059a15942b6800109fa035c0db83ef061a254401e804112010c3643f81b707de00fc18682a112cd0c3643f875912a906c62b8834b02260d142b6834f067a0b2c0d887f7070e08ec23e913f0d5e1cac1868a1d135225dc50b82a110890c360898115133e0c344db8987018e213c3f08063107d0c364cf830d0bea25a2186c113061a262c422c0c708a6213a395c113147228244d6897b042e267c063883e8d5f1abc359d13512651abe89f81b10ae215b41c3847d068a0d2c11d87f7067a0b2c35991350d5e2512359c117022625a4490898b12ea269401746af92961abc4974387868a0cf41658111022602ec3fb887f068a0cf41658001096e0e1c4cf8f1503e50c3643f80010eb212dc3458f571d4e1b9c359816f0d1a21fc08381591e0e0c34123872a8fef0d1419e82cb000212dc43f8a2f1406176c4d582a30f9b3a9c4ac46af853e17d62298217119d06c63e68345067a0b2c08881130176045c08981b10bea1abc014892e8d5f267c35789230bfa26b23ecc02912651abe08b81130d5e00a44a546af90fe045c0898f5702d600bc13089488beb28842fe893083630d1419e82cb000212dc0d88a2f140626ac1518ea112f23d5c16f8175139506c600084b710fe06c41c3ca1d13520a8475389568363171c00084b7133e1f644d689bf03621abc34541b1802218941a2834f0bea06ac0d88591070d17d643889b50b1216d42fa47d9933e171c00084b711761f6451f89a50fee1a2c2da8844934b05ac7ab47d98b8e267c45d8011068a0d3c4d285b50fb245940d547d9933e000425b8117022617d4357868b138605d43ec49c3a2ca27624d2c001096e00441a2834f036221c4322817513a63a847558984917700441a2834f0b1216440d887f710e2274c0ba864490e30f0c0bd88ba8fef21fc0888115146a05ec0fa887100fa1fda4cfc29d053e26fa4ccc4fb00020754167487fa28a267a433c17502a920c63128ed08bfb17f489a47d18b2221fa3e3c113022a4442352c11102263c2405e469f802e20c2302c4b711fd17f60029136824f045c0898eb1024d176e0888113017513c627888fe88eb0df47a942b1a04e02f211bc23706f60ac42008f50856308dc1bd85c11fda15c42b2834b0222044c2b6867d08ea0ac40008169017618143d1840110ce3c3427c84330d4911d611b837b0b823fb42b8834b022615b42c289a1146e169c2d684771dbe20d43008164856308dc15886290bb610e2158c2c705160d2c2b885c11fda) (ReplayFast.packedGroup 6 0xf12057c003002a00142ba856d226e0fb201fc08f00cd00f602885f08077000c00a856d0aea17f41f24015807a12dc0888113017a000c2ba856d007600541f2403b80760fbc01e84b700020d1419e8ecd1d960b3a01dc56d0aea000c07983e507da16d4499803d096e0444089803b017a256c4d6803d096e0004001887f068a15d42b6833d007e02bc0db80c712f63b74164910502c900ee01d8605007900ee4ad89cd01e624cc43f8345022a26b405780f1018e00ec4bd80130246081c63240f3807a12dc000828b022e044c89b816b02ae282475889cd121a0ecc4f4403d807a28cc0c284f1020e03cc499811702263ac44e680f31266061489b816b007a28cc27889ad0e32048c145820700021bb42778a21054228fa0c2c003075e0e7451841078e320a2c3fb84ef000103ce01e8a330ada15d4001801107ca03cc0c2810703aa433c14586b2820f00f4519856d0aea000c00883e509e213bc083800083ab15b42ba800300220f9401e8a3309e21fdc38c4185807a28cc2788a21030a28244ff899f0e31061601e8a3309e2433c083c28b0e3103ce2b68575000600441f283ed02d617ac0798a21020e06544e689e1106228e2083c4f1135a28244ff8f57147d03ce2b68575000600441f283ed0bd616d479b403d90fe10bc2438a3c802b44dc32b81b28007045c08980030fb221fc001803d002a1c944d6895b01e203cc1a2834f067a004408384b70002075414581ab05923b74258897a820f000c0838a210006256c01e80150e4a26b443f8719053a28248b883ef0061041e001895b007a005439289ad01e605ac0578719018e0a2c4bd8edd2172229c4e640f3800600f400a8725135a21fc07980f112b50056001895b0006041c4d68015007a21fc07880f303660b0c000887f0006041c4d680f101e606cc0b58015007a15942b684f90a0a081c89a8933015e031c4bd8edd0fd503ce0018117022600bc0798932820f00f400a80918222044c7954015807a02440d981d1000602444ad816b226a24cc00a8fad1219005643f8003007a02440d9895b135a03c42e08a31226a24cc2b28117022215b41de8a35015e005401c803b036e0fbc1cc87c509f2182c31485df1da502be057887e8123000c89a89331442045c0888113068a0cf407981071412061404889ad05920a743e588748123000c51891351266061407981071412288401e887f056228e42e38a35077a024403e807f0ede286451942b18006288401e8571022615b408a8631056201cc4bd847d042e1fd2158c63106960d1411d849f09e63f340004185800603cc0838a09007a0d2c1a2817502f6273451a858d0b8e04bc11d8833093d041e001803d10fe1bc44ad80f1135903d61de8fac8007000c01e85bf107d00c6753803f05162342001c0030062211401e81d101ea00c41a581170222044c1a2834f067a06cc0178921020e24fc89782b0820f044c01e8111126903d6018803d03a206cc42a8117022600bc01e834b02220d141a7833d126a02ec24f828b1d56171c492916b128100c601e81110226041c0c28003135e0ee407a803085bf403482a4107806203d40d98031000600f4088811307720f0c4d78a430b8e24d424f4031800600f433f887f0ae2041c2b6803107720f0c1df83c111e626bc4bf8a4303a206cc07985c708fa291482a8453148210ac8a88535090213520e8c1110226061649a85ec81e703cc4054091822604540c287e28063000c01e8091006225a40e8897f03660e1c4ba4031807a000c048870705be06cc01885c7142e0e1c3da403183660c345068a4302f60554810803110150c360d9830d142a0e1e1cd839d07de12dc2ee8001036e0d461458158861b06cc1a7833d1eb20fbc0e385dc85bf21fc01e800303a20b7c000828b058626ac13089ba85bf3f944d741d18222044c8a440918222044c4a8894d229225740d9809112ad061608b81150ff2004c3d540918e0e258c1ce85c7096e2584000817b1f99000e01e83870122000c0e883b9030a0b7c4a687070f02258a16fc3b910fe044408980f101e6205440580c7032a261431a90131305074643f897f12ba031c057c0f1015e3cec3574185830a254c4a6895d1d2e0d840638961109600840b585c6830b21fc088811301e203cc40a8fad018e23f2001c38700060ee407a407ba01a01d2001c03d070e0244001887f0ae2044c2b68115148a257407880f3101603d41e18a43032a273c0918207042a01ec513850508e503d63e3836081e7045c088811301e6205400987c281e7045c08881130032005c3d9400390fe000c4ae80f101e6171c755880b1486060c4e740f380220b7c0b5862310fe02940898345069e04540da89cf0246081c03d84671482344c04182c3144d000e00883b9000605ac1868a3710fe02942b2856d09f2000414582c301e6020c26787cc81e70f4c48840038772188c08981150b8e3aac1b0835d087e01ec103800313a618d480889d0800721fc08b8111022a048c0c1896101e2244c3f680030f8502461c3803d0222044c0d9869f0b8e024475580f3141a28544e483b903060d441ce40f39d56044408980f30772212425b84cf06a23dbc0ba89d081e7044c08a8a43139e1adc89186d8812306cc089809101e625fc52180c7078605ec41740f3814a04440898345067a0ee442484b706a2))) (q (q (ReplayFast.packedGroup 6 0x139664282131c6912c663d86611915128e30d85ee894305d45a7449f9c520ee471941ab8bde078c0d544519c120ee46ff443384fe0272204c46506090f562798f2d11da3dea1e9cfef1fad0a9e29f851708b201f404882a68793031c35743c58a86152479343ad858208121d1c2af0d410e8673a82151b190e4e5508ae7158a2ab430c8ad0870f104c1aac39306d902de21c80b708790d3e1a0827d18c90d2e69085951a8d0d1668f85951a810cf66ca85951abd0cd670a85951b550c1619a84388003000418243358002128a186c00107a90c1e00088248607000477d42ff80023bf2169c00111dd0b4600086488563000475c4299800215da072c00101c9038e00080e284b7000438b42378002096a0eac001066907460008510835300040d441b38002432a0cec0010339067e000819e8363000414c415f8002433208bc00121d9045600083028227000487c411180020bfa083c001060d03ce0008f0e815f0004272409180020d5203ec00105a501ee00082d0805f111421640139ae616546ab40078002004c0038eb280270f241d4400789420eb2001c3cf0b1641841ba836c8003000425b80ae80030004009802f0366001c00181170222044c2ba856d0b0a0e3401389a106da02f41f486b508663d1a009c013005f001c001811308fe044405e858501e5004e00380030222044c2f680bd017616141c689a106da10cc0af857e8003004c003800109e2000c08981171ed621fc03d8091020e00bc020808f0d4a001c43f81170222044c1a2834f022a3cac0d8842f1426260c79e80731dba05d40fb81ab0f9201f43df4091800e13c40018113022e3dac1a58345069e0cf4217893e805f001c278807b0082045c08a80070f6213d4217800709e206c41458113022a045c3d28003142640bc3d4817b003229341e787aa8027001c00084f1022621fc08a90c7020e00bc00981d1011e02447ff807283a3022443f402f885e28a2009c007000213c443f842f03a90006003800103a200ba000c02f0026000404881b3022e044c08a807300ea009c103843f0852284c49d82370db23cf211bc115022601cc103887f145207c40eac25114a5024621789828003001c001887f0fe613cc304800112f2228c4c44013805e024402e887f0026205c4ac825112c9004e43f80131212280c7ee82511435004e0d98013051644dc0ea401380ba001c08b8111046e13cc0098037073e056401a87c4802721fc41d8012846f21fc083808f010e00dc2178a40806f00dc1cf41d58366001c1a7833d000213cc2178a41046e24ea083c42f122102460178091000d00be00181d50fe600bc00382b10bb60a2c00390c710fe041c48587591209041e43f8fdd020e1e9c4f142b1800e176c14590c710fe25e43ac896e805f04540018117000e07543f9887f0ae215941a58111068a15d41a7833d036600bc4bf897511fa0ac40008f81059624847a491670f8a1f3c3d8898500fa05d42c587d320d225aa158c1d5005e000c3f981b3226e24844bf894d069e0cf411b402f8366000c0ea87f310fe00bc4ae883b141a004c1589137126d0ac608a8003022e243c43f87f3107601043d787a904de05d44e784750015004e00385710aca045c08881130aea04547c087e70f621ff40098936805f21fc001800703aa15c42b28111068a15d419e802f00023e041658a650c5a10fc2318bc3122e242447c86bb073a0ef44818f21122500be43f81b30562023c0d9811702260d3c19e839d073e0ebc1f7802f038e0c3408b8113022a1f943d787fb0fde004c48f430d8006159419e826f0dc6183c2bc838d06d10ac608b8113069e0cf447d839d075e00bc47c8237838e3cca0eac5650ada13dc057c8ff000d01ee217895e802b081c4934007800e000c1a2833d002a000416482cd071a08da00ac5650ada005403d84fd09f218a4057410790fe1e9c4fd40af9fd2000a03dc07b0aca15c42778491015d03ce1c6836d07420dea057c00308023aca03dc015000e0f1400189a108663fa200ac5bb0aca15b42dc84fc800f000c003807b06960cf42c9825f002901ee00180070b2602bc2bf8571069615d42b6807b025e08a433e838d0196169c2dd85d507d23b242de87e8815f001c76e80030ae215b4313862d08ee268203dc345067a0574167878b036500562b2856d00023cbc27c878b0361001e001834b069e0cf412f814d0b0a0e340ea85ad0c4e26843278200800b132c39990988007000c00a8005226e0444089807b000e3cac0578003002a00141a285750ada0fb443585810da200ee30d85f0800f000c01d80af01e60e8400a83af02260454083800710ca0d848888978800f001c07984b710fe450c3f08014820f0444089803b00f602ec14584f10e5503ce47f807a815f00ec00185750ada16fc2da85c3074627741f640078222044c03d80bb051602f425b800680f700ec0018345067a02bc1eb85b5020e44f403d86290c5a0b3400083a1086a0dea03dc03b015e16d403d8fed01e501ee03d8119020e02bc2c081d58ae20d2c1a7867d030b05342d6407b820e02bc2b8834b101201ec01d80af0b6a005443f818513a2020c43589ca830b3ab4079410780060c3c00a40f390d60f1203dc01500060ebc089811501e601ec4b440f3802a000c1d7803b015e0f5c2da8707136e44f47f6886b0c4a) (ReplayFast.packedGroup 6 0x43ca350c36f1dd60db2329c1df0d410ae62bc862b05723cbc376831b0ca640fa3b0cdcd099a371239ecd4519ea38cc0418e6c8dff15ec85988f504091bee2ca8b8c819315ec40980c91d4d04760bb811c8d7f16045c985950b022d3a355cfe7027119d631585b90d55148629082f50ec10a1e1158286865708948bd426d8dce0ec488d87631e061e3437b8675065609b435f863e8def18f431c82e10d7d1b9e37386e90c711b6e39e86fb120e1bfc0a089110db61bdc37e81bd0af6243c0ac46f78dee1bfc486890692231bec37f89070dee1cf4410890d0df9243e1458f390241243637d81410af615e41d9812102d6081c0b38165051606dc3ac86db11a60802485c0c50d5d24260ba83b2920f160c2c08af682a706f40a946cb8af615e434886ca920b15ec8084903890e3e1a253c4a70a19240620e850c91ff09f430448fd832e436a02cc02300b1041e13f810684ef09dc13e891c90f309dc43c4057883a015a47dc27311e623e61f7907091e716c42c0901c91e315ec13c827f040123be2c88f3491db18ac10286ab04060bd413a807a91cb0df4471c3ef06f51aa607886a891a303c40478086919f3f7457d45cb8af615e42e5842c8ebf094440944898ebe1222453c5951c59228e26783e0908b093442244338b2a361a0e4c1c91d35020604081f08147164c0518433045a3b5c1b7489d90d213ba445c61f0b5121fe30d90ac90f3076c0a6487583b20774074483388ca3bda3ddc33b0f751dde31888328e7f1ddc39f47fb89e61fea30bc3410c2d1cde2d888e285cf1cdc49340d385ce034a356c62b0d59128e2c084a2850f11c41434871856e27523f7c7ef0f610e1e2c2838690ab16dc88547e58b722392111c2a904450bbe17787e48f6314643d8430b8b7a0c2a086c10d14211a6e2dd869a83a30e3c0e8484b835e077c80447378b263cfc7bf888a843301ec0ce81491a85072e0bb811f0246055c0aa82690396085410c83010e6d21161288dca907f060c1d94547877a3d022a2c5450a8e183a41dc29d02b11af610d86bc828f1ba40a348338fd611242298e26906330e464384cf191d1cb619b872c85c730145fe83b91615034e171851501a520be680824f19c11cfe64f824f195102be057900285930c4c3d582c88917122c39f48258626041a286c5190a7a01f222ac50d08a9205e0bd8fac860b1194316830485e31f3c273807c83ef16f413a81f705e22056186816890173d3416885048d970b0483586cb02cd202626d8461086d105627990551ef60b142dc903a85cb162c1e7906105ca0dc41b68415060504562c68f93022a41da402c30d02c9200e1dc910690030b040fe45ed81b2009a1ffc38d0b0a169c25589a087f3003c04685ec82230ffc1fc83030e9e04441b847fd8d863d6a3fdc2c70ad61fd406147f980420d8406291608fef060c07a47f5863a434a3f9c7f3185a33b42238cfe8fe71fcc614845319d11fce224844518491fbe2b0856720d91b963728f1e8fdb15b461146578816142c32b4319863201ea278cd6f1ae211146b544ef89e213bc70947eb98de31c42228c6a8fd3310c646821518dd1f9e5c081771679190636886d30c8219ba3f2c69922191f8e2c3881a8fc34124113815f1e311f662d687d383ce0532192c6230b660c92204c58508111f4606c80728f9f10f421d87cd891e117403e459d8af615e47bd82c5040e16723e5c5490c9d1f1e08581091a751ebe36b83a8821b1ebc503838d0f5e281c4d089970f5e281c21f810d08fe0dec450897308d611bc288c4030a2104360868109010d1f1628f807c8f5f265c3d787c712e51ebe3e289c7120e043408781090012021409d82430f5e280412689da8f8b1f1448347c9845644a23e3c44711411f16086810f13b6050400447c3a0b63b7a3dfc311063202ea3ddc609063a02ea3dac59515191ece266802e8eb7052409546bd842638f42238e2a88ab1af43ad84548f6314fc209807c895f12bc33e47af844e3b62333c6670c79057e188812f025a09dc0af47ab866e0d0c0e344758b2604bc095820702761d0c794843f08e90a1e313858f0cb60b6c03b82871dad1ea60ed814d0672071a3d3c30d0ad51e96872830d21e11dbe1e78ce88ea701041de90208e9f0db41b7841306050bce17980768e7302f432780c08e6b03647b4864f01791cce305831f0c0d1cae1a1834904711c6627a90ee8e2f119c82a40e781ce01d236bc0d9082d194e2bd857903ee194a365c20322b6041a23dc62b1e5a0b4423d4407883e016a1fbc40720790136203804d0ea60fda356c2b90d5a0c6c10246bb8a2a0b9c06a42f98d9e0be487e431f863e1b8a359c33b0dc5128e2d886cb09451a96222842b10c60d7a350c28500f51a7e8be856b035d1a3611f82cd062641da330c62508ce10e232bc49906b21daa1cac3951ded12ce14384b31da9193e18a81048c9312cc143867c8c2f0d0c17a82f9025e0532304c2e9062601ea302c1f3085a18dc34545fd8c363d122f6c12106be081c64945eb88b201f22efc5791fe50b4e23182d28bbb160443c45db8d1a056436b81b70e7115de2a786068aeb33dc658821519bd15c66728cb9042a34222b6c24d049e30ba2b2c38f00f914461fe807c89fb31046c18d9308a6310a069c8e901a513e66f982151c3113c63a78dfd08923172277c6171c01)) (q (ReplayFast.packedGroup 6 0x16ec1d483af065e1a1c463432f823a000c1e385bb08021a6c0da832f07520d5c28c85870afe0f3c20d83ed0c3e18bc27580e5079a19e419b887f0cb2081c1d244dd99fa3a146ec8e3b10a638421d2c335074a390468185731bbd0e961d28cc51b72206478343a58b2a34044298e3e865f16ec2c38003023a0f1c34d81b508020ea428c83af096e0d5c43583cf1dfe106c1f684dd09f60a6403e837b065e11fc24d835709c605ac0978027040e03141b087f314921654579803f0749138e271836106ae0c9c7f084ee89c70d5c11bca5d06c106d634d811d036a137420085bb075214641e38357000613ec83585e3046d137608e84010b760ea41d784dc836b10042dd83a9075e04740da84dd8a7a231a0dac0030b761a6c20083a921fe14641d783c709f60a641bd81b51bb233145e98ab91b7213745a680e5061612946ee88bd1abe138c2c1900689c715fc2d6862f029a09f432c44dd8e123eb46af816b0b0e045a0dac1b5078e165468041b5880216ec1d480030a320f1c27d869b036907662ca8c10836b10042dd83a9078e10a412681f503e20a2c10390cf01ae07640db85e302720e8c05d813b004a3c6c0da44298b2a38fa1e7c003080216ec305860711d20c7a1e6c6e3038e183a08ec11d078f10042dd83a908020f1c1bd8ec709c60a621e3c003080216ec247848d1d8e143420d873286cb166c1b282a3053e34d21b2cef91a5904763c6811c846f13ac28c8003080216ec8af906b05820c7c05d8607039e036420d83ec8143165472e4003880216ec2ff80a1046e3b2c1d484b7078e000c1e68429079e0d9457743cfa0c60f3c5ba8c791a7a0f245fd44298ede33f21e6c003078e10042dd83a9075e08dc05083cd19fa30a4434870719fd0f3600183c708023b2c25b8237014217fc1e68a7d15462bbc54583c920c629ba1e6c0a100060f1c20082370bfe1a6c1b2cd49181a3a0c6458dd901e20954194c08f0109000e1948003080216ec4324057875e3efa001c329000610042ff80a1046e3b2c26e84e90b760ea4444807d065e12dc1e6836520c621a41e7805708520f845ff442988522a7c61987ad166910a61e4914316f50d9600183c708023b2c25b83652286398a1b2c4010b760ea476584dd09d208dc444807d0652000c25b83cd20ae0d941bd847f228610a2194c0a100060f1c2008ecb096e450c34d8c948007100405083c70b760ea40018c2b10d20f3c61683291849000e20085ff078e000c34d8ca48007100411b83c71d96137427485bb0752222403e83af096e0f347df890d000634fc84790570b262cbc6828cb508921ae2486cceb10d20f8467643c788023b2c27485bb07520f1c468c47f12190f1e2008ecb046e0f1c25b85ff121e10bc48b4429875e17fc2148aa515060f2453983d11f7e2b82214c8d10852111c2248c011a7e306a468c8d10852111c2248d411a7e354248bcaf31a9630444688d00921f10042dd83a9075e08dc050890f122e0d5c1b090010fe5245e48784011d96137427482370b760ea4444807d075e0f3448b8bb719d22a5c84790570b262cb43848cb2922f10047fc8eca921f40041e38401046e16ec1d483af121e21942ca87071bb5243e2008ecb046e12dc2ff878d121e09542178d3d10262fea487c42f1b890f1e2008ecb09d216ec1d483c7121a10047658237096e028423f878d085e31e2289c595191d0f1e2008ecb09d208dc2dd83a9096e02842ff829906f611fc80083a5078e144c61690791851144e8a18c53174e12c612a8812878f30d483c8c36874b323c83c8c9884b712c412d8e590892398212dc4470a25028620085bb01420ea2073c595172d028620080e720c610042ff83a50662039c1e680750e76031412d85611d9608dc10383c70462088448780a11219243e2008ecb096e096c2b083d10bfe433c145829906f611fc48789171242247c6a54921a0f2329c8a18d50922f07cc48b907919c61abc5f9490f816634f46508805a28635021e3c4010bfe0e9419880e7079a01d439d83c70b76243c40280a181ce11fc20085ff074a0cc41e68075018a3b2c25b823707a20284217811c922733bc2ca8cc09223165468f478b980216545e7411d9cba16546e240a1846e12dc488842f014230446a586af1a0102861038913122e089c3c5822b01420474357891f8b2a348a08eca97198a33f408e8cb2922f338469b86af17dd244e4898bd3202a2eea489c913198a1abc69149138ae6405465148f591ea2aca488c4b712222f8c5d8914317d1244625b8207122210bc66a8df1103207c2488c4b70456244466a86af1a5d244683c8e1f22863362487c40101ce3b2c12d8561121b0a641bd49079bda2fac0de8db491eb2a4455c80831539039e20083a5066217fc1e68ecb09ba039a198c27f0661149e3ad807a823b050408e451d967e111459d43a588020e941a083cd066201da1e6c40120b216ec1e643a5880216ec1d29059079b08dc00383cd200211ca1d2c4010bfe16ec03b8079065e096c075851d0a4e0e9234dc4010b0209cc2fe861b11d20c7c34d8ee291d310042a08ec68f1b0e342c2878d06dd224610986d88f1b16ec20080068e3f0c5c188833b066e1c7c0b04229876e174a055c62704523b0c05582030cf719ec6cb4763853e224478046bb84562f1a0ebc1d711d21aea28ac10b0a2a) (q (ReplayFast.packedGroup 6 0x343c1b48d1d05a61a6a1b4c585060a30c431682d304ae349c166821b1a4a22dc7f18d1a8303010c0c085951a2e0da469c834b0862352c2e48d5488630b4c3698d5086d306042ca8d551a2e010c1b48d51069610c46a585c98b0a0f3a218caa50b0a0c1461c836b828241fa1b4c62701a2353c45b8bbd0a5234c21a2cef70f4617742359004859b3fa41c685850baa18841b580af06d109661d78f9884af45347a583ff200906060c080430b2a34fc6a885850e0903ce08080f28303165468b4043868a19e41a580430302345c6aa84cd1a522a9412b8e991a9d095e26683b302d63afc47941818cf2010c212859502fb20dc8a18c9e81a3189c33740438cf2010c68b8d4b086234c41a58d551a5226f42de82571a9e0edc2e48d390c1218946a886b1042a1b34091816b02fa060485282f902ce0b341a082e905da210c06882591199034612282490e0e0342304d011069517266a785bd0c5a24142bf42579a52095c3904431869634a46aa84310b92353a218c76d086234e22e4c6b504af189431686e91aa1010e2ca8d230cf2010c12e82571a4a1db41a540438b2a348c02186791a1e1e2c6928d2b0e7e172468e85bd0c12189469386b1042a048c0b590a505f2059c46682e9059918262de8f611f56349a2e4c78b1a4a0d2c1db8d2b123a3cbc316820705523a8c2de886b1a4e1ac409186cd11aa05ac599909f06160f8c878860911fe0a042e4473f9a1e1e2c6928d2b0f1a1cfc68e478d923a081c33285bd10d6349c358863a8f171c84312862d1a4e34747dc8c9e8e8b04ec0b5830f8bba0c3c4794711851605ac0b140438cf2010a12bc6b50caa1894316831704ae15b2021c34b0b2a343c6958d231a36010c692876d086234720f7c1b702d623ea021cd2b1a36343c0218d271176347414f82150e7e07ba372c5d1009b14b402646878f16349233cc6790e8a0d141a586871a2e1b946a790010dc63542372cd2910d21c446a8468786961a1c3c685950dc91e360498623103a17047b0476f8c560b42343c6871dd218ac12e47458cf219fc3b789b9137a345c6a581271a9e40046a881cb1a621d1412e476f92221dbc33c478b8126346a168c2c305a2080a3b7c34b04ba18ac77485951a4634943b6c3b706c20e7421f84b714c91d8610384108e8b28dc16182b914bd1a761d7859a8cf30d2c80086790d3a345c6948d411aa21114388901b1a9d1c462c087059d921ba63698d388d3b2444800869d0cf11b9669386e3876e441a34ec5951a4e11148268c9e8b3f04ec2cf46958c3616042d9869d0d2a3e2c3874679869619e46a08d4b0c52049c8088d4e8da708542088aa48cf340041a586790da6024c34346d3903a221c7a785951a3a1a6e693873f1f551a1e2ca8d248cf3049c48f46558e1e43ec13945eb8b6243022f4c2351d5611c47bb45d9887e14222cfc37d0bb9166e0b588f28adb177475b80a68a5305dc7f0450f8b0a3b9c3e985a68a1b0d0476f43e58a4a0f9227dc22702bf24740af86ec89d316443be44e388261f12253c24f049a33e2252ce371c1a214c73f448985d20b2a23bc56d0eda1fb222ec7611b85100626684d31a6d0fb60ca8166879f13341c68ebf06d90f1e0d388f285cf0654173438b842e2312057c45d0f9a02bc17880b706f50dae22c838b06d50ea62bc836c874f2bac0478c86874b147c2f543898a32147c21b436f883a176207dc0fb0da60bd4493429b887a10dc31285e88533085c2b9429189121d120daccf715d2023c642410b8ad215bc23b810187120dba024c65500f101162c086211fe5010e312866e8027036403a40038006004c2008ec7096e0df43884003880216ec1d483af06ba004c2128003080216ec14c8043211e0e92021c04300920a646968cd10026000c70284d12286380a021c2990026109400184010b763b344f68687096e0404294854106f606d43078607211e167c3c58913074e10bc45e81b70902121c1e3828b219e23f40b5830d04c6010c6e683b31b11010e02280f10085011668f83b31a21010e148829b0d5e042c88c80390a1e010c02286e50e821ba445643c79d4e35021d3ca9f15c642442438ae0865f1654677404980920a6600984010b763b1c275832f0751012620085bb05320ea41d78ec7096e423c7fd814f0026109400181010d0e13ec1bd854106fa183c303861f0092071c19c83131dae0d741d38913100a0a8c848888d090e03c460043a79cd616546e6429988023b1c0098425000610042dd8299074b1a1c0dac78d03690a660098425080216ec27584df07521e3434d829907da0dec2b7849086631654600432f896e2344217407580f20cc403a41b58026109400184010b760dec1d38ec70752146434d83ec802710040098ec6823b2eec69b883d1a45004e08e84010b760ea41d7801304de231a009c4010b760ea428c83af023a0f1c1ab869b036a0cbc1e7801308360fb438285bb10d60f3c30f84010752106c001837b0a7a1a1c24884a7094a0f3424d833706720adc120814d040615ec2d64013865e06d434d84010b760ea428c83af023a0f1c1ab8003079e106c30f83ed074a0dec29e86870922129c25283cd09360ce40a6825d09ba0d5c2d6858309c613a466a8dab158e13bc0098df11032050445944e982ee0cf21d2c4010b760ea4187811c865f000c08e83c70802) (ReplayFast.packedGroup 6 0xb0c101820702a7104456e410f9ca2060c29481231bf6081c2e08fed1ca608542268e24819f133c8b340cd803e03344348e5b0bea389c10a81f1049e3972066c5c5003e033435f88691d922de45b2853916f5033600f8331003e000c06684cf0b66160477484cb073e0ebc1f785fd0c361e72066c5b30bea38944648dfb10d2072472940678bba194c3d1401f8006019c00f80cf019a2c2449c8b7f127a2e241db836106ba10fc1be8499073a0e6c26484bf07de0fc43b3865f055a0dec1038b2d08fe1c6c03b40cd8006033458386351615033606684b50c6a1afc5c886231d8103365c08529021e033209fc5951709043e0be8b5a819f17142d980cf02c62da44348b8b07ea07245ae40cf8006033c43484b501cd033e5bf85f5019b2d9c0418b2a803f019c00f83b9019a033c0878c0d03060eaa087c0cf027e0ee402e867f06c2232408785c11fda054c0bf8183045218dc366417f9c76130467e41539d020ee41ae8499030608a409182e108a904fe09f8c0d03061fb209fc62b11920604087ce11107e2b1a067c3b9099503361dc85f506c210fc434835d06fa1e8c2ee8649050a0bca00fc003003e033473685f51c6221a4737821508222b92066c83f15c9031e2ca8c08803f019c001801f019a029439e867f019e0d841af83bf078221a408786e71f0e031c216852b092a085451286f90f2a1bdc336837d0f45043e71a808319ed033e2228869104503360c186b70d82048c21f8270803f000c033801f085a000c00f8361077e0d7c35b862b0cfe12f42fa90011cea031c1038f1905a22b9c4848450818f3e1c24a8123055a40e40bf85370e8d007e0f5805d087e110422280c7030620fc1e186830d8220ac091801f019a04fc207821d070a197c39740c78c56031c37a8e750d7608ac34b8fec818f17142d980978dea15fa033c15300ce025c58d8b69042610445374097800619fc04b83b906c20d7424c80c70b8a3d6474b81830d821f4c1ce8eb5080a14b44c08229019e033431890f2818f000c04b88490006025c1dc836106ba132425f818f018e1d5474a801d02ea043c20781ab10d202a470841ab8932294435e87670cbe0ab20c7cc8b18de21a43f48368812f38c464088910eaa381c0548e6e80cf054c00181eb0c56063c04b8b1b1612058c2e283b70a521c1c5ae8b8b0586080c03385c10d8a0c2439841638d7e3b2204bc153031e21241dc836106ba126433f84b70992025c7ac818304521b0475a840502460b8431b8514812f0ee40d580c71d2a00740ba809700822bbc2d9889d0d5a0b0c0b188ec835718ac35a8c8a831f000c5bf8c81018e1d5473786c110d239b20a9c00302a6063c0d584b50c6a21248a888e8835706ac0e191511749070e20586310c4621a40e18183078614a474a8c5f0de63b4a205c42d05c7111c2228c848387320c3d68e32831f063c25a86350db63b220c7c1530006063c0d5d1511631063e001818f174a111c35b83610bea0b8a0c7c00302a610b42238445190a21a40be8c830a52317a0a9c003099e054c0c78b1916ce111c1098530831f12f426384cf031e0d841af86b7081606ac2e388690385171e35c8f870dce25f46368495010614e424541c3990a139474f41ab9906296c24f4153899e000c0a98b071632111c2fa8b810a522d6c47e82c30f12086c2e54153899e12dc001818f06c20d7c35b83af02a60b8c5d281ab0d72301a0a9c40b0d6e12f426384cf096e000c0e185c70d723e1c373897d092a1d943a482ad040e42e414582c302a6317a2e3cc851d3e081c85c828b0586054c70541c3875e000c0d58c831d3e081c5e3828b058611440a9c17502a506ae2d991690b121b0c0d585c6831f111c22290011909058e2d982c3031e070c0b1444d858642e2156c411070906ae15682c303550a96109836880cf234403382a5160e2c2425a8fc1161a21a458542a5896e0294750828b13be081c0918e9f0306111c04bc32710d23032033c62b096e19fc8a8806703022d72033c4b7014a0f240638ea101620a2c07b89df040e104409181211d3e019c0bf813f089a025c38582a491fb2d6c0548b8291a318ac468818118c123464688b19096a18d4474cb1f10d22c72468c4b7109218ac0c08c5e918f0ee47df48bb849a204a392c5291c751c663928719004a1bc2003c585000e2682459c59515e5109e80087c4809310fc2138048911b33ac2948bb29113050483f8e66910f400464c487f842640da432c4c11c01210e2ca8be8903b16545b048059c0614e470047f395862d640a086b5105637fa3f6c3b314f90eae1d581228fa72c6c3f486cd19151f166f88e150a72384a1d5c2070ff104462ca8e02800f0444003409187a2423c1d5858501220db23d6c44714b51e360ab81230516081c85c478b82ea3ef23b7c67d202e0a0410041c9842a072239fc21b0e851c861ef88f28e0b1da43b246e987721b4e0b58fac8d3723cc393879e8d0f1364805405180a207f233cc6251ec1146e28d88c08c430c2c03d460987be3cfa196c30b065a1a4403d45d5842a0da2218c75922ae0eca1b4c121026a07c20c0c2d11e9d05f63b78f4e80870604694804306960da4691817d1a5210c468e85850baa349c12b8d0f042a34a42dc861b1a4a024c0e48d1a8bab21a47768686886316147fa87890b661a1a1b4c1810086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc213acc5f20f61bc2136cc5d18c60ee4434812709de0d820e7cf690f2613b42f140858f2613b47e440678006007c021827500ce1bc40b5859507662b5a033c06704ea02140e78bdd17e2024c5fa41cf80ce09d41d38529104d05fe1da826c80cf09d40bf8003003e010c30d85810b660bcc163856b0de222140e280670fca0e3c1c8807d09c21b1c06085ef01ba073a179c003003e010c04282750c3616042d9857f104e06f41d0860b04d60bca1d0c58107de0e8417982bf063a0f540b5815487ab186c2c085b30be21a4c06143a1a0e21e7a13ac5f504e90c6e370825e861316e47b042758c5616e4001801f00860b147bd8f61207e1b847bd917f1e59090627984151ef63cb416283d50cea09d412086c90a41012e025856c85e7186c2dc805f038e1ff40ed8349111612bc2ee4085810a000c00f80430f6e160c2c0857b0af23dec79682c504ea40fc18d825e810b000c76487b6803f007c001808501e6049c1798595180218a48088c1685e7000c04280c6857b2e8c8088ba8854f084c208417f8b2a2fd2042c2a7010a007c314800308120c242ca817f05c2049c15e85c1146e3d8420882150db6404473342bd83d618a48008411042a13e48088e0082ff000c2ca8629024e05fc2e08f610742130473d417f800640040bf82f305790c2631484090612049c2ca836b95f240445704309952a22ec260847f0cc22ba2153c01f010a000c3148409054e0dac1848127074e404445343a78b2a3912184c141054e18a40938309037a1aac0ac4309861218a440d8411040e3c643768243051603241d3901119ad0dae3148409054e0dac567812720222b521b5c62908120a9c093880b10360ae41b581bd02b20a2c52f436b9586404456442a78f6e0a9c0a0881b0822081c78c86ed0a0a090c1458139019206f466943098ec21412153cad1024e2b9c294880b1589021600f862900060a9c042812701e616e4800881b0b2a0dac20590110982399a042d001061203c412684c1036a0212153c01f00060a9c21380f38c5216141c680f3015f118c22c8257015e106c7cc4427803e049c31485952002206c1b59011079331f44448ae086d71b6c64a836b15f10e9e4468cd0854f18a409383c90b2a33e407883a7087210f42138585054e3aca213ce251ca2202c2948dfa879318a4093859519f203c41d38439087a0f2421f84b706be0d84357837d075e03141bd83ef082e00c43ab8b5a874f11fc1d38086879310e421e843f096e1adc1e48c8288171ad47f48d07202233ba1ddc59519f10e860e48cf68613309c43f8cf885e714a41d042bd82fe0fd42b98cf6843b317c43f8e0c83b318a43434163861a0af403d41538b2a2baa04cc3af13cd025e2ca8e54803f007c04b81d8803f025c00f809902a617047f685950b8238fc0e48e8682a7109c0de883b0e4902660be886d0a5221ba00fc097003e16cc2c085f51fda15fc17987c5037a20ec21440978132025c0018163061208742e08fed0776054c53c8beb13e22ffa1ddc4b5070b165460d421d82a6400410e8beb17fa18645ef430982fa18ac0a99001043a2ff47f58bde843b132c1db84b51829070e0bb878c82c7058c2e0817d1fda2fb460389f114f5058e6028be102ee03361d98a7a8133000c00f80970b66160404c82f30afd026604c84cf073a0e7c1d783ef11e61e7c135805e81332f842fa8bed0eba2ed204bc01f0386025c26787c702a602642e0817d1fda033431a8ea507de0fc41f984cb07760874451842f0392426463584931446058a10ec7c7099e38ac51d842f22b24264249876a819b170406684b5039238a2066c5951d19026606680990c6a14a480088051bd9026604c81bd107638a425a90011c85026604c8dfe819b1f1c26780cd0c6a14a47528a0b20020fbc1f883f3099638041dd88a3085e426462e849302c710fc2ca80751216122a066c62b099e03341ce8fe11d520ebc0b5828b0406081c0168411018a1abc54c40cd82c6026625a90011c31025e0528003012e16141c689a1087e087404c817d1dda095c0668eff028210ac08f847f02d63acc07484030e9d08760d5821d0a520c2210ece091c66208467a40978006025c2e08fed02fa08740e48e5315d2020c2ba8410812f025c1c285291c660fd48008e74870b37ec6f7808319a5025e31583090a5239442dc80970d4a0fbc3ab8cf48613334c3548e0c85c30a7475441c3803e000c0e142d1842a21a470541c3821e16cc2c0857f05e63fb42fa81c305c20b42179c6951f250b86267839d1fc20ebc0b586711de50b462ca8e03096a387a0e1c21d05a2070c7c981c905163a7473d42d1a02a0fd473d421d9c4a38d471b890319bd070e6f7817f9c1a14e4705413f8d3a3f8200fc17f027e007c6068a7d107e2c2200fc13f02fe007c2c28ec910de070c5b48a6f082208548008b8a8387060c41f8ad31192048c56382151dda2bc209fc17f003e000c0d581c302a604fa0e1d00102a6033441f885e83571614764418fa07e080a0c0c5951ce105fe087801e82a7426421f89a0821f16cc7f680cf8c36095a066cad115d214e4575401f8006007c06680cf16ea396441f8ada819f033c5828b770a522d648008b7914d610441d9821502d6135c5b240cf821e2fe40678bfc821f043c46480cf02c638a48008153042a39820b1cdff0c56) (ReplayFast.packedGroup 6 0x40446d641bf8c5a00ac1cb8da7198237345e785bd0afe1b2c021818590e60406145820303ee081201bc03721863c9c16b8f9908b21ec201bc62d08fe12345e18037087e0402015c397005618b40c28043037e430c05b843f1d660dec16e837d06bd06fe316848d0d6a06fc3b682dd05a60e343b7850f04ee3b9a16eccc11b9a109c5e741bf837e331a0c2c02b030a0fbc16e8f6d1e4d0b760158379030b053c16b8377091e12340c242d7a1863c9c1bd84a909ce136c2b240df99722abc7ee8c46806f0bc426d87ce8057037c1cb802b00860a7401b8bbf1ace21cc6554037853a0b5c6668baf09a600dc05a42d7853a055c0b58619107606dc47d81bf9bca109c5ea402b81be00ac5df8d67195627144e0829f02b23c1c0df81b9048e09440ab81f305ba165c7cb429b9e0e09445ec402b8056037a142c0dd212500ae142802b05ae3acc1c3840306e900ae015837b06fa0e3c1c8837509ce0a6c21b8f6f087e0d7c6e58cc11f7237221bac43b00f900ae0a7839707de0dd41fe8403087614447b6843b087a10dc39c857b08b612ac2d687a30b4e21f41f1861f10960534015834101d910ee26d8437079b148c39c4285829e1234247837706f206160c28583050a187403e84db08bd0a162d385ab050a1ea40a686b30c190616259861f0c3a01f426d87390a4610ec2be857b079a0ce47f881848967177c399449d8e6e36ea06fcd59072e037c0218455979a32fc6e08427854621ca06fcab3084e037c1c68bcd168e45dc3fb813b0bba36ea06fc0df05a60b5c12b89a10a2218743e68eb2884f36d421384550939109e6e08427189a12cc6dd83270b62086c33c8dbc8967404489c90e0884f37042138dbb02ee0edc0ab85d30d0a0e7224ecbcd168e1fdc6dd4455968e05d487b859f023d11362b18614884f03642d885810c3619e421383af073a12dc39a80bd080615da213c0d911c21b5c03a40df8abe037c26d8738882b366c1db8d86831f18ac0c74089890e09342b9808900c610aa118c2311dad046e08d80428817165467243d58b2a341a1d0c649014d0da63f58777088e38f2156c57319a10356091836102e60ed41d8835f00d601b424e80d50e2a0ab2198cb591fd62dda193c12302431d1409042f390d23a1a16fc3b9201e212215ece1f13e22b3208dc29d108220ea066c2730e4e23ca054c59b0765019e2679150803f007c0338595150640044f88c1a803f02a4033801f037a23242ca852902aa3aa408d8411071a2be407e8a72803f02a403385850006007c0218595019a17040e482f31dda2bea083c13502410336566900113e2387a054c0a906620b7c0668003003e010c03380a9020e0c9c15282bd06122edc42b8a7c857b2e9c314812705790c9e06680a90b2a087458742df819a000c00f804300ce02a416f81eb06d2081c21390010b310b7e1b48215043a4004586421d90ce04cc8bb410794f6104410a9001180d033606680a900ce041c5ef85c11fda2ffc7d5824d1765041e001801f0086087416f81070612073c5f14107908617041689085181a0edc7f6810685bf0b7c37882d102d61fb216fcb0317c60ee416f421d80ce000c00f8043084a08741528327039e0e8410a900117cd073e16381cf0ad50e862088a74864f2e7c2e090851fda2ea4193901a843b0e8410a821c87430e842e082f31fda2a021d0c2a50cfe0e845f383d510d22f9210ec41102461dc453a4107864e0d82066c0a90006007c0218be10de205ac06640a98816000c00f8043043a019c0548415058e15ac37882d102d6041c0e78fa518f1041e378856b058e1704179810722b22a2220ac067015233448008864815308740338003003e010c05484150006007c02186f102d60b4410e856b058e170403381c90246084c2ca844d039e323a226c1230426081c1368886882b0da410a8207082a036475e87d1087e406c1b0835f0dfa0ebc1be802d02d6047c09d84b30b59109e06c826d1d7a0a2c21f81f506c204d41d78f65023d1056800864a861303642799045126a1f2c7b440a98006007c021821d00ce0c24163856b0de2168c0e7821503d602a427241079ed21e4c13684b7063a10b4083843f09350c2620a82151c1619fc4088308882b1044562426d9d7a40a47b4421d80ce0eac033826d0426000c00f8043043a10541d0421d8006007c021826d00ce084c10e84270899114607786a2889b084c2b9903719a217040e48fed1ccd109e02e83b902460d840b58183087e111c3789055113a384210ec06704da084c001801f008608744648b73024604840b587e702760c3a20ac5a30de10876109805d024605ac378821c84db019c1d5826c8817019c1d5c1bd1fc205641b4811b823607b409c426d80ce000c00f804304da0e84378816b0b8207241d98fed14e10e868008b5f09822ca2168c7fb208909b613680670006007c021867f05a20f541d086f105e605ac2e081c9074e3fb456f43a787720eaa1d0c06707420e9c6ff43d5877a060c2e981230042085406943a790d220121d0c003003e010c03382d107720d8421f83a1028201042088009003a081c04687228743000c00f804307720d8421f9055158e16e42228fed15950b4616882f302a50b465628141105610441688e0884db09b413ac595164109b6001801f008623243da8141107e09d413682f3a112)) (q (ReplayFast.packedGroup 6 0x5e42c38397000202bc6e68ab51b96372427d8c4f0d62057c103863b0cc619947ee416d805605e40b68dc11b6a0e3406582d3075e36f4123825683df05e40f7862d072e1ad4133429b859a0b72133cdc7015f0e3405789a083df00ac0b68ab31b7636d41c680cb05a620cc12b8c4d0bca11d20bcc16d02f207bc3b68cbe83df00ac0bc8185198e161c3169082830b05b465f417982da05e40c283b7203640441ce843f0c5a189425b84551b7a10dc68e8453087631320c2c02b0b0e061431686b509f62aec62a800102be37840dcc2070e9906160b68dbb02da00ac2c385b11e42186c33c8185108e2d1a0c2c16d02f236f422f84551a3a21243dc84b7189a10d421b4179805605b42c38179076e40442be862d0c4a37046d281b91b7905e60b6802b0b0e05e4316857f0d6a16f46d641799b4a06c46dd416d8056161c40d802b02da0614125802b02da06140f7817904973334660838d01960b4c1d782571992091e3088f90830b00ac0b681850b0e091c1db901b20220e7421f8625096e332421b8fa30e0e327c21d8c20848f05b40c281ef999a07bc663418582da00ac2c38185076e40442be8625199a32f466481b9822e1ac43bf418582da00ac0bcccc7036232f20b6c02b02da05e41238dcd108a3c1a0bcc17902da00ac0c281b9179e2f641c682d304a220cc5eb8fd7173906e62c381b9048f0e3406589a105a60ebc12b839b08360fbc22c8eb283732ad442281f1040e04bc0b5819320663eb45a4417982da00ac0bc81b1030b369c6d8838d13420944419846303e2312c10b8dae82f3371c6f1838d13420944419846303e2315410b8de082db00ac2c3816d030a099c1db901b216e0d741ce84990a0614b42028fa3048e05e40dc8d2a848f0a6c5ed41b982da061413390b707de0edc1ae837d06f611fc1ce84b7080a14b480886252036140c24c81eb02f210ec1834179853e3c1c840815704c21a241258247037205e44fc8740830b00ac263816d805605b426b8185076e161c808835d0afa18941be8117073605ac1f785d106f6184424784b289af05b41db802b20220d742be862506fa0e6c1ce83ef096e0dec24784d71b6236bc1288fd70876312a26bc587022e05ac2e886110965131e2c384d704a23c1c2638bda89af37ac0f7c29f210207bc0ab44c79e0e07c45608207031204bc3748b5484cf00ac2c38de502e70a7c7d0416d82e605b20c2cdb31796061468d425387721e420b9c02b0b0e06c45e58ab11b6209440f8820703122d141dc8f9f1f5905b66d6802b1bc6094413081f10516081c07f8de10b7a19e207fc5871fae31543f88f1b0b7a052c40a40b5812632b2052c0c500d100ae0158127072e03cc05280b5197e33043b68cc6816b00ac093839701e618a42708397005603cc09380a5098e135c02186292002206c26480ff08fe123426c80930c5219fc4f989f51b762f5429082b90ede3ef4078881314be05cc0b6808704ce094c1458665016a3c4c28388aa89af4154120843f1b6a406c6dd44c78c52136c4058db5202236ea052c02b024e131c0528cc70126332a052c02b024e0e5c079862909c20e5c05284d700850296263802b024e0294800867f09ca378c6f389f913fa072a272c25101263eac6f044c78056049c1cb80f30c52131c270cd612022356a26dcdad2022369a263c397005603cc09384c70086206c26b8cc1120a331a26bc02b024e0e5c079862909ae13666e590111bc5135e015900104a2135c409847f0991135e7d58bd68993206c80184b709b20e7c1f781d106f5131e82a82d1087e36b480d8da6850b159c142436986ae0da21a2c2db068901161c78044897b0d0c43a449d86721eea1a7c283069d116622c87cc81f7149407d443d8b661ff21d2c1db11fd0e4608c801e805700ac1bac1f705b90c1e6e08ccd158237ac80f8c5a85bb0b4c12b41f7871a161430e8037091e0c1a01bceb31f32100c1d289a0805707dc0158037179a2efc5e585bd0cf22f5c5d78fb917b107de015803703ee37046b38db30b7a19e40e48de883ef00ac1cb839103ee010c15088731956330465e85bd0cf210f46648215064d07de0fb85bd0cf2127425e8cab1aca358c12881f1042e098461d828b02ce05a41ba848f05ba10ea1bac375101210dc06180c11ed2116c0c380db0a2217f48be44bd8b7a19e425e81c91992379c1308251051607c40b3821302d6315c1ba8f69074e2d4225ec5bd091e0b742de8679087612f40e48de718ae12fe1288fb4897b0724664449d9ab607246e441f7997a36c46ab8da704a207c410a8daf0c4a19bc0fb4435886a10ea1c8c02b006e0e5c65f8da51ab236d41c8804309a621cc145879110920edc5a38f931b750e462de86791b6a0e4422f843706eb12dc273839f06ea238a22fc43f06c2406c1d7849c872319e4247839105bb136c16e4391891e36f421d8739189a031410d845300d90dd61c7839106e90b7633c848d086a144403e857f03a20b7221dc48d091e1ce406e84098a2201f41c782dd8c3a12ca0c2c2a110e500de316802b030a161420488b7197a36cc5588c4b037e00dc68d41bf84b21e420c2c1bf0c5a1ad4015839705ba010c0c2901117a9061631686b5087610f480881851bc910f66668cc709a63a6221dc62d03ed0b7631682dd070f16f4178c6cb0afd0b7631686b503ef) (ReplayFast.packedGroup 6 0x16f42ca875911de02d414585bd221e059c0b4816b03220c340a58f1d16f603d457040b583ee398a043c02b010e02d42ca8e4d1bee109c69c83570192189413340c9805637dc7f0816b0066392456b80c91c8a23ec479861b0f5642f479840c9a0360edc40b845302f22dbc0e88c72816b021c0158033016a15ec2c685952022391205ac0330ef616f4477808700560d5c1cb85951c9a2dbc72483b90f7231cc3f881b10f4a2b5c72283e705f2062c02086b100aa1f72054c22d1e35021e01580330152021c17085950eb20a8471140878b7a161c04340a9805600cc05480b51e4240442ca8e1b10a63a4205ac02b049a15cc10385950af600ac01981291a62189470f8fd718ce00cc08c80b50022224c21a8376816b189470f8b611fae0ee41278c66815316f43ac828b221e021c2bd901105bd021e2b982070eb20a2c1268169036e04e409d812c806700cc0158391010e13fa018c39105a2010c018847f117612c46be40318c52400c21c84b7087e00c4472835e810f00cc40d802b07220e5c0798127010e090415c880b0086297c054828b1b0e32bc12a80c881530e5c120804305720e443148a5f051602a465c80b5196902a6064901104aa366a043c033072e03cc0158391086600cc093802b072218a4054802b0066049c1cb80f30b723fb41c88629099211fc246848f010e010c82a84f301aa0f3423e40d5824e03cc2dc81d90612144403e83e7071e1874211860b03ba0152043c8bb202235ea019c0870066035406882d308b2305c3b68c0081ab00ac2ca80330c5a07dc35a8087182e40446004087810e00cc015845910d603442de82d30c5a08f413b80d51b0d09de0de862d02b20a2c101820708220daa11ece032022386a05bc0b707b504063168387008604040644087806600ac0fb808703ee10cc31686b50b2a03568088d9a810f00ac04380d50b2a0f2206ac0330c5a00ac06a90110c5a1ad41ea40d5806618b48088087006618b4015827708fe165435a83971d1a3a4464a8453047a086c3dc804301aa0e1c70d42778c5a3c9c86185d7096e20b482c40878056021c19780330c5a1ad401580dfa0220f52043c0330056037c043859508fe18b435a83971cce398c73586b1047a010c1c3832b03a2380c7518b7b035e0f9c0bb83bd118108f62698ea71fce204a0e8c48f0e6a03641bc826f00e9021e316848d0ede10148088595091e123423f862d0d6a0e5c5c98e91010e386c2138fe1008605ac39a9095120217b2043c62d060e16f4021857f01e2204c043832d0486023411082770511037e31686b500560e5c79390c301be12dc28b845b0a220b5c1bd8043071e0744357857f018a16f421b909d066223243f940a9a02232d2019c0a9006611645fa4033805600cc05486250cde165433c85bd057902a601980a9006f00ac2ca8c1f177219e412685bd006d02a601980a9005619e42de85951972368c4298d72815300cc312866f005619e42de8595015234344108e228153189441e8e1b20220b4c70140458342101a019c033008a00ac2ca861b05ba32e42b8832719dd011611e802b0066186c16e85951c9a38b46be8e49072e0c9c103821b18e602a4246848f008a01f42f08b6f1092134c1428042815305e456b83af015108f601580330826165411e441380561d64145824d0c360b7435a83970b2a10546cf8da31b0e3f5c42982a1188e35cc0218f9308262d0220ac02b0b2a1d6414585730c360b7435a8397104208541098e931cce326470f82a11f26010c5cb84138772093e21a81788067093c019840b881600aa1c4c3f107e61d02127c02b0712093c0198cb900560e2412780330ae2041a204c02b0b2a2ee21c4c02b0b2a00cc2b881f0806f3c1c5f44033805600cc01b824d04aa0af45fa40378b2a08f415e80371d263a445318e231b46299c1fa81ca857b35f472285291bed00de78382bd1ae500ce01583970b7a00cc23f803701be0e2412682551c8a0ddc716438985f216541c48e911b461024726438984ba10c446a841508be10241db8e2c81bf0e2406f44098392399c1bbc3b702f100de12b861d006d08a63588228806716f417c802b0066093412a8d7d06ee07de0fb825686ef09541268e491c9a39143588ad702820e5c71683b710561c1c5b7847721360ddc246848f08110dde47580df87c61064209837a806716f417c802b04ba116406f857f1fd208f401984311d224044735403391b2123c1bb83790bce235c25988831dfe00cc3ea40df88b200ac11e80df1d262bfc6d189f11c9908f65fa8c1b150627c45e440df8b7a0be4015825d072e204c021843111b210d411e845501be233410a821b18e510c62188d9f0d62366a218c45f0d6239242188afa88bf391474689f115f111662ca802a88ab233c64c42df85be1afa21dc2c1036607e41118642886f430c1ed845b0a210f6e86183db06f50c1e160830714be250c3c9430783660c1a202c62d05bd0c1e31682c1075a1c7c52f40359eb20ef477280352041099e13390111c590b361f785da85370a8c47342678cde3912125c27d224208ea0f7c6b1077a17320c2c29f02ae07cc00ac16b002902be31680ae82f30e6c472835c82db186c2d8858711e617bc0d286d0805700ac2c3881b005605e40b6824b02f205b41cb81850c5a330414d8cc682db07bc0b6862d0056))) (q (q (ReplayFast.packedGroup 6 0x4841cb81cb0b823fb4127909900861bc40b58123042a091c01b41cb8cfe048412c8db113f227f466580832002379c10a81cb064e378a12cc121003e4004127842b209a19ac7d58cc882f3048455a81791b95093e2228a49048f379c1208cc882f33304422824120a2313a090c179003e04843c74179803e357c090c179024216f400f81c902821654018824d1a0100c609c81b70061072600f88b282f3048400f824702f20e342de824f07de07247598ddb08fe331416d88191fba314a127c17904b20e6a0bcc2470242007c6e2824f02f1041e30d810711e505e600f81eb06c205e421f847f198a06e47ee850918a5093e1d783b9076e2d346ec819b11e5091e00f8ab88243007c19e8255003e0484123824f12121bea123c01f169a091c0ba8123042a055c6ed829f10d2377a123c01f157237641de870917a5048609087a104cd048612a824f0242091c2ca890904ef007c5c64247803e37145a683b902ea3eb45e94121848e0954133824f04ee007c09084110b2a084c647412184ee007c6e28c530426048400f8fa518a50a264348a5c84ef036413b84110766081c0b58edf050b0d244544277803e16c413b816b0246055c10a829f1bb640046ef4277a12a17b41d7836f1dfe3c141cd426784aa093c12a81eb003e099c0bb8eb502ae0ecc08f8123053e0a4c4f7814311ee377c049859684cf37641c884dc849f007c55c824f053e1d6454b4255803e0cd2123c397003e010c1238d5f1ade007c3ae8cb2849f2ae41c88af4849745ac6ec4247803e0e5c02182470496007c12783910b2a3a2c41d81371e0d093e00f824f10d20fd46ed424f803e37741cb8ddf106e0a7443b8f068497007c1cb8043048e007c30c8dd905c2007c60642479b560e4470b82a11d3a3852120c251090e176421541d1846a074211ec4cd109107de2238c4683df0a542c8858d1bc107762ca8da283b31d645db41b9903220bc662415f8b2a3a2a093ccc1072232ba081d03310b504066668fdd18b503fe0018dfa81e305ec0c18d56810f09cc18f85fc806f00dc109808681bf114c39f40c982ee2b5200fc003003d02de5998fad153900ae7018dcb1c5a214c735401f8056007c604801f005602da00fc375003d025e62f82171c15007e00f8103005633e200fc0df003e161c01580c90c5a13ec0008ecf012e16547068aeb1cf6321c0de845302b23eec3a140c981be03c400f8587005603fc12e81011d9e16f43bd862503620f9c0818e7f1c6e2e1473d8e77049a1ac41e180c8820f0f942f841038b2a037a080c595094903fe06f802b012d037e0158cc3003e00ac55b858701be13ec62880f11bae37543168dc300021ad46e98dd108a61ac431c86631785037e015801f01e2375c2c38db7020236a42de877b0cf2374c6ea825d04a209847ed828b040e06c407f82f915fa0f9c06f4101805603c46eb8db710ba3752078c7e3003d03560c4824b009d02de2ca8bd0803f0dd4001802b01aa00ac0af802b003e18b409380b70d6a03c4080838703723832080c62d0d6a010c0818ecf19f204041218201040e041a081c62d1c1a06f419f8feb1cf103c60158dd4816f00ac00f81270c5a1ad40ec80b7070e16546e88feb1b5102de01581030b2a010c31686b5198637440788feb113e36a405b857f10d6123424781010ede1bfc3348665115907662ca8dc283733fac73b4127872218b44058da91fd6049c6e840b78c5a02da00fc02b0006007c71b801f0056000c3c2401f803e000c015815f818e2f4200fc01f0056000c1dd8cc28063047c38881f4803f000c01580d50056007c01888530b2a000c7068aeb0b7a104410a86791cf500c61c8802b00062f1200fc01f006200ac0018dd510ba36a444f82511fb607241098dd318a2119c330847f0a1100c601580031bae000c6ea80031fb6057c10a87171ba5007e001802b0086007c6ae803110523642018c02b0006007c0218d5d1b02363c80a80311ad9007e0018043003e20a41c88003005622ec23f84c11cfa19840dc8e7e803f000c021801f0056207c6ea401f800600ac6eb801f1baa11fc3af41d3895e16a20dccfdb04c2084c1508c88803f007c0af8dd51b6e19847dc8dd282bf0e446ea8db7097e314206acd8f0b2a3572057c1e50ced021e10b8d62806f30ec10a8c5680671654726402b8056021c204402b806e0e5c05780370056021c01985951802000406a403780661f8c01b802b010e00cc2ca8bf5183e093478381b117d1037e35888d4806f00ac04380330b2a2fd460f8c17049a00dc7838c1b17d21ac445e8b0f077a0e6c1ce81ef0ba614b40e983f6810f00cc3f18033010e00ac2c38397015e18b476785951e4208f40de8fe102b205ac145812b040a04ec46940d586ae18b479090111a0e3a342c384fb06d6057c0dc8c94810f0354043840a81ab021c01580d50c4a19bc16980df065d074605a807881e7065408a8d9910a903560158033010e0354015859503ee33ba06ac0d50b2a343441e81b119b503562ca83d5076e0e6c1ae817907de0df42478d0d1a12091c25940b5825a34540974087810e00cc01580b501aa00ac0198087016a0b4c45340d58b2a07dc71640c985f2235205ac0b5049a03242c882d30ae6081c0948110819302d42c38573040e0934094859503ee380a05ac759051616f41f68573040e) (ReplayFast.packedGroup 6 0x163c1e740138026400400580990016358c07c80130202356c222909906c2343c1dc81cf166d03e60099001001602640058d571ac604046ad844501f20d8484c83af1a1e409c10440f99ab63aec59b40eb8bea3582009c00b0132002c07c80131ace13340758d5b031e43741f78f23073a212421f83b7166e01d46b080e101b21a347c9418f872e002c07c80130d760b04021828b04b2359a07cc00b002602646b38d571382133407c8d59053e055c0ac8f0703e61a2c7918265073903e631387c9045619bc6b09167166e01140c740eb9d7e1de2009c00b002602660018d5c8027002c6b38d6300261ecc6ad4013801617246b3400b801640041ba80f90016026400981f703b9004e04c80030b7a160c138861b0026010c2658ea521320ebc1f7843f0be6128c03a819b033203aa138c099000609c40218595086618d46cd427185be0bb4009c433058a0e7c216827107de10fc00942ed8ef20ebc1ce84cd197635fc1208da285bf16f443540f9801640041ba80f900160b7c04c81dd1e460c2c41e82ec861730fc6bb42df8016034407c809905be07de266830b085e3c8c8a881f7090e32ba185c595188d0bb66b5844718790b7e6c48d9d1f82312204cc58f058a02641ce418f8d761f241158311059e0d041768ede81f3000c005801f01f2010c5d584cb075e1de40c782710865063e2ca838f1b4503e60c780f9086609c4162c4cd03b909c64248b2522862d0207cc00b01f20b140b5909511520ebc19d8343073a0b2c7e2418f8016049e1c682da81f31aec3e4822b05160a1c0228ea91aea35ac11e8b38808b03643e882791dbd00e607e83df01b200a4022909480170dd401c800b003e03e427e842b0cfe10cc18582de81f300e40c7800b000600e407c81cf0086133c84c8ea5085e10fc1f7847f06f601d41be80c505be425c357812681f300e4005867f003e09c407c84fd08660ddc185d01b085a130c215909706c212542ca89d702fd09c601c818f88660ddc22283610b2a0cb207cc003031e00e400f80f90086133c217827105bf32dc2438d9e81f3036407c867702d60b167f08cad1ae609046b44271899e426421f84f1088a09c46bb418f861600e4001818f00860b7c2658d8507722cfa0c7c00b058a18ac8ad8f2d0b7217d418d818e86170c2c1bbc5951b3d0c2e0058ec90072007c18584fd0006426402190270b390c2e00580390006021402182df8b2a12d46c340859e5a0b140428ffc80730dd401c801f071a16140e5cf9913420e1c35040398072000c09fc9a108de3e641c6834500ff095c30e83e88073002c0018038807b036407c81cb05bd00e67cc83af0072073c265804280733e641ee89a108d60f6403e83af0b72144436f87e51d66183c30f84cb0a7a071c02182bf1ed1002e1ba801f06ee002c27e8f23072a3624624813f1f8235d46ce803d0d69002e1ba837706160e5426690dd085e0fbc23f8f23073a0dec28e83b906fa32bc55590df0082002c099807f00710e566d08d8910062d0a185c3750b2a0c2c1c7c4cd072e437421783ef07e60fc4791839d087e124c2858075018a036402186af0f8e263c245430b80ba007c1ba8377072e36846c48445027e35d4185842c827f36241c78d9d027e0d821c7d01b1b110dde1bb8374870f0ebc1bcc34720b10dde2ca85c91b450c2e624830b0b7a12dc5d587351ed20364454815b21a202f21bac5950006363a1b5c303072a01f21aac24303f9058e2e08162807b186c2bd85bd1f26066c428803c867f05ac454804281173cb4162808a866305ac17d432f8a860412025c04b0ca9022e121808a865b0ee45a04271853a02cc13881f283970f7c07e81cb01b203e42038028864f37c42228df4863f18bc35a42fb8c3616c447985f1217e42f417d850c861318bc45b430783ca17b205fc4b700823e3c01c839901de007406280be85f3126c3b98ebc812316ec048423188e20b6c75e82310935021e2b1808685e313dc2b4851921390b7e45481ad0ce6143207cc3490e563b7a024d1190092424207bc0f901ee203216ec4f50bfe02f42a6873880ef10fc03c8077018a023400e835900150b5e06d80c083970f7c0e542d19be2048470342bd9ce60484720424f849e35e215cc4cd1c090a9628c84f6852b05d47ab426782ee2e4a0e9c1d30b55022e243808b08a2450a12cc8db1955019615084d100ca4462127c1211b150196059806506a507de0fb8d86842b0f641aa420d8c4e0bc2104d095205a3da20e5c4711e7d05e61e880d90dae3dac84e908f083e0ea20a1c3dd0fad00ae015812102033e644d083af087e10ac23f839b07de3aca01bc1f10cce10aa018c9a1087e4132015c121006e00ac15285950062050408084cd02820ecc0b58f23073a0ebc1db835907f223cc64a41018722307c68683ab049a0404711403187222bfc48c891b15062a6c266883d049a07c4217839f0eb22b342de8209041a12141f8829700623c8c09e880c805700dc1c881eb0b2a2b846778141049a00ac080c5bd006100de0908179006e04044fc89fd1bd6332c266842f073e1da4299848122360e72080c1cb020213340a19143175d050e26687b3085e450c1cf84830cd626544c883f11e4645441ce865703e207d461083f90412083414b81431019072e560884f152104066668251090e09040804037803e)) (q (ReplayFast.packedGroup 6 0x3e1c216909708fe14ac1be84950aba0dec6698be107de15cc3ac8f8f0416084414b81bb1f290cc62d8861b217d0c6e7108e131c1608f45af4305800e0c145b28e25000e2b3c0b18ded17d61d4c714830b86623f82182c163000e0c147348e01107a2ffa182c163000e0c141858b7316ea0c6c5be430b82c6001c185831d9cbe214c674430b800e0c7414f830b107a2fe218ec00702c6395c6018ae31fc21d4c0b582fb1cc90c160b180071bf637f45ac8e05099a0e7c2a383ef1bfe09ac054819f04e50b0e4658ede831f3bc43e141638b0e206c199818f02c610a20c7c18f060a0b0c82443058006161c2ca818f02c6001c3f887811c5a39240548e37088a1e9c84c8d38831f058c1a183330b0e000c2ca80a9069a16cc434898d1c9238dc30d8445060a181c84c870f07de34e40c7819f063a0e6c3c983b916dd0d362ca8df7069a05ac1c78d3904b239140bd8b6e871f391431a8e36869b3f845fa434382c6001c2ca8e2d0667161c3f0416386860ccc2ca8e150152058c60882e11a96036476f88b11a01058e199859502c638540038e5d15e602a45c683b918222e342c385b90afe1d4c741861b060a0d321c3c8b904b10dde0018e4e86670ccc1a1c58706110cfe1db83b90d7d0cce0b1867f06660cfc1a1818910d2081c2b983770b2a2a6a1bbc189040e15cc2e285951a120dae22290971f0e0d8421683810a5626740bf434386860dac2ca86e306ed0d0e1a1867f0b2a08241bb8f9d1d190dde80d90b70c6a10fc1f7807501b23e746a8436b8b2a2be2104c445212e12d47c3901b06c210b41c0852b075e12dc0bf820913650d0e1a18189040e16542b98cda8687165470d8f9d10c2406a19fc16306660cfc1a1858d0b8a19fc2ca8fa310d20dac57d8c1b172e35440de8ea910920dd614580be86d7111484b8f871d760d84216852b092a251c0bf43438b2a3e741a18b930dc62e5a1a1cebb088a2bec60d87531d190cfe2ca8b611f3a218475d433d800e0442199c1630666001c2c380a90b2a33bc701824d1f4e40c46a080d904b220d476f4333800e0e5c2c380a90b7215fc199861b060a181c38783ef07fa06dc083816b02aa2b0c5ef8f8f16b10cce2ca8e0318022dec01a8e6282c7000c054858706661fc40b14333894e161c0f882070b2a38340948c08865b0674095431f8b2a000c72a43098fe202a40b1c12702c502d605485871dc23b7c3e880b4833f161c0cf875b038d0c162dc86e10d1e067c2f8418f8152161c189818f074a209409540258152161c0ce8258800f0094003826f8722002a09fc46b20ad001e012828704de04fc2df800684df02a44d0846b1daa3e6412b841b060611bc13283eb0daa08642dc85110dbe3acc307826f06261a9a09fc025050e04fa176c53f22010a1e311859308e20b6c3c18235209509961ef83c6849f04ec86f4203833e149a051c49b01463af201ec5850609009600f8025007a080c14782648407009401e82ed0611049e0c5875a807b000c093803c80ff09cc2a5870e807b01fc01e818080ff009445b862f007a00940af858513423e6412b813f08d611bc20d851105fe3acc29e854903f206fc021403d804a22dc005862f0b2a00f473f89a104ae04fc575843f0c3e050488c833f023d00f609f89a11f3211ac1d784cb065a010c1108045100100960938025063e009414380ce804b009401e404d809a0e7201ec03d0b76001a01ecf99075e268421f838d05b6002c101807f007a010c12781f709964464707424f8086093c26e84cb1cf239d42d08e32849f010c0bb83331eae093a03fc9a108de0e3416d807f1f310cce0bb804309960ecc1c94203934211bc235838d05b63e64196833906920d0411081c7035a095c20d8eff06d60fa42f68511059e3acc101857d0a890cb61c6858504ae19f43ec432385b61e0c2d285e8804b000c01241e78b2a388a012c38d05b6033c0f3838d05b63e642c98227004a095c2f2812e86370a7c185c4cd0c090bb62c987f1044e04bc0c581b31e3a1e5c1a7807b056a07f418b82030afa05a2168c0b51dbd0b1606c8259106a01e215ec227056e063a0a4c0031bdd009600182650152164c4d08f9904ae11bc20d83e90292079c113812f004a3b7a0a4d08b0f2e064c0a4807180e219da158c30d0b7a1e940b482a583160aec03d42718b261dea132c47105b61e0c3bc823504bb169407d865884b304ac0a488a883cf02a42c9838d13423e6416d846b08de3b5412e862f04ae19f42bf841b0b5a17ec1f482ff03ce14442fb83eb06f601ec13785490646237411f424f803e0af20fbc01f05a1040e1ab8102837307ac0dc410b803e042a0eec01f0665066600f824e828715a40a1418f81520ac2015c119005503e600f8bd28153052c054400b80161402075c6270b1e3b3a04cc55f0899004e1db80d9072e0d84754843f051601d47b48403054a105a005c01f067a002c009809901f2356c0018d5d187603ac4348fc11ac103ae0018d5d1ab630ec6b180eb1ab23e1c7eb866b1ac903ae7e080ea81f316e461d88591ac6112407c817d1ab2085c5548743195503e66ab8c3b0b7221646b1844901f2356410b80371ac903e60018d5d0c563b6c6b080931ac9026600580130006357461d8d67099a02648a88d5a8133000c6ae8d67099a30ec04c83e11ac502666b380031aba) (q (ReplayFast.packedGroup 6 0x560998013041e072c04f8e7d191233ec576844918163f8400a8742813f007c00985930bd60e344d08f990d42027c07d905907fe18040638787037a16540a98cf91cee39ec04786b10ffd072e2c9801f00260e340e5420f8026007c085c59302160e344d08f990d42147c88187a307d104ce00f80130b2a34046478af3001316541ab808f08ea05ac0aa8133026e003c0048fdd06521254207853505220e0a104cb7f170e2e0c58c84d107c1077e4b684f683b7439c8748370833f087c03d412b8d960b0411190e3075a3464095831700f505be22986b682db317470082170559058e139826b033e0d240e34161899a0f82098c29f099a0b3486e408987863efa00bc01f06ae3fb42778ebb002e317a031c01f05e63a0a006d151088e10ac29588a1053e3c1c00684bb03e6055c3448249048a0dfc1c0820f02de1d0200bccd301123832006c29f03e60a7c783815902ae04c4007800d00c6005c1ad4135993608f46424013803e004a04ac125005d004e04a80130b0e058204ac58700261dec04a80130fe204d40b6823502c6062e3178ece812b02540094161844e063c0d987f1026a05b2095c18b0256076c0b0418f8b0e1e5a024c2a11f8e01220b6c2c318c904d6116834f025904960c882af21b502563f880a9056100be1868169054a0592009c0030026000404a85951c7e001c0b18013012a165472e81251d5600bc0d38591016a39c47418fa3076e352c09a839c824b21b404ac013005e165404a81631d56069c00381251c9a391471688971c6d04960b18eab0b2a05ac1058fe1183d047673f883d1811025675581a7046a001c7068e031c360edc1b084cb087e3af4698402f805e165470a8e3f02c601de1058e8a805f00bc009800700ee165404a84cd041638b44248b6e812b165411a8eab02d6058c5cd8fe1031e058c0038c0280ef00bc0b185951c462d8411e833c805f1e6c00985951d5605ac0b18e7f0aa238da009c5870025009611380d90fa223c476f401380ee058c0128125012a089c0c4802f030216547458e83076e1e4460880131a9500be0b182270312047401785951d26225c746402f8f6616540b1802f096a12dc6aa82bd1ed10476113812f02d616547f08c08812b04940b681df012a38f44298cfe812b08240ef816d024a01dc05a802502c6047410881630d9e38ec3588bef0026025411f8d3708020a6a08ec077004a04940b681df041204740c481a702c60cc208ec0b502c63e8c08e80e7096e3a6426e420983be04940b6831b1c61077e0b6812500ee02d4012816303be1ecc1048211834e213430d85b10da217c2104c20b112e390a0efc16d024a077c1088e3483bf04940b6802500ee11140ef8bed22320e1c1a541df804a1114092816d00ee02d40b1829f22320d2c07384b70c0905b6092807702c605b4720816318260b841c38d4c82db01dc0b182a3024a01dc012816d02c6077c7258e8f183a406c7f082e1087e05ac6a982c50255077e2ca80b502c612d401784b701ce0824553416d82c639f40b18e39088a302c0de8fe106c220ec0b583af212a0d2a092c025024a0c2c4368077044e06240ef879a824b01dc0b182a3004a05b47098e07024a01dc70883b7045205ac12c87911a5d05b6092802500ee058c0b681df0547069c17d41df899a00bc74c8e1882db009409280771c1637bc22280a922320d2c06c8cd311623b7a09ac4b701cd049603b80b5004a058c70b8e0f1c4200bc25a84b71a66039e06c88df1ed102d61198f10804b01dc0b180dd01ce165419e8077000e0094113812f02d6055c14582a303fa01146a0402581ce0cf403b800702c602d41038233118a1b3c7148e2b000e1ac40b18beb120e3aa414583650f263da406c8259004a12742a18fc9024a230c09a88ae816b001c0b1812d025e05ac0ab80b506c9039e2ca800702c639aa06ec1a70662062205ac0b51d7901de2c38077060a0374073816d0df5063e1dc87f881cf060406ec30502c603740c781df0f66039a0efc5951735063e06e830500ee05b6113812f02d60ee411387f881bb0d0c1828077044e04b4097882302c60d340ef816b044e111405483611eae3b7c0c783af069603740b6434d9cfa33ec4818e7e868721b43cd8305103a08f4185c16303cd0c16003833d00ee089c097816b0b2a3f84600407782c60c1403b830b1c9638f471a823d16d90c2e03b830503760d0c5b48ad31c622fbc3a98e3b02c60c2a1a1c163088a0d0c4018f2316e10d0e0038b67064f2fb41b086b71fc20ebc14bc59b093d06ee6f783271d762d5a03bc30502c601dc0dd829704163a2214bc16306860a5c5cc883d16190a5e0b183b91e82307414b8d0a8687058c73e8211907a301a0ddc30500ee058c0dd82110667082c5c74211860a01dc0dd833302c60762105c29f1e0e04dc0ac41d984160a7c41e81d884170ee46818c1314b229541b085730eb23f841cd844f0896082c108829302de0e22199c1631ce60c6e14f875919e506ee0b184450376200c7918b3116220a5e12687de8377058c0dd8b87107a2c1a0ddc44506c20efc1e08fa30b2a3e1c21690970dce14ac24a810d049a3c1c44c84d4821b266c245407782c60c6c08681bb16ba381c5638be300820ee41b08077116233520ddc1630376200c3d98b62837711147078b5b141e2b141b083bf0782) (ReplayFast.packedGroup 6 0x16540318057190e39ec03682170ae633e2036c01f002a004c71a8e2517da1ddc2c3813480af018c2ca800d003e025c06e80570b0e004c617824d0ae6081c0948bac80af037400a85950026161c074806d026e3ba402b80d4826f111c33f8fc11f7e10b426188a106be10ac24a817f1d1901b633f85950022399c10b84490ab23e840f88293051a04dc29d806d0c7e18f40a381d702e20552074c67f002239747d18e87042e114c811863f03ae01b206ec0150cfe16540098e2d18e60da456b836120360d7c45083811c7e10b4261817f1c91025e00f809701d2004c2c3820b192231fc64d84452036037464b40e9802a004c00c820b01d2058c7348fc11d1d058e2c38217089215cc6788fc1026a3062074ce5f1d12408c7424097802a004c04b8c7518de1fac79140978b0e037400980150b0e025c074877702c238bc09a8bf681d3390c7e08e2a812f389c71e90231c75018e2ca80150026072c6438e7b19f20a6471b40198b1a062402781a704fa08ec17a81630b6600ea006c015002600642ca8df7001a005e04b857319a500360098019002a003400f85951bee018c2d98b611c2a005c0858e0280c7004c00c801f00c6042c27781bb1d760ae4216406396c62d7458a816116bd0066031801f0b2a004c0748e7b190e2e1400c816d8216395200cc21708a61c1c7eb806d026e00640aa40e9802a004c5b38c6d1c6a38c40858449064e3892031c00d0b8a004c00f859501d205b4107816f00c631f464c8803191d018e2ca85c500c6231c2ca8e67042e15cc6774063803e39743dc806282df19fc00f8b8d16f629cc5cb8b21042e15cc1b5416d8b2a007c00a801316de392408587771d7638b2074c01f002603a410781d9041605b40b78c9b100631fa0b7c20b118e007c7348ae3042e0f8460181f3178206f41ba416d80262c8c5cc82170ae62cc2074c015003e004c10780ed01d231c4635880318dd03a600a801f01da05bc71e87b91c4d00362ca800d1c1a00342ca80150026007c6fb810b09de2d8475d816c801b1654009800d01d2042c5c28e77190e165473d8211042e3b9409b81f0842300540098e2d06d21ada074c00d0026042c07482090422087e63d825b1d7508460bd8fe1009b05ec1de839b0ba20134772420980262c6c58b8b1d0ca2406a074c5950026082410880e904b63aec73140e982563b9409b81f1042e03a45784211802a004c71683691d7508265c98b8d1f822dea095c3bd02f63b947ac88170dca0e72006c7e3041e0054009801f001a13bc0958209012e383c7058e071c12154c6fd4209837610b42668c691c3a3f0470241bb9bfa3aec5ae412b837637b2006c01302560824108821f044620f40068ba4844739f472b87991cf100360098211043e0a7c3ac8ce7001a1bbc574421f96322e1c1c58b82842339bc739838b19010826095801303b2082c10282091d76111c2228c9a841339940bd8fe1180508165918b951f822df20ecc33304163a240ec8e5e82570054009812b16ce38c46368e25011238ca095c013002a04ac0b78c7518d61ecc638416f80260054076816f1c9638bc3bb8eba82df005411e81611c5504ae00980151c7a38ec7138777203503b65b48b7116da1ecc5b2401590720052074caf71f822b7a00ac001002a000c0d88595002a007c00980e901da08140b7812b06960b8c10486b71ced04ae009801501d216540958c39042235420b7ce87171a3a0c0b78c8e840b005400980e90b2a007c0c7810b1caa2dec735819f8a8e398a0c7c10b1cb903b600980e90876049407685bd0bc641aa076c55f0a8603b40c0412b899e4264424865081d3064c11180e90af21b2c3488165031e12f40cf40e98446064c3be90e3211615f409580e903ca01ec15a8d19062e08120dac2c1075a456c18c41818582030200ac0030029052e2248e668267097c0fe410d86da3c5c1b84015802a1e6c000810c81f7165463340a5a046384200ac001002603ec086813305c600546428e7d180e06f40ac911905160d2c8a884b7018206d40524015802a03ec099810d00261654643859500260b8c2c38c09026b3f84383816b075e00b409780c5112904ce09a810d802a03ec0098181021a04cc2ca8c988267043400985950f663272086c447021a3c8c2c38fc10295043622385950f662bfc7e087071f664324450838102fe14ac1f0401582660054063c0130f0d0056099801510450276268834a802b04cc2ca8e7f01f6004c099821f003e005423c82290b2a004c171815307c21adc38384c509760efc7d990c90dce228424a80c70ece043404e874b011e184c73b861b100d08a62ca81331709087e0998135802a0c7a099c0fb00260604099821f026a2c7a10fc4451d7609d2099c4471e46084422381328423111c2ca87b31d762e6a0c0c0fb002a004c78581810b2a399a0c0c59502c239aa0b1c58d01b9052e06e8e8e82673aec5cc40fb803e004c28980150266007c0c080fb003e052c229801f0b2a340480d8af30e86081c0c48e828267007c099814b8b2a3a1a099c01f0302004c00f81330a26007c2ca87b9171904ce00a80fb803e0282063c587043e052c0964015800200542c9801f0026031c1078011071a2684350905907fe17e42ca880e818f031c00a89a1087e3c8c0f340c7802a007c43640158002005204fc3ef02c5))))) (q (q (q (ReplayFast.packedGroup 6 0x10c2d1864c818f2b8c0038a8e813f027c00180e9199a031c65e80d51982007c6628cc301ba133408a8849164d03a60638cbd01aa330400f8cc50006330c06e8115164e0ee488388691991031e06380d51982007c662839701ba03a466484451d762c9c0c48ccb040e00da074c58d02e6419466640dd9986330400f8cc5198e0edc06e8f411999037600f8cc5203611148008cc881ab32ac001802b1985032604f87b31981031e0018cc2813f007c66280030202330a04ecd1b197a020c6d3406b803e0364028c09905e21cd2025c01f0242373a00ac00d0b2a022400f8003002a38fc71b83911c9a01541d981771c890056006800301120e4456c801f15a62b4453b805501923f82006c59501120e440a78003013a027c063800d002a30240de85291cee03442d885810c36012c035835103f900561c8814f002a0ecc0b580d501a216c435a85810c36012c82085f100d6014206ac52907223a4406a87b30c4e3a3200ac391183e005402a8c16802b0e4444b8c1e801b022404f809d0b2a0e4400f814f076605ac0bb80151d06003431885b10b02186c025803b208242fc02840c7813e02740018595018e03740748c0881bb0e4406e80e9837a05042088159040e0a2c1aa813881bb30042e48c1e81ab06f40a0841102b2081c14581ff0271031e2ca801f1cba0e3407e83b302ee3a0a04fc5950392000c5758a8307222bfc02a8fe102ee2be204ec595003e027c0a0809d22ee000c0638b84819b16c408340c787222e6c1d9805504cd027e2ca821d14e502762ca821d17190256549800715090226004800a80f33af4044807880d70e44035408981c20b3a035c8b9217d015e004804280ab43741f780cd075e3d0200ac00d0c4e3a1a009c4cd0139003635a8e828013000c02b8055001a16440048189034e420c2d886470075002602a81b1001a01544348015003e00240098595191e040463980dd012a022202bc009018d015600480c700aa01ac004800d0b22004c02b85950ef6319a02bc00d002616547ce820b19390156004800d0026007c02b8055163a31ec64583b91e823e7464b405580260024006859501120ef400f8055073a005c4184055877a319c0bd80548113004c590406b8b2a00540098c730013165403581b100d600342c8877b001a01ac03b8009003e39dc18f8b85011239c203bc5910ef6021a035c595001200540068e371c1a3e7408e4057810e0032004c0570362003402b8869001209940c482070b2a027c06e8077088e03542b98f23143e01aa06ac8c50ae6299c035c447085a3efc26184b907621c04035842b092e122a03bc01f00ed027e2ca8057001209940068869002a03a47168097888e03a47918e4c8013003402b8869002a16540048097013e03742238ebb1736082c5b0409f90d238b42238f231d762dc204bc0150b2a0034434801f04ee03a404b80958772027c1cd4057801a164402b877b001a3e742ca8009012a035406e844701da3c8c7e08e1c81db002404a859501aa0374223820b20363a4206ece03041639aa06ac00d1f3a0054716844720363c8c7234095801a3e742ca801f012a01de03b8e14812f0c746fe4095803e005471f4009820200340048f9d003e165474581851c29002600f8015012e33840048df080af165400685910026021c06a8eed012a03b40068057033e2dea04ac0950b2a00342c88eed003e005c6808e8b1052352a06ac00d1f3a00340438095003e004c06a80ed01ba03cc5ac8e050a8e37fa079c20b16fa04ac73240ed888e3aec791820481bb2b0c1058ae281ab165406a8e150666082c0958e8481ab2b1c1058af4812b16540068591002a035477680e901ba007c04a40e9803e38fa06ac015001a3e7400f80d5012a03762238fc11d762daa06acad316d238ec0958df0814b16443bd4097802a165456b409596ca389c71485471c5d021e00f89a11f3211a47b8849109c63aca036c1950b62164430d810701e6021a02bd0011cd5005e2de822f01290036001800d117a005c006801300ae083c03681b1190501b60d8801f043e2c7202bc013002e015c107806d163231dc17186b680db16542e28017002601b404b8ebb088a326204bc017002631f2036c017003e082202bc013003e005c28940558f7a2a3200bc003001a22f4009801f00aa003400b8e6f1706042c72984470d6e06c473a401780aa003402b806d012e029410b8707002e0f0c14c8cf4814b005422486b7036238ca04bc01516ce0a64595406d80aa1654009801f02d9015e00a801f00aa38c410b857319e5015600688bd00aa165402b844700da3aec5cb406d801a06c402a8057088e3aec0368595026d01b600a805500ae0d5c00f800d01da085c811806d002f06542db801680db1ecc5ca405780aa007c006811900ae2e2c57886eb077216f460780638da6045a02bc01500ae085c2b987b91659015e3dc8b6880ab015445e800c80ab165402a820f1ccd015600681b100ae11242ca801f001a004c107847907ce161c0938b7b15c2015460080411cc60ef43ed4057803e004c2ca818e802f451c0b3400d8006015c3cd805700261654633800d002a004c00c8595002e015c00f8e0300c638647e08e1280c7015c00f80170b2a380c0528fc11c35005e02b80150026018c00b8dee80c7015c2ca801f0202385202bc00d0026) (ReplayFast.packedGroup 6 0x14e112822101b20214316887100f6042c24d846108ca10fc09f8207072e00941f18053004e05ac0918d5b20363582042c49b072e021407682250442009406c846f0a3e041c84a810b10e206a40d64085893610fc115814708e600e4042402d805a042c0d64085804a002c09f839701da021407e828b02ae092c6d54157815645ac7918db2828f0e5c24d8225044203642b7846b095612a484e810707c621c40d4814700f504fe1cb80d9000e007c083832b10e20114110822b00f6042c09f849b0a3e11cc2b784ab09520f8c0d481478bda07940f485ae827f0e5c00f80d9008a01bc06a907d0ace158427b87388217036401481e1212901160038107008a0802083c62b0c4e03f40fd82b71d7a1f4425684730abe15a428b81051f0103f606c8f690f26150c27b85670a2e41f2076c0d908f60b040c087930a8613dc28b851909363af484a827f044a06340da807b0afa127483540e98b0e041a043c087000600f40328c4b01d2231c6d340e99aae16145588db10056369465e848720a20f3c7a182431de9021e0018425002200f403280ed1b4e042c2e480e9010d03b601e8065118e312a074c8691b65019601e80651aae03b455880351d5603a40b58da7077201b2032c011027e369c7cc812715620ebc7d680fd00c904fe01e83b9003e36ac09f8f411b6504fe00f8dab220e400401a40ed807a007c6d580e91006369a074c01f020236aa061c5bd21e2059c157830c807f0a2c06080c3018a03bc01f81ed065102ae6f1808b803e37646639143109e133c6f2808b1a4902966d9878b1acd00d600f8ddb006a36f41238035157a007c6ed8dbd18ae379c8128cc8806b00d46f48de7003e376c03b8f01090e332201ac62b0b7215fc01a85871ac501ae0768ed4806b00d40358daf000600f400f8ddb005636f42fa80551bd101de001803c806b378400f8ddb000600f401a80a5009b007c524901a806b01345a880351b92000c01e806b1b5e37840bb83a6809b00d400f8ddb1b92000c01e8de1076e132c69380d901323f9439c4035806a2d446f0806b1b5e000c01e801f1bb605dc0ab81230516081c1368585000a349a01acde100d636bc001803d006a0132035c0770b7a000c01e806b157a03a469380ab1bd23d0479183af087e06c47aa8de1076e3722074c003007a3f7c0d88dc90c6a3782055c127000600f416386f1221e05ac0ca8b511f5a0ef46f0406b80d636f4001803d0056358a052c1011b9101ae0528d2708f637a400f8ddb0d96000c01e83cf000600f400f8ddb014a349c23d8de9099a0b046e488491e462d4452e8f9300d50296664801f1bb6000c01e84cf2286379a03bc01f1bb501963198177094100f601e813e80c3189c767403d807a02ac6e1403d802e3574030803d00ee374c0c78c5104360194661407782da01860b78db6807b11146e98583088e314421f86bb04561f2433d8060802f02945a5801f1b9e005c6e1815f198600f40a38db6802f029403b8da9003e373c5a5835702c6374c00b8dd115fa05ec7df8c51046a1fe203bc01f1b9e02945a580771b86058c6e9801715fa03a47df8c50814b01dc6e1801f1b9e058c6e980011b6e046455b80a502b1058e0b8813e8287161c0a1415f803e00440858017010d01b67d68126802f005c00f8dcf02322adc00081591b6d005e00b801110d201b200bc2d31b9e00046db801702c636a200bc00101d231446db801702bd067e3138fbc831f00f46e181719baa240c661416f998605bc0a38c5082df2adc8128dd482db330c6ea848702da3ebc628416d9986375424386270d7608ac3e4831104be09ec215843f0b06196a09fc01f1b9d00f6055803d1b9d02ae6ea89a1087e413466140778b0e007c09f80ab03621dec03b810a815702ac6d4413f803e373c4d0838d0196147c21f8587027e14446228eb28157330c00f8dcf1baa02ac0188dc280e301c449340ab803e373c66184870b0e240c2158dd3087e40040558dd702e636da032c743156d005e0328017069505666d4816d02b231420b6cd5d02da055c14f8f9d1bad05b66ae81631b86111c0b58591025e081c3a18cc282c706140afcd3f1bad0566661814784823752074cab70f8208d4755828f169605ac09380e91f59050e1438142804b03641138025025a1f440978283033a0adc3df81fc826b030419780ba8257373c1db8dd88253002455c4127824e04ac5e6813502522f3a095c1270256002c001802b17a104ae09a8bcf00062f44095900117b5049e001812717a1050e3c1823508e20dc412e82da826f163c3139082826b050c09a4127824e04dc5e78143803e04045e9413797b2007c5e98903175d04d60018bd08257007c5e984cd02562124580412b8256049c00f8bd3026a2e7411a8189112e2f5209ac01f10f62f4a095c01f0f662f4a094c01f17a6000c5e880d117aa0edc8008f4117b504360a1810c824f0e145eb411d84160052083c0b501cd03f61c6834481e7085c01b407f8b0201fa06dc6c9034a08cc06d82fc81db09fc141812c81d300441d78afd01963c741be824e81bb0b8c88c40d5801209ba03fc03b217a23ca019c07f0e3900362ca800d000639fa006c089001a00ac00a8e4d05be388a006c003178a022401580330112000c00f800701aa00340f340d58b7a057c2ca8c9d1d260024224821b2132)) (q (ReplayFast.packedGroup 6 0x330202dc05b00a6043c0018869006a00f400f82891d762d345a980f31625014e001805b0bea21a401a801f007a00ac2c0805f00d206645a68ab9015206c40298065024e0ee47d688491f42054405f4069888a3aec5a98903164d017e2c0810f1ab602a40d880531b4e036c101826b11f21a6a02dc603007a00ac00f810f004617d414488690032012c02d809e8033008c00c405ba09a359202cc02b0079014e15982bf0405014661d801f18a6308462c802b090e3134217801f18a60e5c26784cd0086316c049847b1895011e004801f18a60edc1ab836114ba3d047ce8c5a808b00f41dc812b022a2d3201cc08f00d100a655c859300522d347d18dab007204bc10383531bbe170408b40398b263e8c6d5816b007200f408983af00d900e62c98fa31b5606546ec816b005b0ef40364029805205ac0c986451b5500a62c9812f040e15646d588a506a6377a013cb4d0ab604aa012cdc5007a008c0d98b4d1abe2ae4012816b030619342db8dd8804b0ee47d680f88047011c01380290046011484a85ed00a2009401c851900fa150c3c9809b0911009e0118027004a115c016849b08da1cac454402d80a61e4c011802d08ad014e014802308ae01440128489067622a201cc02900a200947b482e901cd00a60119095075e00a427a80d51fca00f2014c0d9017a011c7b482b3004600a401c802700464254023802508e20d9c1b1823904fa014a023c023008a17b43e8845700b60d2476a402981b202f401180290073126c016c27f010900a67b482bf0566036405e8023008a42542f68027004a147c014807b047207a4236843d00fa0f8c2a685fe80530a14011c051004a008c19b80291ed20afc0734029804e01440118337067606b401485430a7e15043c98313005a1794306402d8052158c02340298052159c28b80e2805300a4013805100460cdc19d81ad00b20afc2d98793064200e40168623222500b619c8337004e007c0128239027d00a6013805100460cdc19d806f0359008e028802501b204d417582cb05ba01ac01183af004e009406c813505d6014416580d500be00f41ce84b7017a1ce42a68029028e078c016402981b2009400f8051026a0bac16580d500d60ebc01e839d096e1ce42b0855f017a153c01483e303420c942398fa880d700a4023c0d9213900a600f8027004a036409a82eb00a20b2c06a85690ac615bc39c84b7008e1a6427a803d073a0ebc014810b0842107c0d685ef1ef241f42c4847280b3014400f802509ee039a016c5b90c15009e028801f004a0364027802d004e00a40d180e700b214642b183cb09ed016606c802d005201ac01381a700a2009402781a301ce14641f180d9005a00a40288025009e009c0d180e709d6075400f87ef20b201d2016c04f00d6014400f802501b2026420e80591d5603a428c813f046600b404dc33b00b502660278051003e009484a810b0346039c02d85690ac60fec27b404f80d6036404c809b0ace15bc84e873909ea0f8c0d3804f015e17b204dc09900d6007c06c907d0e72145c23982350f061f441418ede813301ac00f80d90abe158427680bd0a9a41f42ff847311020262035c593016a026c051856109da3da415f806b0fa208b40ce807b060e0cb2051c0d901720c0c05140b987b200a420f80ca813705e40128593016a014400f80d901ce077c2b1909d075e12dc004839d0079014602880d701b202f425b8007013600f475f80d901ae02f404d8051017211bc00f8793058e13dc2b1909c81af026c00f81cf01fa193c2a6818701ae02e4028909506ce11c400f80250315035e00f809b039e03f40ae80d681730144012849b1d7a09fc05c8ed7010a08c47a9819705f102e624d8ebd04fe1e4c15782bb0c41014604d801f01b202e40cd81cf00a102e604d80d90bda425402280b907c60dbc83b40b98ace147c83e409b81b2026c7b480bd1d9a0c542a681048137170c275809b0172178c0b4409b8f260aec2e183a309be1c6400f80ed14c2063403d87af02f203943f7809b093611b40ee40ed8f26056c2f6836f2129035e0ad860e80a70a042d640458bda107484a402d859604d2012c01f01b20094160818101da1e4c2a185e301ad009602981eb01b200940168045044208941158133007a041c00a88711bf6381c705807b088a1034085413380de0092022c025008a01be2da83d70f5d01160298045007900b600382e500790096012802d066e0d0411282ab02650096029802503d6000c01e80151ada38246fd8e07072201140378e0e827f3af48b687d0810b036433b8ed506761c0a037c2070456154c705402d80a6009406c8007007a0f440164053804a01bc1cb813f01da021408380531ef603f415587d1056e01ec14186270c923af40ab81ad212a0d8c773415780a61f441cb813f1ef6021407e82ab00de0adc03d82830c4e0e820a3c0271dde00a2042c06f00a61f4406c832b10e20214100413f80de014c3e880d90c5a24741958871010b09e403d406f80a60d2406c8ede80a70e5c06c8221044a0214037887100a601ea037c62b03f603f2029c33b010a0e5c06c80530ac204142b085671e56223a029c05300de038e06c907c810b014c0378225044203643168a6510e212dc03d8ebf0215014e112822101b2126c042862d08b621c403d810b00a6038c1e284e70179) (ReplayFast.packedGroup 6 0x41e12a806d1896008c082c087168901b603680fb189501b603680fd8f3600f2036c01f066a015c07e806d0c5616e42bf8fed208e04141c88da7096a1c4a082cd6b096a35c2081c4cf0996426475286af1d4e0ec41da844107e60b62036c0570206369c0338087168a12d47918035087e1f24115806d0d75040e2ca80091ae6380c7118acd09963c8c0a0835907f103f607c80fd000e00c601e81ab006103f607c8c4b18be002461e83910b92003207cc01f18c2001c6d5405780ae346a07ac0010069036e3c8806680f3005468e406d862201e2019c5810c3601b401981d28183161c0b94099802e026205ec591006902e62c38fa2813305cc0334069802a36d2031cd810722395a030c023008501161db810300463152013c0b914d10086627802316910016001803d029e008401380af000a00c62e48066800b00840a78027015e0114001803d000a002c0be802b006236fa02dc3cf1a7e019a022c14f004e02bc0108003007a027c0be806901d600d2017c0c500e9009e001803d000a002c010802f004e111c7df8f231d760ebc03385c102fa45645598b471b76027c06f86810069009e0178021000600f401384b5006a011466380d1013d01160228003007a008401384b5006a133c09380831d4e450c14586bb1b7d0116001803d0042009c26583af099e212401781271842315458985550d5d009e01780050016000c01e80210086009c62a801700ce016c7914027800600f40108023004e01148a1884916a50116011802f0042000c01e8b27198e027c40185b7041a00d2017c005000600f401083b71f82132c028804300460e74013c021000a000c01e84b7099a019c37882c705ae036a012c05118a9008601283af1f320082012c021000600f4002807d003e05f403387911a460e6c1ce83ef096e16f40fc906b0fea3aca010c003007a001403e801f1abe053c0018099003e03e40be8cc51572019c0108d23004a1b2c62980df00c200d2010c01f000600f4439879104a6009a002c005003e053c00180990232008402281271572161c2de877b00c62d32002c271024e164c05e801f000600f40028c5315722d343f881b10f4a37640b580f4800b164c05e8003007a03040178005186103062c980c10612019a060c0030b9200f205ec05d003e000c0a785bd018203f404c8045017a13a411b40bd8182007c5a6814f000603f404c803d0f7200d42c88ecf0182007c001814f01fa026402280bd0c4603b205ec0c1003e000c0a780fd0132011403380bd025103f6060801f0b261dec5a68ab901fa019c05e801f000600f41d783bd05ce376205ec127003e1dec5a68003007a1e447d680bd1a4503f600f80c10b263b3c69f862b006a36e410b81b903e100be0a781190042164c3bd8003007a049401781db06720f3c09a82c700cd030602e814f023200842c9877b1d9e000c01e83cf000a019c69f862b006a0f8425b80f3058e04940ed80c081e7112468e80f31a5103de0b587f881db1c1c01a40b980462a1a05bc0d5000600f406a800b00fa18ac3c5817d1b550236097812d0276003c046807305ee062463240a5969a008c6294067803e006605c8dcd1bbe006462d8447000600f405b806680333734001803d0032359c05b8b550772032401a81271d5605ac7d68ac080330064001803d0056370200ccddf0032000c41b80a5016e2d52052c003109200f200cc11900462d5400c80350d76189c16080a48193007c06480b7999a007c0018deb1bbe41348a18447016e20da074c8210029039e19181428077160401d402f8b7a00ba072c01f06ed038e170801481b7005c34f40d9907a005206bc0090079034e1db817e819b042407b40cb8b020332064cddf003300645aa40c38c4e00d205fc4490e7d02f60b590e5018502e603b801f0202377a05bc02318b502161d3803c80cf3aec5aa4021804202ba023c04718a9008600580670326049c0b58191032a000c01e8103004202147d68b131f822d3a042ca69118e2a1a010c03d0206017404280b71e8202e455d8a690ba6008440180d281733eb45aa85c1015200ba042c1030995019e00580b9000600f40338eab006a11140d8810306c1019e01e8067010a1bc405e83b91e82316c7e081b11bc902f6589887b16a9019e267884900ce2c4a042c03d003e2ccc61888490f72021441b40b9917a002a057c003013333046d3801f015e05f422e801f01323712057cab51b6a007c6e280af189e09046e540af803e37148128dca806705343d4833b0065027e04f8cbe8147356c2fa802b1b69023e0478dc6813733042688099a286372a047c1770c3236d47ab81c31b9901be0378076810b3e7401a404f8012372c00f8dc5114a369c55a8cc1108a40940fa8c4f053a013c68f4053899a133c5608053153901f600f81211b7101ee00b804280df372c0498dcc80db0ce41a481c7006501ae25a803480d30324666405f803e162c1ef810c80b700ac2128a49088e0344626401781aa043c2fa85b300a636d47f68035002e016c02f8b470046313455980df197d017e06a80530bea043c6da85b31fda00d402f80198006200c01e401781aa014c2fa810f1b6a16cc7f6803500be00645a380031006005a02fc0d500a617d406a801f1b71016e06a85f51ab2014e00f810f10d200d4029828900b6313c55a82170e86))) (q (q (ReplayFast.packedGroup 6 0x8c5a3801d0006016200ec077003a002c016802100ba00bc01980370046009c5a3892d1252049c1cd835d06c201045934037805a0074005802f006600dc2658078806f0084016801d001600bc0198037005a0084265839b06ba0d8404f8127134e268c020c3f307e20e0422182410e0900de00f88f4806700b400e800b004201740198023008a2d1c19f8098806700841db802d0016007401780331a3a013c1038235006a111401b8d2880670edc01784b5006a07bc11a8eab02d600cc5348881157500ce1db90990c8a0d640468dba805f007c02e80711b710076017801d024d00be00f802d0016000c01e80110042003c5598ab91d76200c424843f006a014c2c881d0803b000c01e804100420ee41cd8ebb07de10fc017801c805b00b40058003007a00cc010806b0c56189c030806680d7000c01e8033004200b47f580ab00ca019c3d980d10069019601e801710d201ac021403380ee007c0168d5f00ba019469180a50f16007c0168d5f00ba019469180a5024e02dc007862700662ae43fb8dd880cb01dc00f802d1abe331400f8127084e00642fa862b1fd63762016c01f005a089c010805d0b0e1f840338003007a01945a680a50312348c095879080cb161c3f0806700c70004030c7b30069013e59981891a4900b603b822700420ee4016858d01ee04ba016c011044e003c054858705a1008600f800f00da00ec0308003005a36d46e5802110721174027402180da018402e80631a3e0084011802d1b6a000c01e80af001e00ec6ad817500ca18ac3138033003e00d422e8067007a371c0d783e7077a1ac428d88be80cb1ad46e3854700dd018e03680611b960184036800f0076000c01e84cf009f450c660402d80da0184001803d156a003c01d80af009e2d240318d1f005a371c00b813100cd018e0368061000600f45a4800f007602bc14e84cf1136459c6ad8dc70b1a3e82027c01f00c201b4001803d015e003c01d80231a3e018c00c804f1ab6028c047404f803e0184036800f0076018c00c8587009d018e011809b1a3d0186036800f0012018407f800300c603645fc4061801e01b4030801500ca37b2030c06d001e00ec03080d51c0a2b0c2668075004601246964075801235ac5ac807f17bd0186030839700da0024011804301aa04740718c0280c30024036805d023a002c1c880c712122df201dc01f1b8a37f4004801502420392007c01f00da00142ca803b1cba000c002859500da3954002807307221654036800f099a39aa007c073000a01b4053842d073e10bc21f83ef08fe01d41bd80c506fa02c40308141082202b400740618012017404a8a6b0d5e0182058c59500da2b8403fc14100fd029e002859500da300203fc39f21be10bc1f788628077001403980090076008c03f80030086029c26784cb21323a941db83b1087e0fbc03a80c501c202c4059828b1f260a2c00285bd02ce05a40b5830d0766047c091826314fe245409e82d50199029e01d8023000a0024001804300fe01cc1c88595014e39fc0248e36814f16f401180050012010c2ca80b480ff00ec002859500fe000c00f8e7080ff008c03980050722165400483970086007c6088e8b1a0221cc3c8828b076e3e4c741403b803e00142ca803b171a007c2de80030076001403983910b2a0024738812115e638fc41f814110d63a0c08f816b00fe0aa486d403b80e600140368003014e02e401d80cb01b6175456840db888a000c4f8836107660ebc1e1829681972d9c4f88a6c8077000c0028595170a00142ca80030b7a3024039839101962ba41d9870d02d61b6c73a830f00fe185c01d40cb800a165400185bd181201cc1c8806d15d6160c0a083b30e1a437c0b58e7706fa0c3c065803b0f46185c2b486408173029c00280730722165405c80db047a307a06dcebb087e0ee403980050722165442484cd07360fbc03a80c5003a010457f40b980562dba053c5bd000a002405c82c120d619340e2813505ee45f41868221100209ec43c80a6817316f40018073000a0e442ca8009008602d40028595099e12d42658849067e3abc76740b59cfe22d44358e7a80e702240024071814a02e4691406d800601b41c68f9913420b6c23782570836033c1f4402d82f600b2036cf99075e01c40038091007a008c02180db000e008c038858500da024402180730e423e641d780b5007a16e436f83470c1d02d600f8091007a157c2c280050f561e4400c8ec90b721b7c16482ed000a1eac048803d0c0e187c0e3831301b6157c7f2910080e716140388007000a05ac0398d3f016a0f7c0d0879f0c36071c3d4833903a502d62c2806d02d601cc36f8ec91a7e01c400380230abe00143968fb706e61a9c29e853f1d6501ce003807100ce16140118091008600f40398371075e1e42039c007000a017421f91191eae03e2038c0e70b2601b42b080a90cfa164c0368561015202d410c833b004626841c68f9900e23b9c76a88350e7601ca036c21505fd019602e839700da04240038023168a0e5c0324109872e044408340fb81f6041c12a806d02123f0c2ca8e230b2a189c004866f00460f9c70d84cd0d7608ac011901b076e10fc0d786270b0619746b98b6105de060c45f41098c4e002461e839118d21ad444b8c6281f7041c12a806d01f6008c08881090b2a387a084c8031039) (ReplayFast.packedGroup 6 0x240058005005a1654010801d005e0084018c0031c6d00be002802d0b2a003c63980050722025a010c5bd000a0024005814100060084021907b0c9900860028595001e00240058141000607ac00e83b3082205ac1038165036e04e41219129004212d484c8447193100860028595001e0374017401d803e001400e8595005a38fa00ec01f05be00140398141001e1654647907f1d0d006e00d800b001e095400e8009005a312c6d28001006a000c01e887b1072032200ec01f066a000c07e801d0042006c6ab802d1b4a20e46d94021803a17246d3401d8112006e0088391003a00840188003003638145618dfb099a01d200dc00300360082018c0110b0a0e44006859500420f3c0018e0c8043007c4368010803b007c00885951c2a007400885950722003404889a1087e3c8c706401d803e0044436801d0006006e00d8021005a37da010c5950021007608880108037006c3cd801080370d5c07d887b002216541c88e228023001400d801d004e000c01e801b006200840088dbb002e01540334031803e006c0194021803e006c019803b004200ec018801b1a3a006c0028da5002236ec14a87a1168d00ee018801b004e01146da403180ce01dc00d8119072e010c267803b004200c46df403b8036004401d803f804e36ea01dc01b007600fc0158068807f0464020403b8036001400e401b800600ec0078049006a0d5c023803f0892006a024c137009d00fe01e80110156011c01e8119007e017c84c8042807f011c01f803500960f84589401b887e012c008801b001e31543048b128077012401a803d008e00ec033816100a10126313804880a3011c01e803b00ce00d43d9801a809300f402380110b06012401d8067099a45448418dc68093160c84180488097011c00280870096000c027c03d002202aa025c003007a05d402380d1006a3c9440180d1001e033c627403f807a046426784cd007e010a023c01f008e371400f80111bb203440674047803e00446ec8047006a189c3a89082808f007c0078c53198a037c55c403b803e004401d85f51bb100ee01d8119072e011c03280498022003c62a4047888e0e5c008811922a2133c02180171ef6081c55d8743198d01061cb80648077004408c80a31b8d006e0078c4e8023004402081770036011c007803b189d011e00d80410022009c034401b808e007c00d80211b71011e03b801b008204640158dbf0126019c2668031a286027a00dc01f0082011c01a81771e4a006c0018030808f189c7f58041800a00446d38005000600f465e8ab1003e00146d5800f189602fc01a858f00b5004600f8005002236ac001803d001e3f04625401d804e3692008c00f023200440288076802300440bb86dd033e00d2008c027003a01040338011008b347488c84470047003c626401180222d1c00e8023189a3f0403b40418232000c01e80931b7d007600f801d0067009c6dc401d803e3fac31380350dba006e0078c528023046400280f1002200cc1e1801b02aa226c2e88eb506020f0c81081cd223a1dd439481c1102e007201fc01700cd00ee0918fbd0436030a01bc595000900be71b817d1cfd00b601380090016009c0158089000616540078c87054e2baa013c00f000a00840138067005a00ec0578c4f00060a7c01e91331ab6058405e8172805b007c0138067000a00b40178dab088e000c791803c8067007c00281051b5500be016802700ce07ac001803d10f6030403e402d80ee007c0078c53004e019c0028c4b0ec63162013c00f000600f40138037005a00944348017006a12d4618402d800600f4013802f006e07ac019803f2036010455d9099085a349425b858700590106001803d03d6009c01b8869002e00d425a80f2807f001484c8fc11a36005c6d64033806e009c0f5800300ca00f4017901b157635841098032806f00840078003015e313c01b8d5b0426155c2ac807b1b8d00de0078021189e00bc01381eb1f3a00d410b8081013d00be00f80270042003c001803d14ba0a2401780af189e371c2ab8f9d1ab500be2238025808e0092013c01f0042003c0f58003007a01f46e280271f3a2922013c01f1bba007c0078c5303d6000c01e807d1f3a00d410b83d28043008401a8027042e00ba019c743013d00be00f81eb134210fc04f87431572413455f4027803e003c6298003020200f2010c01f004e0082016c09f007e3e82013c027000600f401581850015009e2c78d3f00ce01dc00f8005079e36aa010cd3f003100768bb86d91136219c13482d506020512007c01d001e008410e808880430074004800b0042000c00e800f002a002401380230235009e1c8811d16210086001801d001e005400481bd1076010c01180e907220364598400f800600742ca8021001e01b402e802701f63832013c01d0012008400781f7004e00b4004800b0b2a00ac706402d801205246b48391047a37e2013c00f003a00240fb802100ba009c0a48a0516ae008c02b8bdd0206333a013c00f003a00242ca80270086008c5b04027801e007400481f70042020c06a804919b9007600f800f00da017400e8dab0006021c0838b451b4a008c04e401d8006008400e802702ea0212013c01f004200b402e8027005e36e44f28079024e01dc081809e805f00b40138021003a046400180430096020c04f4027805a)) (q (ReplayFast.packedGroup 4 0x6e00f800913260062009c01f00120064001801f0012003c0168c531b7218ac4c6812b0012000407640078016001c006c00301ad001e0048007001e21ec01680631899001e00f80090066007c004800f000229746298007040e007c00481290e863312003c01f0012000401a800703123aec5a64007803e003c0048c5320463762002c007005a003400d8005001235f41c88e4d003a004c2e48030803b007c0068007003600140048e3f1b2a000c0158e708027006c0028595003a001c0168e2c801b00dc00d4007803a006c002800902fa001c2de8003001a003c2ca801300860834735831f18fa05847334013803600140078007003a165400685bd063e31f4435814b2131003600f8007003a006c0508004800f006c00280eb0042000c0be802f0b2a001c01d800d002616141e783e11cf500ee64385c9193900be00285950012002c07585bd000e19340b5802f07662a32017c0050b2a00240058f2507662bea010c01f00360014001817d0012008402185bd01d619340b585951d0e3a2c06782571d06184435885ce8043006c002817d003e165473881bf1d15007600d801d004200bc00f88b3000900be002817d001e16540178a8d10f62bfa017c00302a60012010c01d003600b400f80050012000c0058ad1005e2b4a00ec01b000a) (q (ReplayFast.packedGroup 3 0x27c21f800f1bba2ae46dc8c5304a2098401c832900520a2c06280ef0176348a007c01f0012035c2e48f9d003100360038f99000e007c4d083af01ae003c1bc8eea800f002c0068005000e002c016806900120004007801f1b8a00d41cb8c4f14ba0f8484c84b708ba347c2ce8ec8800f002c006801f001600240038019003a006c0098009002e008401380228043002422380272132347200ec00b000e006c009800f001200740168fc118990076004803e8037003c00f801b0026002400c801d1f062974012801f001200647c1803522a2406c383852f09862aec4f9808b0702034a00ec00901ea18c425a804d1a49) (ReplayFast.packedGroup 0 0x168001002a0012000c0110016000c003800d003e039c00080091342)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32902 : (runProg 6 (evenMask 217) (s32902,get4 s32902 0) p32902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [63] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 58] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h99 h116 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s32902 := ⟨⟨⟨⟨⟨⟨Z158,Z5007,Z158,Z158⟩,⟨(R (R Z1304 u73 73) u81 81),Z6449,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u119 (R u99 Z2015 99) 119),(R (R Z7135 u71 71) u123 123),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨(R u119 Z2823 119),Z7649,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z522,Z5253,Z522,Z522⟩,⟨(R u96 Z1452 96),(R (R Z6745 u68 68) u71 71),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2193,Z7265,Z2193,Z2193⟩,⟨Z3108,Z7824,Z3108,Z3108⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),(R Z5970 u68 68),(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1574 32),(R (R Z6888 u71 71) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2347,(R (R Z7381 u75 75) u123 123),Z2347,Z2347⟩,Z3395⟩,⟨⟨Z1113,Z6205,Z1113,Z1113⟩,⟨Z1833,Z7011,Z1833,Z1833⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7523,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5071,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1336,Z6494,Z1336,Z1336⟩,⟨(R u112 Z2076 112),(R (R Z7175 u75 75) u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u116 Z2878 116),Z7686,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5293,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1485,(R Z6785 u68 68),Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R Z7297 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3151⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6034,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1608 96),(R Z6915 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),(R Z7415 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3514⟩,⟨⟨Z1137,Z6294,Z1137,Z1137⟩,⟨Z1899,(R Z7042 u71 71),Z1899,Z1899⟩,⟨(R u116 Z2672 116),Z7565,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3885⟩⟩,⟨⟨⟨Z354,Z5122,Z354,Z354⟩,⟨Z1359,Z6602,Z1359,Z1359⟩,⟨Z2138,Z7205,Z2138,Z2138⟩,⟨Z2973,Z7717,Z2973,Z2973⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5479,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1509,(R (R Z6817 u68 68) u83 83),Z1509,Z1509⟩,⟨Z2305,(R (R Z7322 u75 75) u83 83),Z2305,Z2305⟩,Z3184⟩,⟨⟨Z992,Z6082,Z992,Z992⟩,⟨(R u96 Z1648 96),(R Z6957 u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z7451 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3619⟩,⟨⟨(R Z1173 u55 55),(R Z6349 u83 83),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1942,(R Z7087 u71 71),Z1942,Z1942⟩,⟨(R u113 Z2725 113),(R Z7587 u83 83),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4773⟩⟩,⟨⟨⟨Z472,Z5173,Z472,Z472⟩,⟨(R (R (R Z1412 u75 75) u83 83) u123 123),Z6707,(R (R (R Z1412 u75 75) u83 83) u123 123),(R (R (R Z1412 u75 75) u83 83) u123 123)⟩,⟨Z2169,Z7231,Z2169,Z2169⟩,⟨(R u51 Z3004 51),Z7760,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z714,Z5733,Z714,Z714⟩,⟨(R u32 Z1532 32),(R (R Z6846 u68 68) u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2331,(R Z7346 u75 75),Z2331,Z2331⟩,(R u119 Z3252 119)⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6150 u71 71),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6980 u123 123),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2473 112),(R Z7496 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3735⟩,⟨⟨(R u96 Z1241 96),(R Z6405 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1970,(R Z7110 u71 71),Z1970,Z1970⟩,⟨Z2774,(R Z7624 u83 83),Z2774,Z2774⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5057,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1309,Z6454,Z1309,Z1309⟩,⟨(R u48 Z2039 48),(R (R Z7150 u71 71) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7662,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5260,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1463,(R Z6754 u68 68),Z1463,Z1463⟩,⟨(R Z2210 u35 35),Z7271,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7831,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5982 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),(R Z6894 u71 71),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R (R Z7395 u75 75) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3433⟩,⟨⟨Z1121,(R Z6226 u123 123),Z1121,Z1121⟩,⟨(R u99 Z1845 99),Z7017,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2553 113),Z7530,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5083,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1342,Z6506,Z1342,Z1342⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7181 u75 75),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2936 113),Z7692,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z622,Z5306,Z622,Z622⟩,⟨Z1497,(R (R Z6793 u68 68) u83 83),Z1497,Z1497⟩,⟨(R u112 Z2279 112),(R (R Z7305 u75 75) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3155⟩,⟨⟨(R Z931 u81 81),(R Z6049 u83 83),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1629 32),(R Z6920 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R (R Z7421 u83 83) u123 123),Z2401,Z2401⟩,Z3536⟩,⟨⟨Z1141,Z6302,Z1141,Z1141⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7048 u71 71),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7570 u83 83),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z4736⟩⟩,⟨⟨⟨Z374,Z5138,Z374,Z374⟩,⟨Z1371,(R Z6624 u123 123),Z1371,Z1371⟩,⟨Z2146,Z7214,Z2146,Z2146⟩,⟨Z2982,(R Z7730 u123 123),Z2982,Z2982⟩⟩,⟨⟨Z677,Z5541,Z677,Z677⟩,⟨Z1513,(R Z6824 u68 68),Z1513,Z1513⟩,⟨Z2310,(R (R Z7329 u75 75) u83 83),Z2310,Z2310⟩,Z3193⟩,⟨⟨(R u116 Z1028 116),(R Z6094 u123 123),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1652 96),(R Z6961 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z7469,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3654⟩,⟨⟨(R u32 Z1203 32),Z6354,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,(R (R Z7093 u71 71) u123 123),Z1951,Z1951⟩,⟨Z2749,(R Z7594 u83 83),Z2749,Z2749⟩,Z4801⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5185,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1424 32),(R (R Z6718 u68 68) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,Z7237,Z2176,Z2176⟩,⟨(R u51 Z3017 51),Z7767,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z720,Z5746,Z720,Z720⟩,⟨(R u96 Z1546 96),(R Z6860 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,(R Z7355 u75 75),Z2335,Z2335⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6174,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1759 u97 97),Z6985,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2478 112),Z7501,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3761⟩,⟨⟨(R u96 Z1247 96),(R Z6410 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1974,(R (R Z7116 u71 71) u123 123),Z1974,Z1974⟩,⟨Z2778,(R Z7631 u83 83),Z2778,Z2778⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨Z247,Z5062,Z247,Z247⟩,⟨Z1314,Z6465,Z1314,Z1314⟩,⟨(R u48 Z2050 48),(R (R Z7156 u71 71) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,Z7668,Z2840,Z2840⟩⟩,⟨⟨Z568,Z5264,Z568,Z568⟩,⟨Z1476,(R (R (R Z6766 u68 68) u75 75) u83 83),Z1476,Z1476⟩,⟨(R (R Z2238 u75 75) u123 123),Z7277,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3133,(R Z7848 u123 123),Z3133,Z3133⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6002 u68 68),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1599 96),(R Z6900 u71 71),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),Z7401,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3439⟩,⟨⟨Z1126,(R (R Z6241 u75 75) u83 83),Z1126,Z1126⟩,⟨(R u116 (R u99 Z1852 99) 116),Z7028,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u113 Z2557 113),Z7545,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3876⟩⟩,⟨⟨⟨Z308,Z5095,Z308,Z308⟩,⟨Z1349,Z6538,Z1349,Z1349⟩,⟨Z2110,(R Z7189 u83 83),Z2110,Z2110⟩,⟨Z2946,Z7705,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5345,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1501,(R (R Z6806 u68 68) u83 83),Z1501,Z1501⟩,⟨(R u112 Z2286 112),(R Z7312 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3163⟩,⟨⟨Z941,Z6058,Z941,Z941⟩,⟨(R u32 Z1638 32),(R Z6931 u75 75),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2405 48),(R Z7432 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3589⟩,⟨⟨Z1145,Z6322,Z1145,Z1145⟩,⟨Z1925,(R (R Z7056 u71 71) u75 75),Z1925,Z1925⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7576 u83 83) u123 123),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z4746⟩⟩,⟨⟨⟨Z379,Z5143,Z379,Z379⟩,⟨Z1376,Z6643,Z1376,Z1376⟩,⟨Z2154,(R Z7219 u83 83),Z2154,Z2154⟩,⟨Z2989,Z7743,Z2989,Z2989⟩⟩,⟨⟨Z692,Z5603,Z692,Z692⟩,⟨Z1517,(R Z6831 u68 68),Z1517,Z1517⟩,⟨Z2314,(R Z7333 u75 75),Z2314,Z2314⟩,Z3207⟩,⟨⟨Z1044,(R Z6110 u71 71),Z1044,Z1044⟩,⟨(R u96 Z1656 96),(R Z6968 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R Z7486 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3679⟩,⟨⟨(R u32 Z1215 32),Z6374,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,(R (R Z7099 u71 71) u83 83),Z1957,Z1957⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7607 u83 83),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4817⟩⟩,⟨⟨⟨Z504,Z5211,Z504,Z504⟩,⟨(R u32 Z1431 32),(R Z6728 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2182,Z7245,Z2182,Z2182⟩,⟨Z3056,(R Z7801 u123 123),Z3056,Z3056⟩⟩,⟨⟨Z735,Z5907,Z735,Z735⟩,⟨(R u96 Z1556 96),(R Z6866 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,(R Z7361 u75 75),Z2339,Z2339⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1099,(R Z6184 u83 83),Z1099,Z1099⟩,⟨(R (R Z1763 u66 66) u97 97),Z6991,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),Z7509,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3784⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6422 u83 83),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1981,(R Z7123 u71 71),Z1981,Z1981⟩,⟨Z2782,Z7636,Z2782,Z2782⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨Z267,Z5066,Z267,Z267⟩,⟨Z1325,Z6483,Z1325,Z1325⟩,⟨(R u112 Z2067 112),(R Z7166 u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2866 u52 52),Z7679,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z591,Z5272,Z591,Z591⟩,⟨Z1480,(R (R Z6774 u68 68) u75 75),Z1480,Z1480⟩,⟨(R u48 Z2253 48),(R Z7290 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3141⟩,⟨⟨Z883,(R (R Z6021 u68 68) u123 123),Z883,Z883⟩,⟨(R u96 Z1604 96),Z6909,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z7410,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3456⟩,⟨⟨Z1130,(R Z6254 u75 75),Z1130,Z1130⟩,⟨Z1873,Z7035,Z1873,Z1873⟩,⟨(R u116 Z2666 116),Z7558,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3880⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5106,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1355,Z6558,Z1355,Z1355⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7200 u123 123),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7711,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z660,Z5436,Z660,Z660⟩,⟨Z1505,(R (R Z6811 u68 68) u83 83),Z1505,Z1505⟩,⟨Z2300,(R (R Z7318 u75 75) u123 123),Z2300,Z2300⟩,Z3179⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6073,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1644 96),Z6947,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R Z7442 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3615⟩,⟨⟨Z1151,(R Z6341 u123 123),Z1151,Z1151⟩,⟨Z1931,(R (R (R Z7066 u71 71) u75 75) u123 123),Z1931,Z1931⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7581 u83 83),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z4760⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5147,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R (R Z1408 u83 83) u123 123),Z6651,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2164,(R (R Z7225 u83 83) u123 123),Z2164,Z2164⟩,⟨Z2995,Z7749,Z2995,Z2995⟩⟩,⟨⟨Z702,Z5696,Z702,Z702⟩,⟨(R u32 Z1522 32),(R Z6838 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R Z7340 u75 75),Z2327,Z2327⟩,Z3234⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6126 u71 71),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1723,Z6972,Z1723,Z1723⟩,⟨(R u48 Z2466 48),(R Z7490 u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3708⟩,⟨⟨(R u96 Z1229 96),Z6398,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1963,(R (R (R Z7105 u71 71) u83 83) u123 123),Z1963,Z1963⟩,⟨Z2768,(R Z7613 u83 83),Z2768,Z2768⟩,Z4868⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5230,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1445 96),(R (R Z6738 u68 68) u71 71),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2186,Z7250,Z2186,Z2186⟩,⟨(R u116 Z3092 116),Z7811,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z739,(R Z5954 u68 68),Z739,Z739⟩,⟨(R u96 Z1560 96),(R (R Z6876 u68 68) u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,(R (R Z7375 u75 75) u123 123),Z2343,Z2343⟩,Z3337⟩,⟨⟨Z1104,Z6190,Z1104,Z1104⟩,⟨(R u99 (R u67 Z1809 67) 99),Z6998,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u113 Z2507 113),Z7515,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3829⟩,⟨⟨Z1284,(R (R Z6441 u83 83) u123 123),Z1284,Z1284⟩,⟨(R u99 Z2004 99),(R Z7129 u71 71),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u119 Z2816 119),Z7642,(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5024,Z159,Z159⟩,⟨(R (R Z1305 u73 73) u81 81),Z6450,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z7136 u71 71),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R u119 Z2828 119),(R Z7650 u123 123),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z531,Z5256,Z531,Z531⟩,⟨(R u96 Z1456 96),(R (R (R Z6746 u68 68) u71 71) u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2201,Z7267,Z2201,Z2201⟩,⟨Z3109,(R Z7825 u123 123),Z3109,Z3109⟩⟩,⟨⟨(R Z774 u71 71),(R Z5974 u68 68),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u32 Z1575 32),(R Z6889 u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R Z7382 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3397⟩,⟨⟨Z1114,Z6206,Z1114,Z1114⟩,⟨(R (R Z1839 u35 35) u52 52),Z7013,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7524,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3860⟩⟩,⟨⟨⟨Z289,Z5072,Z289,Z289⟩,⟨Z1338,Z6495,Z1338,Z1338⟩,⟨Z2079,(R Z7177 u75 75),Z2079,Z2079⟩,⟨(R u113 Z2924 113),(R Z7687 u123 123),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z617 u68 68),Z5303,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1486,(R Z6786 u68 68),Z1486,Z1486⟩,⟨(R u112 Z2273 112),(R Z7300 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3152⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6042,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1624,Z6916,Z1624,Z1624⟩,⟨(R u112 Z2387 112),(R Z7416 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3528⟩,⟨⟨Z1138,(R Z6297 u83 83),Z1138,Z1138⟩,⟨Z1905,(R Z7043 u71 71),Z1905,Z1905⟩,⟨(R u116 Z2673 116),(R Z7566 u123 123),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3886⟩⟩,⟨⟨⟨Z359,Z5125,Z359,Z359⟩,⟨Z1360,Z6610,Z1360,Z1360⟩,⟨Z2141,Z7208,Z2141,Z2141⟩,⟨Z2976,Z7724,Z2976,Z2976⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5530,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1510,(R Z6819 u68 68),Z1510,Z1510⟩,⟨Z2306,(R (R Z7324 u75 75) u83 83),Z2306,Z2306⟩,Z3189⟩,⟨⟨Z1001,Z6084,Z1001,Z1001⟩,⟨(R u96 Z1649 96),Z6958,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z7452,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3620⟩,⟨⟨(R u119 Z1178 119),(R Z6350 u83 83),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1943,(R Z7088 u71 71),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z7589 u83 83),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4775⟩⟩,⟨⟨⟨Z475,Z5178,Z475,Z475⟩,⟨Z1413,(R Z6709 u123 123),Z1413,Z1413⟩,⟨Z2170,Z7233,Z2170,Z2170⟩,⟨(R u51 Z3007 51),(R Z7761 u123 123),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z715,Z5743,Z715,Z715⟩,⟨(R u32 Z1533 32),(R Z6847 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,(R Z7350 u75 75),Z2332,Z2332⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z1090 u81 81),(R Z6158 u71 71),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1749,Z6981,Z1749,Z1749⟩,⟨(R u112 Z2474 112),(R Z7498 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3758⟩,⟨⟨(R u96 Z1242 96),(R Z6406 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1971,(R Z7111 u71 71),Z1971,Z1971⟩,⟨Z2775,(R (R Z7625 u83 83) u123 123),Z2775,Z2775⟩,Z4912⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5058,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1311,Z6455,Z1311,Z1311⟩,⟨(R u48 Z2041 48),(R Z7151 u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7664,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5261,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1466,(R Z6757 u68 68),Z1466,Z1466⟩,⟨(R Z2214 u35 35),Z7273,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7832 u123 123),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5986 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1580 32),(R Z6896 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),(R Z7396 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3434⟩,⟨⟨Z1122,Z6230,Z1122,Z1122⟩,⟨(R u99 Z1846 99),Z7019,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2554 113),Z7539,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5089,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1343,Z6522,Z1343,Z1343⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7183 u75 75),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2937 113),Z7694,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z628,Z5310,Z628,Z628⟩,⟨Z1498,(R Z6796 u68 68),Z1498,Z1498⟩,⟨(R u112 Z2280 112),(R (R Z7307 u75 75) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3156⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6050 u83 83),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1632 32),(R Z6924 u75 75),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),(R Z7422 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3540⟩,⟨⟨Z1142,Z6306,Z1142,Z1142⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7050 u71 71),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7571 u83 83),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z4742⟩⟩,⟨⟨⟨Z375,Z5139,Z375,Z375⟩,⟨Z1372,Z6626,Z1372,Z1372⟩,⟨Z2150,(R Z7215 u83 83),Z2150,Z2150⟩,⟨Z2984,Z7731,Z2984,Z2984⟩⟩,⟨⟨Z678,Z5570,Z678,Z678⟩,⟨Z1514,(R Z6826 u68 68),Z1514,Z1514⟩,⟨Z2311,(R (R (R Z7330 u75 75) u83 83) u123 123),Z2311,Z2311⟩,Z3201⟩,⟨⟨(R u116 Z1030 116),Z6098,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1653 96),(R Z6963 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R Z7472 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3656⟩,⟨⟨(R u32 Z1206 32),Z6358,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1954,(R (R Z7095 u71 71) u83 83),Z1954,Z1954⟩,⟨Z2754,(R (R Z7595 u83 83) u123 123),Z2754,Z2754⟩,Z4802⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5186,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1425 32),(R Z6721 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,Z7238,Z2177,Z2177⟩,⟨(R u51 Z3019 51),(R Z7768 u123 123),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z721,Z5805,Z721,Z721⟩,⟨(R u96 Z1547 96),(R (R Z6861 u68 68) u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,(R Z7357 u75 75),Z2336,Z2336⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1095,Z6178,Z1095,Z1095⟩,⟨(R (R Z1760 u66 66) u97 97),Z6987,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),Z7502,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3762⟩,⟨⟨Z1254,(R Z6418 u83 83),Z1254,Z1254⟩,⟨Z1975,(R Z7118 u71 71),Z1975,Z1975⟩,⟨Z2779,(R (R Z7632 u83 83) u123 123),Z2779,Z2779⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨Z261,Z5063,Z261,Z261⟩,⟨Z1315,Z6466,Z1315,Z1315⟩,⟨(R u112 Z2058 112),(R Z7157 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7670,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z574,Z5265,Z574,Z574⟩,⟨Z1477,(R (R Z6769 u68 68) u75 75),Z1477,Z1477⟩,⟨(R u48 Z2243 48),Z7284,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3137,(R Z7852 u123 123),Z3137,Z3137⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6010 u68 68),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1600 96),(R Z6904 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),Z7403,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨Z1127,(R (R Z6242 u75 75) u83 83),Z1127,Z1127⟩,⟨(R u116 Z1856 116),(R Z7029 u123 123),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2558 113),Z7549,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3877⟩⟩,⟨⟨⟨Z309,Z5097,Z309,Z309⟩,⟨Z1350,Z6542,Z1350,Z1350⟩,⟨Z2115,Z7192,Z2115,Z2115⟩,⟨Z2958,Z7707,Z2958,Z2958⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5356,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1502,(R (R Z6807 u68 68) u83 83),Z1502,Z1502⟩,⟨(R u112 Z2287 112),(R Z7313 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3165⟩,⟨⟨(R u51 Z943 51),Z6062,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u32 Z1640 32),(R Z6933 u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2406 48),Z7433,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3591⟩,⟨⟨Z1146,Z6329,Z1146,Z1146⟩,⟨Z1927,(R (R Z7058 u71 71) u75 75),Z1927,Z1927⟩,⟨(R u113 Z2712 113),(R Z7577 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4751⟩⟩,⟨⟨⟨Z395,Z5144,Z395,Z395⟩,⟨Z1379,(R Z6646 u123 123),Z1379,Z1379⟩,⟨Z2156,(R Z7220 u83 83),Z2156,Z2156⟩,⟨Z2990,Z7745,Z2990,Z2990⟩⟩,⟨⟨Z694,Z5658,Z694,Z694⟩,⟨Z1518,(R Z6832 u68 68),Z1518,Z1518⟩,⟨Z2315,(R Z7335 u75 75),Z2315,Z2315⟩,Z3208⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z6114 u71 71),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u96 Z1657 96),(R (R Z6969 u83 83) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),Z7487,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3680⟩,⟨⟨(R u32 Z1216 32),Z6382,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1958,(R (R Z7100 u71 71) u83 83),Z1958,Z1958⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7609 u83 83),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4844⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5213,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1432 32),(R (R Z6729 u68 68) u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,(R Z7246 u123 123),Z2183,Z2183⟩,⟨Z3075,Z7802,Z3075,Z3075⟩⟩,⟨⟨Z736,Z5923,Z736,Z736⟩,⟨(R u96 Z1557 96),(R (R Z6867 u68 68) u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,(R Z7370 u75 75),Z2340,Z2340⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1100,Z6185,Z1100,Z1100⟩,⟨(R u99 Z1796 99),Z6993,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2484 112),(R Z7510 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3787⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6429 u83 83),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1992,(R Z7125 u71 71),Z1992,Z1992⟩,⟨Z2783,Z7638,Z2783,Z2783⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5068,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1327,(R Z6486 u123 123),Z1327,Z1327⟩,⟨(R u112 Z2070 112),(R (R Z7170 u71 71) u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7680 u123 123),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z607,Z5277,Z607,Z607⟩,⟨Z1482,(R (R (R Z6777 u68 68) u75 75) u123 123),Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z7291,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3143⟩,⟨⟨Z894,(R (R Z6023 u68 68) u123 123),Z894,Z894⟩,⟨(R u96 Z1605 96),Z6910,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R Z7411 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3465⟩,⟨⟨Z1131,(R Z6261 u75 75),Z1131,Z1131⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7036 u123 123),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u116 Z2668 116),(R Z7559 u123 123),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5107,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1356,Z6559,Z1356,Z1356⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7202 u83 83),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7713,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5455,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1506,(R (R Z6813 u68 68) u83 83),Z1506,Z1506⟩,⟨Z2301,(R Z7319 u75 75),Z2301,Z2301⟩,Z3180⟩,⟨⟨Z989,Z6074,Z989,Z989⟩,⟨(R u96 Z1645 96),Z6949,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z7445,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3616⟩,⟨⟨Z1154,(R Z6342 u123 123),Z1154,Z1154⟩,⟨Z1932,(R Z7075 u71 71),Z1932,Z1932⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7583 u83 83),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z4761⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5152,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R (R Z1409 u75 75) u123 123),Z6678,(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,⟨Z2166,(R Z7226 u83 83),Z2166,Z2166⟩,⟨Z2996,Z7751,Z2996,Z2996⟩⟩,⟨⟨Z703,Z5712,Z703,Z703⟩,⟨(R u32 Z1523 32),(R Z6841 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R (R Z7341 u75 75) u123 123),Z2328,Z2328⟩,(R Z3235 u55 55)⟩,⟨⟨Z1070,(R Z6130 u71 71),Z1070,Z1070⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6974,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u48 Z2468 48),(R Z7491 u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3710⟩,⟨⟨(R u96 Z1232 96),(R Z6401 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1966,(R (R Z7106 u71 71) u83 83),Z1966,Z1966⟩,⟨Z2769,(R Z7615 u83 83),Z2769,Z2769⟩,Z4869⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5236,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1446 96),(R (R Z6740 u68 68) u71 71),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2187,Z7252,Z2187,Z2187⟩,⟨(R u116 Z3093 116),(R Z7815 u123 123),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z740,(R (R Z5958 u68 68) u71 71),Z740,Z740⟩,⟨(R u96 Z1561 96),(R (R Z6881 u68 68) u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,(R Z7376 u75 75),Z2344,Z2344⟩,Z3339⟩,⟨⟨Z1105,Z6194,Z1105,Z1105⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z6999 u123 123),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u113 Z2508 113),Z7517,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3830⟩,⟨⟨Z1287,(R (R Z6442 u83 83) u123 123),Z1287,Z1287⟩,⟨(R u119 Z2006 119),(R Z7130 u71 71),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2817 119),Z7644,(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5030,Z160,Z160⟩,⟨(R (R Z1306 u73 73) u81 81),Z6451,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),(R Z7147 u71 71),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2833 119),Z7651,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5258,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),(R (R Z6748 u68 68) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2202,Z7269,Z2202,Z2202⟩,⟨Z3115,Z7826,Z3115,Z3115⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R (R Z5978 u68 68) u83 83),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u32 Z1576 32),(R Z6891 u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),(R Z7389 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨Z1115,Z6214,Z1115,Z1115⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z7014 u123 123),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7528,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3861⟩⟩,⟨⟨⟨Z293,Z5075,Z293,Z293⟩,⟨Z1339,Z6501,Z1339,Z1339⟩,⟨Z2083,(R Z7178 u75 75),Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7689,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z618,Z5304,Z618,Z618⟩,⟨Z1488,(R (R Z6791 u68 68) u123 123),Z1488,Z1488⟩,⟨(R u112 Z2274 112),(R Z7302 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3153⟩,⟨⟨Z920,Z6046,Z920,Z920⟩,⟨(R u32 Z1627 32),(R Z6918 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),(R Z7418 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3533⟩,⟨⟨Z1139,(R Z6298 u83 83),Z1139,Z1139⟩,⟨(R Z1918 u97 97),(R Z7045 u71 71),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2674 116),(R Z7567 u83 83),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4733⟩⟩,⟨⟨⟨Z360,Z5127,Z360,Z360⟩,⟨Z1362,Z6618,Z1362,Z1362⟩,⟨Z2144,Z7212,Z2144,Z2144⟩,⟨Z2978,(R Z7725 u123 123),Z2978,Z2978⟩⟩,⟨⟨Z671,Z5537,Z671,Z671⟩,⟨Z1511,(R Z6821 u68 68),Z1511,Z1511⟩,⟨Z2307,(R (R Z7325 u75 75) u83 83),Z2307,Z2307⟩,Z3190⟩,⟨⟨(R Z1014 u52 52),Z6090,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1650 96),(R Z6959 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z7463,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3652⟩,⟨⟨(R u119 Z1189 119),(R Z6351 u83 83),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1948,(R Z7090 u71 71),Z1948,Z1948⟩,⟨Z2734,(R Z7590 u83 83),Z2734,Z2734⟩,Z4779⟩⟩,⟨⟨⟨Z478,Z5183,Z478,Z478⟩,⟨(R u32 Z1414 32),(R Z6710 u123 123),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2171,Z7235,Z2171,Z2171⟩,⟨(R u51 Z3008 51),Z7762,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z717,Z5744,Z717,Z717⟩,⟨(R u32 Z1534 32),(R Z6856 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,(R (R Z7351 u75 75) u123 123),Z2333,Z2333⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z6162 u71 71) u123 123),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1750,Z6982,Z1750,Z1750⟩,⟨(R u112 Z2476 112),(R (R Z7499 u83 83) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3759⟩,⟨⟨(R u96 Z1244 96),(R Z6407 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1972,(R Z7113 u71 71),Z1972,Z1972⟩,⟨Z2776,(R Z7626 u83 83),Z2776,Z2776⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5059,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1312,Z6462,Z1312,Z1312⟩,⟨(R u48 Z2045 48),(R Z7153 u71 71),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7665 u123 123),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z565,Z5262,Z565,Z565⟩,⟨Z1471,(R (R Z6762 u68 68) u123 123),Z1471,Z1471⟩,⟨(R u99 Z2217 99),Z7275,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7846 u123 123),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5990 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1581 32),(R Z6898 u71 71),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),(R (R Z7397 u75 75) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3436⟩,⟨⟨Z1124,(R Z6238 u75 75),Z1124,Z1124⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z7020 u123 123),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u113 Z2555 113),Z7541,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5091,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1347,(R Z6526 u123 123),Z1347,Z1347⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7185 u75 75),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2939 113),(R Z7695 u123 123),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z634,Z5311,Z634,Z634⟩,⟨Z1499,(R Z6798 u68 68),Z1499,Z1499⟩,⟨(R u112 Z2281 112),(R Z7308 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3157⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6051 u83 83),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1633 32),(R Z6925 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z7424,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3564⟩,⟨⟨Z1143,Z6310,Z1143,Z1143⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7051 u71 71) u123 123),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7573 u83 83),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z4744⟩⟩,⟨⟨⟨Z377,Z5140,Z377,Z377⟩,⟨Z1374,Z6634,Z1374,Z1374⟩,⟨Z2151,(R Z7216 u83 83),Z2151,Z2151⟩,⟨Z2985,(R Z7732 u123 123),Z2985,Z2985⟩⟩,⟨⟨Z679,Z5596,Z679,Z679⟩,⟨Z1515,(R (R Z6827 u68 68) u123 123),Z1515,Z1515⟩,⟨Z2312,(R (R Z7331 u75 75) u83 83),Z2312,Z2312⟩,Z3205⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R Z6102 u71 71),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u96 Z1654 96),(R Z6964 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z7473,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3675⟩,⟨⟨(R u32 Z1209 32),Z6362,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,(R (R Z7096 u71 71) u83 83),Z1955,Z1955⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7596 u83 83),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4805⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5197,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1426 32),(R Z6723 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2178,Z7240,Z2178,Z2178⟩,⟨Z3052,Z7798,Z3052,Z3052⟩⟩,⟨⟨Z723,Z5879,Z723,Z723⟩,⟨(R u96 Z1548 96),(R Z6862 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2337,(R Z7359 u75 75),Z2337,Z2337⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1096,Z6180,Z1096,Z1096⟩,⟨(R (R Z1761 u66 66) u97 97),Z6989,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),Z7504,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3763⟩,⟨⟨Z1255,(R Z6420 u83 83),Z1255,Z1255⟩,⟨Z1976,(R Z7120 u71 71),Z1976,Z1976⟩,⟨Z2780,Z7633,Z2780,Z2780⟩,Z4928⟩⟩⟩,⟨⟨⟨⟨Z262,Z5064,Z262,Z262⟩,⟨Z1316,Z6474,Z1316,Z1316⟩,⟨(R u112 Z2061 112),(R Z7164 u71 71),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2864 u55 55),(R Z7671 u123 123),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z588,Z5266,Z588,Z588⟩,⟨Z1478,(R (R Z6771 u68 68) u75 75),Z1478,Z1478⟩,⟨(R u48 Z2247 48),(R Z7285 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3138⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6011 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1601 96),Z6905,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),Z7404,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨Z1128,(R (R Z6243 u75 75) u83 83),Z1128,Z1128⟩,⟨(R u116 Z1858 116),Z7030,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7550 u123 123),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3878⟩⟩,⟨⟨⟨Z310,Z5100,Z310,Z310⟩,⟨Z1353,Z6550,Z1353,Z1353⟩,⟨Z2121,Z7195,Z2121,Z2121⟩,⟨Z2959,Z7709,Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5368,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1503,(R (R Z6808 u68 68) u83 83),Z1503,Z1503⟩,⟨Z2292,(R Z7315 u75 75),Z2292,Z2292⟩,Z3175⟩,⟨⟨(R u51 Z945 51),Z6064,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u32 Z1642 32),Z6936,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z7434,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3593⟩,⟨⟨Z1147,Z6330,Z1147,Z1147⟩,⟨Z1929,(R (R Z7060 u71 71) u75 75),Z1929,Z1929⟩,⟨(R u113 Z2713 113),(R Z7578 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4754⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5145,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨Z1380,Z6649,Z1380,Z1380⟩,⟨Z2159,(R Z7222 u83 83),Z2159,Z2159⟩,⟨Z2991,(R Z7746 u123 123),Z2991,Z2991⟩⟩,⟨⟨Z695,Z5678,Z695,Z695⟩,⟨(R u32 Z1520 32),(R Z6834 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,(R Z7336 u75 75),Z2319,Z2319⟩,Z3210⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z6118 u71 71) u83 83),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1658 96),(R Z6970 u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),(R Z7488 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3684⟩,⟨⟨(R u32 Z1218 32),Z6390,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1959,(R (R Z7102 u71 71) u83 83),Z1959,Z1959⟩,⟨Z2763,(R (R Z7610 u83 83) u123 123),Z2763,Z2763⟩,Z4847⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5217,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1440 96),(R (R Z6736 u68 68) u71 71),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2184,Z7247,Z2184,Z2184⟩,⟨(R Z3077 u52 52),Z7809,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z737,Z5943,Z737,Z737⟩,⟨(R u96 Z1558 96),(R Z6868 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,(R Z7372 u75 75),Z2341,Z2341⟩,Z3333⟩,⟨⟨Z1101,Z6186,Z1101,Z1101⟩,⟨(R u99 (R u67 Z1798 67) 99),Z6994,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u112 Z2485 112),Z7511,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3826⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6431 u83 83),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z1999 u35 35),(R (R Z7126 u71 71) u123 123),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2785,Z7640,Z2785,Z2785⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5069,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1330,Z6490,Z1330,Z1330⟩,⟨(R u112 Z2071 112),(R Z7171 u71 71),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7681,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5280,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1483,(R (R Z6780 u68 68) u83 83),Z1483,Z1483⟩,⟨(R u48 Z2260 48),(R Z7292 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3144⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z6026 u68 68),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1606 96),Z6912,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R Z7412 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3510⟩,⟨⟨Z1133,(R (R Z6285 u75 75) u123 123),Z1133,Z1133⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7040 u71 71) u83 83),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u116 Z2670 116),Z7560,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5110,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1357,(R Z6562 u123 123),Z1357,Z1357⟩,⟨(R (R Z2135 u73 73) u97 97),Z7203,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7715,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5459,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1507,(R (R Z6815 u68 68) u83 83),Z1507,Z1507⟩,⟨Z2302,(R (R Z7320 u75 75) u83 83),Z2302,Z2302⟩,Z3181⟩,⟨⟨Z990,Z6075,Z990,Z990⟩,⟨(R u96 Z1646 96),Z6951,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z7446,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3617⟩,⟨⟨Z1160,(R Z6343 u123 123),Z1160,Z1160⟩,⟨Z1934,(R (R Z7080 u71 71) u123 123),Z1934,Z1934⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7585 u83 83),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z4763⟩⟩,⟨⟨⟨Z459,Z5160,Z459,Z459⟩,⟨(R (R (R Z1410 u75 75) u83 83) u123 123),Z6686,(R (R (R Z1410 u75 75) u83 83) u123 123),(R (R (R Z1410 u75 75) u83 83) u123 123)⟩,⟨Z2167,Z7228,Z2167,Z2167⟩,⟨Z2997,(R Z7752 u123 123),Z2997,Z2997⟩⟩,⟨⟨Z704,Z5720,Z704,Z704⟩,⟨(R u32 Z1530 32),(R Z6843 u68 68),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,(R Z7342 u75 75),Z2329,Z2329⟩,(R Z3236 u55 55)⟩,⟨⟨Z1077,(R Z6138 u71 71),Z1077,Z1077⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6975,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2471 48),(R Z7493 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3715⟩,⟨⟨(R u96 Z1235 96),(R Z6402 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1968,(R Z7107 u71 71),Z1968,Z1968⟩,⟨Z2770,(R (R Z7616 u83 83) u123 123),Z2770,Z2770⟩,Z4874⟩⟩,⟨⟨⟨Z518,Z5242,Z518,Z518⟩,⟨(R u96 Z1450 96),(R (R Z6741 u68 68) u71 71),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2188,(R Z7255 u123 123),Z2188,Z2188⟩,⟨(R Z3101 u123 123),Z7816,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z749,(R Z5962 u68 68),Z749,Z749⟩,⟨Z1570,(R Z6882 u68 68),Z1570,Z1570⟩,⟨Z2345,(R Z7378 u75 75),Z2345,Z2345⟩,Z3393⟩,⟨⟨Z1108,Z6201,Z1108,Z1108⟩,⟨Z1818,Z7000,Z1818,Z1818⟩,⟨(R u113 Z2515 113),(R Z7520 u123 123),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3831⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6443 u83 83) u123 123),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u119 (R u99 Z2009 99) 119),(R Z7132 u71 71),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u119 Z2821 119),Z7645,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5038,Z161,Z161⟩,⟨Z1307,Z6453,Z1307,Z1307⟩,⟨(R u48 Z2038 48),(R Z7149 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7660,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5259,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1458 96),(R (R Z6751 u68 68) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,(R Z7270 u123 123),Z2205,Z2205⟩,⟨Z3121,(R Z7830 u123 123),Z3121,Z3121⟩⟩,⟨⟨Z777,(R Z5981 u68 68),Z777,Z777⟩,⟨(R u32 Z1577 32),(R Z6893 u71 71),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R (R Z7390 u75 75) u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3432⟩,⟨⟨Z1119,Z6222,Z1119,Z1119⟩,⟨(R Z1844 u52 52),Z7015,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7529 u123 123),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5077,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1341,Z6502,Z1341,Z1341⟩,⟨Z2084,(R Z7180 u75 75),Z2084,Z2084⟩,⟨(R u113 Z2928 113),Z7690,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z621,Z5305,Z621,Z621⟩,⟨Z1489,(R Z6792 u68 68),Z1489,Z1489⟩,⟨(R u112 Z2275 112),(R Z7304 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3154⟩,⟨⟨Z927,Z6048,Z927,Z927⟩,⟨(R u32 Z1628 32),(R (R Z6919 u75 75) u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R Z7420 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3534⟩,⟨⟨Z1140,(R Z6299 u83 83),Z1140,Z1140⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7046 u71 71),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7568 u83 83),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z4734⟩⟩,⟨⟨⟨Z366,Z5133,Z366,Z366⟩,⟨Z1363,(R Z6622 u123 123),Z1363,Z1363⟩,⟨Z2145,(R Z7213 u123 123),Z2145,Z2145⟩,⟨Z2979,Z7726,Z2979,Z2979⟩⟩,⟨⟨Z676,Z5540,Z676,Z676⟩,⟨Z1512,(R Z6822 u68 68),Z1512,Z1512⟩,⟨Z2308,(R (R Z7327 u75 75) u83 83),Z2308,Z2308⟩,Z3192⟩,⟨⟨(R Z1015 u52 52),(R Z6093 u123 123),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1651 96),(R Z6960 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R Z7466 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3653⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z6353,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1950,(R Z7092 u71 71),Z1950,Z1950⟩,⟨Z2748,(R Z7592 u83 83),Z2748,Z2748⟩,Z4799⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5184,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1419 32),(R Z6711 u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2172,(R Z7236 u123 123),Z2172,Z2172⟩,⟨Z3009,(R Z7766 u123 123),Z3009,Z3009⟩⟩,⟨⟨Z719,Z5745,Z719,Z719⟩,⟨(R u32 Z1535 32),(R Z6858 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2334,(R Z7354 u75 75),Z2334,Z2334⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6166 u71 71),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1755,Z6984,Z1755,Z1755⟩,⟨(R u112 Z2477 112),(R Z7500 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3760⟩,⟨⟨(R u96 Z1245 96),(R Z6409 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1973,(R Z7115 u71 71),Z1973,Z1973⟩,⟨Z2777,(R (R Z7630 u83 83) u123 123),Z2777,Z2777⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5060,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1313,Z6463,Z1313,Z1313⟩,⟨(R u48 Z2048 48),(R Z7155 u71 71),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7666,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z567,Z5263,Z567,Z567⟩,⟨Z1472,(R Z6763 u68 68),Z1472,Z1472⟩,⟨(R u99 Z2226 99),(R Z7276 u123 123),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3132,Z7847,Z3132,Z3132⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5998 u68 68),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1582 32),(R (R Z6899 u71 71) u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z7398 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3437⟩,⟨⟨Z1125,(R Z6239 u75 75),Z1125,Z1125⟩,⟨(R u116 (R u99 Z1850 99) 116),Z7021,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u113 Z2556 113),(R Z7544 u123 123),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3875⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5093,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1348,Z6530,Z1348,Z1348⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7186 u75 75) u123 123),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2942 u123 123),Z7696,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5338,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1500,(R (R Z6804 u68 68) u123 123),Z1500,Z1500⟩,⟨(R u112 Z2285 112),(R Z7310 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3158⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6054,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u32 Z1636 32),(R Z6927 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),Z7427,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3568⟩,⟨⟨Z1144,Z6318,Z1144,Z1144⟩,⟨Z1924,(R (R (R Z7055 u71 71) u75 75) u83 83),Z1924,Z1924⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7575 u83 83),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z4745⟩⟩,⟨⟨⟨Z378,Z5141,Z378,Z378⟩,⟨Z1375,Z6642,Z1375,Z1375⟩,⟨Z2153,(R Z7217 u83 83),Z2153,Z2153⟩,⟨Z2988,Z7741,Z2988,Z2988⟩⟩,⟨⟨Z680,Z5601,Z680,Z680⟩,⟨Z1516,(R Z6829 u68 68),Z1516,Z1516⟩,⟨Z2313,(R Z7332 u75 75),Z2313,Z2313⟩,Z3206⟩,⟨⟨Z1042,(R (R Z6106 u71 71) u75 75),Z1042,Z1042⟩,⟨(R u96 Z1655 96),(R Z6966 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),(R Z7481 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3677⟩,⟨⟨(R u32 Z1210 32),Z6370,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1956,(R (R Z7097 u71 71) u83 83),Z1956,Z1956⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7605 u83 83),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4808⟩⟩,⟨⟨⟨Z501,Z5203,Z501,Z501⟩,⟨(R u32 Z1430 32),(R Z6724 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2180,Z7241,Z2180,Z2180⟩,⟨Z3055,Z7800,Z3055,Z3055⟩⟩,⟨⟨Z724,(R Z5883 u71 71),Z724,Z724⟩,⟨(R u96 Z1549 96),(R Z6864 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R (R Z7360 u75 75) u123 123),Z2338,Z2338⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1098,(R Z6182 u83 83),Z1098,Z1098⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6990 u123 123),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),Z7505,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3764⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z6421 u83 83),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z1977,(R Z7121 u71 71),Z1977,Z1977⟩,⟨Z2781,Z7635,Z2781,Z2781⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨Z263,Z5065,Z263,Z263⟩,⟨Z1317,Z6482,Z1317,Z1317⟩,⟨(R u112 Z2065 112),(R (R Z7165 u71 71) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7672,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z590,Z5267,Z590,Z590⟩,⟨Z1479,(R (R Z6772 u68 68) u75 75),Z1479,Z1479⟩,⟨(R u48 Z2249 48),Z7286,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3140⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6018 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1603 96),Z6907,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R Z7409 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3455⟩,⟨⟨Z1129,(R Z6245 u75 75),Z1129,Z1129⟩,⟨Z1871,(R Z7034 u123 123),Z1871,Z1871⟩,⟨(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),Z7551,(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55)⟩,Z3879⟩⟩,⟨⟨⟨Z320,Z5104,Z320,Z320⟩,⟨Z1354,Z6552,Z1354,Z1354⟩,⟨(R (R Z2131 u73 73) u97 97),Z7199,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2965,(R Z7710 u123 123),Z2965,Z2965⟩⟩,⟨⟨Z654,Z5422,Z654,Z654⟩,⟨Z1504,(R (R Z6810 u68 68) u83 83),Z1504,Z1504⟩,⟨Z2295,(R Z7317 u75 75),Z2295,Z2295⟩,Z3176⟩,⟨⟨(R u51 Z954 51),Z6070,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1643 96),(R Z6946 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z7437,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3614⟩,⟨⟨Z1148,Z6338,Z1148,Z1148⟩,⟨Z1930,(R (R Z7061 u71 71) u75 75),Z1930,Z1930⟩,⟨(R u113 Z2714 113),(R Z7580 u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z5146,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R (R Z1407 u75 75) u83 83),Z6650,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2162,(R Z7224 u83 83),Z2162,Z2162⟩,⟨Z2994,Z7747,Z2994,Z2994⟩⟩,⟨⟨Z697,Z5685,Z697,Z697⟩,⟨(R u32 Z1521 32),(R (R Z6837 u68 68) u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,(R Z7338 u75 75),Z2326,Z2326⟩,Z3211⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6122 u71 71),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1712,Z6971,Z1712,Z1712⟩,⟨(R u48 Z2462 48),(R Z7489 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3688⟩,⟨⟨(R u32 Z1221 32),(R Z6393 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1960,(R (R Z7104 u71 71) u83 83),Z1960,Z1960⟩,⟨Z2764,(R Z7611 u83 83),Z2764,Z2764⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5224,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),(R (R Z6737 u68 68) u71 71),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2185,Z7249,Z2185,Z2185⟩,⟨(R Z3078 u52 52),(R Z7810 u123 123),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z738,Z5951,Z738,Z738⟩,⟨(R u96 Z1559 96),(R Z6875 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,(R Z7374 u75 75),Z2342,Z2342⟩,Z3335⟩,⟨⟨Z1102,Z6188,Z1102,Z1102⟩,⟨(R u99 (R u67 Z1800 67) 99),Z6996,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u112 Z2487 112),Z7512,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3827⟩,⟨⟨Z1281,(R Z6438 u83 83),Z1281,Z1281⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z7127 u71 71),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 Z2815 119),(R Z7641 u123 123),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5070,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1335,Z6491,Z1335,Z1335⟩,⟨(R u112 Z2074 112),(R (R Z7172 u71 71) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7685 u123 123),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5287,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1484,(R Z6783 u68 68),Z1484,Z1484⟩,⟨(R u48 Z2261 48),(R (R Z7294 u75 75) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3150⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6030 u71 71),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1607 96),Z6914,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R Z7413 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3512⟩,⟨⟨Z1134,(R (R Z6286 u75 75) u123 123),Z1134,Z1134⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7041 u71 71),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u116 Z2671 116),(R Z7564 u123 123),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3884⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5116,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1358,Z6566,Z1358,Z1358⟩,⟨Z2136,Z7204,Z2136,Z2136⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7716 u123 123),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z668 u69 69),Z5476,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1508,(R (R (R Z6816 u68 68) u83 83) u123 123),Z1508,Z1508⟩,⟨Z2304,(R (R Z7321 u75 75) u83 83),Z2304,Z2304⟩,Z3182⟩,⟨⟨Z991,Z6076,Z991,Z991⟩,⟨(R u96 Z1647 96),Z6956,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z7450,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3618⟩,⟨⟨Z1162,Z6346,Z1162,Z1162⟩,⟨Z1937,(R (R Z7082 u71 71) u83 83),Z1937,Z1937⟩,⟨(R u113 Z2724 113),(R (R Z7586 u83 83) u123 123),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4769⟩⟩,⟨⟨⟨Z471,Z5167,Z471,Z471⟩,⟨(R (R (R Z1411 u75 75) u83 83) u123 123),Z6705,(R (R (R Z1411 u75 75) u83 83) u123 123),(R (R (R Z1411 u75 75) u83 83) u123 123)⟩,⟨Z2168,Z7230,Z2168,Z2168⟩,⟨Z2998,Z7753,Z2998,Z2998⟩⟩,⟨⟨Z706,Z5727,Z706,Z706⟩,⟨(R u32 Z1531 32),(R Z6845 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2330,(R Z7345 u75 75),Z2330,Z2330⟩,(R u119 Z3251 119)⟩,⟨⟨Z1083,(R Z6142 u71 71),Z1083,Z1083⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6979,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2472 112),(R Z7494 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3716⟩,⟨⟨(R u96 Z1238 96),(R Z6404 u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1969,(R Z7108 u71 71),Z1969,Z1969⟩,⟨Z2773,(R Z7617 u83 83),Z2773,Z2773⟩,Z4904⟩⟩,⟨⟨⟨Z519,Z5247,Z519,Z519⟩,⟨(R u96 Z1451 96),(R (R Z6743 u68 68) u71 71),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z7256,Z2189,Z2189⟩,⟨Z3105,(R Z7817 u123 123),Z3105,Z3105⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),(R (R Z5966 u68 68) u75 75),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u32 Z1573 32),(R (R Z6883 u68 68) u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,(R Z7380 u75 75),Z2346,Z2346⟩,Z3394⟩,⟨⟨Z1112,Z6202,Z1112,Z1112⟩,⟨Z1831,Z7009,Z1831,Z1831⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7521,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3832⟩,⟨⟨(R Z1302 u81 81),(R Z6446 u83 83),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u99 Z2014 99),(R Z7134 u71 71),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u119 Z2822 119),Z7647,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4977⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32902 ok32902)
