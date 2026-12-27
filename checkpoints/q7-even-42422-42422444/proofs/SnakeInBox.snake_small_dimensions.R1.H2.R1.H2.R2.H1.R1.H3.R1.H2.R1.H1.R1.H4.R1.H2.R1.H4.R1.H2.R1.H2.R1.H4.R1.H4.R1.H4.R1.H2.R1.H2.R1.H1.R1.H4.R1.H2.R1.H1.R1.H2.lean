import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s25438 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7600959370658021179432) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 141298653020198) (lf 26941189349415) (lf 26941189349415)) (node (lf 990910679573217476) (lf 9002956941965119864846) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3391773) (lf 945849385739665450) (lf 3391773) (lf 3391773))) (node (node (lf 112711552868493) (lf 9372062982216054931510) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 639585921796259848) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 111055641034772) (lf 6241755165) (lf 6241755165)) (lf 3539279)) (node (node (lf 30238650343447) (lf 88519813005320) (lf 30238650343447) (lf 30238650343447)) (node (lf 178126521466949) (lf 639588119879991308) (lf 178126521466949) (lf 178126521466949)) (node (lf 140753663295664) (lf 111055641034774) (lf 140753663295664) (lf 140753663295664)) (lf 3506559)) (node (node (lf 270353) (lf 10804838420) (lf 270353) (lf 270353)) (node (lf 990906280989769924) (lf 9002956940865608237068) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140204578660539) (lf 765702099425345572) (lf 140204578660539) (lf 140204578660539)) (lf 9371864807339775852568))) (node (node (node (lf 40134926016521) (lf 7527055302971760164908) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 945849388893880362) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151126) (lf 6979502100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309863) (lf 1125993373519233066) (lf 3309863) (lf 3309863))) (node (node (lf 1216014783430656015) (lf 8043699260418551283784) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094124077) (lf 74771488489480) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 7919697940) (lf 17114587355) (lf 17114587355)) (lf 3195235)) (node (node (lf 32437673631771) (lf 1157503178955145228) (lf 32437673631771) (lf 32437673631771)) (node (lf 1646665) (lf 882782497342144524) (lf 1646665) (lf 1646665)) (node (lf 13724936103172250681396) (lf 1126034055449444374) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 7379409277394614468624)) (node (node (lf 30239724216359) (lf 90170758299670) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972559) (lf 1125977980355641358) (lf 14966972559) (lf 14966972559)) (node (lf 2089087) (lf 882795691616272420) (lf 2089087) (lf 2089087)) (lf 7600842270470639566876))) (node (node (node (lf 7379454313395251101828) (lf 9372080991117006307372) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1482805) (lf 141300800766022) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 765702099425329172) (lf 16711885013) (lf 16711885013)) (node (lf 3522871) (lf 1126007667170279492) (lf 3522871) (lf 3522871))) (node (node (lf 7600842271574514024582) (lf 9298086866831360507980) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228309039) (lf 738665110377365512) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 90162503909398) (lf 1810641) (lf 1810641)) (lf 3408241)) (node (node (lf 981886983818403978) (lf 76972793536524) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 972891882211803272) (lf 9224065668171392303116) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 65428660084791) (lf 1098962979258679322) (lf 65428660084791) (lf 65428660084791)) (lf 8043681215233716191248)) (node (node (lf 101166882300068) (lf 141303619682326) (lf 101166882300068) (lf 101166882300068)) (node (lf 14027432081) (lf 693632412638461966) (lf 14027432081) (lf 14027432081)) (node (lf 3187075) (lf 9224317882944665042980) (lf 3187075) (lf 3187075)) (lf 6420241643651337650206))) (node (node (node (lf 42333143965709) (lf 7822338320538517733428) (lf 42333143965709) (lf 42333143965709)) (node (lf 11437512784544503480342) (lf 141304022384744) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066955) (lf 137447141064724) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342661) (lf 945866979402203210) (lf 3342661) (lf 3342661))) (node (node (lf 188437) (lf 9372026969911710318676) (lf 188437) (lf 188437)) (node (lf 2105535) (lf 909801896486158344) (lf 2105535) (lf 2105535)) (node (lf 1621357445551554600) (lf 7919157270) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3449251)) (node (node (lf 17044242358287) (lf 1157518572252381198) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436448843) (lf 7453250294686092181516) (lf 5436448843) (lf 5436448843)) (node (lf 140754200232120) (lf 909811792090808346) (lf 140754200232120) (lf 140754200232120)) (lf 7379409281792660979736)) (node (node (lf 1417261) (lf 1157540563290570778) (lf 1417261) (lf 1417261)) (node (lf 48933972369477) (lf 765690008958222350) (lf 48933972369477) (lf 48933972369477)) (node (lf 3244301) (lf 7919419430) (lf 3244301) (lf 3244301)) (lf 9150548917749667250206)))) (node (node (node (node (lf 9463472261) (lf 9371864816135868874792) (lf 9463472261) (lf 9463472261)) (node (lf 97318524510351) (lf 115459526115366) (lf 97318524510351) (lf 97318524510351)) (node (lf 65426915254355) (lf 1125977980356329486) (lf 65426915254355) (lf 65426915254355)) (node (lf 3522845) (lf 7748542331546732412970) (lf 3522845) (lf 3522845))) (node (node (lf 112711552966797) (lf 9150485882748046737466) (lf 112711552966797) (lf 112711552966797)) (node (lf 11585104751533025091610) (lf 74769340989448) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16980353243) (lf 7919419412) (lf 16980353243) (lf 16980353243)) (lf 3424597)) (node (node (lf 5838921751) (lf 1157509775756574728) (lf 5838921751) (lf 5838921751)) (node (lf 117111747289221) (lf 738667307118788620) (lf 117111747289221) (lf 117111747289221)) (node (lf 8255365235) (lf 7919419414) (lf 8255365235) (lf 8255365235)) (lf 6420151563962208682000)) (node (node (lf 1319057) (lf 107762944606228) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 1125976880844701708) (lf 1695823) (lf 1695823)) (node (lf 138555311210682) (lf 945846087204519972) (lf 138555311210682) (lf 138555311210682)) (lf 6346391615862070296604))) (node (node (node (lf 84122371432583) (lf 9371765739143089799212) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879702673) (lf 93469293854762) (lf 11879702673) (lf 11879702673)) (node (lf 14899937495) (lf 738675003700232212) (lf 14899937495) (lf 14899937495)) (node (lf 3162411) (lf 1098986069003124804) (lf 3162411) (lf 3162411))) (node (node (lf 113809185431687) (lf 8855365006862502707272) (lf 113809185431687) (lf 113809185431687)) (node (lf 8389107757) (lf 1125974681820774408) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 137447141720084) (lf 14967038111) (lf 14967038111)) (lf 3342691)) (node (node (lf 50031738724379) (lf 141296639590412) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 76972793446412) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104664330421) (lf 7231862351899992031258) (lf 139104664330421) (lf 139104664330421)) (lf 9150341744470226436112)) (node (node (lf 1384489) (lf 93461307203606) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 765690004797308942) (lf 5436465169) (lf 5436465169)) (node (lf 17114816703) (lf 9002893903664964468772) (lf 17114816703) (lf 17114816703)) (lf 8043618171436002656284))) (node (node (node (lf 9597722763) (lf 9297996778346138517550) (lf 9597722763) (lf 9597722763)) (node (lf 12416622757) (lf 17247944774) (lf 12416622757) (lf 12416622757)) (node (lf 1794139) (lf 945846087204503572) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 945866977925742662) (lf 3506491) (lf 3506491))) (node (node (lf 26939175837705) (lf 9372062994310682837068) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819325087) (lf 738665113598590984) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 909817289648668694) (lf 2105561) (lf 2105561)) (lf 3506545)) (node (node (lf 33537051025421) (lf 141296640376844) (lf 33537051025421) (lf 33537051025421)) (node (lf 181424653697099) (lf 738667311682322444) (lf 181424653697099) (lf 181424653697099)) (node (lf 13798705064518622036022) (lf 765696603746287642) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 8043699229632225706000)) (node (node (lf 32438747504683) (lf 738678859909857306) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 693632415859687438) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 882798990016725030) (lf 3350935) (lf 3350935)) (lf 7895990176750040891422))) (node (node (node (lf 1207006483456327693) (lf 8855337975369133785142) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8120639541) (lf 630578715964833800) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 945849385739436052) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260743) (lf 1098989367672602698) (lf 3260743) (lf 3260743))) (node (node (lf 679959) (lf 9150666042126304673878) (lf 679959) (lf 679959)) (node (lf 2105533) (lf 7748542312855034740744) (lf 2105533) (lf 2105533)) (node (lf 7583932461) (lf 909820588183601174) (lf 7583932461) (lf 7583932461)) (lf 3219847)) (node (node (lf 52231030431767) (lf 945833992576573454) (lf 52231030431767) (lf 52231030431767)) (node (lf 5167996941) (lf 9224137725765430362124) (lf 5167996941) (lf 5167996941)) (node (lf 69827377979451) (lf 84670314758170) (lf 69827377979451) (lf 69827377979451)) (lf 7527046284777389129752)) (node (node (lf 3020251149) (lf 1157562553523453978) (lf 3020251149) (lf 3020251149)) (node (lf 48933972254741) (lf 882783599270068238) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7919697958) (lf 3244303) (lf 3244303)) (lf 6862963506918730334248)))) (node (node (node (node (lf 13221601413) (lf 9150548923247225389096) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 17247944742) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 84664140349460) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195173) (lf 9224281857446180896810) (lf 3195173) (lf 3195173))) (node (node (lf 7527046286980976582794) (lf 9371864826031473524794) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819325099) (lf 945830694041583624) (lf 12819325099) (lf 12819325099)) (node (lf 14832803997) (lf 1098989367538040852) (lf 14832803997) (lf 14832803997)) (lf 3375457)) (node (node (lf 84628054252200188107210760) (lf 1157532865501102088) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 116561655931012) (lf 909804095509004300) (lf 116561655931012) (lf 116561655931012)) (node (lf 68727597867123) (lf 111058593857558) (lf 68727597867123) (lf 68727597867123)) (lf 7895891089861657165840)) (node (node (lf 160532187676709) (lf 115459526115348) (lf 160532187676709) (lf 160532187676709)) (node (lf 12322848423588720623630) (lf 78067875872782) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8389566557) (lf 7231889378995314442276) (lf 8389566557) (lf 8389566557)) (lf 7526983236581629083676))) (node (node (node (lf 110511187370119) (lf 7527172396562072010796) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879653521) (lf 107760797139012) (lf 11879653521) (lf 11879653521)) (node (lf 5973385241) (lf 84667093172244) (lf 5973385241) (lf 5973385241)) (node (lf 3309867) (lf 909834883848290372) (lf 3309867) (lf 3309867))) (node (node (lf 96217938911367) (lf 9371909869724328706120) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685107357) (lf 7231817306008113594376) (lf 12685107357) (lf 12685107357)) (node (lf 729169) (lf 882790193923571734) (lf 729169) (lf 729169)) (lf 3342697)) (node (node (lf 6107389979) (lf 1157518572118163468) (lf 6107389979) (lf 6107389979)) (node (lf 99135754527527676485861384) (lf 693631310979350540) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355885252788) (lf 9002749782979330211866) (lf 136355885252788) (lf 136355885252788)) (lf 7527055287578597376016)) (node (node (lf 57728185999399) (lf 10805100566) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965257) (lf 945833992576483342) (lf 7583965257) (lf 7583965257)) (node (lf 1056895) (lf 945846087204782116) (lf 1056895) (lf 1056895)) (lf 9371864809538799108124))) (node (node (node (lf 10403045515) (lf 9150548926545760272430) (lf 10403045515) (lf 10403045515)) (node (lf 16443154597) (lf 1157559258209747018) (lf 16443154597) (lf 16443154597)) (node (lf 67626072694859) (lf 93461307244564) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473729) (lf 115455700910150) (lf 3473729) (lf 3473729))) (node (node (lf 79724190736521) (lf 9298122896727891165262) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325175) (lf 765686708141637640) (lf 17114325175) (lf 17114325175)) (node (lf 9445732885817342951584) (lf 90167872618518) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309941)) (node (node (lf 85837127663781805736280084) (lf 141296773808142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113813212455051) (lf 765688905285812236) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528440393817) (lf 765696606967513114) (lf 66528440393817) (lf 66528440393817)) (lf 9372026932528314974224)) (node (node (lf 102816082665643) (lf 765700457674129434) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 7748371179367729233934) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 107756837699622) (lf 3514795) (lf 3514795)) (lf 8043618172535514284062))) (node (node (node (lf 112709673787531) (lf 9150512902146787754038) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416639157) (lf 6272523563778688778248) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 1125993373518610452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3539273) (lf 115456640614482) (lf 3539273) (lf 3539273))) (node (node (lf 3557007381) (lf 9150666044325327929434) (lf 3557007381) (lf 3557007381)) (node (lf 1450145) (lf 945830696458010632) (lf 1450145) (lf 1450145)) (node (lf 200118633070636) (lf 1125993373518610454) (lf 200118633070636) (lf 200118633070636)) (lf 3342715)) (node (node (lf 855771900802187406) (lf 141296774479886) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5167947789) (lf 9002893890470824935436) (lf 5167947789) (lf 5167947789)) (node (lf 69827243696219) (lf 945840592062660634) (lf 69827243696219) (lf 69827243696219)) (lf 7822230218754297856024)) (node (node (lf 103915460059301) (lf 90170758578212) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726248130400632852) (lf 78072305467406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3457297) (lf 882798990151155754) (lf 3457297) (lf 3457297)) (lf 8855256902879259574312)))) (node (node (node (node (lf 9530572935) (lf 9298239969427482083368) (lf 9530572935) (lf 9530572935)) (node (lf 3288719377) (lf 141298653249578) (lf 3288719377) (lf 3288719377)) (node (lf 65427317907527) (lf 107756703105044) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162407) (lf 9224317886243199926314) (lf 3162407) (lf 3162407))) (node (node (lf 25840603766799) (lf 9371927876426256826426) (lf 25840603766799) (lf 25840603766799)) (node (lf 16845856939) (lf 1125974681820758024) (lf 16845856939) (lf 16845856939)) (node (lf 6376054863) (lf 1098993765584617492) (lf 6376054863) (lf 6376054863)) (lf 3490145)) (node (node (lf 972878685320454280) (lf 141296371826696) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1468220762757857351) (lf 76973732954124) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68727597867061) (lf 115456640434198) (lf 68727597867061) (lf 68727597867061)) (lf 7600761199080276983824)) (node (node (lf 98967590600869) (lf 17247944724) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027448463) (lf 945833992576466958) (lf 14027448463) (lf 14027448463)) (node (lf 1153060609606975676) (lf 765702103586127908) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 9371657643955939688476))) (node (node (node (lf 110512261177481) (lf 7896134299634698403884) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483739828) (lf 945863684692525124) (lf 12483739828) (lf 12483739828)) (node (lf 14564384969) (lf 1098962979258581012) (lf 14564384969) (lf 14564384969)) (node (lf 3457327) (lf 9002956971651933814852) (lf 3457327) (lf 3457327))) (node (node (lf 7600770206283894702214) (lf 9372026963314640552008) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16980091061) (lf 9002704737087451774984) (lf 16980091061) (lf 16980091061)) (node (lf 1827025) (lf 84669374873622) (lf 1827025) (lf 1827025)) (lf 3309933)) (node (node (lf 120409073868939) (lf 1157536164304470028) (lf 120409073868939) (lf 120409073868939)) (node (lf 972891882211803272) (lf 7748326142271943819276) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 69827109511255) (lf 882790193923670042) (lf 69827109511255) (lf 69827109511255)) (lf 9150404794865009737744)) (node (node (lf 89464347826477860678565896) (lf 141301337702422) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027448521) (lf 1125977980355657742) (lf 14027448521) (lf 14027448521)) (node (lf 2105599) (lf 7748542328248197529636) (lf 2105599) (lf 2105599)) (lf 9372026939125384740892))) (node (node (node (lf 13624369291) (lf 9298239972726016966702) (lf 13624369291) (lf 13624369291)) (node (lf 65424767508519) (lf 141301337997394) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 115454224154644) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178821) (lf 137447141605446) (lf 3178821) (lf 3178821))) (node (node (lf 97316510998665) (lf 9150666037728258162766) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564861) (lf 9002776794681489833992) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 111055640772630) (lf 62129453998121) (lf 62129453998121)) (lf 3277175)) (node (node (lf 846764701413228684) (lf 1157509776159227918) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 113263389532298) (lf 1098955282677284876) (lf 113263389532298) (lf 113263389532298)) (node (lf 113643749955258445950943288) (lf 882790196339834906) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 7379400274593406222360)) (node (node (lf 102266259734699) (lf 88521021374490) (lf 102266259734699) (lf 102266259734699)) (node (lf 14363033811) (lf 945833992576614414) (lf 14363033811) (lf 14363033811)) (node (lf 3293449) (lf 107760058925094) (lf 3293449) (lf 3293449)) (lf 7896125284738862252062))) (node (node (node (lf 86321394720901) (lf 9298122883533751631926) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622761) (lf 630578721601978376) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 107759119400980) (lf 8389369947) (lf 8389369947)) (node (lf 3260747) (lf 1126015363751788626) (lf 3260747) (lf 3260747))) (node (node (lf 46731190542357) (lf 9372081028500401651824) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 7231763265011608305676) (lf 1613893) (lf 1613893)) (node (lf 1695919) (lf 107759119400982) (lf 1695919) (lf 1695919)) (lf 3441021)) (node (node (lf 1318945) (lf 1157562552718147598) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 1098955282677547020) (lf 112713566560397) (lf 112713566560397)) (node (lf 13946297033705831219258) (lf 1125984577426096154) (lf 13946297033705831219258) (lf 13946297033705831219258)) (lf 7896107267041817853976)) (node (node (lf 846773498580123812) (lf 141298250989604) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510330785989) (lf 7748542316153569624078) (lf 121510330785989) (lf 121510330785989)) (node (lf 3424537) (lf 9002893906963499352106) (lf 3424537) (lf 3424537)) (lf 8855274917277769089064))))) (node (node (node (node (node (lf 1138821) (lf 7896107275837910876200) (lf 1138821) (lf 1138821)) (node (lf 34637770743847) (lf 10805100582) (lf 34637770743847) (lf 34637770743847)) (node (lf 1098999269854716114) (lf 945833994992893966) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3440925) (lf 93465468256298) (lf 3440925) (lf 3440925))) (node (node (lf 95118293049477) (lf 9372080996614564446262) (lf 95118293049477) (lf 95118293049477)) (node (lf 67624193450027) (lf 74768267247624) (lf 67624193450027) (lf 67624193450027)) (node (lf 8389369885) (lf 115454224416788) (lf 8389369885) (lf 8389369885)) (lf 3277139)) (node (node (lf 47830836387863) (lf 141296371138568) (lf 47830836387863) (lf 47830836387863)) (node (lf 117111747322053) (lf 9002650696090946486284) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986913395) (lf 115454224416790) (lf 7986913395) (lf 7986913395)) (lf 5756068777307456864272)) (node (node (lf 1319071) (lf 17247289364) (lf 1319071) (lf 1319071)) (node (lf 8117504253868195217548) (lf 945832895481266188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654890217690) (lf 882795691481808932) (lf 139654890217690) (lf 139654890217690)) (lf 7822347312344609701912))) (node (node (node (lf 40134926082057) (lf 8855220876281263800364) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 93469293740074) (lf 7583703057) (lf 7583703057)) (node (lf 122060287959250) (lf 134148203397140) (lf 122060287959250) (lf 122060287959250)) (node (lf 3326247) (lf 909834881834991684) (lf 3326247) (lf 3326247))) (node (node (lf 1216014783430770703) (lf 8855355999663247949896) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094124061) (lf 945830694041600008) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 137447141605396) (lf 14967070879) (lf 14967070879)) (lf 3228003)) (node (node (lf 50029859676187) (lf 88520081440780) (lf 50029859676187) (lf 50029859676187)) (node (lf 44535120453701) (lf 76970511745036) (lf 44535120453701) (lf 44535120453701)) (node (lf 13724918087124272185396) (lf 137447141720086) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 7526983229984559317008)) (node (node (lf 161631296618535) (lf 141298250317846) (lf 161631296618535) (lf 161631296618535)) (node (lf 999913480378728590) (lf 693632409685639182) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 14093889002893577273406) (lf 7453367401470543560740) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 7822230220953321111580))) (node (node (node (lf 7379454317793297612932) (lf 7896026214343152943150) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64324987297813) (lf 141301337702470) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 882795691481792532) (lf 14564368537) (lf 14564368537)) (node (lf 3309881) (lf 1098986069137719364) (lf 3309881) (lf 3309881))) (node (node (lf 1187857) (lf 8855419052257054507084) (lf 1187857) (lf 1187857)) (node (lf 8523341879) (lf 7748371176069194350600) (lf 8523341879) (lf 8523341879)) (node (lf 2105565) (lf 765702099425329174) (lf 2105565) (lf 2105565)) (lf 3441009)) (node (node (lf 981886983952621706) (lf 141296640262156) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1663051) (lf 7231862344203410636812) (lf 1663051) (lf 1663051)) (node (lf 69826975031351) (lf 84670314496026) (lf 69826975031351) (lf 69826975031351)) (lf 9150485859658302554128)) (node (node (lf 101166882300040) (lf 10805493782) (lf 101166882300040) (lf 101166882300040)) (node (lf 16174948553) (lf 7748326143371455447054) (lf 16174948553) (lf 16174948553)) (node (lf 3219847) (lf 1098968476951674916) (lf 3219847) (lf 3219847)) (lf 7527046288075924013086))) (node (node (node (lf 42334217707533) (lf 9371864822732938641460) (lf 42334217707533) (lf 42334217707533)) (node (lf 12752191671) (lf 141303619698804) (lf 12752191671) (lf 12752191671)) (node (lf 138003676356819) (lf 882798990016725012) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162439) (lf 9002956974950468698186) (lf 3162439) (lf 3162439))) (node (node (lf 221205) (lf 9372081013107238862932) (lf 221205) (lf 221205)) (node (lf 1548473) (lf 945830694041993224) (lf 1548473) (lf 1548473)) (node (lf 1621361843598065704) (lf 137447141064726) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473785)) (node (node (lf 52228882915343) (lf 88520216068110) (lf 52228882915343) (lf 52228882915343)) (node (lf 5167996997) (lf 7748398199865981878284) (lf 5167996997) (lf 5167996997)) (node (lf 2056315) (lf 945840589646643226) (lf 2056315) (lf 2056315)) (lf 7526983234382605828120)) (node (node (lf 24741897609229) (lf 141297579786266) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158341) (lf 882783596988366862) (lf 64327135158341) (lf 64327135158341)) (node (lf 3293453) (lf 115455700910118) (lf 3293453) (lf 3293453)) (lf 9371927861033094037534)))) (node (node (node (node (lf 11074084997) (lf 8855364989270316662824) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 141301337702438) (lf 11879702699) (lf 11879702699)) (node (lf 48934106587159) (lf 1098956382323769358) (lf 48934106587159) (lf 48934106587159)) (node (lf 3359007) (lf 909820590197129258) (lf 3359007) (lf 3359007))) (node (node (lf 6346382602072256233604) (lf 7600977394952135344186) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12685107371) (lf 765686706262409224) (lf 12685107371) (lf 12685107371)) (node (lf 14832853149) (lf 137447141326868) (lf 14832853149) (lf 14832853149)) (lf 3539285)) (node (node (lf 1253401) (lf 738678858701897736) (lf 1253401) (lf 1253401)) (node (lf 116561924391109) (lf 76968364245004) (lf 116561924391109) (lf 116561924391109)) (node (lf 7986896979) (lf 137447141326870) (lf 7986896979) (lf 7986896979)) (lf 7379382255796850196496)) (node (node (lf 1351717) (lf 10805100564) (lf 1351717) (lf 1351717)) (node (lf 44535523139655) (lf 78066802130958) (lf 44535523139655) (lf 44535523139655)) (node (lf 139654822838458) (lf 90166933110820) (lf 139654822838458) (lf 139654822838458)) (lf 6420178592157042720796))) (node (node (node (lf 92918464454791) (lf 7527109346167288709164) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686313) (lf 141298653642794) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 84664945688596) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 107760058941508) (lf 3195179) (lf 3195179))) (node (node (lf 96217938911371) (lf 9150512912042392404040) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107741) (lf 6051225685288554807304) (lf 8389107741) (lf 8389107741)) (node (lf 17114587343) (lf 738675003700232214) (lf 17114587343) (lf 17114587343)) (lf 3178857)) (node (node (lf 3959676955) (lf 1157509776025010188) (lf 3959676955) (lf 3959676955)) (node (lf 57730333745223) (lf 1098955282677153804) (lf 57730333745223) (lf 57730333745223)) (node (lf 138555110105300) (lf 738675005982015514) (lf 138555110105300) (lf 138555110105300)) (lf 6420241635954756255760)) (node (node (lf 26940786663461) (lf 93469293232150) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448841) (lf 882783596853772302) (lf 5436448841) (lf 5436448841)) (node (lf 17114587327) (lf 882795694837497892) (lf 17114587327) (lf 17114587327)) (lf 9371783744745506291740))) (node (node (node (lf 10403029131) (lf 9298077843139431333934) (lf 10403029131) (lf 10403029131)) (node (lf 16443187381) (lf 141304022384710) (lf 16443187381) (lf 16443187381)) (node (lf 51133398278219) (lf 90166933094420) (lf 51133398278219) (lf 51133398278219)) (node (lf 3350935) (lf 111057654333510) (lf 3350935) (lf 3350935))) (node (node (lf 82209907429036952849072140) (lf 9372081008709192351820) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325179) (lf 765686706262556680) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 945846087204503574) (lf 1777825) (lf 1777825)) (lf 3539313)) (node (node (lf 51129237020685) (lf 1157562552583929868) (lf 51129237020685) (lf 51129237020685)) (node (lf 181425459003467) (lf 9002749775282748817420) (lf 181425459003467) (lf 181425459003467)) (node (lf 13798732086116386258998) (lf 7748398207562563272730) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 9371864802941729341456)) (node (node (lf 163830319906859) (lf 1157515274522755098) (lf 163830319906859) (lf 163830319906859)) (node (lf 50033618231379) (lf 9224065669270903930894) (lf 50033618231379) (lf 50033618231379)) (node (lf 3416479) (lf 93463186325542) (lf 3416479) (lf 3416479)) (lf 7896026205547059920926))) (node (node (node (lf 1207006484530069517) (lf 9150485880549023481910) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639529) (lf 5682227753418909384712) (lf 8120639529) (lf 8120639529)) (node (lf 120410684874907) (lf 93465468026900) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293511) (lf 9224471026222716846154) (lf 3293511) (lf 3293511))) (node (node (lf 679963) (lf 9372026971011221946454) (lf 679963) (lf 679963)) (node (lf 1515697) (lf 909801898499457032) (lf 1515697) (lf 1515697)) (node (lf 8389238829) (lf 945849385739436054) (lf 8389238829) (lf 8389238829)) (lf 3244411)) (node (node (lf 86441664369572614550798358) (lf 945833995731091470) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 44535388872717) (lf 882782497476739084) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727732068443) (lf 1125984577425817626) (lf 68727732068443) (lf 68727732068443)) (lf 7379481339386699038744)) (node (node (lf 3020201997) (lf 141298250334244) (lf 3020201997) (lf 3020201997)) (node (lf 64327672045637) (lf 9002893891570336563214) (lf 64327672045637) (lf 64327672045637)) (node (lf 3293455) (lf 134148338384934) (lf 3293455) (lf 3293455)) (lf 9297933724652820332584)))) (node (node (node (node (lf 13221798021) (lf 9371909852132142661672) (lf 13221798021) (lf 13221798021)) (node (lf 11745452175) (lf 141304022384678) (lf 11745452175) (lf 11745452175)) (node (lf 65426781003847) (lf 90162369576980) (lf 65426781003847) (lf 65426781003847)) (node (lf 3227941) (lf 945849387216158762) (lf 3227941) (lf 3227941))) (node (node (lf 7527046286980775231620) (lf 7896134307331279798330) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819325083) (lf 74773770174472) (lf 12819325083) (lf 12819325083)) (node (lf 14832738461) (lf 111058593857556) (lf 14832738461) (lf 14832738461)) (lf 3408225)) (node (node (lf 84628054252200188107194376) (lf 141296371548168) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 116561924366468) (lf 945832893064839180) (lf 116561924366468) (lf 116561924366468)) (node (lf 68727329415253) (lf 1126010965704917014) (lf 68727329415253) (lf 68727329415253)) (lf 5829873768000938803216)) (node (node (lf 99517413531813) (lf 141301337702420) (lf 99517413531813) (lf 99517413531813)) (node (lf 12322848423588720590862) (lf 765690004797292558) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8389566525) (lf 765702101304426532) (lf 8389566525) (lf 8389566525)) (lf 7600770212876601507868))) (node (node (node (lf 110512261111943) (lf 7600977387255553949740) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686377) (lf 141300398080068) (lf 16174686377) (lf 16174686377)) (node (lf 8120901705) (lf 909811792090447892) (lf 8120901705) (lf 8120901705)) (node (lf 3326251) (lf 9002920942854914785348) (lf 3326251) (lf 3326251))) (node (node (lf 113810124955783) (lf 8855419050058031251528) (lf 113810124955783) (lf 113810124955783)) (node (lf 16980091067) (lf 693629114103578632) (lf 16980091067) (lf 16980091067)) (node (lf 106390194915959185433296928) (lf 84667093172246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178861)) (node (node (lf 120407194837147) (lf 882794047046451212) (lf 120407194837147) (lf 120407194837147)) (node (lf 114912455598217) (lf 6272586616372495335436) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554908508340) (lf 738675009203240986) (lf 138554908508340) (lf 138554908508340)) (lf 7600842263873569800208)) (node (node (lf 57727112241161) (lf 17247551510) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416017) (lf 78072305074190) (lf 5436416017) (lf 5436416017)) (node (lf 1056893) (lf 90166933372964) (lf 1056893) (lf 1056893)) (lf 7822347314543632957468))) (node (node (node (lf 11476787339) (lf 9371909855430677545006) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 141300801126474) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033349713947) (lf 107756703236116) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506497) (lf 1098993765584617542) (lf 3506497) (lf 3506497))) (node (node (lf 97316511015053) (lf 9371909873022863589454) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819226783) (lf 7453250292487068925960) (lf 12819226783) (lf 12819226783)) (node (lf 2900082) (lf 93461307244566) (lf 2900082) (lf 2900082)) (lf 3342709)) (node (node (lf 85837127663781805736280076) (lf 693632410155433998) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416439435) (lf 882782497342275596) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528440295513) (lf 9224137733462011756570) (lf 66528440295513) (lf 66528440295513)) (lf 9372080975723843518480)) (node (node (lf 96218878664843) (lf 1157518573057687578) (lf 96218878664843) (lf 96218878664843)) (node (lf 7718215763) (lf 738668411193950222) (lf 7718215763) (lf 7718215763)) (node (lf 3547567) (lf 945863679390810150) (lf 3547567) (lf 3547567)) (lf 9371783745845017919518))) (node (node (node (lf 95118293049483) (lf 9371900852629469298742) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639145) (lf 7231754255613330292744) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 107756837699604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162443) (lf 1126015363751673938) (lf 3162443) (lf 3162443))) (node (node (lf 5704491029) (lf 9372026973210245202010) (lf 5704491029) (lf 5704491029)) (node (lf 2105521) (lf 9224317867551502254088) (lf 2105521) (lf 2105521)) (node (lf 200119438377004) (lf 107756837699606) (lf 200119438377004) (lf 200119438377004)) (lf 3375485)) (node (node (lf 999903581619609754) (lf 1098956382188871694) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 114912724082885) (lf 909804095509413900) (lf 114912724082885) (lf 114912724082885)) (node (lf 69827243696187) (lf 9224317877447106904090) (lf 69827243696187) (lf 69827243696187)) (lf 9371765728147973521432)) (node (node (lf 95119232770189) (lf 141298250596388) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 1098956382189174798) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3490065) (lf 7453367404769078444074) (lf 3490065) (lf 3490065)) (lf 9150404808059149271080)))) (node (node (node (node (lf 1122313) (lf 9372026945722454507560) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 909820594022334506) (lf 7583703087) (lf 7583703087)) (node (lf 52232641372183) (lf 4697800724) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 1098971775352242218) (lf 3211559) (lf 3211559))) (node (node (lf 43432789811215) (lf 9150666026733141884986) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845856923) (lf 693629111150755848) (lf 16845856923) (lf 16845856923)) (node (lf 8523603999) (lf 115456640434196) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 972878685320454280) (lf 1098953083653988360) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 179225630408775) (lf 1125976880844013580) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528305913909) (lf 1126015363751493654) (lf 66528305913909) (lf 66528305913909)) (lf 8043483056850111528976)) (node (node (lf 94569275629700) (lf 137449758998548) (lf 94569275629700) (lf 94569275629700)) (node (lf 14966972619) (lf 78072305057806) (lf 14966972619) (lf 14966972619)) (node (lf 9445872513900345000124) (lf 9002776810074652622884) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 7379454319987958022172))) (node (node (node (lf 110512261243017) (lf 8043708252224643252268) (lf 110512261243017) (lf 110512261243017)) (node (lf 1491124) (lf 141300398358596) (lf 1491124) (lf 1491124)) (node (lf 16711885015) (lf 84670314397716) (lf 16711885015) (lf 16711885015)) (node (lf 3391797) (lf 945863681806843972) (lf 3391797) (lf 3391797))) (node (node (lf 7600842263877932630150) (lf 9372062992111659581512) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12684992669) (lf 693629117324804104) (lf 12684992669) (lf 12684992669)) (node (lf 2105567) (lf 1098962979258581014) (lf 2105567) (lf 2105567)) (lf 3342701)) (node (node (lf 837756402579759242) (lf 945832893064945676) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 114362699776136) (lf 693631315408535564) (lf 114362699776136) (lf 114362699776136)) (node (lf 69827109511223) (lf 84667093270554) (lf 69827109511223) (lf 69827109511223)) (lf 9371765723749927010320)) (node (node (lf 97318121808009) (lf 10805379094) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448465) (lf 6051225688587089690638) (lf 14027448465) (lf 14027448465)) (node (lf 2105597) (lf 945846088681275428) (lf 2105597) (lf 2105597)) (lf 9372080982320913285148))) (node (node (node (lf 13624500363) (lf 9372026949020989390894) (lf 13624500363) (lf 13624500363)) (node (lf 65425170161703) (lf 1157562557281550418) (lf 65425170161703) (lf 65425170161703)) (node (lf 138003542139091) (lf 6979633172) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195205) (lf 134148338384966) (lf 3195205) (lf 3195205))) (node (node (lf 7674638256168252850316) (lf 9372026966613175435342) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564857) (lf 882780298453483528) (lf 1564857) (lf 1564857)) (node (lf 66527500509225) (lf 115454224154646) (lf 66527500509225) (lf 66527500509225)) (lf 3375481)) (node (node (lf 990895282853224602) (lf 738678859104550926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 119860459298954) (lf 76973733101580) (lf 119860459298954) (lf 119860459298954)) (node (lf 113643749955258445950812216) (lf 9002893898167406329882) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7526974227183351070744)) (node (node (lf 95669055742090) (lf 141297579507738) (lf 95669055742090) (lf 95669055742090)) (node (lf 14631469267) (lf 78072305205262) (lf 14631469267) (lf 14631469267)) (node (lf 3326217) (lf 115454224416806) (lf 3326217) (lf 3326217)) (lf 8043699237328807100446))) (node (node (node (lf 95117487743109) (lf 9150666024534118629430) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416622745) (lf 639585915219591176) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1098986069003108372) (lf 6241820749) (lf 6241820749)) (node (lf 3293515) (lf 1126034055449460852) (lf 3293515) (lf 3293515))) (node (node (lf 46732801155093) (lf 9372081032898448162936) (lf 46732801155093) (lf 46732801155093)) (node (lf 1459212463857270853) (lf 639588117598289932) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139654084542638) (lf 1098986069003108374) (lf 139654084542638) (lf 139654084542638)) (lf 3506557)) (node (node (lf 270367) (lf 10804707348) (lf 270367) (lf 270367)) (node (lf 121509793849485) (lf 1125976880844423180) (lf 121509793849485) (lf 121509793849485)) (node (lf 13946306040905085960250) (lf 1098962979393536026) (lf 13946306040905085960250) (lf 13946306040905085960250)) (lf 9298059816646293913624)) (node (node (lf 846773498580123788) (lf 1125990077601628196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 134705007206611) (lf 909805197034340366) (lf 134705007206611) (lf 134705007206611)) (node (lf 3473689) (lf 882798993372381226) (lf 3473689) (lf 3473689)) (lf 9150422822457658785832))))) (node (node (node (node (node (lf 1138823) (lf 9298059825442386935848) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 17247551526) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269854716100) (lf 9224317870850037137422) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3473693) (lf 1098971775351963690) (lf 3473693) (lf 3473693))) (node (node (lf 112710479093893) (lf 7527172404258653405242) (lf 112710479093893) (lf 112710479093893)) (node (lf 67623924883483) (lf 693629111150739464) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832853205) (lf 6979895316) (lf 14832853205) (lf 14832853205)) (lf 3293523)) (node (node (lf 47832447000599) (lf 88519813021704) (lf 47832447000599) (lf 47832447000599)) (node (lf 112713432342661) (lf 76967290503180) (lf 112713432342661) (lf 112713432342661)) (node (lf 8255348851) (lf 6979895318) (lf 8255348851) (lf 8255348851)) (lf 5829855753602429288464)) (node (node (lf 1319069) (lf 93469293232148) (lf 1319069) (lf 1319069)) (node (lf 990906280989769868) (lf 9224317869750525509644) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654890217658) (lf 90164651409444) (lf 139654890217658) (lf 139654890217658)) (lf 9372026936926361485336))) (node (node (node (lf 1188989886728896521) (lf 9297942734051098345516) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702701) (lf 141298653528106) (lf 11879702701) (lf 11879702701)) (node (lf 122060287959250) (lf 7919026196) (lf 122060287959250) (lf 122060287959250)) (node (lf 3457321) (lf 945863679390826564) (lf 3457321) (lf 3457321))) (node (node (lf 96216999387275) (lf 9298077857433082495048) (lf 96216999387275) (lf 96216999387275)) (node (lf 8389107771) (lf 74773770190856) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 134148338384916) (lf 14967038159) (lf 14967038159)) (lf 3260771)) (node (node (lf 3959660571) (lf 141296639574028) (lf 3959660571) (lf 3959660571)) (node (lf 48933166964805) (lf 909804095509020684) (lf 48933166964805) (lf 48933166964805)) (node (lf 13724936101522781667380) (lf 738675003834531866) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 7600770206279531741200)) (node (node (lf 161631833489447) (lf 10804838422) (lf 161631833489447) (lf 161631833489447)) (node (lf 1712209) (lf 738668406630432782) (lf 1712209) (lf 1712209)) (node (lf 14093889002893308837950) (lf 7748515306650433257508) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 7896026204447548293148))) (node (node (node (lf 7379454317793767399558) (lf 9150404811357684154414) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11363716799950966136868) (lf 17247830086) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885001) (lf 90164651393044) (lf 16711885001) (lf 16711885001)) (node (lf 3359035) (lf 9224471022924181962820) (lf 3359035) (lf 3359035))) (node (node (lf 9346855575561) (lf 9298140910026889052236) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325111) (lf 738665112659066888) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 882795691481792534) (lf 1810593) (lf 1810593)) (lf 3457393)) (node (node (lf 1286173) (lf 1098955282677243916) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 738667309400621068) (lf 50033081294923) (lf 50033081294923)) (node (lf 13798732086666477846614) (lf 1125984577425555482) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 9298059812248247402512)) (node (node (lf 828759099802157192) (lf 17247944726) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027399313) (lf 693632414920163342) (lf 14027399313) (lf 14027399313)) (node (lf 3252619) (lf 9224471005331995918372) (lf 3252619) (lf 3252619)) (lf 7600833264370896437278))) (node (node (node (lf 42334217805837) (lf 9372026952319524274228) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 1157562559563251828) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066907) (lf 93463186325524) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211591) (lf 945866980341727306) (lf 3211591) (lf 3211591))) (node (node (lf 679957) (lf 9150566962934502342742) (lf 679957) (lf 679957)) (node (lf 1548465) (lf 74774710108168) (lf 1548465) (lf 1548465)) (node (lf 8389533773) (lf 882798990016725014) (lf 8389533773) (lf 8389533773)) (lf 3506553)) (node (node (lf 34636696838159) (lf 141296774201358) (lf 34636696838159) (lf 34636696838159)) (node (lf 42336231399437) (lf 765688909446594572) (lf 42336231399437) (lf 42336231399437)) (node (lf 69827377979507) (lf 84669375234074) (lf 69827377979507) (lf 69827377979507)) (lf 7600770210677578252312)) (node (node (lf 3020251173) (lf 1157559254988521498) (lf 3020251173) (lf 3020251173)) (node (lf 46734814781461) (lf 7453367389375915655182) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 1098993765584617510) (lf 3326221) (lf 3326221)) (lf 9372026940224896368670)))) (node (node (node (node (lf 13221568645) (lf 9150512894450206359592) (lf 13221568645) (lf 13221568645)) (node (lf 11879702671) (lf 17247830054) (lf 11879702671) (lf 11879702671)) (node (lf 65426915254343) (lf 9224470993237368012814) (lf 65426915254343) (lf 65426915254343)) (node (lf 3490079) (lf 9002920928561263624234) (lf 3490079) (lf 3490079))) (node (node (lf 7526974222789667537028) (lf 8855355991966666555450) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107355) (lf 882780298318872584) (lf 12685107355) (lf 12685107355)) (node (lf 14832804045) (lf 945866977925742612) (lf 14832804045) (lf 14832804045)) (lf 3424599)) (node (node (lf 13745439023113) (lf 765700456466169864) (lf 13745439023113) (lf 13745439023113)) (node (lf 954875284611965060) (lf 882782497342128140) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8255332435) (lf 945866977925742614) (lf 8255332435) (lf 8255332435)) (lf 7526956208386795044880)) (node (node (lf 160531650773029) (lf 17247551508) (lf 160531650773029) (lf 160531650773029)) (node (lf 52232104534087) (lf 693632409685622798) (lf 52232104534087) (lf 52232104534087)) (node (lf 2072701) (lf 1098968476816818212) (lf 2072701) (lf 2072701)) (lf 6862900449926877265948))) (node (node (node (lf 110510650499207) (lf 8043618180232095678508) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686289) (lf 1157562554597195818) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 765696601867108372) (lf 8120901719) (lf 8120901719)) (node (lf 3244331) (lf 1126007667170000964) (lf 3244331) (lf 3244331))) (node (node (lf 113810124955787) (lf 8855401035659521736776) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685107381) (lf 693629111956094984) (lf 12685107381) (lf 12685107381)) (node (lf 14966972575) (lf 84664945688598) (lf 14966972575) (lf 14966972575)) (lf 3211625)) (node (node (lf 6107160603) (lf 738678858970333196) (lf 6107160603) (lf 6107160603)) (node (lf 57729259986953) (lf 1125976880844029964) (lf 57729259986953) (lf 57729259986953)) (node (lf 138555110105268) (lf 7748371185964799000602) (lf 138555110105268) (lf 138555110105268)) (lf 7600833256674315042832)) (node (node (lf 22542605918217) (lf 141298653020182) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965261) (lf 78070023372814) (lf 7583965261) (lf 7583965261)) (node (lf 1153061709118423230) (lf 9224254832549881741348) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 7600977378459460927516))) (node (node (node (lf 11476770955) (lf 9150512897748741242926) (lf 11476770955) (lf 11476770955)) (node (lf 12685058213) (lf 1157540566511796298) (lf 12685058213) (lf 12685058213)) (node (lf 51133398212635) (lf 90167872618516) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375425) (lf 1098989367538040902) (lf 3375425) (lf 3375425))) (node (node (lf 82209907429036952849072136) (lf 8043744299713359953998) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292335) (lf 74773770321928) (lf 12819292335) (lf 12819292335)) (node (lf 2105553) (lf 90166933094422) (lf 2105553) (lf 2105553)) (lf 3178869)) (node (node (lf 51131384569877) (lf 88520215658510) (lf 51131384569877) (lf 51131384569877)) (node (lf 181425459019851) (lf 738667312621846540) (lf 181425459019851) (lf 181425459019851)) (node (lf 2039929) (lf 765696606027989018) (lf 2039929) (lf 2039929)) (lf 8043744265628499492880)) (node (node (lf 163831125213227) (lf 88521021112346) (lf 163831125213227) (lf 163831125213227)) (node (lf 63227757764691) (lf 7231862345302922264590) (lf 63227757764691) (lf 63227757764691)) (node (lf 3449251) (lf 93465468026918) (lf 3449251) (lf 3449251)) (lf 9150404802561591132190))) (node (node (node (lf 1207006484530167821) (lf 9371846809433940754486) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8120639513) (lf 6051162634893771505672) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855771) (lf 1098971775351734292) (lf 138003407855771) (lf 138003407855771)) (node (lf 3342663) (lf 1126010965705277514) (lf 3342663) (lf 3342663))) (node (node (lf 1946361877) (lf 9372062999808240975958) (lf 1946361877) (lf 1946361877)) (node (lf 1515681) (lf 945830695518486536) (lf 1515681) (lf 1515681)) (node (lf 200119438671948) (lf 93465468026902) (lf 200119438671948) (lf 200119438671948)) (lf 3277179)) (node (node (lf 86441664369572614550798350) (lf 78072305164302) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 6241755205) (lf 7748515293456293724172) (lf 6241755205) (lf 6241755205)) (node (lf 68727732068411) (lf 945840591123136538) (lf 68727732068411) (lf 68727732068411)) (lf 7600842268271616311320)) (node (node (lf 90671650296583557193433100) (lf 1157518573728776228) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132995510293) (lf 9224254820455253835790) (lf 51132995510293) (lf 51132995510293)) (node (lf 3408145) (lf 1126034055449444390) (lf 3408145) (lf 3408145)) (lf 7379517376979811090472)))) (node (node (node (node (lf 882795696314450053) (lf 8855419032465845207080) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12819226767) (lf 1157532867782803498) (lf 12819226767) (lf 12819226767)) (node (lf 47834326425623) (lf 2550317076) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309861) (lf 9002956957358282653738) (lf 3309861) (lf 3309861))) (node (node (lf 7527046286980976582788) (lf 8855419042361449857082) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16845889723) (lf 1098953083653881864) (lf 16845889723) (lf 16845889723)) (node (lf 6376087631) (lf 1126010965704917012) (lf 6376087631) (lf 6376087631)) (lf 3440993)) (node (node (lf 101165808427144) (lf 1157536164036034568) (lf 101165808427144) (lf 101165808427144)) (node (lf 47834058006599) (lf 76972793430028) (lf 47834058006599) (lf 47834058006599)) (node (lf 64329148440629) (lf 115455700910102) (lf 64329148440629) (lf 64329148440629)) (lf 6420169578360718196752)) (node (node (lf 99517413499013) (lf 17247830036) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027448523) (lf 882783596853755918) (lf 14027448523) (lf 14027448523)) (node (lf 114852675792889672658288700) (lf 7453250307880231714852) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7895918118056491204636))) (node (node (node (lf 110512261111941) (lf 8043699245025388494892) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686353) (lf 909834887673495620) (lf 16174686353) (lf 16174686353)) (node (lf 8120901657) (lf 945840589646282772) (lf 8120901657) (lf 8120901657)) (node (lf 3391789) (lf 909834884787814468) (lf 3391789) (lf 3391789))) (node (node (lf 113811198828687) (lf 9150566955237920948296) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058221) (lf 7748326140072920563720) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 909811792090447894) (lf 1827037) (lf 1827037)) (lf 3195245)) (node (node (lf 120409073885339) (lf 88520081850380) (lf 120409073885339) (lf 120409073885339)) (node (lf 119310502109321) (lf 7231817308207136849932) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135043461982617780) (lf 9224110711864247484442) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7379508356586416799760)) (node (node (lf 57727112224777) (lf 111061479538710) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 1098956382188781582) (lf 7583965201) (lf 7583965201)) (node (lf 1056889) (lf 90167872897060) (lf 1056889) (lf 1056889)) (lf 8043708243428550230044))) (node (node (node (lf 13624270987) (lf 8855419035764380090414) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675520925860) (lf 1157562556744679498) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626072694811) (lf 4697931796) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522881) (lf 115456640434246) (lf 3522881) (lf 3522881))) (node (node (lf 114908697059469) (lf 8855419053356566134862) (lf 114908697059469) (lf 114908697059469)) (node (lf 516145) (lf 7748398197666958622728) (lf 516145) (lf 516145)) (node (lf 66528037642313) (lf 107756703236118) (lf 66528037642313) (lf 66528037642313)) (lf 3211639)) (node (node (lf 85837127663781805736230924) (lf 725164211931660302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119860593524939) (lf 945832893064986636) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528440295481) (lf 882790194058133530) (lf 66528440295481) (lf 66528440295481)) (lf 5829873772398985314328)) (node (node (lf 102816082649227) (lf 882794047985975322) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972429395) (lf 9002749776382260445198) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 3178761) (lf 107759119400998) (lf 3178761) (lf 3178761)) (lf 9150485867354883948574))) (node (node (node (lf 112710479093899) (lf 8855401025763917086774) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639129) (lf 630578719320277000) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 909834881834975252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195211) (lf 1098993765719113810) (lf 3195211) (lf 3195211))) (node (node (lf 5704687637) (lf 9298276037806919712880) (lf 5704687637) (lf 5704687637)) (node (lf 2105505) (lf 639588114242846732) (lf 2105505) (lf 2105505)) (node (lf 2089167) (lf 909834881834975254) (lf 2089167) (lf 2089167)) (lf 3391869)) (node (node (lf 8191210140627843104910) (lf 1098966829294845966) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912724082829) (lf 945832893065248780) (lf 114912724082829) (lf 114912724082829)) (node (lf 69827243499579) (lf 1098962979259219994) (lf 69827243499579) (lf 69827243499579)) (lf 7600959361861928157208)) (node (node (lf 97318390243469) (lf 1157536165915082788) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 78073244991502) (lf 119311307530437) (lf 119311307530437)) (node (lf 3522833) (lf 7748515309948968140842) (lf 3522833) (lf 3522833)) (lf 9371765736944066543656)))) (node (node (node (node (lf 22541666230281) (lf 9372062974519473537064) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 1157536166317735978) (lf 3288702993) (lf 3288702993)) (node (lf 65427317907479) (lf 111055640641556) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227943) (lf 1098971775486558250) (lf 3227943) (lf 3227943))) (node (node (lf 43433863553039) (lf 9372026955618059157562) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001260044443) (lf 738665108095549448) (lf 138001260044443) (lf 138001260044443)) (node (lf 14967070935) (lf 1126015363751493652) (lf 14967070935) (lf 14967070935)) (lf 3539297)) (node (node (lf 1269787) (lf 1157559253780561928) (lf 1269787) (lf 1269787)) (node (lf 179226167279687) (lf 693631310174011404) (lf 179226167279687) (lf 179226167279687)) (node (lf 68727329169461) (lf 7919697942) (lf 68727329169461) (lf 68727329169461)) (lf 6346391609265000529936)) (node (node (lf 98967322140804) (lf 88521021014038) (lf 98967322140804) (lf 98967322140804)) (node (lf 122609439694991) (lf 1098956382188765198) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153060609606779068) (lf 765702104525652004) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 7527046286976412385308))) (node (node (node (lf 6198790635083801870468) (lf 9298140892434703007788) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1523892) (lf 141300398473284) (lf 1523892) (lf 1523892)) (node (lf 14564384921) (lf 1125984577425457172) (lf 14564384921) (lf 14564384921)) (node (lf 3424565) (lf 9224317900536851087428) (lf 3424565) (lf 3424565))) (node (node (lf 7600842271574581174410) (lf 9372081006510169096264) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4228341807) (lf 9224065665972369047560) (lf 4228341807) (lf 4228341807)) (node (lf 1826977) (lf 84670314397718) (lf 1826977) (lf 1826977)) (lf 3285391)) (node (node (lf 981871590655615114) (lf 945844441829752844) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 118760746287240) (lf 9002704739286475030540) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528440148023) (lf 945840589646381082) (lf 66528440148023) (lf 66528440148023)) (lf 7822320286348798918672)) (node (node (lf 101716168319113) (lf 17247830038) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432137) (lf 693632410490978318) (lf 14027432137) (lf 14027432137)) (node (lf 2105593) (lf 9002956954059747770404) (lf 2105593) (lf 2105593)) (lf 7379454321087469649950))) (node (node (node (lf 1155085) (lf 9372062977818008420398) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 141303619682408) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439131) (lf 134148203528212) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227973) (lf 1126034055449444422) (lf 3227973) (lf 3227973))) (node (node (lf 7674638256168252850312) (lf 9372062995410194464846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564849) (lf 7453367386077380771848) (lf 1564849) (lf 1564849)) (node (lf 1621361844068098120) (lf 6979633174) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3408249)) (node (node (lf 8117414157133615939724) (lf 141296773939214) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119860593516682) (lf 7231889365801174908940) (lf 119860593516682) (lf 119860593516682)) (node (lf 113643749955258445145505848) (lf 882790197279359002) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7895909108658213191704)) (node (node (lf 102266125508746) (lf 909815645750247450) (lf 102266125508746) (lf 102266125508746)) (node (lf 14631485651) (lf 1098956382188912654) (lf 14631485651) (lf 14631485651)) (node (lf 3178765) (lf 6979895334) (lf 3178765) (lf 3178765)) (lf 9371864810638310735902))) (node (node (node (lf 112709673787525) (lf 9372026953419035902006) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622837) (lf 5682236760618164142088) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 107760058925076) (lf 8389369941) (lf 8389369941)) (lf 3342667)) (node (node (lf 2080579607) (lf 10805583892) (lf 2080579607) (lf 2080579607)) (node (lf 178125984563269) (lf 7453124193896525578252) (lf 178125984563269) (lf 178125984563269)) (node (lf 1974385) (lf 107760058925078) (lf 1974385) (lf 1974385)) (lf 3359103)) (node (node (lf 270365) (lf 17247158292) (lf 270365) (lf 270365)) (node (lf 114912724033677) (lf 7748542315054057996300) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204713140443) (lf 9224470999834437779482) (lf 140204713140443) (lf 140204713140443)) (lf 7822338305145354944536)) (node (node (lf 846773498580074636) (lf 1157562554194542628) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 134704470319301) (lf 9002920913168100835342) (lf 134704470319301) (lf 134704470319301)) (node (lf 3490073) (lf 9224254835848416624682) (lf 3490073) (lf 3490073)) (lf 9297996775047603634216))))) (node (node (node (node (node (lf 9262121092) (lf 9371846801737359360040) (lf 9262121092) (lf 9262121092)) (node (lf 11142112670088899641358) (lf 141300800765990) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1761367) (lf 1098956382189453326) (lf 1761367) (lf 1761367)) (node (lf 3490077) (lf 1125993373518839850) (lf 3490077) (lf 3490077))) (node (node (lf 112711552835717) (lf 8855337977568157040698) (lf 112711552835717) (lf 112711552835717)) (node (lf 11584834534455803985946) (lf 738665108095533064) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832853197) (lf 134148203790356) (lf 14832853197) (lf 14832853197)) (lf 3391829)) (node (node (lf 5838725143) (lf 725164211529007112) (lf 5838725143) (lf 5838725143)) (node (lf 117111478853765) (lf 693631310173995020) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852679251) (lf 134148203790358) (lf 7852679251) (lf 7852679251)) (lf 6346364587667236257808)) (node (node (lf 1319065) (lf 141298653020180) (lf 1319065) (lf 1319065)) (node (lf 990906280989720716) (lf 1098955282677825548) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1144052860663316666) (lf 909817289648685092) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9372080980121890029592))) (node (node (node (lf 1188989886728962057) (lf 7896026213243641315372) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702697) (lf 1157559256062263338) (lf 11879702697) (lf 11879702697)) (node (lf 122060287959250) (lf 137447140933652) (lf 122060287959250) (lf 122060287959250)) (node (lf 3522857) (lf 107759119417412) (lf 3522857) (lf 3522857))) (node (node (lf 96216999387271) (lf 9371864833728054919240) (lf 96216999387271) (lf 96216999387271)) (node (lf 8389107765) (lf 1098953083653898248) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 1126034055449444372) (lf 17114587351) (lf 17114587351)) (lf 3309923)) (node (node (lf 6107144219) (lf 88520081457164) (lf 6107144219) (lf 6107144219)) (node (lf 57729259987013) (lf 945832893064855564) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905641074869) (lf 6272631660065350516762) (lf 136905641074869) (lf 136905641074869)) (lf 7895918111459421437968)) (node (node (lf 161631833538599) (lf 17247289366) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436465229) (lf 78067875889166) (lf 5436465229) (lf 5436465229)) (node (lf 17114816735) (lf 882795693897973796) (lf 17114816735) (lf 17114816735)) (lf 9371765730346996776988))) (node (node (node (lf 7379454317793767399556) (lf 8855274920576303972398) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 93091568025198314593222676) (lf 141303619682374) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564270233) (lf 909817289648668692) (lf 14564270233) (lf 14564270233)) (node (lf 3473723) (lf 1126007667170394180) (lf 3473723) (lf 3473723))) (node (node (lf 44531361898505) (lf 9372026965513663807564) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819325103) (lf 9002749773083725561864) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 90164651393046) (lf 1777873) (lf 1777873)) (lf 3482023)) (node (node (lf 15944730714125) (lf 1157559254048997388) (lf 15944730714125) (lf 15944730714125)) (node (lf 1486237360290627659) (lf 7748371178268217606156) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 13798732086666477846582) (lf 7231889373497756303386) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 7600977371862391160848)) (node (node (lf 1400875) (lf 141304022384662) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 9002704740385986658318) (lf 16174948497) (lf 16174948497)) (node (lf 3318163) (lf 1125990074984349732) (lf 3318163) (lf 3318163)) (lf 6862972508620426952734))) (node (node (node (lf 1206988891270283277) (lf 9372080995515052818484) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3825639449) (lf 141304022384758) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 909820588183601172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227975) (lf 9224317903835385970762) (lf 3227975) (lf 3227975))) (node (node (lf 221207) (lf 9371927891819419615318) (lf 221207) (lf 221207)) (node (lf 1548449) (lf 1125974681821167624) (lf 1548449) (lf 1548449)) (node (lf 8389533741) (lf 93463186325526) (lf 8389533741) (lf 8389533741)) (lf 3187075)) (node (node (lf 52228882882575) (lf 1157536164438687758) (lf 52228882882575) (lf 52228882882575)) (node (lf 6241755211) (lf 9002776796880513089548) (lf 6241755211) (lf 6241755211)) (node (lf 69827377979483) (lf 1098962979258941466) (lf 69827377979483) (lf 69827377979483)) (lf 7379454317788934766616)) (node (node (lf 4094009387) (lf 141297579900954) (lf 4094009387) (lf 4094009387)) (node (lf 64327135158293) (lf 7748515294555805351950) (lf 64327135158293) (lf 64327135158293)) (node (lf 3211535) (lf 115456640434214) (lf 3211535) (lf 3211535)) (lf 9372080983420424912926)))) (node (node (node (node (lf 11074117765) (lf 8855401018067335692328) (lf 11074117765) (lf 11074117765)) (node (lf 105015105904783) (lf 141303619682342) (lf 105015105904783) (lf 105015105904783)) (node (lf 65427317907539) (lf 1125977980356444174) (lf 65427317907539) (lf 65427317907539)) (node (lf 3178789) (lf 909820591136653354) (lf 3178789) (lf 3178789))) (node (node (lf 7527046280383705464964) (lf 9298077849736501100602) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16845873339) (lf 909801896485748744) (lf 16845873339) (lf 16845873339)) (node (lf 16980353237) (lf 111057654333460) (lf 16980353237) (lf 16980353237)) (lf 3318163)) (node (node (lf 84628054252200188107210772) (lf 882794046778015752) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 112163609419908) (lf 76970511728652) (lf 112163609419908) (lf 112163609419908)) (node (lf 2007157) (lf 111057654333462) (lf 2007157) (lf 2007157)) (lf 7600743184681767469072)) (node (node (lf 160532187643941) (lf 111061479538708) (lf 160532187643941) (lf 160532187643941)) (node (lf 43435743043599) (lf 738668406630416398) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389615733) (lf 90167872634916) (lf 8389615733) (lf 8389615733)) (lf 7379409283991684235292))) (node (node (node (lf 92919001325703) (lf 9297996777246626889772) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174686381) (lf 107756837699617) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 882790193923571732) (lf 8120901717) (lf 8120901717)) (node (lf 3260715) (lf 7748542345840383574084) (lf 3260715) (lf 3260715))) (node (node (lf 113811198697611) (lf 9150548940839411433544) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685107373) (lf 6272586614173472079880) (lf 12685107373) (lf 12685107373)) (node (lf 778329) (lf 765696601867108374) (lf 778329) (lf 778329)) (lf 3309929)) (node (node (lf 50031738740763) (lf 141296639721484) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259970569) (lf 6051225687487578062860) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135043461982617780) (lf 738675008263716890) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 8043555114444149587984)) (node (node (lf 57727112241189) (lf 107762944606230) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448785) (lf 909805195020648462) (lf 5436448785) (lf 5436448785)) (node (lf 2105473) (lf 909817289648947236) (lf 2105473) (lf 2105473)) (lf 7822338307344378200092))) (node (node (node (lf 13624254603) (lf 8855401021365870575662) (lf 13624254603) (lf 13624254603)) (node (lf 16443220149) (lf 141300801011786) (lf 16443220149) (lf 16443220149)) (node (lf 52232909905995) (lf 1125990074983677972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408193) (lf 1126010965704917062) (lf 3408193) (lf 3408193))) (node (node (lf 82209907429036952849055752) (lf 8855401038958056620110) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292319) (lf 7231889363602151653384) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 1098968476816801814) (lf 1712289) (lf 1712289)) (lf 3277173)) (node (node (lf 85837127537679366701088780) (lf 88520215674894) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410416455883) (lf 9224110704167666089996) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528440393833) (lf 9002776804577094483994) (lf 66528440393833) (lf 66528440393833)) (lf 9150548910053085855760)) (node (node (lf 163831125229611) (lf 141297579245594) (lf 163831125229611) (lf 163831125229611)) (node (lf 5839167571) (lf 738668408912248846) (lf 5839167571) (lf 5839167571)) (node (lf 3482023) (lf 93466407551014) (lf 3482023) (lf 3482023)) (lf 9371765731446508404766))) (node (node (node (lf 95117487743115) (lf 9371864823832450269238) (lf 95117487743115) (lf 95117487743115)) (node (lf 94300641405253634983526424) (lf 630578717172793352) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138003407790235) (lf 93466407550996) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457353) (lf 1098993765584797778) (lf 3457353) (lf 3457353))) (node (node (lf 5704458261) (lf 9372081014206750490710) (lf 5704458261) (lf 5704458261)) (node (lf 2105529) (lf 9002956938666584981512) (lf 2105529) (lf 2105529)) (node (lf 200119438671916) (lf 1098971775351734294) (lf 200119438671916) (lf 200119438671916)) (lf 3309947)) (node (node (lf 105014032031887) (lf 88520216346638) (lf 105014032031887) (lf 105014032031887)) (node (lf 51132458639373) (lf 882782499758440460) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727731871803) (lf 9002956948562189631514) (lf 68727731871803) (lf 68727731871803)) (lf 7379508360984463310872)) (node (node (lf 97318390292645) (lf 1157532867380150308) (lf 97318390292645) (lf 97318390292645)) (node (lf 64327135043605) (lf 945833992576876558) (lf 64327135043605) (lf 64327135043605)) (node (lf 3440913) (lf 137447141720102) (lf 3440913) (lf 3440913)) (lf 7896026211044618059816)))) (node (node (node (node (lf 9597689991) (lf 9150566937645734903848) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969082510) (lf 93469293461546) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 65426781003799) (lf 93461307113492) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326245) (lf 945849388155682858) (lf 3326245) (lf 3326245))) (node (node (lf 1171471) (lf 9298140900131284402234) (lf 1171471) (lf 1171471)) (node (lf 12550758555) (lf 74774709698568) (lf 12550758555) (lf 12550758555)) (node (lf 6376087583) (lf 115455700910100) (lf 6376087583) (lf 6376087583)) (lf 3473761)) (node (node (lf 118759605141657) (lf 1157540562082611208) (lf 118759605141657) (lf 118759605141657)) (node (lf 1468220762757857351) (lf 1098955282677137420) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68727597867093) (lf 1098993765584617494) (lf 68727597867093) (lf 68727597867093)) (lf 7379400270195359711248)) (node (node (lf 810742502202318980) (lf 141303619682324) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912858300559) (lf 78070023356430) (lf 114912858300559) (lf 114912858300559)) (node (lf 139105067245757) (lf 7748398213060121411620) (lf 139105067245757) (lf 139105067245757)) (lf 8043492070646436053020))) (node (node (node (lf 110511187435657) (lf 9371864818334892130348) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550856885) (lf 1157536168062566468) (lf 12550856885) (lf 12550856885)) (node (lf 14564384981) (lf 84669374873620) (lf 14564384981) (lf 14564384981)) (node (lf 3359023) (lf 945863680867319876) (lf 3359023) (lf 3359023))) (node (node (lf 6420178585566483398790) (lf 9298239987019668127816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058205) (lf 693629116385280008) (lf 12685058205) (lf 12685058205)) (node (lf 1827033) (lf 945840589646282774) (lf 1827033) (lf 1827033)) (lf 3244397)) (node (node (lf 120409073901723) (lf 141296639983628) (lf 120409073901723) (lf 120409073901723)) (node (lf 118761216090308) (lf 693631313126834188) (lf 118761216090308) (lf 118761216090308)) (node (lf 66528440377399) (lf 765696601867206682) (lf 66528440377399) (lf 66528440377399)) (lf 7896026197850478526480)) (node (node (lf 89464347790445215167578120) (lf 115459526115350) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 14027448525) (lf 78073244598286) (lf 14027448525) (lf 14027448525)) (node (lf 1056881) (lf 1125990074983956516) (lf 1056881) (lf 1056881)) (lf 9371927859933582409756))) (node (node (node (lf 11476885643) (lf 9298140893534214635566) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 141301337882706) (lf 1499191) (lf 1499191)) (node (lf 67626072629275) (lf 111055640772628) (lf 67626072629275) (lf 67626072629275)) (node (lf 3547567) (lf 1126015363751493702) (lf 3547567) (lf 3547567))) (node (node (lf 114908697059465) (lf 9298140911126400680014) (lf 114908697059465) (lf 114908697059465)) (node (lf 96718788214909369626001440) (lf 765686710423339016) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642281) (lf 4697931798) (lf 66528037642281) (lf 66528037642281)) (lf 3252619)) (node (node (lf 121506572230797) (lf 693632416597884942) (lf 121506572230797) (lf 121506572230797)) (node (lf 981897982156300426) (lf 76972793577484) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 113643749955258445950943320) (lf 7748515301152875118618) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 6346382606463792283672)) (node (node (lf 837765199746654346) (lf 1157532866709061658) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410953392339) (lf 882783596853903374) (lf 120410953392339) (lf 120410953392339)) (node (lf 3211529) (lf 1098986069003108390) (lf 3211529) (lf 3211529)) (lf 7600977379558972555294))) (node (node (node (lf 112711552835723) (lf 9150548930943806783542) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711622839) (lf 7748263089678137262088) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 945863679390810132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244363) (lf 9224471030620763357266) (lf 3244363) (lf 3244363))) (node (node (lf 29139004497941) (lf 9372063014101892137072) (lf 29139004497941) (lf 29139004497941)) (node (lf 9445588753034933305504) (lf 6051171644292049518604) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2089135) (lf 945863679390810134) (lf 2089135) (lf 2089135)) (lf 3416479)) (node (node (lf 999903581619609742) (lf 141296774594574) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 121509793849541) (lf 76972793839628) (lf 121509793849541) (lf 121509793849541)) (node (lf 13946306041455445950554) (lf 84670315036698) (lf 13946306041455445950554) (lf 13946306041455445950554)) (lf 7822320290746845429784)) (node (node (lf 103915460010125) (lf 141298250874916) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704738771155) (lf 1125977980356050958) (lf 134704738771155) (lf 134704738771155)) (node (lf 3408153) (lf 882798992432857130) (lf 3408153) (lf 3408153)) (lf 7379535391378320605224)))) (node (node (node (node (lf 40133852274697) (lf 9372080988917983051816) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 945849385739436065) (lf 3288670225) (lf 3288670225)) (node (lf 65426780905495) (lf 115454224023572) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260711) (lf 9224471008630530801706) (lf 3260711) (lf 3260711))) (node (node (lf 43433863667727) (lf 9372062984415078187066) (lf 43433863667727) (lf 43433863667727)) (node (lf 9224227824150619963546) (lf 882780298318888968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070927) (lf 134148204068884) (lf 14967070927) (lf 14967070927)) (lf 3162467)) (node (node (lf 2080612379) (lf 141296371941384) (lf 2080612379) (lf 2080612379)) (node (lf 179226167328839) (lf 76968364261388) (lf 179226167328839) (lf 179226167328839)) (node (lf 13724936103172250681428) (lf 134148338384918) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 6420178585559972954128)) (node (node (lf 98967590576260) (lf 141297579147286) (lf 98967590576260) (lf 98967590576260)) (node (lf 13893197967) (lf 78073244581902) (lf 13893197967) (lf 13893197967)) (node (lf 1153060609204125884) (lf 9224137738959569895460) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 7527055294175667142684))) (node (node (node (lf 7379382255801213173892) (lf 9372026947921477763116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1523894) (lf 1157562556342026308) (lf 1523894) (lf 1523894)) (node (lf 14564368585) (lf 90162503909396) (lf 14564368585) (lf 14564368585)) (node (lf 3359031) (lf 107760059220036) (lf 3359031) (lf 3359031))) (node (node (lf 7600842271574581174406) (lf 8043708269816829296716) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228341791) (lf 7231862342004387381256) (lf 4228341791) (lf 4228341791)) (node (lf 1810649) (lf 1125984577425457174) (lf 1810649) (lf 1810649)) (lf 3375473)) (node (node (lf 981886983952629915) (lf 945832896219463692) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 118761216090248) (lf 693631316348059660) (lf 118761216090248) (lf 118761216090248)) (node (lf 69826975260727) (lf 84669374971930) (lf 69826975260727) (lf 69826975260727)) (lf 7896107262643771342864)) (node (node (lf 828759099802157192) (lf 134151224066070) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16174948557) (lf 7231817309306648477710) (lf 16174948557) (lf 16174948557)) (node (lf 2105585) (lf 945846089620799524) (lf 2105585) (lf 2105585)) (lf 9150341752166807830558))) (node (node (node (lf 24740957921293) (lf 9371765743541136310324) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544570728470) (lf 17247944808) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 121510733373595) (lf 7919157268) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293509) (lf 137447141720134) (lf 3293509) (lf 3293509))) (node (node (lf 7674638256168252833928) (lf 9150548947436481200212) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564833) (lf 7748515291257270468616) (lf 1564833) (lf 1564833)) (node (lf 1621361844068098088) (lf 134148203528214) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3424633)) (node (node (lf 990895282853224588) (lf 765700456868823054) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1679437) (lf 765688907164893196) (lf 1679437) (lf 1679437)) (node (lf 113643749955257345633878072) (lf 9224254827052323602458) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6420178589958019465240)) (node (node (lf 102266259726474) (lf 1157536165243994138) (lf 102266259726474) (lf 102266259726474)) (node (lf 1744981) (lf 7231889366900686536718) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 134148203790374) (lf 3195149) (lf 3195149)) (lf 8043744273325080887326))) (node (node (node (lf 95118293082253) (lf 9298276005921082507318) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622825) (lf 7748272096877392019464) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 1126007667169984532) (lf 6241820701) (lf 6241820701)) (lf 3457359)) (node (node (lf 5838675991) (lf 1157502079175065608) (lf 5838675991) (lf 5838675991)) (node (lf 178126521434181) (lf 7748272099076415275020) (lf 178126521434181) (lf 178126521434181)) (node (lf 13577380161131920359472) (lf 1126007667169984534) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3383707)) (node (node (lf 270361) (lf 88521021014036) (lf 270361) (lf 270361)) (node (lf 121509793800333) (lf 945832894541742092) (lf 121509793800333) (lf 121509793800333)) (node (lf 139105067032763) (lf 1125984577426210842) (lf 139105067032763) (lf 139105067032763)) (lf 7896125281440327368728)) (node (node (lf 1433647) (lf 93469293232166) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 945833994053369870) (lf 134704738771141) (lf 134704738771141)) (node (lf 3375389) (lf 909820588183830570) (lf 3375389) (lf 3375389)) (lf 9371783751342576058408))))))
set_option maxRecDepth 524288 in
private def p25438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x220c2d784cd0992130c17a82e9080a056c28787a70abe051c36f84e709ca1734414886f0bde0e1c040873b04463d261da80ce9e8f115c52646f58dee1bd27a2c435022e1dca743ce8703993d0e26682f505e6020406f4f419e7a0c022e0c5c10c1e064279fc2fb1e7b198479dc61703213ce652881a49e6f185432fc68f0cbd3cbe2dd85b9110616f444088730a2e3cba79ac033006a001a4ccc9990a9e2652799c4d30cb23cc6373869e9e5f265c2dc82e909860bd40af87a71e5a03b43b94f2d89920bd417781169e570a5c11c4f29853608fa793c50909a53c9602881429e47012c0034ec786ca3b1a790c4cd0992004400483408bab1b9c2ea4f1f8b7616e42c1846d0b853be63118ef906393c7602880069e37090c0c84f15877a3c5237ec2e1097605d2348c04b011d169625985a50dfa1a423afc09d01361d7a78ac303067114061dc849f1e2e3c54268834f087e0c4a1e1c5bf0786140278cc5bf0a013c5e242848706251db61a783a28ecb1d9404c876c9d0b134c74281ca9e2b0ee41d14f13869e0e122e8c607051217443244f118096022a787c5d30d393c362e686de9e171bdc34346998ba21a642594f09896e0e8a37ec6ff0df927f637b863a888b11142b049fb93f627f417b4983830e3b7426482f68c7b055412386030dc218f208ac187022926064c0898305ed27fe4ff8a0105ed261e4c2898705ed3b161a48ec503993b760c3811882e3060c16481708c3b134c76e81a28bd3028c30e84118dae17a2205c411081612ca322c6ff0c893c1e14c81de8b4b16c42d24f058dee1802773c5b709fe0b5c36286c70ca13a4602681f3011527ce5848251162d270631486b38dce1aca484cec506951fee28284d28ff3133417a82f30102036a3fbc5bf0b7a1fec3fb84d50ff119ae347866a8b8716ec2dc858505320a044e089d313ce278c2e181a9036606bc48489cb00163b2c0cd89e503c23a6c2e3c6a30b8b171474845c39382279c4f985bb0b72160c2df85c713be11a44f084131dce18ac2e1861b0cca068c51b831e9dcf27042dd85b90b8e277c2c2829913a60a042df8e7d12b20e7c27d81ff039d39f610281ce8b8f27044f385bb0b72161414c89d30502160c22485bf0b8e073c0e681ff09f60e241a681e50cee272c2e28ecb0d463a6c4f249c1938227b22e3c5bf0b7218ac31885c30b8e186c33d81a3069a28de0ff838909f527b60718998938316ec2dc8583098612ec773847313e6161414c8281089216fc2de8f05138213ec0ff89ed039e18ac31685c30b8a186c33286a3034e068c51b8e7d09b223dc29f84d29cfb27cc2dd85b90b0a0a042df89c109f607fc4f681cf0c56170c332861b034e18b42e286a3063a15042694a378a7a136c18e49ed8b7616e42c282990b7e270427d81ff0b06112414089f31dce130c25d84731e0a16f451b854f144e3b2c29689ed1cfa0904753c1a3031e294676a8618946f16f426484bb05de0b844d682630852097420f8876938316ec2dc85850532270475349ef80923b624e0cee7097613341d183890b7616e42c184490b0a0a0414c89f3098611cc78282f305de27042e2862d0cee07341a689ef03c207a449c800f0092066c0038017038527be0e6834d03ca27d24e0c6670d460c6c18f8327080e107c1ec8e9b138218c42e3867b069a29441fe8a36938307344e08ecb07fa07944f74f058b7e16e45278a251e0a073c0e681ff09f60e241a681e50cee27dc2e28ecb0d463a6c52e4f058b7a16ec31686310b8a171c351867b06963a6c1b18a5d1dae28ea773c0eb1dcd3bbe2df85bd1ddd17262e486329dcf16ec2dc858308d23b9a4f9c5bb0b72161414c8a19148a2924140858308923c140e7862b0c5a170c2e2861b0d46068c74d81af148e3b2c4f94f05949216fc2dc81ff040a13ec4b28389073e29041a686770cf617142e386a30c623a6c0e68a471d9607944f94f03869a3c0676281ce9dff3ae418d4efd8b92188a77dc623063e3be62e4866c8bcf1ba42f3491f835206cc0d7891f13f23bde005819a9deb0e3c4124ef3834619ac34786209de30c84193832d147a247c006830e90f716fc2de84d909b621ea777c4d909b623a2776c00d1d41209641284d29dd71b5c33b46178b92185a774c01106f20c4a773c9e101c6264a772c1e51dc70644770ced50c511a1634786848d071af43414edf89a63b7630d86e90d413b6e0d7818e9db300440034ed787fa14aa76ac6e70c1d177637385dc9da73af41a54e839d0619da768c02d01b93b3e06880171d9b012405d485d8a86217246ec53d11b93b2e2de85bb04a214b2412c6a71d860d32411c5bf0b7620944114ec986c63b1e1a58eb305f93b163188ec38d1e19ea760c9f5035e293a75fc36306953af633d84d30b8e1a9a75dc31f1d733a4c33a4eb786c63ad61a583011d6719cc758c6e70cb13abe02480d101753ab630d885984ae069a412c5bf0b7613a4275885890472094272882293833a6c4e04eab8c56170c30d81a29d5309740d24ea781c6261a752c14700d93a8e0248ea1802e001a74fc049000d3a761b183009d37140c2694e999d02073a74bc4d3063e3a563508e938dd21992748c62d03993a3e36b862c9d1b1714745c6a309a53a260f4836910693a1e2698e858c5a3a0e36b86a29d0318ac73fc6e90c3539f651281af13d9) (q (ReplayFast.packedGroup 6 0x3c3434a474b89d2210236dc5bf0b721b6a39dc3291489008e2df85bd0b7223dc3c2881b1172136c01189188db71394275883e8c9f3cdc0c7428787ae050a122c0531d4101ee17982450b7216ec46585bf118e0ba40fe8910804309142de85b9119216fc46382f305d23d2c0fe864f1012135c1438f21001201ec453891900421d2a143c5bd0b7223242df88c70c9e202426b8995048a3d2c39d80071e5a1e044de8287021a005c48c42878b7216ec46582e905e609147a581f90b7a23242df88c70c9e202426b873b000e1ec44f1829711220a947968781086a09ac0e385af09760bd417081770fba20a415f855f050e191436d47b1848a16f42dc88c90b7e231c327880909ae27dc25d82f505c2047450681ad1232005c4de817312e205843ee464f848a18f617982ef038114660048006854f05844b842458b7216ec46585bf118e091448842479d2a134a122cecb110207cc0f085bd0b7223242df88c7048a202426b85bb1196091c2888a250b1e29842dd85b90b0a134c14085c6848f16f42dc88c90b7e231c122880909ae2972122c18b0b7216f446485bb119616fc46385af048e229c21984d509ce20dc0c988630a320a9c134855f048a1b7231dc5bd0b7614b2123c5b90b76232c2df88c71e5e16e431d803b0f0200e43a585bd119216ec4658519048d18ee2dc85bd119216ec46585bf118e3d0c440800f00ba062c2de85b9119216ec46584cd09920bd417982ef0c761d2c06e80490c9e1ec404984830556064c43182690c7a03dc741463d82fa18f2327c8810b7216ec46585bf118e01fc488463b8b7216ec46585bf118e244c2dc84c905ea0bbc4318e83048f16e4440800f09860bd4174824701ee1ec40ad804b0c9d09162e5863b0489193e7a68006848f16f42dc88c9086a09a42dd88cb054e16fc46383b504460604440805d031616bc25d82f505c2091c31d85cb0bda17dc32780cb021e0b5c04b816502ee1f72440c18b0b7a16e446485bb119616fc46384cd0992130c17a82e91102135426b88a710123b743a58f4903023d2c0c98863054e057c3d8833f04d2006c01d8781086a03dc089824713fa17da7a6c2f305de00cc0e14f4b8b7216fc46385bb1222232a7a4c5b90b7a23242df88c71102135c40485bb11963d0e28c8f2f9226218a76ec4cd05ea0bcc01c80de9d07046c3c0491383262446273883691030ba417985b90b7e231c2dd88cb09ce20dc0fd8ecb14ba163c530887d8b7616e4437c2990b0921b62698e830691217e17e8f37031920a62de85b9119216ec46582ef05d2143c28c825510c51fd630086f70bed1e9e2e786c48ee7003c12a473b85e60ba40fe804d03f119be4898911064e2462328c55f06621b8c363866e83730bcc17781c1038605a60058ea082c716fc2dd85b9110621f441485b90b7e21f42dd88831e9a16e42de88811e5a1dcc136817f0a6a21b421985bf10fa0ec476e816300ba022404087a70e76088c7a485ed0bde17c42e585cd0b9e18042fc86510d2e05a408841639dba16e42de88810b76220c0b1851910be3cb43b9826d0b7e21f429a886d09aa10cc1d884cd09860bcc174838703fa0be40c5819306621fd433882210372189e2e9862682c716e42de88811e5a1dcc13685bf10fa14d443684d508660ec42dd88830b5e1334261855f09ca1b8c43785cf0cde3b74198816305f20e1a76ec5b91e5a1dcc29a886d0036007c7a1873a82c701742dc85bf10fa16f4440853510da135421983b10b5e09b42af86df0b9a058c0bf85ef0f4e01fc39d8223019d058e02e85b90b7e21f42de88810a6a21b426a84330b76220c0b184e50e760204437482989ce20a248ec0a710e702a427d47cf93de03720b1c5bb0b72220c15584830b7e21f41da8223030216f444085af05ea157c36e86df0b96173430085ef0d2a054c06584b3023a058c04b86fd0f9d14d629a801b0c4b1334264833e8a6b16e42de88810b7e21f42dd8883099a132417982ef0c4a135c3fa88730682071427384e5105221bc0c9830310be14d428c891c90e716e42df887d0b76220c7a685b90b7e21f42de88810c4a135c3fa80390e7600ec3b9803500663d4c7a884cd09860bd41748edd070e0e1418188731e5e20a402f87a702ba3d1602c80069e5f16e42df887d0b7a220426b87f50b760bcc17481fd1e5e064c29a48738b7616e444185bd110221cc28b85bf10fa0bcc174894709ce14d4414819303f93b762dc85bf10fa0ed42de8881086a05fc02e80cf0bda17bc2f885cb0b9a173c30085f90ca21a5c08881690f4e01d400341698b7616e444185af09760bd41708483055612cc0a982d702d204740b987ce8c4b16e42de88810b7e21f42dd8883099a132426182f505de139c272882910de3b743128f4f070e017404080890e761e9c0c0822309060aac7a485ed0b9618040a981551e8a3d2a76ec5b90b7a220426482ef04da3d4c76e87729eb701dc0034625923216e42de888110e610bc2dd88830a2e16bc2af86e30b9e189436f85cd0bde16fc43e84e510de139c41482f305d23d447a481fd031629740dc853503261fd27a4c05d01021cec0c08f489eb30c747abc2ff1eab3ac43314f5384d609b43fa803b0ee53d4611082230fea00e439d4f4f8b7216fc43e85bb11060c0c7a6c4e510dd3d2e08e85b90b7a22042df887d0b76) (ReplayFast.packedGroup 6 0xbcc2c786db07e600b40fd894b052e11b42c343098c02172c36e85b90b7e006c0f688e11e5a1e142dd88f909060aac18285bd11ee10d4136830901ee2194059821f0b5e133426182f305d2157c1c280210db607f40c987dd085e3b2c4a3442f843e02cc26184cd070a008417482f30db607f4005802c87e7277c1b4892a861305f41f943058b7e16e426484bb05ea0bbc170811d02e61f9409188f3060a18d20f6c0b30b7616e42df88f90556120c2de88f70b5e132426184bb05ea0bbc1708517085e07b408e81730fca048c479847708e6158c1e485950df21734344864107e107b62dc85bd0b7e23dc2dd88f90556120c26482f505de1892059c5bb0b7216fc47c82ab090616f447b84c905ea0bbc184811d03da006c05988e10c4b18d4217817d04da03e41f9c1130fea0542059c1ed061216fc2dc80b311e611ac02c80230992130c20085bf0b72132425d82f505de0b840068007002e05dc21287e511d6040c31a41ed8b7e16e4184811d07e607b447043f38b7216f42df88f705e60b8417482ef13061e141368435099a0bd410f80df0ea216ec47c82ab090605f4264851701f218940a885cb0c0617dc2e681130d12007c1f988b905f20d020f6c5b90b7e0bcc17082e905de008c4c18785099a0bd410f80df0ea20c2405988f308d601640f680070d0e1bdc00e8f4d10351bde2dc85bf099a0bcc17a821f01be1d4426488ff00c23c5403d46878b7216fc17982e105d20bbc4c18785099a0bd410f80df0d0e1d420f6c5b90b7e0bcc17082e905de008c4c18785099a0bd410f80df0ea20c2405988f308d607b4343c8b9003e03a448b44278cb20c020f6c4c909860c1c20040b3889212ec17082f5061201640a2813d02ee087c26684c306b60d741c380b303da001a184c5b90b7e132417a82ef0c6a008c2dc85bf05c212ec17a817301fa1f92182c5b90b7e0b8425d802305ea05cc3f284c9020623ac1eb842684d30f5c20041ed8b7e16e40068305061222e447086f71011008e10f89290b7216fc10f82e905e6008c0fe883f03d6268a011c1ed04d2172c34385bb0b7216fc47c8483043e16f447b84cd0992130c17a82ef00460e1c17c830311c2145c21783f30c8303e431ac1170f09008e01181ed0042002c10f8929005b087c2df85b9099a0bd417982e900c201943a8883f01b600b40fd8053000d0aa626684c305e60ba402b8059043b07ec1c283b283db16e42df897d043a07b443280f70c8108762df85b90b7a23dc3ee89bc83db008c005818b04d2172c31a85b90b7e087c0c9883f03da005c36d807b0e96001a0f6c5bb0b7216fc47c82ab043e133417a82f301b61d4402f821d125e07b449081c705511d2e10f84cd098601541c2415580aa001a011c5bf0b7209a42e5862511c2133417982f5043e037c3a8860109920bbc0aa811b0f0a03dc432802306820c0c01080610db623fc0c9801d1035008e2dc85bf05ea0bbc264811b0f0a03dc43284cd05e6087c06f87511172008c3a5819300be20fa0aac5b90b7e133417982f5043e037c3a885bb11f2120c0be84c302aa018403d8387060622e4404c5b90b7e133417982f5043e037c3a884c905de046c481801f0f0918962dc85bf099a0bcc17a821f01be1d4434386010b7623e4241817d0b7a23dc2618517085e1bdc0aa83f300c20be431246f78b7e16e426482f505de03e437b474b8b7216fc26682f305ea087c06f875109920bbc47f801f0def046c3c24625870e01ea134c5bb0b7216fc47c817d043e16f447b84cd09920bd417985f704d221947968785086a09b4088810f003603e406f88e10ea2007400f881b11721bdc0c9883f06820c0c31246f785e60bbc0e242698b7216f42df88f70bee09a4320cf2d0f0909a6134817d086a03dc087462589d600822fcc999132d0ebe2de85bb1dad0ea617a80490e95087e10f83af000e16fc2dc82f505e60b84026804900960ea410b86fd10b61f9404c875100e201bc1d9c6db00410ebe79682f305de003c00481bf1e42008a1d4c5bb0b7216fc47c84c309760ba4170804d0092012c027895d0b860a7c23b8979113a15bc47942a98b7e16e417982e1012e081410b885a843f16e42df8f2d0f0a087c48e85b90b7a16fc47b84cd05ea0bcc06e802d00561f7432089bc843f16e42df8751043e0ea401988b9076612ec00b82e105ea05dc3f2801b1e5a1e1417982ef03820aa410b885b013219044a842a9831616e42df8f2d0f0a05fc02e85bb11f2071c0f9883f055208740f680cf0c6a1bdc2f643a9843e0bcc17781c2843f3cb410f86250045087e2dc85bf0ea2206c10f8f2d0f0a007400085bd11ee09b421a817f00ba005c02383a9019e17bc2e685f90c8204421d4c5b90b7e133426484bb075e0ea401088db07460de419b473b82fe044c06785f90dc217ba320c5bf0b72132425d82ef05c210a413188eb020a058a2e9c5d30c8118fe37f863e82ab0aac0aa466f8e7619bc519832d14751f762df85b90fba135440447dd8b7e16e43ee88b88b9f173c2f8460b8dfe182a41bc05b000d1b5637486d48e97012c37e473b8cde0cbc39d46db8b7e16ec2dc86db0e9623e2414c04f000d202626d881a8fbb135c40347b1803e24623c0c5bb0b7212ec17082f502ee1f9c2de88fb0b5e1334264833712e228ec52289bd117a059c19284b30abe))) (q (ReplayFast.packedGroup 6 0x3e44814029805216ec2dc802f000e0214041855a805f16e42dd802300e601d43008840805b00a42dd85b90b7a23ec01182f5099a132426182e9003600bc26a84d7117a207c03c8337007600e401a87870ea605fc1368435076a00b4067873b0be617d42f8869b0cae1b1c329869d0bf604440a685cd00de16ec2dc82ef05d21eec07c80f711c6219c1818255032602520a6c5bb0b7212ec17082f502ee1f9c2d784c305d224840af816502ce1eec16b814d096500b62dc85bb004616f447d802f09aa22f426b881f00721d4c01d8787006a1334264833700520bd426182e900ba0884016815f0f76017c07b88410326219a016c05d0b7616e42de88fb00de00b43dd851700c2210446581930606219c471851b132d00b617a84c305d200b40ae4221804616e42dd85bd11f600bc26b863d103d046603785bb0b720bd426182ef05d2057c12a87bb01ee219a080c99504aa090c4334079804616ec2dc82210446207c01c8752806301bc2dd85b90b7a23ec26484c305de0ba412a840510ce146c471402f8b7616e417a84bb05c205dc3f38f2d0f0e04044de40298b7616e42de88fb004616bc17a84c909760b8401888bd07621354219811902ee1f9c52289bd02021e1c014802f0ea6207c111826b09fe1b1436386e300f21572080c5bb0b72132425d810080f3107c03c4119804616ec2dc85bd11f600c445e84d505ea133426482f305de03743a981190f621e1a018c4cd09920cfc01185b90b760a1c3a983b5044606042de88fb0b5e0bd426484bb05c2006c019803102ee207c3c387e709ae09ac21a84ff0d8a1b1c2fd810102210a9e364869b0be50a1e17a84cd05e63b42080c10300f310a4477406f8b7616e42de88fb00460bd426484c305de0ba4037815b02be012c080828702361e1c15388bd09aa246400f875300f2001a153c2f502020ba4261806f02be056c0258f21000d0a1e08082e909860bd4037815f02b6012c28c410185d2130c17a806f02be056c025850f0b7616e42de88fb004616bc25d82e11e5a1e1c0bf826d054e006c00b81770fce0ea445e83b109aa18944ca89bd05f2040c080863b0f021074477888307da238c11b828687530a9c2dd85b90b7a23ec01184cd099212ec19b8033075e207c21284d70b0d01be15385bb0b7216f447d806f1e5a1e1c13680050f76143c01185af05ea12ec170801b002e05dc3f383a9117a13543128995137a25c417c80f90206058420e88e311de278c1eb813c8753133426483ad066d0a9e2dc85bb099a13241538341867e22f2153c5b90b763cb43c3810b05f216f447d826d0a1e008c2d784d50c4a26540a5c10d1379042e2dd85b9099a1324038406f8b7216ec26684c9081601bc038c3410cde22f2037c40b0b7216ec2de88fb00461334264806f09aa0cdc45e406f8b7616e42de88fb0ab210d4136801b0f7605f428785af0abe1b9434d85fd022201bc00480070b7616e41d4804b00921f9c15389e280df01bc2dd85b90b7a23ec2ac826d0f7605f4287840b1476265426684c9060a250c19b8a45029622f4191878100a206e2037c5bb0b7215642058a3b02161334261806f12860dc41c388ca80df16ec2dc8009007a001c03780710ab7181c42045598b7616e4240c2f509920bbc240441d8b7616e426484c30802172c471440b8b7216ec28785bd11f6008c2d782f509920bbc17c840b117a107400d862504da120608b8786883b008c2dd85b90b7a23ec26a82f5099a132417982ef023624643c3801f0ea61f3c06f440b8b7216ec3dd84cd09920cfc1d6c5bb0b7216f447d83ad04d609b440f803b0f0d0eb600d83af0a1e16ec2dc85bd11f6008c2d784c9097615643c38435075a135c40f80390ea6088c1da840b0ab6108c477841d11960c0c47180f9132619044c6441d82fa120403080cf0bea17c432b86c70d3a17ec259841d0221102e01183b5044616ec2dc85bd11f610d40be86df0dca1b8434d85ef0bfa033c089806101f2232c18188e2875b16ec2dc85bd11f615643c3843500360ebc0be850f004616bc26484bb132a295c2af80f90dbe1b9447186e10d360c0c34a85fd119604441d68481081618d22acc01b075e05f428785bb0b7216f447d80230b5e00dc01d8753103e088c1da84d714ae291432085590dbe14ac37083030bde232c03080ce8c8316ec2dc84c90976104c31ac42311dd18961d884d508661942303c5bb0b72008c300c4e911951736791815a8b97265451d83e514ad161e5228a57137a10544774517804616ec2dc84e700be1eea239c4c3070d10be37d83098d36181a10fc21f0f6e1eac0978798843f087c3e9812311310c164a189e3028e2652154c0230b7a16e444f84d70ffd087e09481210fc507b617982e903f502ce14281cc80f7068450640238b7e16e426182f505d2087c011815f0f7100b615480068047087c2dc85bf099a0bd417982ef05d20b84011802d01be260c3a887850612008403088ff021a2492016c0b3043e1334261807b02fa16ec2dc85bf11f2120c155801b03da2384182802d02a6087c26682f505e60ba403080650ea220fc06d801703f607f4029800b000d0c2626180b3043e13341c2402d8166087c26684c3005a01ee1c2807a805b0c242dc85bf0b7623e400d81ed11c20c1426484c30a1e1014174800d06be0c3c20180b3043e) (q (ReplayFast.packedGroup 6 0x754024805100aa02b40ae893913be281c2e1829f08ee29540b381c9043d059e0ea804902cd0756055803b004204642dd85b905e60ba41708967009e01641a88353124225642c181fb12f20a7c1d981c983d202be14282210ace20ba01dc0210686046c0248051015a02bc01081190b7616e40b3803b0b8616142c1892f050211240b2c36903d2074a01dc34309860ba401d84cd070a16fc2dd84bb05c20a7c23b81ed039205940ea888d09ce223a0eac34307e6115c10e41658b7e16ec0b241c983da13341a184c3070a16ec0e481d5109615a413541ed8686130c25d84770b7607b41f9821d08ae08820f6c343098612ec23b84cd070a0c1413541d586860fcc142821c82cf00840f640ab8156059c02a805113be008408c85bf0b720ba417084fb140e07fc2e1829f14aa0a140e7862b0dd23ab411f41678042011a0a5c32705f902ae0b381d500a201242df85bb004204642dc84fb03fe02ac0a585c30b0a160c497828108920da448481ce82970d0c26182e9007613341c285bb09760b8414f8477029609ac18283310ace15d444743318b7e16ec46184e711890c164158575106909ae1a184c3097611dc2668385129627a474481e9105604bc3e1414b8686130c25d84770b7e16ec10e814b07e60a1422b8165912a139c44b414b8686130c25d84770b76072c31686d70d4608841a2814b08ae0592110c82d0ad220f210ec369129507561a180210235074e48481cc82cf00841a182f305d2046c02481fa82cb27a44f384511d3627841d789e48043133425d805300b60e8c01085b90b7616142df81d509f5057e3988747013e1c8a010c2f500a6015c37e804d05e6133406d805b000616fc2dc84c3097611dc1d184fb03fe074c0ea838502be059c0108a55140e294c28484d30d421ba430d81a30352066c760402189860ba417a815d02ca008410e84570e5e1d24032871a82cf014c02b805b009a16fc2dc84cd09760e8c27d81d302be130c1c281d503fe11dc17a86fd02ce06a41108a55140e294c0d185091dbd088626182e905ea057411081659256252c4a48165126d0886010821d08ae09ac41d87b500ca22fa10eca4b071e0da445f87ad02461f5a010c9e913b60e3c1b48021117e15d4445416780a6015c02d804d0b7e16e426684bb074613ec0e985bb02be130c1c281d508ee0bd437e82e902ba000c0cd8167043a277c52a8a0713ea087c76081eb0fd615a43f4421d843a08820b3c167126d08762df85bb043a115c13588d511ae139c41d426b81360da43ed421d85e60bbc17482e1149608744fd42219256276c4e5821d871e0da40f5883282cf24ac49c894b1292059622b85091de9057e26684c3070a12ec23b85bf0b7624844b3895912f2115c1b4815e8297115c49585bb099a130c1c189d706ca00842b388c08233052c49885bf0b76133426184bb05e60bbc17482e103f627fc08c8a1d070a046c1b4805113a6170c516847708ae057e46288c309ce20d208cc2f305c20bbc17489ff143228ac08c800300aa016402385c307120d44516830f0a120c840a6c4d31d2a0c6a0a5c04f0092046e26684bb0235046626684bb0232013c024811b8746011a08cca15099a130c17982e91262046450e838306ca07ec5128a150b7e16ec26684c914320cdc19388a51062139c451411980aa011c1748059099a24c45128a150b7616e426482e106a20d4c2c18a2d053e0dc450c8337064e2284452856f1109011e2df85b905e60b8410b84fa808b011c000804482270aec0374111845a036a085c84510ba2142080c33b098e0cf2067c3b70ed902161de848709a101e62db84fe80e30f1406d406f830a057a01ac22d03f500c625a84b9070900a621c84a50772134200dc5b90b7612040388029019e005c01a8053003601bc4cb8007001600c2038c01b00de16ec2dc82f50992130c17484050202057c0424035803600a42dd85b9099a132401a801700e100d603c80351d3e00a2080c0350052012475080cf8036042a01ac01b0012003c01a407985e60ba403c81fb076501e6266801b08e500ee26684c305e60ba410e402d9df2069200dc5bb0b7216f447d8023099a132400d802d09aa135c45e881f1e6a0cfa016c03b003600a426684c9005a004c1888075800e005c19f403b803600a42dd85b9007600b44ca8013000e005c7968075123100ee00d85bb0b7216f447d8023099a132426a84d7117a207c19f83070066001a00dc029012e16ec2dc85bd11f6008c17a84cd0992130c174804900a205743dd817d019e135426b88bd103e0cfc01c801b00f200ec3a98787076a09b421a80cd0be21b1c2fd811301f203dc08c88e310ce0c0c0c983b2819f16ec2dc84c30052012417482f500a2057418287ba810b238c07c87ba80eb052c3c34073809a001a01ac06f0b7616e417a84c909860bbc1748255023600c420288670f0e265c07d88e2805b01bc52e89f70b7616e417782e9020100a6266802d09920cfc01485b90b76133417982f5005a03743a985bd11f6008c45e84d512e224640628942805f0de4027808c805316ec2dc80290f76017426682f305ea00b406e87530b7a23ec01184c905de046c3c3802f05f20d0421a83b50446060426a801f019e0cc42fa86570ce100be2dc85bb05ea0bbc264811b0f0e01bc26684c30672101445e88e3003e) (ReplayFast.packedGroup 6 0x1ee25d802109860bbc170807b03fe13e41a281dd05320a5c23a835d04c612ec17982ef03821324211833088170d8c76943318a7e006c1988a0d137a293c12e8a45071e00ea198c5bd067a157419883b38976130c23a85bd03fa14ec0dc88e4868b0bbc170807b03a202aa0fec3b3142501ee17782e104c601ea0b3c5bd08163bbc0b3407b80423c1c0ef829703b6132425d84230216006c04b85bf0b72133427d83a3004212ec261847506b607f417982ef038201ec1a8851880f701ec1a285bd04d614ec2a1855880f716f42dc851704d601ec40341fd899a132419b830303f9145e29d8543115d07f617982e91dd207f227fc40b115e135c40143ed83220eb62698f310c1d0d161d68a0c837306e47a389e08373115422889de8037006c2dd85b910de06e210ec54f10ed06e600d81b9068907562dd85b911a2234c2b388cc8373084c1f6802103be0a5c2df85b909f607541c4839f0372292c5248a4313b629042848455104906e601081b90976130c23a858709fe087428b44ff804206e42b8421d8b7a08742098a5713c209ac22b853909fe22d426c88168a2f145c4f3458794b603ac4f443ed87da161c1ee4147828e1e922e1ce7f0cb516be4f689e68b0f00842df85b9098612ec10984fb03be0e7c14b84768af73ccc1804571863e199437486750d4215ec13585870ae2134a2c3c4d30a120d34529457b93c6293c22b834c8aeb3a343754573941603ac4e744ff8b7e16f445988f109b62052239c4d7111108de28d84728037006c11b85b90b76161417982e105de0ba427f89fe804716f42dc802311da1354458455d8b7e16f4474853b10e9156e1f3854f11bd156677788108a7f146c52184171365146e209841f1371102e2df840a8a33295c07589e28a2f03ac52c42378036145c2dc85bb0b06161414d85c3139e284411b846901d6282a11bc5b90b76161414d85c3141a160c2248281004216f450381d5037209ac28c8e9b141e14b411b84d30a7e0d4228cc5bf0b721a9c351868f0dae19ec316834d146e073a28bc5b90b76006c2c2895d09ff0a6c2e141ed84d616fc2de81ed0ad21fdc44d84db110d07b62df85bd0b7607b2240c25d135911ce52c841513891076335831e8817203c77788ac84d716f42dc80230fba09ac26c88ba87db132425d8428876303844c043a988d60f7219ec5bd0b72008c47684d710250726319857b0c961bc200dc33d003600842df85b9068a0e7c27d835d03fe0ea423581c905020ec450580e9134d0f5e35284d28763132425d842303aa00840dc83b107da29241eb83f384ba26ca1f6c3d70b7e16f41f6825d1372104c74c81a31dde22b426b88ae87db27140748a5887af0bbc170826306a316fc2de835110f621a426b886a876709744e343b194be3a641d7c1a7075b09744de43a985de0ba41708353853e02aa1a2c2ef05c2098c4ae834512e10d462df85bd0fe21fcc26a87ec868b25944bb85bf0b7a132425d89510852097420f887710ea135c26a802c86833b7c0d2401b80360cf64b08a25004206e450c8a2b05e60b8417782e913fe16fc2de84c9097626b4214826304ba107c19dc87506631fbc26b8876860b132425d82ef05c210a4131810a8553202c40684d5100109ae2de85b90fba2072085c5bd0b72042a08cc41f1379042e08581190a7614e442141198b7216f408581630a7a214a01dcefb034d006e08d801b03fe00ec52a8a0714a6142408c416789aa204208cc1190c3902be5318a59075e28f201dc01b03fe02bc01d81cf0c5a1b5c35184d30a12059c52f40af85e60bbc17482e114c2284c53381c90502073c315862d0dd21b5c30d86a303463a6c0d780af14c9088676f81a682d31aa4269401b823616fc2dc84fb0712006c52a8a53148214240b4821d1d2d087e35084d2843b101c20983dd149905a652a8a530a12281c224803b0232134c28486a10d461ba436b86650c361bac18f81a50a8615ea08cca4f00423b040d98169122900ee17782e1050202aa00dc5bf0b7213ec1c4811b004200ec00d81b90232059c35386a30d1e1b5c33d862d069207340ea85bf0b7a16ec27584e903db23d440c84db116d075601084cd09920cdc776833e82cf16f42dd84d30a1214342828a4914c62964295852d1d960ebc1ef824113f228f40f28363064e3cfa08cc1670b8e01d200dc28100360d3433b867b0dae1a3c35186310231006e2ba856f0035072617782e10155046601081b9023207340f0816709a60aa42dd85090aca284448f87fc82cf07840f481e5128627dc0aec00f0335046626985730ada006a03acf2714bd00ee01084cd099200ec1a4835f043a0d8c51f801100ea0c3a01dca4b14c219d433b86e90dae1994351831b00760c9c51f40af9d9627ea056c011061d02ae131823e8077299c5258e9b063e299420983af14b5008601d8097004204642df85bb0b720bcc17482e10236011c27c804f00b20d441a9858303f60a7c1d980ab015a0814057884709ce2122057c03b0042046404b811b009e16ec023835109f201641a985b90b060bcc17481fb05c20a7c1d980ab015a08141c4823f04ae069c310868f0bd6028c057812f0aea27a2057c5bf0b7621542738856815b07a449740ab815608144118820815716ec50980af139d00ee01081190b7616e417a84c309760ba417080ab0076)))) (q (q (ReplayFast.packedGroup 6 0x8f22b0c013033d0c5e18b855f86920c841af830e8abb0da41a4455b850208fa2a1c1cd0502150a2abc1e51d163a3c1f6c1cd07da0a042ab455984e2098a2abc2410479150e11e8241032114fe1c7831e8a77112416b45398b6a189229ac75f0ec9146e2da855e8a3316d42ab415382fa054a0a8c17d02a1053e0be814e82ff16c42d140cb8302032a087c17f021d145e2d9859489ff195c30444d98d36183226bc64b0bc9134e32585da899b1a3c2f144c98d1e1762261c6c70cfd12ee363863889671b8434644818dc21a22239c6bd0d9d115636b86b6888b1b5c2f044278dd21ab2211c6e90bad0fce37386cc87671b9c35543af8d4e134a1a8c697096509be34a84b282f71a4c259416d8c8609ba0b5c17b02d5044e0bd816c819b060406640838106044a067c49f019d0d162de8444822306240884071831201c2017c011005d0cf60098310860f003c74840df8312037a06ec18901b9056e0c2815a81b7062406d4159830a05620bbc18302ed05ce0c18172822f061c08b43058b76167a181c5bd0ac105d60c1817485eb16e42d642f38b761672177c5bb0b350ba62dd859885c3016c1ae42d78b1a1622143c2d709663c3c32a426b83ca059a11bc64d05ad07b60d781a483ab0d8c17e41c18d7e1bfc31b41a19d2618420b3c3ad0319058e34f84d2828f3af41a6844907ba101c74b411b9eaa0c7208cceb90699042e3738426815f3d5c18d40ab9eaa0bf203dc053018101d6193804787c60bfa019c32705f5008e2f481a68043107c18f401b80f602ac00d8097004216fc2dc84c9098612ec17982ef05c207040e1826308523b2c005823b047e0f741ec8007032600ac0198405061e033c02384fb10fa0a5c23b8379015e16bc01180751419008e25d84c90852025c17a82e102ee0bbc13185bd0b72042c0b18023068a14f418a88ba82170ba417a84c302b616f4085833d0a9e14e42fc89e5028e251a085c53b0a861f8404d874e815f12ec264842905de0b8413181670b5e16f42dc80af11ba058a057c5390a8621c2055c0af0156006c04b807b099212ec0d0811a815f02ac00d809702360c1c17080ab05de0ba41a940ab823202bc5068a1109f221f4055810a815f01ec78f801b012e04641818a671492297c27c81ff004216f42dd82f5015609ac11b838f14a60d6418286fd06a207443fc823f03da095c0d386230c961aa4057828703aa135c2b48804815f01ec1e483270ff602ba1a8c26b00f63c7c53383c90b76247c0d186230c961aa426985050aca02bc1938804867b1f3404d87388607046419e807580f63c7c53081ff00ea1a84374861b075d02ae17782e101560c0a19ec2e105de0cf4055c29701550cf603d8f1f023213e4181810a8663153c2a442878faa026c3a142378b7e08dc14384db09ae22a2143c5bf0b7a236426c88aa821709ac26484bb05de0b842148263050e042a181c07b0042133426484c309760cdc21483dd07b211dc1818358823304641988a10867706cc0d24331823216fc2dc84c9097613ec52f842914920e2403d8f1f14ce006c1e4809709760f741ec80cf07be3bc418d86630cca1b9c37486590d42134c28282ff015d0c16235835c82330464182430780f616ec2dc84690b05068621483a8823316fc2dc84fb02320682154c6bd0db1068650283890342107c4d341a190fa284c2848e97140904662df85b909f6068408c421d8d7a1bb208cca4510fa29841c480750d421ba43328119063d068617a801b012e00840ef82970dfa0bbc170821d04c6068413582878a860d420d0c07b080e0f6400d8097004216f426684c9066e0c1c0038287034214e429e853483430aa40d087cd01321ce2154c7bf01321ca210ec4bb099210a42de82ef05c20cf4131821d034214ec40842378b7e16f4154421d8b7e16f419d41d58b7a11cc3fb41b9835218720b3c5bf0b76233c46884e7107101ee26484bb084601ec524816700362844515820505e60b8404b8217008e297c1c482370b7e16f44278851063e135c779416780f6292411b807b1492132425d842302ce21f4533801b0042130c25d82ef05c2098c0dc84f903aa0e3c529835d08ea07f614b823e83ab16ec2dc84c30976234c46881d50ad211d414b88928373271400d809709760bd417081770042077c3e4829702c2279a0b3c87d14ce296426484bb0846006c04b80210b7e16e417a84cd098607fc0ed81df09f60a5c1d184750dfa279c1ad84550ff21f7c04c874c821716f40b384fe80f701ec26484bb08460bbc1708263047e0bcc170801b012e085c085853f0b7a0a040dc8ecb03fa08141988a25043a289a0fec4c90986100c2de82f305de0ba41708a0d1416283c2ad898083730bcc170801b012e085c0858047071216fc2dd81b903fa006c1a283b3063e3a4c31543b3866228044f581e503990cc6102848083730bcc17481f880f701ec27c887d099212ec21182ef05c2098c29f8021047e16fc2dd84c309760a5c0e8847506ba06e40fec82710ea139c43c41b98976130c23a85b903fa0ecc0dc88e680f70bbc170826305ea006c04b802103be0a5c17984cd00f6076c0f980db1e0e3b2c26484bb0846042c17a801b012e1bf426484bb084616f42dd83f302c60cc429c851b10fe292c2c78a4687e715cc12e89b901d6267a1a2c3f314090cc639b80990f95) (q (ReplayFast.packedGroup 6 0xe241978aa11d5e2c8a1e5c36307960bea227c3af0cd63a2c77582d70b0e081422785a308260c740758bc5064e2efa2d1cbc117c6114c75f444f9d163bac10f86d5075e197c33582d70b0e08142d1844f063a181c19380e51729168e1028413089f18245f142d785ae161a225c0e517350b5e0568201040a3a2c7478eeb08aa03ac2ca82d70e6203944f78b0685af3a2c7478eeb08aa165410f8e7f015a0ebc075866b00261cec187835f06920d2c224844f08960b5c0f081e7033606a42d18bc112ae2f144a98413063a0e2c19582590349168e00980e50b451cee00983210e6e2bec7918bc08e7309742a5473788260c7227ac013071213d41a4834d06be1124189858b0b060a04159848f039a0c140f08529033d1cc60098f1c8c130d8c304472f865e07522ecc19f047a07842ec472984f2070a38dc25104750f0e00983c3046608bc0cd45a38b46001c0288af48e03003c74f46ff87de3a7237ec1e900d5190e321867c8df3008467b46f796fe27bc5ff46f197de27bc5ba46ed891e0c12375c0e71a551ba669586e781ce331a372cc4301c2331204ac0e11539024604a800301211b8e2c5858305660c12370c2b906091b7e67d80e118f51b761a686db88920f6a362c3fb07b51af619481d48d6f0c9c0ea46ab871e0e4a338ccf701c231da2e2c5c50c25157e6b680e71a29130e0718c4a8727157c18d40ad87263a2c77580ad06c60d2c22483af0cbe1af21c9c5570ce202b46d88363075e197c0a58dba825f0c94206831c815b1aac10f8e7f075e19ac2ab812f015a36843508bcd0726005c6628abf04ba06940d98da687273a2c7478eeb08aa16545a183af0cd61a845e68049043e39fc0038da700122afc62181b301c60e4c0d2441181c6310a056c6ab0aae02b410f86d5084e39fc1d7866b08221a84261825d174a005c6668a9d065a06cc26ec31d0a7a138a261c66b034a137400b86b70366130c54e44dd97a62e94261c41f0d8a0c72208cdb3082209746634411834a069c0d982051582005c5e740ad8d56058c1f9821f084e39fc1d7866b1d1611547758e8f0aae16542088f1f06861a8426180ad15ee2d2426e81a504ae08ec12086db07be0ff42f78b4a8db70f6c18584490bfb0d7c1a544dd925a06a40d98a6d001a010c020830f0622110c06b848d00621342056c01113de02b4188895b17a60df424683df07ea0ff4268869d17aa169c2a785830b1a147a261c32109860c744f7840717a60f641ee83df07fa11245ea84dd0695130e190831d080e0f641ee83df07fa11245a5834b09ba2d22208c6ab1d163a3c77584550b2a087c73f8557168a36cc2088011198e09740d281a7035206cc1028ac10bfa2f3a208c9f11e3e331c12e81a5034e06cc0ff820515822f3c19a83331d5e1a741d0842907b904be355821f1cfe0ebc3358e8b08aa3bac74785570ce236946d88595168e04bc36d841115860cb46dd4411802e130a097c5570d5619c46d88e8b1d1e10442d189ef1a5a2f44102838f1dea39f409780a28db70c7420f8cca8db30d8c36bce8b075e3bac32f86cf86961b3622486bc8d8f101c18e46c589b6152235ec3db07be0c02261cbd10986332a35bcc4b01c23332355c5570d551ab623683da8d5733040708c3e8d530734140823c8d4f2ecc0708b9a8d4b2e9c0708b908d47335c0708c548d430e3c77a8689063d1a7e1a68689880e1a22277c4ef0b091a7622d846309a11a6e21c83d889df163427d84fd09dd1a5e1fe85328d2b33540708c528d27123c1ed468f87f20f6a346c3fd07b11a2622483dc8d0f2d641028b028cff3a2c1d78eeb0cbe182233dc3d1060119de069808a8ce3155c2e3441d875e0e3c20e466f8cd60c72332c0e9198d196607483e31a0d195e0748cf28cab0394329c0e91831194609e818502ae1342326c0e51519192e27884ed03ce145a324c4d70cc1190e2e481ca8c8306b40c6463d81d2335a0e0c1c1040d13660748cc48987081412e81a684433a2c7478221039d0e4e12b8f291a5105ae144816b09b2192212dc205034d096612d8259050d0d461c984c306a118ee123831c8c730f7c189463786c621b231ac44905ad18ce0d9861c8c5b07942a146259d16081474781ca8c47039461442218442186e140860f84ae08fa306c2810471182618083d10695181e794829b04ae152c2d080e50b1611241a5836318f118065bb89ef17e116560f4836905ae11241a542c3840a072a0bfc5490a8a16c4161859502fd17f606880408bf70cb418e42d7839a13cc14082d68bf3004c0f084e90beb06a40cd44e986be13a4187832109c117ce009835f06260c3c1ef832109b917c61978ab28bdf153c29145eb871e3aec1a445e9851e08f22f2c251033d17867138d6506c6114c76945bd8826389c2f083af0cbe3b0c2de45e3878203722f0c36906c62ddc2d18e268bb703a465c45d9850207321bfc37f0625175e16781768b9b031403545bf83ca16fa2e5c2410a61171e07280e9182516fe0da818c8b7b0f2c18045bb889216222dcc0e9199916be770818c8b5b197422a84f28b47012c76c459f8a9e167610f86d50a91166e0748cac8b330abc0fd45958d321c022c3c0e501d230522b9c58d09fa13b22b8c2510ac915a6009831287970f2c1a544e583d20da427944dd8a9e147c27284dc8acf039461f45658536) (ReplayFast.packedGroup 6 0x692226cb0d01c22c820d8c345040a3a2c77583af0cbe07fc19e8e8b1dd63a3c22a8595043e1b5421381e7015a0b5c0d88007089a01245b8854f08f21252226c0ad1d163bac747821f0daa109c5f58be30a9e113424ac4950892116c1a683050712161427d828109fa073426f81e10be912562c186ed07b511e62d085450a8e101c12b83dd0b0208fa226c5a10b462eaa1a2ce8b1dd63a3c22a8595075e197c0f380ad068a003c005839396a61cbc53743459d163bac74784550b2a087c36a83af0cbe07fc0f380ad072609fc1b1863706960e2422483450b420f741ed840707be151417d854f064e377a13fc3af0cd609fc0038b5300922f5a204cd3901ce33521c9ce8b1d1e06c213fc6a11ba1094e0b78253040a09fa1c5c251047909fe0f380ad1d160ebc7478eeb08aa197c2ca827f001e002c5bb8b6f0d7a29e213fce8b1d1e3bac22a8595075e197c0f3827e868b13ec2b9858284ff09fc19ec3630d9d09fe5b78e9f17d1094e0ff816f03ce094a100c3af0cbe37546ee8b570c6e0e3c1c4820117b50966262838084a737546ee8637071e3a2c1d7838917b63a3c77584550cbe16545ab82019d5e1af456641e78402079c204420183ce02b400982011d16113474784f70396073c0f0828109d2067a100c25107fa0cf4009819d0a6209fc1a241e783fe02b400d801305f2071c74583af043e058c7478eeb08aa19ac73f84270daa0fcc2ca84f5089a081410084ef03c2079c0cd819f035208cc12084fb0b4216a412983930bf20d241a58449092a0f7420385450a9616d42aa85530a9e176418e838b065a14e4276847904b2246c4b98eaf12890e4e300854909ce16041c981a507b60e2c1c683df0a4614942da85510b2209644b689ef128113be0ff844d015a3a2c7758e8f09ea115410f8e7f039a0a0427785a90a4206a42a445d98bb209e41298b7917e63abc76680d303851766009819f045617640fd8b790b2e1a5a2ecc013033e08ac0fb89ef17e6258c1fe82f704fe14c22a4c60f034914862d080ad1d163a3c1028eeb08aa165410f86d503fe006c009818b038e066c0ce82b504a6152429085d90d0e00d405d8051167a038c4f945d98bb2168c4f78bb48bc305cc06045d993de2fca2a4c6010b46152459445bd81c62c522d1c41f0e711526009819b03ea067415a89ef12de092417b44e7970e27bc603444d815a3a2c7758e8f09ea11542ca816307e6087c21383af0cd6004c2d181e10336067c0d48233048213ec129844d0a92153c1e184e709bd168e0568e8b1dd63a3c27a84550b2a0ebc3358013039a0a04277844d0a4215241fe82530a6615f41ed45499bbe2d6435589ef17b914860b183f3043e109c74584551d1e02b42f986351da5094e1fe8253067a0f6c1a2857d0a5511366ee8b570d5627bc5ed4419856a089417b416f883205bc22683af0cbe378c6e983630296376a274c58b0b0a1224370416f815a004c226816f0a4207840f4819b033e06a413c8e8b075e087c7478eeb0cd6109c0e782811bb61aac00d84f51bc628245aa8bd909d201241a584490b12162c15c84f70b5202ec06982f68a4305bc742444f8a9e138a226c587083305bc11043cb8a5216221e1c54f0a4106e60dc83ca8467004c1e18233061e103e1df8f18881306e405680130797066c0f08e8486c307a4742432b87c6317218bc2cd047d0b5e12685e8850f0aa430f41b184a217620bfcbbf065229f20b7c1ff015a05bc0bf8e8b075e3a3c77584550cd6197c2ca81b1062e0a1c102836107120b5c19581d50e022db21b0c6370df10c5e71b83170c6e0e3c5ff41b1875e197c0ff8e5116ea389431b838903610cae193832d16da3abc56f4317875e197c71b8b7f062e18dc1c48eae862f38dc35e8aec85af2ffc35b8be6850f0ebc32f8dd30d6e378a0d8cddb040a2fbc757872f15c505fe16b80ad002605bc2b18e8b075e3a3c77584550cd616541b086ab03620c5c1c6838b063a0c84187835f050e1bdc19589ef1d163bac1a5821f0daa115459c893b127e05fa143ce8b1dd60d2c10f86d508aa2ffc5e1896b12d20cac0bfc44d02fe1a642a784d50df6192a0d8c0ad00263a2c77583af0cd61aac20684190796080c100839307160c5437b828702c60fcc10f84271d163bac74780ad13de102449d893f048209440d88b80850f058c1f9821f084e3a2c7758e8f015a25ac4b484090482094460081b18a9e17cc2718521069606c42c98479050d102600985d887972d544f78bd886c33a2c7478eeb08aa16546ed82050de10b5e0b782d686a30e3c1a442d7815a3a2c7478eeb08aa165400982d7040a3c747918afe85af3c8c5aa416f85ae161c10281ff1d160ebc7478eeb08aa19ac2ca844f02de0d440758361063a0c7c1c483cb064e0cb459a8eaf15610f2e59d8d591d5e0d9e1948ab686c30ebc32f85e1166e355431b83891d5e1cbc55943519d163bac2098409081e17841e5845306960d341b3836306c228bc518835087970ebc32f8e8b1dd62cdc6aa863707960cbc1c48eaf156505be7458e8f1dd611542ca83af0cd602b402885a30a920c7c1c480c102de1594794824904c515267458e8f1dd611542ca85a3043e1b5405685bd0aca3ca412882570a92153c0728c868b7b087c36a8e8b1dd6181a2d1c413082e16f467983af0cbe3a2c77586370796))) (q (q (ReplayFast.packedGroup 6 0x54e0c4818505ce133c26282f1070202440fc814f83120614007808c822709440ce410394a2063207cc329035a217a00ec3290039032e2c78505018f0d84279401d899606240c18185098a061c00187ef0fda003c004801d0e2e1c2c39080c701f203dc39e8735080a149c294850f0e861d1413684350556120c0658269027a1d04091815313aa241c4e486030fe23c340da851a819706240c18721030e1c2c0c2871705da0b9c17882df0e7e040c4d08905135e09fc3f840c792f600740c481830e42061c07e870a803b1fb40078009037e031c480801d05da0bc40c180cb038a1ef2065c1bf018e03f44bd40c7830606140c387590ec2047c0c381850eb206fc3f78003030625fc09e80cb08fe031a065c18703061d843bb82690ef2041c4bd40c78306061400187ed037e25fc09e80c708da003c17682e7098a061c065850f04aa0bbc3b7851d0ef5032e0df8187030a1d640a786050b9e180c24085ff0c16031c1e4897f03061d8400183f1095e12c40bd811305aa032a0bdc183030a04f4235898f02760a0422481870ec2026404d8f030e9e2612063c003030a060c3f681bf12fe04ec09e81870ec21d643f78989099612f40c484c5132210043bb847f07c6053c18486fb02f611c43b380c70132026c4c2876b0eea07441a7809082f7158c2bf877b02f30aac28b40c7837e061c0c287590fde1fb426584c508021ddc23f814f1e0a26444c483e10006060c4bf813b050204f4224876111fa0024480817908de266c28687670132031c0e4849b02f51d9e0c18003037e00040c4894d073e02e20dfc7ed0f1e003c00482ed05e203844d08905037e0bb417382f105be061c3b3827f836a09fa3c7c7ed00121fbc3c7890f021a26ba3c7c0ed0fda003c00487f5003a060c0c2878f01fa24123fac7f505da061417887f1037e1e6a3fac90b021a26823f9c0e112451fc607c80f70c9d09a626584c504d11fbe00887ed92460384493428f851e161205fc32f0a9e0bfc3f284e2817b02f400280be8fd704ec245806e8fd300f402183c502210ab611d82ad047d1f9e17582e304e207ec0cb417584460ed403c417182ea05c411f4175859e1db40ba84a307b907d60fa81f705ed1f9632f86ae8fc70e7c1ac45d58baa00923e7c48905e51b8617985328b0307cc0ed81dd0dc21f3a250c4a10b020bd23f0c2cd058a17623e4c01300b61f240cf819b03ba0ab43e947df85a20bd23eec2cb05e90e4e009831306b60e4c21f849f090a0ee42684785893a1e123edc36505f91f3e00781f302ba1eec3e7819e8a8f151c28b47d583fe076a3e7c2ad0f9d1f4e2f981db058e1f3e11382f68f9b124c03747cb892201ba3e4c19f04f2066a0dec00b037a06723dfc32f05f91eee0f9800f02ba09e40cf47b987ba0f6c3dbc43708511ed606280248f63066c15a819c8f57016c1ac47a586520bf23ccc74d09c51e1e23483dc8f0b10e4042478184e61d4a3b6c2cf0ecb12a40bb475f859205da3a9c22b055e0bda3a8c3ef05fd1d3e0c18185052e04ea3a6c66b0d5d1d2e21b8749894a134239dc46906b51ce616484a3026e05ca398ce7f1d260c7429e81a48df30aec0ad46f788760c0a378c23501bd15ce0d984e30ae60692376c46907b51b8602681db058e077220cc487091a0f6a06ec093011a08b406e401b80361062328c01b0ca11a7600d869c810b006c0424029803600a2280c01b0a01134600d84d085ef006c17b46db86be1b561c483588da317140c846cf8cbe1b4235ec2410b81193e32782fe8d6f0e2418d46a180220e0234cc46d02791a5e0f48ec48d0f026c04c85528c97034401f4643853a077231bc1b3034518d6009819a8c5f14240b4402d883e0974016461f8a120eba307c057028518260ad80908c0f1414769460183ca0d8c42f414d864e05322fcc45509e117d600b8f1c8be7016c0ee45d980b6077a2dac04f06f20d622d7c38f09cd05760f9815c8b470fcc0b14595835e068a2c8c243031d160e0f18f1a8ae73bf4358455584ae090411d45538c860d220e7cf3d05f907260e481ce8aa3087431743318a060cc22a5c50707c60f522a4c5af039906560ca823c8a8f1bd40bd45459e660bfa29cc54705520f5a290c057053a077a27ec29703bd13d60438f5a89df3ce40c644ed843e109c27144e79dfe0d2226fc33f061d137609c800682cf078c0b340ab864e02aa26acf55063502ae055831a892b09dc1814479890a11da1c9c013061d0d8622a8e8a85f708a406f427f937a26ec17b422181d603945c6420187be1b6a0dcc205037104a61a5812900d9079e20381b187be0f620b7c16f015a079c0d88201001e002c1108e8b075e087c7478eeb08aa19ac32f8e7f084e165423c8392844302b4005800f03ce08841b18e8b075e3a3c77584550cbe165417e8a7906522dda110c36116dd08060d8816f04023a2c74781cf04420a047458eeb1d1e11542ca821f0daa0ebc32f81e704fe0d8c1a584490b1616242d0858d09da0f741ed840707be151426a82fa868b11b41ee4201840206c41104201836205bc0f38dd506c63a2c7478eeb08aa073c1a585950502112410084f70b15094e2d48262836305bc0f380ad04a63a2c1d7821f1d1e3bac22a866b0cbe39fc2138595068a06c4007800b08f311e41b1872f05fa0c9c53a447994e62dac0d9832d09ba) (ReplayFast.packedGroup 6 0x26720b0c2ed03060b9c17882df129a26044cd897b12fe081414281610f8d044e17c815306ba1a4c44e408783f201dc17c808709960bb426282f1113a227c1ed84050386044a328c11f099612f40c182e7099e0b7c328489f85f2054c26584bd05ce0b7c2358469053e08f412887a8913b227444d897a913b226c07289b6913703a4070899083f30b9c17881f88ca3194414f48998456070a0aac01702a90b2e165829e912f09442984895864e3d62248c3651d690b261648490912710f408b489188d60f6a349c3dd07b610dc252842885d30ba4182845b0d251ea621488088def0c0c37b87a888870ba43e786c505e509ee13d823a887b10f422183d8891f10dc24784d08de7012c027847688a7114c72b84571ac5114e22984511ad5124e1668492896712cc379488f858a098a446c22909f5222e11481da911301340f981d6856f07bc0dd819a838b09440e2406f856e01ba443c2b70f95205e0d9832d00590846138881b102e3c1a105c21104152216009819c869f121c1a784768e9f016c0ed419984a206622acc23f0ab208f2242c58f1a610f96242874f08050cae1958dd31bae0f9c629432b87ca0cac62c43e587de0f946f248839e2e11d2440cf1909f521fe09d8491859e08fa0adc49102b521f614b805703ad21ee148829905e921e60008251047607160e2823c87770f64000878481bb02341dd80a901b91e163c2831090ef0d941a5478586261e141ed468b87c61a2a3e9c1ad0c821f4c0d1484380b2210a020c00901a2005c0204875870e0d5a420c1af09dd16060268580907b20f4335865f108120f630a86211079105e77e883c850f105c143483f848220fc298485f90be14342858e2090e335fc28588648b9715342e5486f86be0d5a436c1f3033d21ae22b834a90d314cc295886784fa1bda432cd710a1235ca431cdbf0a12370242fce170a12386242ec2430bdd216e0f281ca8d170fbc63444ff89fe1a2a41ec1af1079215e2fc830090ab142c0b7407b8e7201ea086c32d021a06cc0134119871e046429f448189020fc235bc6b71d9d214e0f481cc8c931924036485183d63cea427c37103d601b22cac1e91d49040e0d781030b2921160f58f1a857721140b1415982b20ac415d81dc8aeb15d440c484787ca211a117c22f1e31212e1b8814a909307ac5a8484787c631b20cbc1c3032d2116758814a908711bc1ae44d58652135236ac35f0daa0c6a420c31b0db6052a41fc54d09c520f60c687d30b29135626a87a4907706bc2c8430d866a0c3241cc3290ea120d630b8590822b045401e45f98bf21972418c329015d124e11482f6888f0b4c0b9441587ca0c9c17f8f55082a0c7208ac115022e111c020408b8116023c249815a8897112c5ff46cf8d9e148a417c2b503b9178e04585e3012520b65cb80e117591c2e799870a905706140c4808a904f2ee40708ba090470f6c1ee881f886e1012302c58f0c09207614582b50be5206e14c81dc9033163c2bc41d184aa0a640e8420b84160bda40bc2cd00351d2e3a58760902b03845d8481181c22ed23b5c4c7085104d609a881086eb0dd43b5481386520c72408c2b102b51d2622b8ed288030d742008748901f12d425b8404901b1304263840490170b4c0bb480987b20f742428404900f253c402c0e11299200e5c780e1174920060f082810be51ffe0758bba8ffb0ca417f47fb835e0a1e12e81a5050e0cc23fcc97507de25323e8c7d106b51fde193831c8feb013c1ca837506b11fc619387ef85fe3d5439b47e786523d623eac29904791f4e0f087d48e7711a439d87d1837e0d723d4c44107b11e5e0748bb48f1f0a5c11e478d81ce2ea2275c3d702d215ec23986170a4a13ac0c8478181d22eba3bdc3630cfd0f3e1e782fe8ef311442054777864e15123bac4511d6d193e0d783270c9d1dbe0f286d08ed70dec2684767975a039c5e04761976203845cc4759864e2ffa3a7c4b708e91d2e072874581d22e2a3a1c4550cb91d064a780e712a91cfe0748bb88ca3012c328433780160cda39ec05b0fa50e4e1c983588787140c1e145ef8a0617ba39ac3b70d411cc613987e682f3120c0bc41c9809e072213ac275022d1c860f481ca8c1f0a5c30744fd80ae13f221ac2cf08691bc602b874e878f0f1c378464380ae190a250c2cb0941020e24880828e2f1cc4271470b865e0bfa37dc05b06b51be624782f28d430ee4187464b883e0c72112c225042d191610d80788c170dcc18783b906b117de78585f68c0b058c301c3f30a4917fe027835a83bf014c0ef45cf873e0d72294c2f105be085a293c3fd07b512ce3228288823f060c0c2813f023e2674070897e866f06140c4802f0996133c0c38017066e192a08fc4b30262047a28dcf0b07e112ce08f8183030a12cc093878c896704b408fc11f024a060c0c2812b0f2d08de11b863f04bd108613784b30841047e0c187d1030a047c3d444b181c603ac62444af8916056a24dc48b0df10a36146823c83030c9c31d406782fa06040334435895205ca116c22d01bd077e10981de88030d6c1db835c87c3093411e430d801a0c321bfc0910116121c3504361884e1842177c2970be50b5612885328413083c10482f684ff00441bf4269847a0746138823e83930de41ab41c5858a067c3c0819c837f0edc20c83dd0e960f6a0bdc0091d45)) (q (ReplayFast.packedGroup 6 0x4ee25e84c50de609043f6835d089200740f181910c2a3b0c43b88a282733b8c161412381c20072090c2810306061409d825881ef047c25e8183030a131423a81d308e1007600e897b01c61e2a00ec01d06be01dc00f89b5031206140488369124d007600e89b500ef07e412c401d80ee0b9c4d58343003e132c25e82ed099e048400e882b0092253c07b83490cea3a4c73f89a513620e8c4e18303063e081412d853d1099007602e8011003a26c2090c01f0a5213e40c48183009202e4000882a80ef01dc17389ab0686007c0c48183030a04e41bf85690f861e7409080bd03fe072c3188ec306961124091811f05362672090c13906860b9c00f837f0ad206143ce81830f8626ac1c48ec50502048438c899c8ad3133c262838486ff04e44a7834305ce007c4d5818903060bc416f89a5042e081439586870f8104e649382e703d226aa03bc34305ce007c4d58077137e060c0c288a102721944493813d000617141738343114204e408f8193129e0a044d580f71d8904e61738343114226ac00f84bd030606142628449069619cc33e85dd0b9204e409d871900061bcc4a7892706fe078c0e5806b0d0e02743e180cf0f890dfe03b8569137d04e6450801f13560a0409c837f039917160f185698bca26821bfc189030a133c0f4837f124d0b9e378825881ef0e3c4d8409b809a206a03bc2ed03120614173850f01ee026c4938077060e095203bc09b124e143c07b856900ee012c12c456985da0b9c3b940778312061403b882b0e1e26ba202c2810da1026e04d894f04b2064c38c844905021bc444e89ab0e5a05944da43838f22017c3e141f986ba227204dc0970a1e132c25e84cf098a0bc416f89a503f2100c4d882590de20d744d5801f042e26d41d1855b071e026c1a4435d8306061438a41f98a1e0bb407b82e704aa25ec1c1856913620d7c20283e7136e0f6c1ec8449080e07e41ae89b4880b26c44bd8097097a0614267818706ba26d41d1838f0f6603b43c1438392f60d744d783ef00ba061426784c5030e26d41c183650f5e03b43be40f78b8a26bc07b840506e2249a202c5c501ee1dc43a089af0a1e132c0c284c5030e013c4bd84050e661c7a3b8c9af06c626d207bc7410b8a143c26584cf098a1dc44bd8405070203da38fc9a104861c7a3c5c6f113391dc628784cb098a1714202835d92f60d74448889c81ef06140c388610f5e03dc3be47418b8a26bc1f7897a803b249c4d78009003a2412399c189030a003c18380768e33060c0c287188e5b11ac0c945c58e5a0964493823d050225ec17382f10de226ac2e289a1002607ec0cf45c58b06078c2e2472d92f606240c2802f00220d74392c6f1003e3c4238fc7a301da1dc238cc05102751c56235805902791c3e017801e8e13039c4ea46698532077a30dc299047d0cc60d6818e8327060c0c28192855319a415483308b5f0794063414f829e39f20afc1890306061404d815f0b5e208402f879e8b5f026404e87d68ab719d433e8e7f0763172419cc25b0c3639f200ec4cb099e007203bc189030a20ac03b808c803b0ce400e4347897a131402b883708ed07e61c7853f1d720d1a0e9c0590275027e1b481e90195026e0c4818303a6026c0fc80650e3a027c39541f98312060c0c28715013e1c4a04dc183030a018c04d80610f11074e0e980610e1d074e0c481850e5a019438c419380a204f200fc89d076214d4453801f05da0b7c131401f876214d40fc801f000a000c0f084cb097a06242678187047608fc214819304a20a041ee803d1012112419f830f0f8e0d7c0e943b1803e001400188a11e3a0ec229ac29b08da047a1d8c4bd099e0e8c16f822509960bc4214855907ba128444043378586053e740825a803f007c4d282ed05ce0bc416f83b0803f007c4d880e1131502de45289aa803f02dc0a7801f002e041417682df04c60cdc2ad844903f2078417382f10b5e074a19bc9ab121a288c40b8a28829f060c0c28336816f007c0c48183016e13e405c401f803e041645189b4803f07e417382f10b5e07e416f8225097a133c1d1801f020a07840a7844903a60a043a08183030a04ea0a7c183030a04f43a0410583c206240c18187020a0e3c5018205029e1c7c38480fd1361053e16186311d8608141c78183030a026c3c5853506960d7c030814f126914d62248183030a049c09e89d8820b07840c181850a6a1c3c3928ec50aa60a04102812502091c9617382f10b5d1c3e0c181850f4202643c9453583c206240c1818505ce0bc439987250e32081429a85af86be053c0fd45358306061476282810242041609d89cc803f12f426783a305be08940fc82ed05ce0bc450d89ff142e257c00f8a17071e06240c3870f03061c9407e89aa803f060c17382f1030e14d40fd838f031206140c3800f011a0d7c2d785eb06920c8400f8675121a39fc02281a9135604140d248a7931e038c4ee48a1897a0b9c26282df114122960708984914703844c748a1853e11dc08f47c78f8e2612081c2050205227e25e8183030a131409e813b053a11c219bc13d04b30d744bd80e712fd058627b858482a7039c071897a8227133c12c408781d224f203bc2f905be01dc0fc8153010e0cdc1128113113a0be40a9846b08d20cdc16f82e7053e0bb41788161130e1f1e07189d082c305841aec0e101c6) (ReplayFast.packedGroup 6 0x63a14ec2051d560b0a05dc0b9088e02ea058c0030411020e02b8083053a1484003814301620b4c3b243e7835a06d462d426798361d04612410f821e307c1f78cf6821f0f9c1f18c1881f703ec13383f10bee043a3a0c413183d1cf60758c368b63039471c45a58b62169239dc64b0cd6187a1bfca9306fe2a1a173c2cf01010b7e17382df1c291cde2bf87ce8da700a418745ef848617bc0d788350da51cce1b980868e5b0c9c3a8472b835e173a393c0010006127c25180c08e4b14340b1472380b2118425c84b510e91c7e23084b9096a0f7425288748e3b1c6c24a88968e330154091468787f2021a2d1c5030b4617ba24dc68704750236046849b011d15be1fe801103a50ee61dc83c5017112b6193856f0fed02d625680b51015075632d81d48e2b11ac0af40f7809e03da21fc38f087d1c4e07489a88e2308f411d828104ae053a387c505075d1c3624e84768cef012433b47098e0e39dc2848e748e0f14342858e7a8e0b1c14722850d1c711c1628285071c791c0e0748ce48de732040708d008de330bc0708cb08db7039c67546d581d2039460846d181ce03ac681469d81d6038c0738c1e8d3732cc34cc0e11861006e124801a8d2f131c784468b809e048a343c2c5033e067413981048cdf140c05645f38a060eba279c37103d213ca2bac38f063512a6282857487530a64158c23d0be608fa09ec46b06f20dcc1bb805907ea021c09e84a9075104f60a1813d05621f32328c3710f4913b6281854f09d917ce13885d90be61f8400d46438642009a2f8cd61009e2cda1b3c5f1064e0d9a2f8c5f11ac9184e4098f550f4917961b8857a8bbb016c09145cf9e72063a2e2c3dd07b211241ef8eb68b8304f43af81408b0316041d74147871e051a2c0c66b0cbe0c742b7c40703620bfa2b4c1e91d0d154e203811a8a7b0e3c055408380ae1ab42368643053a020c0a0453586c60aea294c66b0cbe0c6c36d82fc8a030c9c2804523843e0aec74986d48a030cbc57140d581aa023227cc58f078513a62d1852282370c9c08d814a89a30cb433744cf864e046c42544cb86d2032a262c23d04d2006a25ec0571e52054c3c74493852a162c168823e891f00140008092887307a40c886150c263b0c7478455084a0d2a153c439010d08b60ba82a70459007600e871a890308d4446426f84de2cbc0f48d26805f0f04017422d876a08b223ac3b71e2510fe2868451104910be1fa8086884b07a4272856f039903de1bc80f68803142c12387368777069c74081ca83070ff40c143938772021a1c1cc3f0366312a1bfc1af15110dd60d68a8286bb07942a94349887e1a6a1a3cc1301d2312217bc1e916110bc6217815085db03ac61642e78d1637d41f38c6285bf211c6fc426f83d607945994259890209ba116c223019908460f181908417128c25483dc84130ff40e941f990e2143443241d383a60f620d1cefb034502fe0d980be838b03a4661401d803a07120fac01d10f1074e00e8784837f00742494189803a082a0c3c01d091d061600e8400830700741dd415f803a1f420a9c01d042104ee00e85808247007439d4121803a0dd208fc01d03e9044e00e8208822300740df4107803a1cf2082c01d0ea503f600e87c881ef00741c9401b803a006a06dc01d0d39021600e80848053007401440b7803a1402043c01d09a1020600e82f680c7039c661406189d208f202fc0550b9d00be040822c803f036c088888a803b06140c4806304b20074008802f0e49007644e8259003a133c262835d07090076173801d00be20143f6805f04b2132c25e81890306061400f835d084a021c07b80b70fb21e54030872681ef06240c18185030e04ea043c189030e03dc0438711030a061c3ae80610efd03de07e801c803f12f426782f105be007c1d1821702bd017e0c9801f003a06240c380e1124603dc07e805e816f03fc00e4087820e007203bc00d02a90196282881880c701dc089808680bf017c031806100ca1c1a031c189030a061c02f875700c61c0a043c01d010e1c2405b8087003a14d408f408780ee096408280b70242007c29a8189030a0244043801c8243060c0c280570d32227a082c153016e007409080e1024503de07b810480bf06140c3805f0eb5048e00e8183030a25fc0288699113504860a98807024625fc378898f003e04844c2405f8312061c3b4805f0e1903de0c48183030a03dc3c8805f0e4503de0c48183030a01940318712816f096407b86f1016d064e02a87e282771d8c38280610ea903de07b81d2823f03a451c41058312060c0c287c30f12018438e40f781ee047c03b813b020a071c450801f06ca064c0fc82ec832706240c18389100e064c05e844903fe3c0443b42ed831206143a3883300be1eb20fcc3890d2d04ee03b811f003a071c00f80e1131e04860c1818506ca07e208fc01d038e06240c280e100ee007c048892281ef007425e84c50502047c09086f30fe60a0408f80f7047a04840018005068e09641ae8719089202dc09d81d3003e04141b282ed12b609443fc8eb485db060c0c281f983f20e0c0fc801d030a061c07e868700be1d6a0fcc01d0312060c0c3872301fa1c320e9c01d01c2262209dc281023e112407b8121000612f426286f3000a0d1c12c835d016e08f409d8933146a078c0e983690695074e12085c10ce5))))) (q (q (q (ReplayFast.packedGroup 6 0x22ae4558cb8916b05ec5e248b39ad614146b348b19ae614146b748af80a601345dd8875165d13e66a08d3f1a86351428483d708e630ac12184f88b37166c69e48ad801a05a430b8d65186e35d44568147178922b60bd82451676160c6a6483b84ba20ea455c0e1186d20ee65c8cbb10763042454c5090ee5229e0d983408e1b0ff4346852709fe1c3243fc25710fd22960f288a39082101612b840490f321e430d44ef89de1012450c32d09d9227e61c889d81c232ea44dcaad177a05ec36b8b30912f06bc59d489187be0f6c23b83d8911f0d8c1a8488d97462c740bd8a9a9117140c2848d7c910f32fc0708c3c90f3095c43c487f84821caa43cc72b04821f5243ac3650a791b5e1b286d690e306bc22344c586c6079426286a904020d2a300c1af064e1802432cd4d1a9221861b1884d835e14840a54405847608fc1208404909732f40708c3a8edf08ec11f824105021dba056c0ad1a8d211e0d68340907f0904383483582d2058c2a2861707660f7c41f818e9033093c11e46398196163c1af86390a491d7e0c78ed50ebd1d36209832d0bf61d3422747ef80260072320c3ad0c811f9602387e5089d1e4619487928ee706b410f81631cfe3b543aec1a50aaa0cc239cc2510e3608f439b84408e673ccc41c46fb889212a237cc23b111e08f2256c3270959172e005801c83431e442e581a086c3113c1b0818e8dc3203c23c46d3996a0384619468f882610c2343c45b0d890bee19a82fa8a9314dc694800d03a634a229bc6231a5914ae61480e1195512763368efd0cc60ecc0d9833b0a6e138a153c49d0eb9063624e82a682530da40f4818d0c2a15242668ec302510c5e18b801a896f004404643c5809e02321cec355072b0e543b942b385661be20e4c04f07f207241ce840f011a0f14187439d87ea0fe40c283dc839311ac1ee86d303910e5e1cb839c880712d425b8402885f116434740b78f5602dc37d430d87ea0c321adc35906b60e5424a4303891a10ba13ec27906060b8c13e86e084f314c413c852a8c130f741ec8465085d178600685f48b3302f40b9c2c902e5103e1fa84948667163c600428b9916163c643427985720bca11ac40f046a1fba003c00d000d08ae21b8686820f07a440c8b46820b08ac2cc40d7856209e41458291020a041a01fc00d002e0ccc06b803e89ff21a42448526872709fc043437785ca08ac304427f87f209fa14ec1e505390bee199808684f709d41fc874707260c3a06fc0bb01be0bec16e85e084eb0ddc399411784ea09ec08b449789fe05421ddc2570c350afe1ef81d285430b3416884fa82d719f439c4023840a0eec12d814f00460a8431082bf1d860d3424b816a87633bf41d8471580b21c52419c0e5182d20ae0748cec90431434654481b8a1a03a467f45f986e217e240cc1eb03ca2d8a2fcc5f905f9202e0708c968b87170c3df449588c21252403cab501c62a42402c69d186918b6070862c8ff3142c2818c988fe7141c65247ef881e08bc172808a8fdb03ac61447e381d62c1a3f0c0e5185d0bb607282ec8c93192417e47d981d21f5e0758cb08fa333dc0738d568f9f039c68c47658eca33aa270c1b309c11f260f481e516851f1e1af81928d67081431b46298c6218a426686b300d608b427847c5993a1f0e0708d1a8d530c047a0865d04823a3c35447c186fa0044348454782fa120c2a347b5852202023d9c5030a1638e23d7c5030e111eb632b8e248dab03ac36a42b585160ad40ec47a3875a3c6a3d0c1af06811e7e59380e716711e6607487988f3b03ac58e42a984ba107c15487f68f33038458942c3858607b2223c16302d23b5477e84468f2b08f411f855904e20b6412a41a18b3e06842fd479387c61fba3c8c1b5065a1e642fd478b9616038458f478980b6057a297c50502c513be12b84ee895b148417f42298a0a0602052c1af0a5e1484038c66d0959010e0028003008600f4052822900e116b674e83630b5917a617482b90bd11e1614b81de8f070f6c11e888702811dfe3468527080e112408c45bd8b7a2cea37bc1e30a8514be77e8617088d09de11d852f04ee1bda39cc661067909e61398279047500be02d805f03260e7c0ef82130e72076c01780bc865f0cbc3da45398a9e140c29c459586d216521cec39d010d1df61bc81928ee70e6c043477181c233ca20bc617082d14ce0ab8380892b116404344418a5a14cc22084948ed314143a4476581ce352a3b1c32d03661c5e21387168e0f06b42e7449b893608f2019c3270066079c18e459f836a063a218c5030b3d020e236808281f710c407d40dd800a0372178c2ab05e1127e149887e890f141c3834475890e11d21a7c49f069d0ade00582b687c30a2c1f0473785661cda389c713143d1d7e28181628ebb10ec043464183d61902067c017019d01f61e08385070201f418843e781720e841f3475b81ca36ea3abc0e518991d561cf884285ef079417b42f182f2120c178475381b60f721f3c399010d0e0e5c580e317450dd660a837518250dfe1bf83e7070518b60718cb6898b19f42e486731daa18b223bc49d085212fc23b41538c36054c3ea41dd80ae0a5c27e84c503b9093e125824f01010f2e23686ad0aca0a6c1e5474788d20d52291c3270a451d0665680e3182917de14b82b08a43198430b865b1cfe111e0d282c38aaa) (q (ReplayFast.packedGroup 6 0x38d2147c59b0faa186c12082570e560a3a182c0e3025b039c60e412b8b0a122418240a3840a0e742f380a3025604b4781439d8c5619d41ce8e7c858706bc161439d82620d3215cc0e71a19040e0c481d88153095c12085ce8077040c054846900760f741ed8123086e016415c86231a510ae6054812300b200ec695846907b60f7c1ee8407112a00ec054812300b234ba081c0a90206068e23481a28207040c01d8411015211a401d83dd07b6101c1ef88950985040e01d86e68153040c01d80a9080a1d546964103807602a4202846f1a5900ee01d875500761c6401d82b90152040c6ab83a91a960e743be8b38873b078c4518d6c82070ae4054803b1ac6064c1af884d1ad900ee01d868b057202a4237810303ca0fb2081c46f0b7d00ee23780a9057200ec2ea86a908d2040c5df81a387ba0f6c1fc822b086e0e72081c469068608140818b3507ba0f6c091822b080e17c43a38389112e068a081c46902060f741ed84371ab2188e1fc822b073900ee23782b90152175431186a90076232c5d1403b83ca11a41ed83df07ba101c102803b07121d1c1af8f410602090432d823b1cfe095c12d46a99672078c1f6462397822cdc0818d648bab0ae405485bf0d7a177436e43ed87da2f0a2dfc3a91a9502a605482218eaa11ba054c5bf0c46175435480a904411aa62ea85bf04421b343f08097009e017407486a911191b362df80e91965088636685910441175638687550ba91c3623785d58baa16fc31146e3876205a22eac5d50eaa1b5236dc565107e3ca22eac46f0baa03a42df8b1c8bab11bc2ea81e307da08822eac46f0d9912ae2ea866288df210c02c846f05361b6c255858a8db73ca414d85d702851b362df80e90d7b0ea465745bf87921012270c32d09c10cbe0d9832e8b6b0ca429444b183d21892202c2b909610ce6310863106710ae62df804f024616fc20280eb0572039c2da877d19ed16d60bd80e7009e1aa4551440587521012161c6150c420b0a25bc55503d9101607585bf01ce1a2c67581e5080902a602783790b6a17fc4f780a9096d16fe1d485bf0d7a16fc07586cd01c6078c38c88a3192d1b3638c86da8d7b03ac071871916251aae0f184ee8d5306b419485290bb71854310875c8b7f0ea42cd878d0b7e038c57a45bf83c6228c0718b9a8b3715242c8c1e507d9152607180e7182d12360738ce484570dcc24684690a4e1e1c1158537894e1b8a198c0270846184419844f98f0e1bb420383df0fcd00ee01d831f04ae198c35e823a890b101c1ef8894880b2ec41f6c405066d0ae607582b8875b081442d429d835e0a7215cc2b908d20f741ed843702be000c34583ad0d0e08241ce842909720e1a1d6c46907ba0f6c21b8429096a169c3714351835a3a9a15cc0e71a05040e0f18102851f038c6424023815a1b4c147802301ca142c61d402386a234b469e8d711ada158c43c8d4b186a008c45181e30572205c65b43519ac6142c6b4428f851e02b42cd428f815a0ad4438828e85732ad44668bc2856b02b429b428f8bb635b20e8cc390a0a30f2056c0ad056a07446a185091a89074615a81d10da60ae469c80ad0e1a0ad427c828e8573219469d42b5851e074405682b50e1a23140d782b9187635ec15fc3ad0b210ae615c862f0c2e3bf441d81ec857330f43af8d7c856b02b415c82b51abe14246ae42b583a20a3c0d780ad056a35a4193852111220bfa15ac1d1051e06bc0568509056a35aa15cc1d110e20a3a15ac327005a32fa147cd251a5602b469a8d330a121b4c0e8828f1a521c34698854f02c6087c1f98763155615241ef84850a3d0a3e284814d0c3e087c1c7866b0cbe1d8c5dd88cf155605ec59741d19a7e02b46bc8d770a1207446ac86d31a5e1c3445688ba83a31b4c0568d791aee35942848350815b1b4c05688ab02c20a3c0e88d38851f34ec14c815303be01345de88751661058645586d3015a1f54120861b04ae1cac0b041d182a61f5405881d1056a0ae427b828e82c3058469741a186ca1b3443b41618532054c3ea8d2b115e34a405881d1056a0ae40b040ad91a214ac36986a91156068442588d30b7e058c1d78e8b07e619ac7618e8f015a0afc0f183ec857f0afc00681d30d560f7c45f88d502f62c1c42e8b3c91ab2e3442e8bc6857f2ae455d8a8514d6090c00882bf0b4502b60568d5c91a735446a78c2d1a6e1d7e12181af0ebd068645588d3114a235469c83fd0d1a101c0d048d59a72001c55645bf82c63b542df48d39a8e0ff4104868d001a101c0d08aae9137038465c4865864e0ebc3bb866b07be15d41ec84070bf6226a354c52b0da613144328d368a83078c1b286a880470e3c1d880e10cda008c2a0831e91a314ac69d8d65114a3522467c365006523360bd8b38919703845c648c9967a140c59f48c79ad2140c6b348c5911635ec461c5051afd23063358ec30d55212e4258503113d22fe59f817b17911b760708c2c8ccf0a040324551839a154403240af863602bc33383df1dd61b72003c1830162001a45ec1e509dd22ee6bc8d75156e22e62828772916f156c1a6483f84ae20fa45ac29900c11e961be830e8eeb1a2429f46858a1a141c6be454b997e141465d404788a2011a18ac3e30ee9011e1d7865f0d0a011c41283150a950d461b183af0dae14d432f8ec316761e941a888b5156d) (ReplayFast.packedGroup 6 0x36bc2b386651b61159e38a86e8838b0714456452b91fe36e226cc1dd056907160e285670a5507162958757038a16e445583af09b20c9c294805900aa1ffa3abc1c511561d5c0728c4b11ee03945c78077150d071645581690fda0ec40e247ed81ca17dc3f648ab8076210e28680e5189d0c36186835a8a5714ac6dd871511e914ae2958d890e2a22aa0f3c32703cd14ae481852a80670ebc335865f0065079e0f381808a5714ac07388429207016438a89031b4a0c9c47e803b0e2a218a481c03b0e2a370448185f71b2e241456180770dc62f42482c7151996205c6df49038a1236fa480c0eb0da523fe0728c4691fb14a41d7439788d60f6c1ee843700b20fe409e839691f7038466548f981c6142462641e783ce1512421c843195523de3b1821e91eb130c69748f381ce2a721cbc39706ad23c60708d148cff0d9433f48ef81c62a0c3b98c1291db001446a48eb88aa1092474c28110a5239e070885b90b63292472c3ef0921238e4068386916322c467a48e188ae0a140b248df81c2330a46ecc7111b7038467848d98a12391246bca9f01c22a3246ac0e71085025604a8a8689df1424277483b907633fa469cc6301c23392468c0e7199d233e0f280b2919b110c22048cb81c602b2462c4c5187d170e2e1833a90db003c43648bf83763bda3a4c3650e9122ee1f785e49163038463a48958a122252457c5091a2522b666480e1188d22ae66080e71a4922660708c66912f33640708c56912b140c735476d847e1db409f42ad84760ab412a82db053d224622b888d850a12a2370c3dd0dc20f6243fc0e7119521e60d48340905720ac6078505181517c62f88cae90eb067444c819e90cb03843fc482f905e33f2430ce430a0a391a3fcc5030ff120fe3c7883f03f920ae281882a90bb039c6684447835e1414223485b8a0a32a2417c0e118f9202e41785031015212e4258e1f0a063882425c5090a0a3872421c0e3182520ee0708c7e9067038c61347eb852e015c30783e10fd520be69185051a3d20ae2848c0c9017142469047f98a12329a3f4c3cb0e811f9e0738ce08fc31f846f585091bd91f8628285031bdd1cc639882628e831d0407080e718551de6007801c8d0b14343bc45478556151a13dc3f504f50dde1188376816f02dc18741c980220722083c1c7020d13fe1fe84fe88730da421c4187896a061a245c68511610c5e18b823c81bb000406e4135891604d2002c18b000917062e08ce28fa7330c0708c408f672ea40708b928f1b07ac26546db905e09520eec1fd03ba0b3427e46c581ce334a2e7ccd301c231422e0c0e118c112260738c20830f12240c383da8b7f2eac0708b9489df140c6e244ed99f2038463c445d88ba1b121e6c04b096a055c22e85c085870d943df426b8a0e370a0eac5031b7904c6193876303a904a60028115999603846244009962a05ec54940058012001401d80e705850026002800900760f2c073802280130014004880a800b04a408a800500760f2c011813104d6038c3c683cd035e2c140bd89ef1506060c1968c2309da30921e6c0a5183109ae33485f0826319a46878ced02622ca40bd8305154904c63348ced012e078c2f584ef1d8604c2094c1150012001401d86691a1a345467581af0d562c9c024886119ee3bb41828aa2822b0454135803b0796008c00286691a0a339c0d781290f660c160f284ee84d700246814115801200ec08a80230796343208ac03b060903465b2817b15ad002607487d300120344002803b01d6008c0288eed0db62a92004c26b0012034601d83cc8013001401d8b2901d6008c2b28f29053609a436d824104ae2a942e78017001203440d4811484d700ec13583cd81d60b0e011856510fe3ca2135c26b19f216fc676426b8cf600ec3f081af19d233d419382c30cd6197c18e82ff079a09aa3f0c03b1a1d1f4e33480048f672c8c0bd8aa08f1b078c45146f79d16058c7478ed50ded19ee0728c1a8b7f0d942f585bf0cbe19ea3afca9101c22a8a3aac75516251d7636e8c688eab0384593474781d2306a386c0e916091b9e0708cf68dbb038467546cd81d2305a35ec0e919e91aa668680e1191919d6072862381d2307230cce7f1daa1f4a2f8c0e3182d13be0d684ee82630da4314834b026207322f5c6310c2a1bda2edcad30363176c335865f0362204a2edc1ad0bb517a63d98e3a8bab1fe464d4541964608062a082010b7f21dc339867d1daa12f62e486f6889703a459243ad893e098a002c03b000a008c2b28f290796090412b83ad0e56112a1d6c03b000a008c79482570aca09041e584bd0e5616fc1d68e128b7f00ec00280230aca09041d6803b000a008c25e856504823ca412b872b1055167e0748d1c8107020c1a2459b81d220ca2c2c0e518dd0f2e23683cb053617a42c4425b8b0a096a1d6cee50759161674083ac8363101c0d887fc8a93107c3fd4005800a0eee07180e71715053e5d98bb708622ed2002c00501c6039c5418c210776186476a859f048208ec11e87d504ae0a040a78c1687771acc19d83bb182d11be07180e71505101607383ed81c6306a182c0e31839028e07180e71831001634e80a30faa186c13882570482054c026800500060a642e781a91126010c3f481d8851f0d8c2f584070b89028e1478305071e028c2a4430580760c121cece330a06))) (q (ReplayFast.packedGroup 6 0x2021bec00f0222007406a86e106fa0e4e23b83da86fb03541a9c6e1101e1eda145c93301c20a2a0adc80d02b63c44299869082b71b840ad881f08320242088c353001e00740888377852a018611f82d100c104461a9800f0796126c126824903a60fd413f8081023e18d4119822706ee0df406d87530726044425384fa86a7003c1a9817b0c06007449c83f3043e06e46038c0d1cfe302c5da873b1d52097420f84da87e7126c12081d307be007449c816303720fcc292858f181e168c6044353838e003c24d8249049a022423c80d506a511e6044800f09360b74394863501aa074c1fa801909ea0c3c19f84b908f21ee206ac0191e450226007849b049209340e983f504fe01240448081023e034c31a808b0f82089c1c986090416129405e4089801e126c12681d307ea0b7439486350112056c06a83931e320c5e10a83a10b5613ea044c2c90092003c0e983f5093e0a4c49d807f01120c5c1c986a1017924ee164829308ca3c9249bc937098124e641587750a3d24de070880a917f020408f88be926b140c2828e5e8c07003c00e81d307be126c12089350517322c643828b0c0524d6007801d03a60f7c24d824101c224ce6858d071263163c301c5050c0614ba497c5e1000e30322cace65193616546b8433586260c4419a827484f72c042fa8b3a8413082413d86ec914306cc45048eb9902027c58747ff8006048a085c52f07de042a3d8cf330ca10b9619388ea855f2fb42828bea832f051c3ff403d85ca0abc0cb403583361ec401a803c925733a40a38ba8925311ac02f453797862ce46b185370da5075e0f7819b044e075a493ce5315de345c73a88171cdd1c2e550870b1a0923e62da862091d70ca456b458b9dfa38c42c5833b02f62b722eec1e10bb9239e7458ed31d1e23aa31bc92b0c6d1a261b2832702361a2476348958bca2bea42dc92b067520de67482a91c1d200e2d4812a8fff2f841b180328ff30554017458b9be60ec45f2454d9c1206e45fc452d8a9a14b2095c12b0b1518760ff8215041a187404081a90f6114ee0b485c910a60a04745845506d23b4c29d84e481ab01241be80d4895706cc19684aa8c77101c31d47a19c221414706479596f614145bc477f81ce183a333c019106d15562aa86668c1f183c68d45558a1a141c735418f835e063a255c0c5095615d20c7c18f0aaa1e823abcb810a0a2e12375ca7715de2bcc2658ae88ccf399c2828e628c731f1c065402d9cae346c0168e788bbb0d042ee8e86820b041411e45dd84ae18321dfc1a9033a066c12081e1077d16ce28387fe8a8f16cc2a3451f912a239a260c7f910b5058601d816083930de40e4441d890e1c220c3c4c1030d0efe2828638846b0efc11a40838106200a1e1c7890562112433340478a1a011a08ac54f078603d428f40838b8e020c08a416588a20592208c29b00c10e6e39089c109e50b8607584d88473095c11c4083810623d2057c39b05c1020e49280af038a1044041877f05321e52208c083038a0e3c3bf84ef083902be04180af038a1dd46ce81470efe1d5a057cd811b0e1dfc49440838106249c6c98cc703ba1baa041c92711f2020c01d85dd1b01020e47c8927015e020c0568411051e0712057cd911b2a0e3c0578d98925b14140f3492b9dfa01c247cc927038a0d0c0a3892b03ba02b447c8c4f06860774465492b9b3e14246ce4927924e36146d08db5076205a42848db7007605ac6d749298eea051c6c785031b19249e0e2838f0eea360c0578d8a8eeb0e3c3ba492586860712491c3b100e113462f9841f09a113be2778dc70a0a370a08cc41f023124865fa850917ed239e73485051cd9117622e856f0a4e1a34232842907ff131c1a4838507fd219643288e6923f140c0a348af915e344248ec4c51a01246e28486f68c1f141468b40b589fa183c05a82e0921f039463e459d8502243a26dc4db0b392466579850515dd22ae0728b1a90a307fc0f0887c891b12346a340af864e02ba038c66100e120960b18e8b05763ac4775833d06e22bf21e7c6610cda0c9c1e7831c8abb3adc28a88508a6f0e3c2ae427b87f211a43c3853704f515462828146883b2094344841c88af115c14285508e8719443a184f28bfb3b0c30f41b5865a06d21e8c3df07a217f4189485190a205aa27fc3dd07b6101c1ef8f5884fb0ff41ec83fd09fe22ac13e47bf9e661efa0dac1b5089d245e069808a922b03a46844793864e1e4a489c50701d635ea135c50b04d524460718d6e921f0794743490d81c23432485c0e5121303a461349078da2358a482c90701d22412483cc1b01ca340a482c0e11905240e73885091ce51c263d787090a0a39e2410c50b104123fe5c18509170919ee074867a8ee31dc463943ff87fe0c2a47ec32706522baa47bc15b07b50d2e39783630cba3bac1a548f5988a038466348b78a0a1d3236dc057052e1e3c13486da80e70044039442f87fa149c346842f08c210a4455c43b04f1200619488fc8fff0f8c2f247ed895220040654775876222dc33687748eaf140c6cd474d86521602393c36505751c8e180831f06be0e241ab443788d60f6c1ee84370852129439146e98a121792332c17b168d05ce127823a8183000c000872702e603021a3c34701ca23ea156c2ad047d16e60d9874c8acf1fc4626448587b612141ee41c5838a) (q (ReplayFast.packedGroup 6 0x2c5419480d70c6e06cc038802f09a605c457a802501321ef20abc1570c3619a412b80e302fe0d940c3885b09aa0e3c5cd418786ca2a4c29e8a7a82ff29a442d8b1482af0d0c28780e30dc2101c0a783650ed2046c651414f962a08a458d412d8056035409680e318ea0ac43c48469050211242548c7e825b04b433480e3151a2c3463c84ab172904b61a1850f0dc2101c0718a8d18f231fc2fd8505048d035606180d50b96002c015812d029e2cdc0ab86d302aa2f0446384b082af35542e58d6718620fbc0158b3706ca124418084490cba0f744118e8f08aa061c0ab88e90b11055e2128d6a829f03542e5812d113e04b406a85cb0de2053c0ab86d30e3211a43c384851046101c20c835507120c7c33683b11789055e0158157160e1a2461b41578eea00ac2e5800b02ae1a2444d415784f60c9c4648580829f035409686f10056053c369800b02aa055c2828bcb124635e20abc6e30b020c9c5e2414f829e055c04f8c3c82af0d94070810b197d053e5a08b0702870d8c085412d880a035409685cb01c604ce0738c22825b04cc051814301c6053c09684690dda12141ef8ca10a0617920a7c6890911050e01580e3162a0c9c2c08503163104ce06a800b0056028c0a180e30266141429783af0b021b8c7588ec3064e2e6c0d08155191d050e0718b1b125a2c52099c0e7184d03560a1869b0286035401586f102660d9c0a7873909fd053e59e8d75090a11a434486d2826700ac06a81430de2053c0ab8133186e205c61d415790720fbc32d865f1d26204c20383dd0f0e112436984910be62cfa0a7c367150a29ac55b8751090a197422484691dd621dc3694143880a0354051846f01ce038c099c02b160a0ca427c84ff08923b1c60e40d58186035434d840501ab03540a1814f02ae04cc61c4157826622720a7c02b029e22dc443414f950a29ac55e850502161604371835f06ca05fc0c986d282871bc406ac0a301aa038c0738c2302671c6c128823d058a0a7c171826281ab038c073837d01a9044603884d3065d036644588c281ab039c071874d1505033e5b4850516cd02f607386988137357c2828d5a81232b9c727834b1cb10226106804b890202f201ec1fb0e52066a015c00f0056012c039803d03a609fc24d83f5049a092404488bf05920a4c0a1846505f61e940434089801e022406a40738096003c14b83e10f7607f444481d7059a020201ec00f003a00ac1e5803d00e605ec069844908d6212c06c83af0cbe02446ff8c650dfe3812048c197022101ce015803d001e0074069846b10960ebc32f80731bfe319470286ff1be101ce01e821f084602446318acf19ca04346fb402b801e026c24d824d049204cc06781f3009a05740398307005608c404085e30522083c444409b8136033c43681f30e9e20741248188823306cc22741119c1620dc70640d99be237ec6f98ce502322f7a050cc6718e231b42a88b928137028406781f30135033e01e80c38be203840738c2c8143003c1a9409185ca160203fcc6501c2339a01ec00f003a01fc414804f012200f4235882309360dec0ab8249091e127c08f403d80fe024400788290d16007401e817b01a611843d484c7069210f4088823f047a156412b82d1059a093416e8133029e20ac1a0888103520e240678045091e030c0f080a10ece03640a684ae814302845df828517d9053e04986e28223003c00e807f0d16024401e80d310520a0409a84a1029e033c24781e10221053e027800f06b2126c11a824d049213ec16388be822300740498e86814307343158e8f0bce0abc10280a08123003c088403d80fe003c4148019038e01fc345800f003a02442ac829f05c600f2048c0d308c21ea426388290d160b7478c814f047e0b441668090829f034c23087a9098e0b7478c82d910521a2c0e382cb058e02464398091078904460e481d28127070c2604091869e166201ec29f049a00f203fc07f0122003c00e811102f60f3441184650f521a5c263846d0096071c1c0814f0ab20bd409a8093045e089427d414f85ba0a4c78c82a1047d03665c58b9b173e0aa45ce409180fe0e4c16b8091094a1c4412488be81230444007801d00fe0e4c16b813302f6071c252855901b2101c1ec83dd1012203422d84a10d2e0e0404882eb042e220206cc4a500fe05ec088839305ae04cc007801d01a6116c23187a9098e0e0404882490476095c0a74091823e020406c8090894b12941c9414f90fe053a257c0e31789129e5d08b9b04522e720e8c1c307760742157c2af1d1501fe03f83cb094d0e763ba839d0dc5129e088800f003a01fc16b84a70ab2034c250845b08c61ea426383810266003c2578249093512be040811f08f2024434b8480894f01fc252c00f003a0dda1dbcc79151a306440b8c7c86fb141461342279532141454a41c381c2038c2a5415b955214145534133895e23da069c3db101e1ee2047c50310c101fe1be8111001e007424d824d04920e4c03f811f0102066c0698677044e055c024808f02b60e041ed83b7026602f203fc393001e126c124837d0092044400e82dd0592127c14981c3047e050c0cd8257059a112403f80bd0712129449b83af1d860d3472588a715c112960e38937075e05a43358ec306360d3447e858a8727003c0888353803a1b841a9839288f30124007811f122e) (ReplayFast.packedGroup 6 0x38a2048c029010e00fc021844302a60b541ed84490121053e4758c8a812300ac3b88089029e02441f788ea82a700a40a9807e82af055c7148b791cba1ba472d4157926a055c44a8be282af0ce42ad86e30cbe1e5449a851f034238a20a9c03f00860f7c2218029010e053c38d82510881053e0158771029e02260448c86829f04f428288eb01c21c2a09ecc8b01c2342a048c0911c5902260708d06810f004c24d824103a6007401483df051500a601f80870026074c1fc808908d6016409e83dd061e00a41ab40898112021c009849b0482074c1ef801d026624c446e40898112021c009801d007e00ac2f0893907e61b8c5fe8b03022224ba044c0870026074c1fa83f9093600fc021802b007a053c2148088829f12e401884de81130b742ac83dd0c12128409b84dd011200620a4c0510ed9026e4988b2c810f021c38a803e810f00fc021802b010e026c0a48251119a1c6a0a4cdf91c1a2d9c42586d6826733bc0708c6c8137026c128803f0e36010c46641199c82142471f409b810e1b7c49b809a82230da447340898732022206ccb1701c22caa043c03f0e2a021a050c3650215026e01f811d00560ebc371865f1d8604441d78ec30cbe1d342c0832711fa068453c4087807e026c28788d301b2028400585f5010d036628288dc8137143c01f811d0056026c08c800b0bea24e41d786e30cbe3b0c06c41198a1e24dc050409b8a1e00fc015839d0136002c2fa8bed15f2027c5f2409b8136023e287808e8223002c2fa80d9904a09ec0d08bfa81430ebc32f874d0b020c9c47e86ff1525026e10f8423116213b404d809f1075026e5398b0d021a2c8204cc0e119fd021e05080e11255010e126828c807f00fc34d8405007f010c009801d007e046404d403f8132010c009849b049209340e983f507f20074015809b0ac6082436980d91a9e2cf43ba8d7b178e35d401f808715720e940f483690a760cb43b1849d09ce177c35a85fb071a01b4272840d0a8d036604d80430056004c10480990da6126c12081d307be036409987750292168c61d8bc903d20da429d803f157606cc196811109a6135c01380ed00d905260818d7681370264021809b0026007444f41339a9a168c6a840d99676168c59f409b8132010c009849b0482074c1ef801d01b224c42748d7f0a9e35e204cc0430026007404c809b02330a6430d88b505a2156204dc02b0086004c04c8209003a026c08080e318da2c5c6528c9f0eea2e7401f8a9503d20da43b185df0c560462043c08701b6082c1d085a709260224040409b80860264009820901c6126c12081d307be04cc04d8c6b0b4631ba099cc8f0b46324a04dc02b0026074c1ef849b0482038c04d8775020632845cf853b007e0da40f48a9703660cb408884d70b920466036812510a5044635886bb09c6144427241038a0614ea04dcb150b462c6201fc0130936092412681d307ea0fe44498017002600d401f82330376021c18b80808133010c00981d30206026402d87890c16103a04cc0430026007404c809b0132010c009801d0056038c6368b17050a13042b441038086004c00e802b0132026c08080e3162e0da443585fd194904060718c908133010c04c8013093609040e983df01c6328c2d18ca881ab126c12081d307be24c204dc0e3194d026628280430026126c12081d307be1812021c0d5008602646aa8c3101360b5c1d482990faa1b4c1288d6707de0ba42dd8eb68137010c04c8c311aaa00ac59b809b1566172c45988bb1acd026e04c80431ad6035404d86d305621e24140844909521ce46b3409b8132010c6aa802b166e0d946b285c30f7e095c38d88b281330354081804301aa00ac04c800b048a172c04d810100b60ac43c482810892227c08883270a521c3c4434111895235e2080c14f0da605241938d790aa22f1204dcd5f177e356c04d8147020102660998099023203543c4802b008600bc39c8ab9167a35d40888bc68233035404c813300860d9c02d85290d5e1e2422482b10502054c0ab8c37023230ea0abc50f0f12116401583ef0ea220c432d83891d261eac409840711c60f620a9c4a915790266099804306ce00ac06a81490132053e3698b3d0dc235d41b2855282931b4c28786e1080e0c743318eb10ea21f6c5834133808603545588d59065a04cc6ad871b04a2095c1f084430a5a15ca099c0431abe035428785050266040608086d282670d0c31d86e08087010c202412d87be0b52021c0d50086040e16b82990c361f541288249116a0b4404081ef0205010e02180d501c604cc04cc71b04a20f84466404381aa00ac2878099025a0b5c0a982990c361f5412488b505a202040f781bb03b2224c021412d81aa04b4071814900b60ac43c482810892061c193852901ce1bbc1e18c26829300ac06a8099001604b4122850f0292038c0b88b108293143c1a186e1080e038c0a784a706ca0e3c3b480ab194504b606a8099001609140718c7f172a14140a38c7502030ac43c482810df5026606a802b025a055c04c83a90c36095c0718c8f10b62a3a04cc02b01aa04b40ab81010a1e038c04c817100b60ac43c480d702b20a04224817f065216d435780e7030e18dc0d9885b09c20b043cd844f09c616dc10d817d0292099411b41878952328a0bfc4a9153105c664786e1080e133a04cca691622)))) (q (q (ReplayFast.packedGroup 6 0x194c0748c2518461e445414019893600ac126803d05ba006414f8731047d006600c8f44804b0394010401985ba1cc400c823f00be0e7c10684a1026e012a010c0210b960094014802100562bcc0148e57003a1c6c001801304ae38f40238e72804b00840158029004a042c00e80030e36095c0058c8300ca148c64b410b8042172c014802b00420944012801d00061c6c388825700ca042c5718bef1ca2064c1af87be8217148c47840658a12240c5788e55008f23e419d4025804200a401287ef18ed00960108029003a004c3734021808e00a4015810d0f8a003c01481590042320c0128029027d00960278801152100860ac8029034200941d7865f0ea2042c1d5812d06be17fc224804f06b20e240c98029075e19ac1eb821d08be1b8c1ca814917de25a4199842b00420c7c032836d0aee106c14185a4804b00a41a18024821b00ac086802900160454089813f82aa1b8c5cc4115832e0452096c00b0052038c0aa86e317850456005815500521b8c40a410d808e0434014813f022a00a40b8802912221ccc096413f8052055c089410d8052011c08681159626044c54887b119050436014804700561f0c02c8029027e00a40868e5302a62dd2086c02910021d7a012c2f902fa39bc0b48aef1ca6134c0124047808e00ac07b8142804b04340124047808e00a43e24047808e002c0158029022a32645898113029d0456023802b00160554014841d07ae06e42398c0118060ccc08a8bfe808f00ac0148047193231dc58981130026053e64e81b903d218e45cc4047808e00a43e1412d81c62ad2023c0290056011c0cb80e10052053c67b4025843e109c0b48efd075e1324335832d036618cc3b185fb0d660cec270831b09c6009c0128203076a1264136839104be174c340404795de29dc48c81e9019618941af819314fd00ae015859b010e00ae014802b008e188c6464047805603940de402b808e00ac0bf819903f61c6c12b801d0016003c0968b1b15320d942e18ca2825b094411e8281003a143422880e904120d9443b86730cf23ac410e85790b1a04b41804209801e2c120fdc1990ef200a45898365003a002c38d8a9104ae170c64b41c991c230d20ccc0290ca631da0bfc0e5008e1de40bf8047003a0384014800b0e36095c0e481e1033206a40d286210cbe2a8c59382c31a290726014800b04a208f414081cd0c62197c5518d030ca22c9a0bfc0e5005605fa050c5070cfe2c12023c0a1005600a4023855503f607246408c91075e197c03a8c8e83f700ac05086bd008f19540728047190e0c546454047808e1a146534047808e24220e4c0e5014106f6014890c83770fbc0d0c0e11a2d050e0148670814300a401580a1028638bc72485551cc632341f78545064e39820a1c0290286320c63b8113192e0ebc32f866b001e00a4193814d0e5e15d41c48a9117323b3c30e8187849206f20a1c029028638e40c38e52832f00a409f4187805239bc09f8534828705fc01481430f8505f61f785450a0205f457640a180520284354417f80521b9a050c029005605fc0508e571c7a39dc73983ef064e0384307854482ff320c5898c77022605fa050c029014238e47298b811cde0d9409f82ba814300a40c38b7f014238da0c3c0290a5e3ac4373810b0e5a0d945ba417f8e4e325a0bece510e6638da0bbc0e9184105960758c30805700ac33d816482e3038c6b14165805600a4641802901c2340a0acc0290e11044e64e8505193100ae015859b0056021e014875c8057004c00e802b0cea242c009802901ca114428680e918460f5c38786831d860f4413383d48057004c00e802b0226021a0abc0e30915044e00980290226327464c8505043e0f5c60f8e7f08e60efc0148ea91935044e0898029027e038468d81491546053e07080130052345c1eb8473077e05a42698013029e24c412085dd0ac1053e1ef80ef0c860c420a4c17b176104fe070860e8057004c00e802a813f038c6a5402b8056027c36680e5013f00a4015875c810f00a4354404380522014014862c807f038c59c402b8052010c01580290bc2021c0148113007e04fc3cb809f0e7d04fe08980290ec1044e009809a81b303ac24540878aaa021c00981b90f01021e009854c805700a401580438086021c34e86d2810f1b5434e8d73013e35ba021c113008603a43ce4043970a2e044488b38805700a400980310222010c048802b047e04fc1678730805700ac014801305020a4c398823b0482036400980290292021a015c013008602440148113013600fc028849f0e6208ec120802b02930f7c1898311077a0e1425f833e8227112c5be41119e2e11c206cc0d9183a039468640d981c203a4646409b91820ce2018c40300620c4a048c7cb0f9a0c4a043c0870122059448540918c1e044468d408781c2021c0748c98810f03a44988c9c807f2bfc0728af4805703643cc809a805300ac01f8043010e00a414b87eb04d20b24105808103de21f40898176810f0a6c356846d068a1e0c3e58148805300fc38a802900fe00ac01480870122172c0ac817102ae0f6c2248eb701120fbc0a74157805600a404380910b9600fc00585f507be055a0b8ce4d19022dcc727815386e2042a048c03f0086110c01480870056054c1ed82d5089202446f88dff16be31944728e0482b338b47118b6b013e) (q (ReplayFast.packedGroup 6 0x1ca034c003009602b4034806f000613bc00180e711dd01ce00188f280d301cc034404b809601d41e5806e80eb17841e5804b00e700dc2ab406f80de202c3b9406f90ca1dca025c5e1000601a447a80030796012c6678cd111423332025c00309de012a034c00315922b040018ac7153a107c12e84311589012e00180e106fe000c070834104ba3132023c34300060712021c449111a34a201ecb170a0a2c6a01cc0031b4636a46d68b430f92132a01bc22701c2056a018c0030dc900ae0bb8c9680530fa4210402586e60c0c19a402188c202ba005c3cd1045000e005800304421b5400580030442010a005c00300160a641c5800300160a641f0812b09ee1f540ec824903de200c040400b8006002c2b8802105da002c010802918d2000c2b8809e8043002c01080030ae22404001857103ea039407588551875008600585cb0052000c0058571006200840058029004a325c64d8a910262320a012c029000615c4128801d001e1c6c12b8441100e038c012858d0e86358a010c003001615c401580210fb100ae0148003001615c43e880218fde002a00dc62d1009002e001801b00160084014802b01ca012c545402b9c0200f456a40218006006c00580030036159401086d3005203ac7328e631cc22ba44508e488043000c00d85650042002c072806502d21724050800f033e067443a81e104e618340e6400b8016061c0cf819d00560412010c01b005200e40108a91192e00dc64140398006006c2b2800b030e01bc0cf802b823e07dc03940218052000c2b28021001e00ac0ce402180d2201c3cf8907043e00e43b180468037000c1268249004201d4043801b05da006c00180871e52095c2c280e518da31ac3478c648037000c043801b1202022c07280a181d614ec583409181d630ea045c50b1225021e00d802104920934001806f00eb22fc039c295100501be01487650006002c014806902d206e426b806f006214ec57f801702dd01be2ca8b8280d3175402385031221011e0718d70804301cc0348047004203ac61c8c37186216e461d406980d2008403980031e52095c00782490822019403740478042011c03980eb150901ce072802080df16a408f8879033501a6010801b1202008400d80e5000601940758b070a7630b2032c50b0fe5012e6368c6518de16e4635404780063ca412b8021082216840728a95152614e454b40218036011c01489070042157a023c029100d00f670a8e131142385a01cce6f020639c2010c02101c600de64c88a1193500866b788a11ae1006e0018f290492094c20840038006006c1f08251047a008438d403185721b4a012ca7716fe0d8c2e1402188820acc17984bf0e39006e001801b056e061c010802507c2011a010c13b0005006e0108003005204ec0188039006e006c01e80eb01ca30e42d98b06807b00f40b484d701c632645898c9d15222e64062837100d2049c3f6403d967230d445d8d6e80371fac17784fd05a6006c79585d708ce02d201bc0030052077401b4039800600bc018c0030276009601080290062009401c80e900950096018800302760092018c031000604ec01480370fd61e3c0fe85d7096a128c037803c809700e407280eb18720284369403982c63ac402580e3191a2c4c3a48c9c80630084018803900521b540b18eb10d3a012e3698c350dfe35ba01cc029006f122c06c877e80631e1400140259dbe019401b402180420094001818707c206240254025800604ec01080290006107401880250daa00e2018c00b048a000a012c2b700621faa010c0250daa0082025c3e10e9e17640f787b4804b000c09d85f7004200940148705000605a477e804b0fb2019603281ff10b207f2032c297032a21f2025c0030fb200de14b80570fd6075c018c3e1052e07f413482e6804b000c0128029002600c401b8561000604441268091007a1b5201bc013000607c401480310222024401e81e101ca03ac61e8b071872132c3694021800604ec0018021005200dc3828c7701c605a46ab8efd052e1fac17784fd03fe0b4c0d3801b047100de0258013006d012e00180fd03de0f84124804781020a440c485d8804300a40108670804b0094436403d852e015c0a040399d163bac34e85368043004c0108037910a00ae43a827304750096126801302ba07cc0268729046201cc0454021849209340148013000604ec0c48031004207640f0823f0dd6107412b89270eaa229c73084cb1ce50086124824d0312004c148887b010207bc0ed863500a608cc27d87350745000e01080e50042000c3664021810e000e001800f003a00940018021006a00ac0bd803c806b141c2868ca6805700ac001802101ee013c01a8025194e322c63f8a990a0e200201ac0f70a1a039432986e3006a19645cb87c70af500d61d7804f01d216d454140198a1a242a001c021004a2424012803500320944010802b0a1a0074001871b047a11043888037172e2e542918b9a806f1cdc02f40358fde006601280350032002c010802b02aa2424005850d0e4a06e47588b95172e2e7403a8b9a806b009401b8021194e141c0148019001600ac01a81b9174100de0148019004a008401580350a1a002c0dc8744806b002c02a801700be0e7c78e83e511060c4425180b9007200dc01a403d81d21b8c5c540198042009400c87470026) (ReplayFast.packedGroup 6 0x247201fc4c5190100de573850915c9006600c8051006b02f460d80e31965006600c80e1161e080464040198a823402005c007000623d2004c49707e1001e01f8557000200fc0038009001600d4001803b00320ce401b850d17422ee4001803b082a302201bc8a517fd0066001803b0032013c29485910eb100d60008007007e0024005817b000600ec02083050ebe143454c400b80161c542c8802990fe0e0a005c00b000600ec025402781c62ada005c0270c42029417c8029006a11ac0054029800600ec0e3817b006e0ab412b81a5035a00a201bc003007611ac27f8329006d009e0528003007601ac01380358006071c01d82ad04ae00d412d8826806b141464f80e31ae9009e00181c7055a095c32f84c90cd60f240bd8029035a0ca440987fd004e1c1c17e847b0a2a03fc07d40298386089a004c001007e001c004803500de0204284850d005216445ff402983c617ac26680670cbe19ac193884d053a1fdc420831b05fe0dac1b78b9912d61264084802880df00d4001803b00e500d605280350bd601ac2c883bb178900d6052803480d7197c335805908d60f741ed840707be1c8a01ac7150b79002601a85eb0012000c01d88a516fe14345c44009806a17ac05281b100a2002201ac03500de01440d880a500aa143c0c9852906be0c94191865f06020f2426680970012078c355806b00da06ac06680f308fe146c2f6400980122cea039c0731626143458d407381c203945934041808203943af406f8cbe01540c9852906be0c9c18084cd07a6325c5bf80f3109d014617c8436807b21bc1804035806a000c01d81c7083a1c541568257007a078c19b81d0807b070c01e403580a2000c01d8487073e017c0aa80030076071c03786150c4200d438a82ad04ae069c0ff80c0806b00d43ab8583034101be0c9835f0cbe0c040378715012501be0dd803480a3000c01d803703260d7c0f280f8807f000c4928007800e155c01f800700a2001464a85091925014600280e1115d00fe00385570002001c262803f000a18044108c96807f000400384c5007d01060d683290a420bfc07780f5066100fe01f800506c60394020807518090106102838f06b900fe01f800503ca0d8c45e80e501c203e40d4875f00820c8476481cf01ea16b42b58d1a807f001401f81e306ca0394070884d01f2078c04b8629039a0a0411e82410872346a01fc00501ca23fa01ac035022500c613581d51b7d00260718008800f000c0008007006214ac001877b1892000c47d403180060ebc761865f067a0712003c007006100e64218862800f000c00088ad000617141b184070236184c00383cb098602b2003c0030106001c0bd8094800f000c041816b0b92135c1b1803903d2214c0368281028a049411f823d056a09c402883ac80030004003803e80d33b540c74007800e000c00080830b2201bc00180690006020c002807300ed01d62848c0280df01bc0018083000a209a037c07500dd021e1bc804f061901d62828003010607940018083000a10bc4518c06800f0004003803f8006020c2c885be800f000401f8905105a1b8c0018083000a1c4412080070ade04f42828088800f08141a880050272078c53a80070f2900fe000803f00ea1b8c3a540758006020c00280750b2201da040c0030106001403b8711048204e40f188ab170901de39f8c0480eb143403a801100e601dc070809b1a1901de04d8c8c80eb1434001808300e61c441208107027101ce2868760807f00fc037c00300d3155c041403f807e000c041800503ca1dbc4518257066e302201fc5050a12000c04181e50ede22f412b81ad066e00fc0038a80807f2044648877517390006000803f00e61eb4338807500ee167411f825700d201ba03bc005103501d6002881b01d21bdc590406f8ee61932034c21f06823a4c73f81a9034e01040ff83210d6d010e12b81ec807f0004039803f008605ec037404382f601a201fc03f00ea01dc021407580ee01a201fc03f00ea178400280e510421bdc3f14075807e01d438680051042000c074837502cd01d6072803f80d21784002803f193a32340e48b12807f001403a86f7007d01d607181f880e70004018406f800622f407280e906e901a6182875e808703a40728005160a2a0c613850d0c8100c6001834680371b5400d40018002010c018404b80be064c3fa846108b204841fb83d9054e09e2018c031000a01a40bd804b1c5a38ac4548ada809701a40bd804b006101a60188005089a20bc48d883a809700141db804b01321424037404b81c233f2021c043000a10bc002868d0096149a021c68d0a4e011c021804b88ba11da021c0b103060ff42b780070a4e1a3434383cb10d2165c2be857f047e08f421a824b07fe036c1f38399078e06fc27d4039969a14245a7400180720004001803b00d2155c001803b1b5236b402f87150085000601c877d072e01dc02a805f073e064c230837304ea103c1a483110002037a01cc04b00720014034855680df1dcc46b406990c2023c46c4039800636ac6d18da90cde01a40bd803880d3000c6d58da91b422afc4508da68097000c02580ad00d205ec4768003015a01bc2ab80e3098101be00180ad09de000c07181690b92313c17b80b280d3000c02580ad00d20014037885d11a200140718003188a2284625406f800a))) (q (q (ReplayFast.packedGroup 6 0x1f40498d0f0072000c36d800101c601f400284471929024e03e803900061b6c01c807d00060404000403980a201f4049803918ea0294647403980fa000c07180388127024c379408b811601f2049c7150069024603e803b800600ea047c38f0cda19f434f853e802b0054333408b82c6186410f408982c63b540f583710bca064428e80c6810b12e426387a881031a9403485510b8101f60ee8740803f005c00f407b80b6057c24a84bf00b6048c1fb807b07b2219c13c407b87ee14c421d83d880ef000c0b040758006225a039cdc900a20092037c017010501ae62f824100a2009400981d307be168c62d406980a200943528069123e038c1e58d4280d3014401286a5123e317a032c0e119ad015e44b800b1bfd0146028856304f9014602885c100a20ff4356874080a302c41fe818304fa1ab401880410ade149c1ec868708c621a42bf8051061601f423a80ba80a306341dc8435047d009662e80e119bd00860718d3e801b140c0b48617001a2d546c4884518b100360068021004a0554041404d83ca2122012c50302d2185c01281910aae2122012c5030486155c6284021804200343fc8025016d01160f48857060219742228e8f0dfa17340e58853019205d415e81c08087004c06a40298d4a000c0418029035e1a9a014c6a50086011401440478a0a0afa022c003010607f4054878e80871a9400587b28083000c0028082807f01946e5403b81ce00e60ee8001815a000200fc05b02be118406b801f098e0d6c04283c1022e011200fc05b02be007c24a80d7069210f4022403791960002018c003007500b6485802d193a309c38a80e7187900b648580e301c232fc38a8d1a80571c5469b4001805a0394015803105f200040188037008e00b4001803b104201bc026859a806f00ac018802d007200da003c003000e310201bc00305f2171c0028037000231c201bc00b006e31aa01cc031005a00e428580eb007e07744388c36807f000c26c4039805a077404840318b0e00b6017802d001631a40ee8804805b002c36e801b83ba006a015c051005600b40058df503ba1f42016c051005600b40058702805b00ac074804080570144018802b0016384c0ee855e805700c40288039000a00ac01f8327035e00b4015805100720014018800b10be07740fc85090f9d00fe72a85091cad00ae01c8051035e00c4015803f0086015c41a86f7064e380202bc03f035e001441a8169075e0c9c20b8ec31c92015c2298876808700e40288043009b016c0354043805601440188039007e01a40058327035e385c0218edb0e2e1842021ca210e26143c120804d0c42010a026c3270cd6197c3fb812f0636052c17f8499074e0dbc07a8258807f00fc5ba800b1c020134035c41702d100fe0d78327106900e601880510006020c01f8073007201ac3324073800604a2035c051000600c46dd80831b6201ac02a852280d71c9c6dc403f806201440018dbf1b7636c45618763025200e410f403180620144001803f0106002c6ce801700060b8201fc03100a200fc072800b18dd00fe028806b006200fc2cf807300a6015c480800501d62f2421f8d7e80e7105c1e7403f80a201ac018803f0b3d01ae48a803180a200c403580e503ba0592035c06b0016019401b8e0280d7000c0058d9280630144209850b030203a4018406980163802032c0031b2600147034051805e039462a80e518b603a466a832701d21004670402f98b2038466d40178426077c017839f00be005c03d404183ba1f5a01fc32700b620f2018c0eb1972002c0ee8cec805700c401f804100a201cc015800300d6000c1f180650ace3112032c1af00ca32241438c1a80cb06bc1f184ac80a3000c028806501ca39d46de80051cee002c70a804d082e18ba032c0e51cdd01461f7805100ca0014121841d09d50196001875a80a30fbc0018051010603946df80bf02f62b0a028c0e500ed010601f8003008238946d28e371c7631dc71c8549021e17ba020c657007e243c001841301ca310c63c8c7b0ff6306201fc32b008200fc6ed8de71bc637942818776807f18f40728064806300c4001832b007e014462c8c5500cb316c3f88c5e80a300c40018069006200fc00180e51bb6379c6f183270e5a196c749864b19b500fe0018040806300c402887ac806300fc03280e500ea0fbc04080311b761ddc6d8408180ee038c6b681dd0016384a03bc24307de17bc3278e5480eb03946de8e75170200143d786f71c2a0774488406580ca01ce64f8c87194a3264193840080cb019464b806b9892326c64181af0a9e0c9c27183610d62090477e8043808608ea032c3e300ca31142b38c4a80cb01940358b150dee01be63581dd0e7901ae1f181af00d612b4644406b835e1f941938b0f0dee31940ee86d11861014601f8051188631e463e8c7b0a923062028c5b1007e03945b685e91b4a38dc71d82430bde1cac37b8257047e0b7c07182971aad00fe01f804198a603946e9403f808200fc020832b00a201a60728de480a303946f38d891bc6140c2a782430d9e1cb2020c63d1bb500fe62e8c5918b61e4c62f403d81c6350a01bc50d00d21c9200cc5051b35002e00c8557001500660038905000e00040058005003200dc01f804f12420ce432f803508d60f6c34983df007900de0bd8005060a00da01fc03f01c2) (ReplayFast.packedGroup 6 0xf7c2e0824112620092007c0070d2a1a8c004878a800f00d400f800f0022001c001802503a6126c1ef824100d6038467085a319b9001e00380150046011c6c24023806a007c003802502f6008c3f487e10aad008e00a8dcf1b962b2c66984d11b99001e0bd8035003e002c00a803b0046237c0034023802a002c01a801f00ba001442588710ee60342007c035003e05ec0078037001600c401d8023005900ee00a803f1b2500c600a800b006237ec6fc8ce5159e0974281884680470054005801f0076212c1e58053004500ee00a83af0e9a197c54586ff15b100de01a801f001e005444b80250d4600dc6e78dc90a0600ea007c035003e034c224804b02f6000c3808075001e0e2406e834d026a3bac2ac80610fc23a2a007c003006a007c03a80d30892003c3f0840b0d29003e380800f006a007c0698085009601241bb83cb05ae156423c808d09420bac053888080a70014031404b806a007c20c8085070100d602481230096017c23584610fea0e7c00a808b0df200d4126847905ba085444087df0fba08fa01ac01501160ab401a8262806f225c02980e1006d014e44b8015000e13146294045802a31c445c8a8a805b0054005802d1be500d616c82db00dd00ae00a8072803b1ffc00e4019814a005401a40098032002c0f4800906e20244065804500560c0442b865d088a3a3c22a86fd00da1c8442984f304320aac15e82890c8e12ec3d38207076a02740558644805707a41b8851307d60fbc1cd84f30d721aec26685c900da214c151802a808b00640f483710012032c04881691d0e179406384d70b920fac1f7859300da1c84015c151057a174200cc02b008a11b4235844900120dc400a80530006006436b80891b29006628780150f42157400c4053912e181c2e0404580120dc4048805d002a34dc00a800300ee09bc0658d528057002428782f901a50026004802b002a04ca015c05307f60fdc0048091002a00ac1938d4d00b6011470583dd00b20612015c05b00120244015800309fe011405281c48057002404880150056225a029c37100a60bf432d8e930d8e0f62029c3270012005470d8327012200541ed80531a99011600a8e0b08d63532004c37103d20114004864900da0c8c1938445099a18c435c872110a613cc27882a508fa086c03c86c10dea145c2b68e8a801301141b880910792019c27986b90d76197c2e482fd10a60c94151800880cf019c07982f080cf0aac0f48371012a1bf403380930bf102561558371088a197404a406785560dc4033809585fa024e192800981e611fc0044067855611fc1b8865d1d1e214c2b682bb02ea1b2418480f302a101160f4837101220c0442b865b0cba198432f8e93088a3a3c22a86170dfa019c036872110a613cc11183b50556120c15e8095012615b400582bb02ea011477386bf0d921b2c361822d0c7e0c243138f0d013a054407080f101da098410881b702da146421684330631024e1558092812b0aac30f8093896605e2048c091023a009a048c00b023a1d02045c2db05c60a7c134407d9a86168c69f4047800e038466040198032367a01fc015007e2b446328e05035a011a003c007187d01ee25c876a80df095437c405b8686007a02bc8970e321702029c46b003d00ee00a874d028e1b5c565802902f62d4200fc051003e00e401d800b00ae014c02d8037806e330202dc00b01c22312029c25100a5015e01d800b00a21a5201dc03b00a200542e787d311a6005402b8ce7014a33b202bc01501c231940528c6a80a70f2c14688cd047500ee00a80030b9d00e600a803919d2005444c40398016225a01ac0351a6d007e00f80030e8100de00584c519a900d600a86c48063360c0058d90805b005444b80570016176c6ca4027802a030a00bc0170e81007e01a80510002007c00a8897038a002c6f980a51c15007e46a80510146005426280c2802f005400580c2802b01f40018015068600ec00b805103ba028c0004017804e00a4029802d00fa007c00b80150686000c01c80311dda2a9c071883f000100c601d802d003e33ea013c0270062005c00a807d011e051c30b8efd00b612dc037402780fa000c00a8343004e00da037c07d002e3b6c02dc03b00fa005c002811900a21302013c07d006200540fe8257011e016c77e802680b71e3c1208031002e005479d808e8077077403e803b002a0d0c00188ca807701f40188017014a007c6104039805a007c611402d802a01f4001834303ba000400b8031003e00b401c8773028e00a402980e315063bb460c40398a0a005403e800306860774000801f002e0014419402d802a01f4001834303ba000400f8017000a00b42828832805b00b41d74031803e01f400a8343000600c41f6800080631e3c0fe824104ae005c00f807d0e563412016cec30cbe0cf400a402790a2069a00fc07d002a0d0c01d401780fa000c00a834303ba2354000401580fa000c01c806f0072016c158801f00fa0a040af8449002a05a41eb808b043a15e401380e701c6105c2c780171845009e00a803905620a0402d815f0892007c1eb821d0af2022c0b4807d03ba105c00b858f113d007e03e8039006200b200bc03900b6057c2358017003e009c5494015807201f401889370072014400a80178fea01ea00ac07d0006005c00f8014807301f400181c50122)) (q (ReplayFast.packedGroup 5 0x600b8009000a000c00380010082005438a801f001a212c0a3400d8e2a00e2004c0010051001e00a807f000b002c001c005002a000c6e58dd11bc201440128503001d000e00280030316000400a83c9000e37346e78dc90056140c0b183b3036a2b2c0408897010e0032003c00303ca000435280050aae001c336808f112e002423486ed0d161e1c203831f07120d5420c822b00f60e1a004c5c10fc214240288dd8800f000c30b85c90a85001600086a5000a001c0088009064e13fc147889708d611a42e0850900790026008800700021a94004828f16ae225c34585c10a1237a2008c007002a079c6e6800f8aae000a003c065000b315400086a50006001414788970e2a316c193807109fe172423485c1003214244678d42800b079c62d40038002020c0018005001e004444b80070026316c0048033029a2c2c1af8389009e0d62009c0070002020c0018011112e1c54007800503ce0082003c0010106000c00888970e2a001c2044011801e000404180030d4a00140a3400f8002020c00186a2800b00040418003000a225c0078de10a061424012801d0b81003e00080830006001444b8715001e1704284803d18bd003e00080830006001444b801d0002020c0018005112e001c01287e10a061a2c6ec800916b5001600380010106000c3528343003e0094281800f1bb2001462f400f8002020c0018de0800f0004041800300a200940038897001e141428185c100d23782007c0010106000c00388970d4a051c35140078002020c0288003034617040218024800b223c75986fe800300140078001000600543e94005800a003c0134005802600040078007002a00442f08023000a033c3b98a708047005400080110bc2004c0028929001e07ac099804500461e843d1402383d6005400080110bc2001400784cb11b60112008c92900260004002800f000e00540088b5d1bf237f43c68df28023004c0008011000a003c003801500122d8406786d880270144000800f000e005400f805f032601541cf87150e3e11641af8387078216640ff8215041a093c40c81730e6e095c13b81a707be188432f83010919004600a807f001f002c000c007002a00040088d81009a003c02880251b9e140c3d18c50800300440008d85002a011a000c00f00a20094000889700ae064c282858f06be16ba000c015000e01340078051004a00441a180130002008c22b85c08047003c0288025002219bc1a180130fce0002009c00f000e014401283cb0b82163c3c584e50d76185c25e4011801e004c24d800f0026014401282410022074c1ef806b0796038c03e4011801e004c0e9800f00a2) (ReplayFast.packedGroup 0 0xc00580050002006a002c59b00021d72001c587005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25438 : (runProg 6 (evenMask 217) (s25438,get4 s25438 0) p25438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h54 h74 h75 h89 h115 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s25438 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5374,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1149,(R Z6404 u83 83),Z1149,Z1149⟩,⟨(R Z2184 u74 74),Z7155,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3452,(R Z7653 u99 99),Z3452,Z3452⟩⟩,⟨⟨Z289,Z5706,Z289,Z289⟩,⟨Z1466,(R Z6746 u123 123),Z1466,Z1466⟩,⟨(R u48 Z2363 48),(R (R Z7257 u74 74) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3688⟩,⟨⟨Z518,(R Z5962 u74 74),Z518,Z518⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6895 u116 116),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z7362 u75 75) u99 99),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z3885⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6182 u74 74) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1971 u118 118),Z7019,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3147,(R Z7489 u83 83),Z3147,Z3147⟩,Z5028⟩⟩,⟨⟨⟨Z160,Z5422,Z160,Z160⟩,⟨(R u32 Z1219 32),Z6467,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2212,(R (R (R Z7182 u74 74) u75 75) u116 116),Z2212,Z2212⟩,⟨Z3505,(R Z7687 u123 123),Z3505,Z3505⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5756,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1521 32),(R (R Z6770 u75 75) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7281 u74 74) u116 116) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3767⟩,⟨⟨Z621,Z6032,Z621,Z621⟩,⟨Z1818,(R Z6922 u75 75),Z1818,Z1818⟩,⟨(R Z2968 u50 50),(R Z7396 u75 75),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z4774⟩,⟨⟨Z941,(R Z6238 u75 75),Z941,Z941⟩,⟨(R u119 Z2023 119),(R Z7052 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3211,(R Z7522 u99 99),Z3211,Z3211⟩,Z5107⟩⟩,⟨⟨⟨Z190,Z5508,Z190,Z190⟩,⟨Z1307,(R Z6572 u99 99),Z1307,Z1307⟩,⟨(R u112 Z2280 112),(R Z7203 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3579,(R Z7758 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z352,Z5794,Z352,Z352⟩,⟨(R u32 Z1577 32),(R Z6797 u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2478 112),(R (R Z7307 u75 75) u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3827⟩,⟨⟨(R Z669 u73 73),(R Z6077 u116 116),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1870 u116 116),Z6945,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3015,(R Z7420 u83 83),Z3015,Z3015⟩,Z4863⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R Z6284 u75 75),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u112 Z2071 112),(R Z7073 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3318,Z7551,Z3318,Z3318⟩,Z5208⟩⟩,⟨⟨⟨Z262,Z5618,Z262,Z262⟩,⟨(R Z1386 u25 25),(R Z6672 u116 116),(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2332,(R (R Z7226 u74 74) u83 83),Z2332,Z2332⟩,⟨Z3641,(R Z7797 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5849,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1647 96),(R Z6848 u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7330 u75 75) u83 83) u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3861⟩,⟨⟨Z735,Z6124,Z735,Z735⟩,⟨(R u54 Z1927 54),Z6974,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z7453 u99 99),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,Z4927⟩,⟨⟨Z1095,Z6324,Z1095,Z1095⟩,⟨Z2138,(R Z7112 u116 116),Z2138,Z2138⟩,⟨Z3375,(R (R (R Z7603 u83 83) u99 99) u123 123),Z3375,Z3375⟩,Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5389,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1177,(R Z6422 u83 83),Z1177,Z1177⟩,⟨Z2192,(R Z7162 u116 116),Z2192,Z2192⟩,⟨Z3458,Z7660,Z3458,Z3458⟩⟩,⟨⟨Z293,Z5714,Z293,Z293⟩,⟨(R Z1489 u25 25),(R (R Z6751 u74 74) u83 83),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2377 112),(R (R (R Z7263 u74 74) u99 99) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3710⟩,⟨⟨(R u9 Z528 9),Z5972,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1756,(R Z6903 u74 74),Z1756,Z1756⟩,⟨(R u49 Z2904 49),(R (R (R Z7368 u75 75) u99 99) u123 123),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z4737⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6194 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1977,(R Z7026 u116 116),Z1977,Z1977⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7494 u83 83),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5058⟩⟩,⟨⟨⟨Z172,Z5453,Z172,Z172⟩,⟨(R u96 Z1235 96),(R Z6486 u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2240 u75 75) u99 99) u123 123),(R Z7188 u74 74),(R (R (R Z2240 u75 75) u99 99) u123 123),(R (R (R Z2240 u75 75) u99 99) u123 123)⟩,⟨Z3517,(R Z7738 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z333,Z5764,Z333,Z333⟩,⟨(R u32 Z1534 32),(R Z6778 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2434 112),(R (R Z7292 u74 74) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3774⟩,⟨⟨Z628,(R Z6040 u75 75),Z628,Z628⟩,⟨Z1822,(R (R Z6926 u75 75) u116 116),Z1822,Z1822⟩,⟨Z2991,Z7401,Z2991,Z2991⟩,Z4796⟩,⟨⟨Z989,(R Z6245 u75 75),Z989,Z989⟩,⟨(R u48 Z2039 48),(R Z7056 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z3252 119),Z7528,(R u119 Z3252 119),(R u119 Z3252 119)⟩,Z5143⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5540,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1335 89),(R (R Z6596 u99 99) u123 123),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2295,(R Z7208 u74 74),Z2295,Z2295⟩,⟨Z3595,(R Z7769 u99 99),Z3595,Z3595⟩⟩,⟨⟨Z365,Z5815,Z365,Z365⟩,⟨(R u96 Z1601 96),(R Z6804 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),(R Z7312 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3831⟩,⟨⟨Z679,(R Z6096 u123 123),Z679,Z679⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6953 u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z3023 u51 51),(R Z7425 u99 99),(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4871⟩,⟨⟨Z1044,Z6294,Z1044,Z1044⟩,⟨Z2083,(R Z7080 u123 123),Z2083,Z2083⟩,⟨Z3328,(R Z7568 u83 83),Z3328,Z3328⟩,Z5229⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5668,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),(R Z6714 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,(R Z7231 u74 74),Z2338,Z2338⟩,⟨Z3647,(R Z7815 u123 123),Z3647,Z3647⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5857,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1651 96),Z6856,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u54 Z2750 54),(R Z7335 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3868⟩,⟨⟨Z743,Z6141,Z743,Z743⟩,⟨(R u54 Z1934 54),Z6981,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3109,(R (R Z7459 u99 99) u123 123),Z3109,Z3109⟩,Z4957⟩,⟨⟨(R u54 Z1105 54),Z6348,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z2151,(R Z7131 u116 116),Z2151,Z2151⟩,⟨Z3385,(R (R (R Z7621 u83 83) u116 116) u123 123),Z3385,Z3385⟩,Z5316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5405,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u119 Z1189 119),(R (R Z6444 u83 83) u123 123),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2202,(R (R Z7173 u74 74) u75 75),Z2202,Z2202⟩,⟨Z3489,Z7666,Z3489,Z3489⟩⟩,⟨⟨Z297,Z5724,Z297,Z297⟩,⟨(R u89 Z1503 89),(R Z6757 u74 74),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2387 112),(R Z7269 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3758⟩,⟨⟨Z590,Z5992,Z590,Z590⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6909 u74 74),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2947,(R (R Z7375 u75 75) u123 123),Z2947,Z2947⟩,Z4745⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6206 u74 74),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z2001 u55 55),(R (R Z7040 u74 74) u83 83),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u54 Z3175 54),Z7502,(R u54 Z3175 54),(R u54 Z3175 54)⟩,Z5064⟩⟩,⟨⟨⟨Z176,Z5464,Z176,Z176⟩,⟨(R u96 Z1244 96),(R Z6535 u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2255 48),(R (R Z7193 u74 74) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3524,(R Z7742 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z343,Z5778,Z343,Z343⟩,⟨(R u96 Z1548 96),Z6783,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2465 48),(R Z7297 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3800⟩,⟨⟨(R u9 Z637 9),Z6056,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1844,(R Z6933 u83 83),Z1844,Z1844⟩,⟨(R (R Z2996 u114 114) u121 121),Z7408,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4817⟩,⟨⟨Z998,(R (R Z6258 u75 75) u99 99),Z998,Z998⟩,⟨(R u48 Z2047 48),(R Z7061 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7532 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5164⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5574,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1342 89),Z6620,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2312,(R (R Z7215 u74 74) u83 83),Z2312,Z2312⟩,⟨Z3617,(R (R Z7776 u99 99) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z380,Z5826,Z380,Z380⟩,⟨(R u96 Z1605 96),(R Z6820 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2487 112),(R (R Z7318 u75 75) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3848⟩,⟨⟨Z694,(R Z6108 u75 75),Z694,Z694⟩,⟨Z1901,(R Z6959 u83 83),Z1901,Z1901⟩,⟨Z3055,(R Z7432 u123 123),Z3055,Z3055⟩,Z4900⟩,⟨⟨Z1070,Z6302,Z1070,Z1070⟩,⟨(R u9 Z2090 9),Z7088,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3337,(R (R Z7588 u83 83) u99 99),Z3337,Z3337⟩,Z5263⟩⟩,⟨⟨⟨Z277,Z5684,Z277,Z277⟩,⟨(R u96 Z1440 96),Z6719,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,(R Z7237 u74 74),Z2342,Z2342⟩,⟨Z3660,(R (R Z7821 u116 116) u123 123),Z3660,Z3660⟩⟩,⟨⟨(R u9 Z465 9),Z5863,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1655 96),(R Z6867 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z7342 u75 75),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3872⟩,⟨⟨(R Z771 u75 75),(R Z6148 u116 116),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u54 Z1943 54),Z6998,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3117,(R Z7472 u123 123),Z3117,Z3117⟩,Z4984⟩,⟨⟨Z1126,(R Z6366 u99 99),Z1126,Z1126⟩,⟨Z2159,(R (R Z7139 u99 99) u116 116),Z2159,Z2159⟩,⟨Z3395,(R Z7643 u99 99),Z3395,Z3395⟩,Z5359⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z139 u75 75) u83 83) u99 99),Z5413,(R (R (R Z139 u75 75) u83 83) u99 99),(R (R (R Z139 u75 75) u83 83) u99 99)⟩,⟨(R u32 Z1209 32),(R Z6460 u99 99),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2206,(R (R Z7178 u74 74) u75 75),Z2206,Z2206⟩,⟨Z3498,Z7672,Z3498,Z3498⟩⟩,⟨⟨Z308,Z5746,Z308,Z308⟩,⟨(R u89 Z1510 89),(R Z6763 u74 74),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2406 48),(R Z7275 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3762⟩,⟨⟨(R Z616 u75 75),(R Z6008 u116 116),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6915 u74 74) u123 123),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2959,(R (R Z7381 u75 75) u123 123),Z2959,Z2959⟩,Z4760⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6228 u74 74) u123 123),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u119 Z2013 119),(R Z7046 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z3206 u118 118),(R Z7506 u116 116),(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z5072⟩⟩,⟨⟨⟨Z186,Z5482,Z186,Z186⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6542,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2273 112),(R Z7199 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3540,Z7751,Z3540,Z3540⟩⟩,⟨⟨Z348,Z5785,Z348,Z348⟩,⟨(R u96 Z1558 96),Z6790,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2474 112),(R (R Z7301 u75 75) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3816⟩,⟨⟨Z664,Z6072,Z664,Z664⟩,⟨(R Z1866 u99 99),Z6939,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z3005,(R Z7413 u83 83),Z3005,Z3005⟩,Z4846⟩,⟨⟨Z1015,(R Z6268 u75 75),Z1015,Z1015⟩,⟨(R u112 Z2061 112),(R Z7067 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7539,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5189⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5582,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R Z6648 u123 123),Z1369,Z1369⟩,⟨Z2326,(R (R Z7220 u74 74) u83 83),Z2326,Z2326⟩,⟨Z3632,(R (R Z7786 u99 99) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z391,Z5832,Z391,Z391⟩,⟨(R u96 Z1643 96),Z6826,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,(R (R Z7324 u75 75) u83 83),Z2647,Z2647⟩,Z3855⟩,⟨⟨(R Z718 u74 74),Z6112,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6968 u83 83),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z3074,(R Z7447 u116 116),Z3074,Z3074⟩,Z4911⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6314 u99 99),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7100 u83 83),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3357,(R (R Z7595 u83 83) u123 123),Z3357,Z3357⟩,Z5279⟩⟩,⟨⟨⟨Z284,Z5696,Z284,Z284⟩,⟨(R u96 Z1450 96),(R Z6725 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2351 48),(R (R Z7251 u74 74) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3666,(R Z7832 u123 123),Z3666,Z3666⟩⟩,⟨⟨Z472,Z5871,Z472,Z472⟩,⟨Z1712,Z6891,Z1712,Z1712⟩,⟨(R u119 (R u115 Z2832 115) 119),(R (R Z7356 u75 75) u116 116),(R u119 (R u115 Z2832 115) 119),(R u119 (R u115 Z2832 115) 119)⟩,Z3876⟩,⟨⟨Z777,Z6168,Z777,Z777⟩,⟨Z1957,(R Z7006 u99 99),Z1957,Z1957⟩,⟨(R Z3130 u53 53),(R Z7478 u116 116),(R Z3130 u53 53),(R Z3130 u53 53)⟩,Z5015⟩,⟨⟨(R Z1143 u118 118),(R Z6396 u123 123),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2167,Z7145,Z2167,Z2167⟩,⟨Z3434,Z7649,Z3434,Z3434⟩,Z5369⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1159,(R (R Z6414 u83 83) u99 99),Z1159,Z1159⟩,⟨(R Z2185 u74 74),(R Z7156 u123 123),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3454,(R (R Z7654 u99 99) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z290,Z5707,Z290,Z290⟩,⟨Z1481,(R (R Z6748 u74 74) u75 75),Z1481,Z1481⟩,⟨(R u48 Z2364 48),(R (R Z7258 u74 74) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3703⟩,⟨⟨Z519,(R Z5964 u74 74),Z519,Z519⟩,⟨Z1749,Z6898,Z1749,Z1749⟩,⟨(R u49 Z2895 49),(R (R Z7363 u75 75) u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4733⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6184 u74 74) u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1972,(R Z7020 u123 123),Z1972,Z1972⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7491 u83 83),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5029⟩⟩,⟨⟨⟨Z161,Z5427,Z161,Z161⟩,⟨(R u32 Z1221 32),(R Z6470 u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R Z7185 u74 74) u75 75),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3506,(R Z7733 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5757,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1522 32),(R Z6772 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2431 112),(R (R Z7282 u74 74) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3769⟩,⟨⟨Z622,(R Z6034 u74 74),Z622,Z622⟩,⟨Z1819,(R (R Z6923 u75 75) u99 99),Z1819,Z1819⟩,⟨(R Z2970 u50 50),(R (R Z7397 u75 75) u123 123),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z4775⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6240 u75 75),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z2025 u99 99),(R Z7053 u75 75),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z3235 u55 55),Z7523,(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z5120⟩⟩,⟨⟨⟨Z191,Z5526,Z191,Z191⟩,⟨Z1327,(R Z6576 u99 99),Z1327,Z1327⟩,⟨(R u112 Z2281 112),(R Z7205 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3586,(R Z7766 u123 123),Z3586,Z3586⟩⟩,⟨⟨Z353,Z5807,Z353,Z353⟩,⟨(R u32 Z1579 32),Z6799,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2479 112),(R Z7308 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3828⟩,⟨⟨(R Z670 u73 73),(R Z6080 u116 116),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1871,Z6949,Z1871,Z1871⟩,⟨Z3018,(R (R Z7421 u83 83) u123 123),Z3018,Z3018⟩,Z4865⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R (R Z6286 u75 75) u123 123),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u112 Z2073 112),Z7075,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3320,(R Z7564 u123 123),Z3320,Z3320⟩,Z5213⟩⟩,⟨⟨⟨Z263,Z5624,Z263,Z263⟩,⟨(R (R (R Z1411 u75 75) u83 83) u123 123),(R Z6704 u123 123),(R (R (R Z1411 u75 75) u83 83) u123 123),(R (R (R Z1411 u75 75) u83 83) u123 123)⟩,⟨Z2333,(R Z7228 u74 74),Z2333,Z2333⟩,⟨Z3642,Z7800,Z3642,Z3642⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5852,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1648 96),(R Z6849 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7331 u75 75) u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3862⟩,⟨⟨Z739,(R Z6134 u99 99),Z739,Z739⟩,⟨(R u54 Z1930 54),Z6975,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3105,(R Z7454 u99 99),Z3105,Z3105⟩,Z4928⟩,⟨⟨Z1101,(R Z6328 u116 116),Z1101,Z1101⟩,⟨Z2144,(R Z7128 u99 99),Z2144,Z2144⟩,⟨Z3378,(R (R Z7612 u83 83) u116 116),Z3378,Z3378⟩,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5393,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 Z1178 119),(R Z6424 u83 83),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2193,(R Z7170 u123 123),Z2193,Z2193⟩,⟨Z3460,(R Z7661 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z294,Z5717,Z294,Z294⟩,⟨(R u89 Z1497 89),(R Z6752 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2378 112),(R (R Z7264 u74 74) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3715⟩,⟨⟨Z565,Z5974,Z565,Z565⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6904 u74 74) u83 83),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u49 Z2907 49),(R (R Z7369 u75 75) u99 99),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4741⟩,⟨⟨Z883,(R (R Z6198 u74 74) u99 99),Z883,Z883⟩,⟨Z1978,(R (R Z7037 u74 74) u75 75),Z1978,Z1978⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7495 u83 83) u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5059⟩⟩,⟨⟨⟨Z173,Z5455,Z173,Z173⟩,⟨(R u96 Z1238 96),(R Z6488 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2242,(R (R Z7189 u74 74) u83 83),Z2242,Z2242⟩,⟨Z3519,(R (R Z7739 u99 99) u123 123),Z3519,Z3519⟩⟩,⟨⟨Z340,Z5765,Z340,Z340⟩,⟨(R u32 Z1535 32),Z6779,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2435 112),(R Z7293 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3793⟩,⟨⟨(R u9 Z630 9),Z6044,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1826,(R Z6929 u75 75),Z1826,Z1826⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7402 u99 99),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4799⟩,⟨⟨Z990,(R Z6246 u75 75),Z990,Z990⟩,⟨(R u48 Z2041 48),(R Z7058 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z3257 119),(R Z7529 u123 123),(R u119 Z3257 119),(R u119 Z3257 119)⟩,Z5147⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5557,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 Z1337 89),(R Z6600 u99 99),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2300,(R (R Z7209 u74 74) u116 116),Z2300,Z2300⟩,⟨Z3613,(R (R Z7770 u99 99) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z377,Z5816,Z377,Z377⟩,⟨(R u96 Z1602 96),(R Z6806 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),(R Z7313 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3832⟩,⟨⟨Z689,Z6100,Z689,Z689⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6956,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z3025 u51 51),Z7427,(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z4875⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6296,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2084,Z7081,Z2084,Z2084⟩,⟨Z3331,(R (R Z7569 u83 83) u99 99),Z3331,Z3331⟩,Z5252⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5669,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),Z6716,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2339,(R (R Z7232 u74 74) u116 116),Z2339,Z2339⟩,⟨Z3649,Z7816,Z3649,Z3649⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5859,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1652 96),(R Z6857 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u54 Z2754 54),(R Z7336 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3869⟩,⟨⟨Z747,Z6143,Z747,Z747⟩,⟨Z1937,(R Z6992 u99 99),Z1937,Z1937⟩,⟨Z3111,(R Z7460 u99 99),Z3111,Z3111⟩,Z4969⟩,⟨⟨(R u54 Z1114 54),(R Z6352 u83 83),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2153,Z7134,Z2153,Z2153⟩,⟨Z3388,(R (R Z7630 u83 83) u123 123),Z3388,Z3388⟩,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5407,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u119 Z1190 119),(R Z6448 u83 83),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2203,(R (R Z7174 u74 74) u75 75),Z2203,Z2203⟩,⟨Z3491,(R Z7667 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z298,Z5726,Z298,Z298⟩,⟨(R u89 Z1504 89),(R (R Z6758 u74 74) u116 116),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2389 112),(R (R Z7270 u74 74) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3759⟩,⟨⟨Z591,(R Z5996 u99 99),Z591,Z591⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6910 u74 74),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2952,(R Z7376 u75 75),Z2952,Z2952⟩,Z4751⟩,⟨⟨Z920,(R Z6208 u74 74),Z920,Z920⟩,⟨(R Z2002 u55 55),(R Z7041 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u54 Z3176 54),(R Z7503 u99 99),(R u54 Z3176 54),(R u54 Z3176 54)⟩,Z5065⟩⟩,⟨⟨⟨Z177,Z5473,Z177,Z177⟩,⟨(R u96 Z1245 96),(R Z6536 u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2259 48),(R Z7194 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3525,Z7745,Z3525,Z3525⟩⟩,⟨⟨Z344,Z5779,Z344,Z344⟩,⟨(R u96 Z1549 96),(R Z6784 u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2471 48),(R (R Z7298 u75 75) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3810⟩,⟨⟨Z648,Z6062,Z648,Z648⟩,⟨Z1857,Z6934,Z1857,Z1857⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7409 u123 123),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4818⟩,⟨⟨Z999,(R (R Z6260 u75 75) u99 99),Z999,Z999⟩,⟨(R u48 Z2048 48),(R (R Z7062 u75 75) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7533 u99 99) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5165⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5576,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,(R Z6624 u123 123),Z1348,Z1348⟩,⟨Z2313,(R (R Z7217 u74 74) u83 83),Z2313,Z2313⟩,⟨Z3618,(R Z7779 u99 99),Z3618,Z3618⟩⟩,⟨⟨Z382,Z5827,Z382,Z382⟩,⟨(R u96 Z1606 96),Z6821,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R Z7320 u75 75) u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3849⟩,⟨⟨Z695,Z6109,Z695,Z695⟩,⟨Z1912,(R Z6961 u83 83),Z1912,Z1912⟩,⟨Z3060,Z7433,Z3060,Z3060⟩,Z4903⟩,⟨⟨Z1071,Z6304,Z1071,Z1071⟩,⟨(R u9 Z2093 9),(R Z7089 u116 116),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3339,(R Z7590 u83 83),Z3339,Z3339⟩,Z5267⟩⟩,⟨⟨⟨Z281,Z5692,Z281,Z281⟩,⟨(R u96 Z1444 96),Z6721,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2343,(R (R Z7248 u74 74) u99 99),Z2343,Z2343⟩,⟨Z3661,(R Z7822 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u9 Z466 9),Z5865,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1656 96),Z6868,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z7353 u75 75) u99 99),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3873⟩,⟨⟨(R Z773 u75 75),Z6157,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1951,(R Z7001 u99 99),Z1951,Z1951⟩,⟨Z3118,Z7473,Z3118,Z3118⟩,Z5001⟩,⟨⟨Z1127,(R Z6368 u99 99),Z1127,Z1127⟩,⟨Z2162,(R Z7142 u99 99),Z2162,Z2162⟩,⟨Z3397,Z7644,Z3397,Z3397⟩,Z5360⟩⟩⟩,⟨⟨⟨⟨Z141,Z5414,Z141,Z141⟩,⟨(R u32 Z1210 32),Z6462,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2207,(R (R (R Z7179 u74 74) u75 75) u99 99),Z2207,Z2207⟩,⟨Z3500,(R Z7675 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z309,Z5747,Z309,Z309⟩,⟨(R u89 Z1511 89),(R Z6764 u75 75),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2411 48),(R (R Z7276 u74 74) u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3763⟩,⟨⟨(R Z617 u74 74),Z6017,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6916 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2962,(R Z7382 u75 75),Z2962,Z2962⟩,Z4763⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6230 u74 74),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u119 Z2017 119),(R (R Z7047 u74 74) u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3207,Z7509,Z3207,Z3207⟩,Z5078⟩⟩,⟨⟨⟨Z187,Z5483,Z187,Z187⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6548 u116 116),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2274 112),(R (R Z7200 u74 74) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3564,(R Z7752 u123 123),Z3564,Z3564⟩⟩,⟨⟨Z349,Z5787,Z349,Z349⟩,⟨(R u96 Z1559 96),(R Z6791 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2475 112),(R Z7304 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3817⟩,⟨⟨(R Z665 u73 73),Z6073,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6940 u116 116),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z3006,(R (R Z7414 u83 83) u99 99),Z3006,Z3006⟩,Z4848⟩,⟨⟨Z1027,(R (R Z6270 u75 75) u116 116),Z1027,Z1027⟩,⟨(R u112 Z2065 112),Z7068,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7546 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5192⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5583,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1378,Z6652,Z1378,Z1378⟩,⟨Z2327,(R (R (R Z7221 u74 74) u83 83) u116 116),Z2327,Z2327⟩,⟨Z3633,(R (R Z7794 u99 99) u123 123),Z3633,Z3633⟩⟩,⟨⟨Z403,Z5834,Z403,Z403⟩,⟨(R u96 Z1644 96),(R Z6839 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,(R (R Z7325 u75 75) u83 83),Z2648,Z2648⟩,Z3858⟩,⟨⟨(R Z720 u74 74),Z6114,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6969 u83 83) u123 123),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z3075,Z7450,Z3075,Z3075⟩,Z4912⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z6316 u99 99),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7101 u83 83) u116 116),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3359,(R (R Z7598 u83 83) u99 99),Z3359,Z3359⟩,Z5280⟩⟩,⟨⟨⟨Z285,Z5702,Z285,Z285⟩,⟨(R u96 Z1451 96),(R Z6731 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2359 48),(R Z7254 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3668,(R Z7852 u123 123),Z3668,Z3668⟩⟩,⟨⟨Z475,Z5872,Z475,Z475⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6892 u99 99),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7359 u75 75),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3878⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6170 u74 74) u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1959,(R Z7008 u99 99),Z1959,Z1959⟩,⟨(R Z3131 u53 53),(R Z7486 u123 123),(R Z3131 u53 53),(R Z3131 u53 53)⟩,Z5019⟩,⟨⟨(R Z1145 u118 118),Z6398,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2168,(R Z7146 u116 116),Z2168,Z2168⟩,⟨Z3436,(R Z7650 u123 123),Z3436,Z3436⟩,Z5370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1160,(R (R Z6416 u83 83) u99 99),Z1160,Z1160⟩,⟨(R Z2188 u74 74),Z7157,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3455,(R Z7657 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z291,Z5708,Z291,Z291⟩,⟨Z1486,(R Z6749 u74 74),Z1486,Z1486⟩,⟨(R u112 Z2375 112),(R (R (R Z7259 u74 74) u99 99) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3704⟩,⟨⟨Z522,(R Z5966 u75 75),Z522,Z522⟩,⟨Z1751,(R (R Z6901 u74 74) u75 75),Z1751,Z1751⟩,⟨(R u49 Z2898 49),(R (R (R Z7364 u75 75) u99 99) u116 116),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z4734⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6186 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1974 u118 118),Z7021,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7492 u83 83) u99 99),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5053⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5429,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),(R Z6472 u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R (R Z7186 u74 74) u75 75) u123 123),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3512,(R Z7734 u99 99),Z3512,Z3512⟩⟩,⟨⟨Z329,Z5759,Z329,Z329⟩,⟨(R u32 Z1523 32),(R (R Z6773 u75 75) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),(R (R Z7290 u74 74) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3771⟩,⟨⟨(R u9 Z624 9),(R Z6036 u74 74),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1820,(R Z6924 u75 75),Z1820,Z1820⟩,⟨(R Z2971 u50 50),(R Z7398 u83 83),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z4776⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6242 u75 75) u83 83),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2030,(R Z7054 u75 75),Z2030,Z2030⟩,⟨(R Z3236 u55 55),Z7524,(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z5132⟩⟩,⟨⟨⟨Z192,Z5529,Z192,Z192⟩,⟨(R Z1329 u25 25),(R (R Z6580 u99 99) u116 116),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2285 112),(R (R Z7206 u74 74) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3589,Z7767,Z3589,Z3589⟩⟩,⟨⟨Z354,Z5809,Z354,Z354⟩,⟨(R u96 Z1599 96),(R Z6800 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),(R Z7310 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3829⟩,⟨⟨Z671,Z6089,Z671,Z671⟩,⟨Z1873,(R Z6950 u99 99),Z1873,Z1873⟩,⟨(R Z3020 u51 51),(R Z7422 u83 83),(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4866⟩,⟨⟨(R Z1041 u116 116),(R (R Z6288 u75 75) u123 123),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u112 Z2074 112),(R Z7076 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3322,Z7565,Z3322,Z3322⟩,Z5214⟩⟩,⟨⟨⟨Z267,Z5649,Z267,Z267⟩,⟨(R u32 Z1420 32),Z6708,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2334,(R (R Z7229 u74 74) u99 99),Z2334,Z2334⟩,⟨Z3644,(R Z7801 u123 123),Z3644,Z3644⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5854,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1649 96),(R (R Z6854 u99 99) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u54 Z2748 54),(R Z7333 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3863⟩,⟨⟨Z741,(R Z6136 u99 99),Z741,Z741⟩,⟨Z1931,(R Z6976 u116 116),Z1931,Z1931⟩,⟨Z3106,(R (R Z7455 u99 99) u116 116),Z3106,Z3106⟩,Z4929⟩,⟨⟨(R u54 Z1102 54),Z6340,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z2145,Z7129,Z2145,Z2145⟩,⟨Z3380,(R Z7615 u83 83),Z3380,Z3380⟩,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5394,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 Z1184 119),(R (R Z6428 u83 83) u116 116),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2197,Z7171,Z2197,Z2197⟩,⟨Z3465,Z7664,Z3465,Z3465⟩⟩,⟨⟨Z295,Z5721,Z295,Z295⟩,⟨(R u89 Z1498 89),(R Z6754 u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2385 112),(R Z7265 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3719⟩,⟨⟨Z567,Z5982,Z567,Z567⟩,⟨(R Z1760 u97 97),(R Z6907 u74 74),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2910 49),(R Z7370 u75 75),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z4742⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6200 u74 74) u99 99),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1988,(R Z7038 u74 74),Z1988,Z1988⟩,⟨Z3158,(R Z7498 u83 83),Z3158,Z3158⟩,Z5062⟩⟩,⟨⟨⟨Z174,Z5459,Z174,Z174⟩,⟨(R u96 Z1241 96),Z6492,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),(R Z7190 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3521,(R Z7740 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z341,Z5775,Z341,Z341⟩,⟨(R u96 Z1546 96),(R Z6780 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2436 112),(R (R Z7294 u75 75) u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3794⟩,⟨⟨(R u9 Z631 9),Z6046,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1828,(R Z6931 u75 75),Z1828,Z1828⟩,⟨(R (R Z2994 u114 114) u121 121),Z7404,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4805⟩,⟨⟨Z992,(R Z6248 u75 75),Z992,Z992⟩,⟨(R u48 Z2044 48),(R (R Z7059 u75 75) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3260 u123 123),Z7530,(R Z3260 u123 123),(R Z3260 u123 123)⟩,Z5157⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5563,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u89 Z1338 89),Z6604,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2304,(R (R Z7213 u74 74) u123 123),Z2304,Z2304⟩,⟨Z3614,(R Z7773 u99 99),Z3614,Z3614⟩⟩,⟨⟨Z378,Z5823,Z378,Z378⟩,⟨(R u96 Z1603 96),(R (R Z6812 u83 83) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2484 112),(R (R Z7314 u75 75) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3842⟩,⟨⟨Z690,(R Z6102 u74 74),Z690,Z690⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6957 u123 123),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z3052,(R Z7428 u116 116),Z3052,Z3052⟩,Z4889⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6298 u83 83),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2086,Z7085,Z2086,Z2086⟩,⟨Z3333,(R (R Z7572 u83 83) u116 116),Z3333,Z3333⟩,Z5255⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5671,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),Z6717,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2340,(R Z7235 u74 74),Z2340,Z2340⟩,⟨Z3651,(R Z7817 u123 123),Z3651,Z3651⟩⟩,⟨⟨(R u9 Z460 9),Z5861,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1653 96),(R Z6863 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R Z7337 u75 75) u116 116),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3870⟩,⟨⟨Z748,(R Z6145 u116 116),Z748,Z748⟩,⟨(R u54 Z1941 54),Z6994,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z3112,(R Z7468 u116 116),Z3112,Z3112⟩,Z4971⟩,⟨⟨Z1116,Z6356,Z1116,Z1116⟩,⟨Z2154,Z7136,Z2154,Z2154⟩,⟨Z3393,(R Z7631 u83 83),Z3393,Z3393⟩,Z5353⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5408,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u119 Z1194 119),Z6456,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2204,(R (R (R Z7175 u74 74) u75 75) u83 83),Z2204,Z2204⟩,⟨Z3495,Z7670,Z3495,Z3495⟩⟩,⟨⟨Z299,Z5743,Z299,Z299⟩,⟨(R u89 Z1505 89),(R Z6761 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2403 48),(R Z7271 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3760⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z6000,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1770,(R (R Z6911 u74 74) u116 116),Z1770,Z1770⟩,⟨Z2956,(R (R Z7377 u75 75) u116 116),Z2956,Z2956⟩,Z4754⟩,⟨⟨Z926,(R (R Z6212 u74 74) u116 116),Z926,Z926⟩,⟨(R u119 Z2006 119),(R Z7043 u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3181,Z7504,Z3181,Z3181⟩,Z5067⟩⟩,⟨⟨⟨Z183,Z5476,Z183,Z183⟩,⟨(R u96 Z1247 96),Z6538,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2261 48),(R Z7195 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3528,(R Z7746 u123 123),Z3528,Z3528⟩⟩,⟨⟨Z346,Z5780,Z346,Z346⟩,⟨(R u96 Z1556 96),Z6786,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2472 112),(R Z7299 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3811⟩,⟨⟨Z654,(R Z6066 u99 99),Z654,Z654⟩,⟨Z1859,Z6936,Z1859,Z1859⟩,⟨(R Z2998 u114 114),Z7410,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4828⟩,⟨⟨Z1005,(R Z6262 u75 75),Z1005,Z1005⟩,⟨(R u48 Z2050 48),(R Z7065 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7537 u99 99) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5167⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5577,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1359 u74 74),Z6628,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2314,(R (R (R Z7218 u74 74) u83 83) u99 99),Z2314,Z2314⟩,⟨Z3619,(R (R Z7780 u99 99) u123 123),Z3619,Z3619⟩⟩,⟨⟨Z383,Z5828,Z383,Z383⟩,⟨(R u32 Z1629 32),Z6822,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2645,(R (R Z7322 u75 75) u83 83),Z2645,Z2645⟩,Z3852⟩,⟨⟨Z697,Z6110,Z697,Z697⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6964 u83 83),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z3061,(R Z7444 u99 99),Z3061,Z3061⟩,Z4904⟩,⟨⟨Z1082,Z6310,Z1082,Z1082⟩,⟨(R Z2104 u33 33),Z7092,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3351,(R (R Z7591 u83 83) u116 116),Z3351,Z3351⟩,Z5274⟩⟩,⟨⟨⟨Z282,Z5694,Z282,Z282⟩,⟨(R u96 Z1445 96),(R Z6722 u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2344,(R Z7249 u74 74),Z2344,Z2344⟩,⟨Z3663,(R Z7830 u123 123),Z3663,Z3663⟩⟩,⟨⟨(R u9 Z469 9),Z5869,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1657 96),(R Z6884 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R u115 Z2830 115) 119),(R Z7354 u75 75),(R u119 (R u115 Z2830 115) 119),(R u119 (R u115 Z2830 115) 119)⟩,Z3874⟩,⟨⟨Z774,Z6158,Z774,Z774⟩,⟨Z1954,(R Z7002 u99 99),Z1954,Z1954⟩,⟨Z3121,(R Z7476 u116 116),Z3121,Z3121⟩,Z5013⟩,⟨⟨Z1133,Z6372,Z1133,Z1133⟩,⟨Z2164,(R (R Z7143 u99 99) u123 123),Z2164,Z2164⟩,⟨Z3399,Z7645,Z3399,Z3399⟩,Z5362⟩⟩⟩,⟨⟨⟨⟨Z158,Z5416,Z158,Z158⟩,⟨(R u32 Z1215 32),Z6464,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2208,(R (R Z7180 u74 74) u75 75),Z2208,Z2208⟩,⟨Z3501,(R Z7685 u123 123),Z3501,Z3501⟩⟩,⟨⟨Z310,Z5749,Z310,Z310⟩,⟨Z1512,(R Z6765 u75 75),Z1512,Z1512⟩,⟨(R u112 Z2428 112),(R Z7277 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3764⟩,⟨⟨Z618,Z6020,Z618,Z618⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6917 u75 75),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2965,(R (R (R Z7386 u75 75) u116 116) u123 123),Z2965,Z2965⟩,Z4769⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6234 u75 75),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z2018,(R Z7050 u74 74),Z2018,Z2018⟩,⟨(R Z3208 u118 118),(R Z7510 u123 123),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5093⟩⟩,⟨⟨⟨Z188,Z5501,Z188,Z188⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6564 u123 123),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2275 112),(R Z7201 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3566,Z7753,Z3566,Z3566⟩⟩,⟨⟨Z350,Z5788,Z350,Z350⟩,⟨(R u32 Z1574 32),Z6792,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2476 112),(R (R Z7305 u75 75) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3823⟩,⟨⟨(R Z666 u73 73),Z6074,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6943,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z3009,(R Z7416 u83 83),Z3009,Z3009⟩,Z4861⟩,⟨⟨Z1029,(R (R Z6272 u75 75) u116 116),Z1029,Z1029⟩,⟨(R u112 Z2067 112),(R Z7069 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7549,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5198⟩⟩,⟨⟨⟨Z247,Z5585,Z247,Z247⟩,⟨Z1380,(R Z6664 u116 116),Z1380,Z1380⟩,⟨Z2328,(R (R Z7224 u74 74) u83 83),Z2328,Z2328⟩,⟨Z3635,(R Z7795 u99 99),Z3635,Z3635⟩⟩,⟨⟨Z404,Z5836,Z404,Z404⟩,⟨(R u96 Z1645 96),Z6840,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7326 u75 75) u83 83) u116 116),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3859⟩,⟨⟨Z721,(R Z6120 u83 83),Z721,Z721⟩,⟨(R (R Z1923 u97 97) u117 117),Z6972,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3077,(R Z7451 u123 123),Z3077,Z3077⟩,Z4915⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6318,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7104 u83 83),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3372,(R (R (R Z7599 u83 83) u99 99) u116 116),Z3372,Z3372⟩,Z5284⟩⟩,⟨⟨⟨Z286,Z5704,Z286,Z286⟩,⟨(R u96 Z1452 96),Z6733,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2360 48),(R (R Z7255 u74 74) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3670⟩,⟨⟨(R u9 Z513 9),(R Z5887 u74 74),(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6893,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2840,(R (R Z7360 u75 75) u123 123),Z2840,Z2840⟩,Z3880⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6172 u74 74) u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1963,Z7009,Z1963,Z1963⟩,⟨Z3134,Z7487,Z3134,Z3134⟩,Z5022⟩,⟨⟨(R Z1147 u118 118),Z6400,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2170,Z7149,Z2170,Z2170⟩,⟨Z3437,Z7651,Z3437,Z3437⟩,Z5371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5381,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z1173 u55 55),(R Z6420 u83 83),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2189,(R Z7160 u116 116),Z2189,Z2189⟩,⟨Z3456,(R Z7659 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z292,Z5713,Z292,Z292⟩,⟨(R Z1487 u25 25),(R Z6750 u74 74),(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u112 Z2376 112),(R (R Z7262 u74 74) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3708⟩,⟨⟨(R u9 Z525 9),Z5970,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1753,(R Z6902 u74 74),Z1753,Z1753⟩,⟨(R u49 Z2901 49),(R (R Z7367 u75 75) u99 99),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4736⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6188 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1976 u118 118),(R Z7024 u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3155 u117 117),(R Z7493 u83 83),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5056⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5448,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z6484,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2238 u75 75) u123 123),(R (R Z7187 u74 74) u75 75),(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3515,(R (R Z7735 u99 99) u116 116),Z3515,Z3515⟩⟩,⟨⟨Z332,Z5760,Z332,Z332⟩,⟨(R u32 Z1532 32),(R Z6776 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2433 112),(R Z7291 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3773⟩,⟨⟨(R u9 Z625 9),(R Z6038 u75 75),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1821,(R Z6925 u75 75),Z1821,Z1821⟩,⟨Z2988,Z7399,Z2988,Z2988⟩,Z4778⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6244 u75 75) u83 83),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2032 48),(R (R Z7055 u75 75) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z3251 119),(R Z7525 u116 116),(R u119 Z3251 119),(R u119 Z3251 119)⟩,Z5137⟩⟩,⟨⟨⟨Z193,Z5538,Z193,Z193⟩,⟨Z1333,(R Z6592 u99 99),Z1333,Z1333⟩,⟨(R u112 Z2286 112),(R Z7207 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3594,(R Z7768 u123 123),Z3594,Z3594⟩⟩,⟨⟨Z360,Z5813,Z360,Z360⟩,⟨(R u96 Z1600 96),Z6803,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),(R (R Z7311 u75 75) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3830⟩,⟨⟨Z676,Z6092,Z676,Z676⟩,⟨(R (R Z1893 u5 5) u33 33),Z6952,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z3021 u51 51),Z7424,(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z4868⟩,⟨⟨Z1042,(R Z6292 u75 75),Z1042,Z1042⟩,⟨(R u112 Z2076 112),Z7079,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3326,(R Z7566 u123 123),Z3326,Z3326⟩,Z5224⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5652,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1425 32),(R Z6712 u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2336,(R Z7230 u74 74),Z2336,Z2336⟩,⟨Z3645,Z7802,Z3645,Z3645⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5856,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1650 96),(R Z6855 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u54 Z2749 54),(R (R Z7334 u75 75) u99 99),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3866⟩,⟨⟨Z742,Z6140,Z742,Z742⟩,⟨(R u54 Z1932 54),Z6979,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z3108,(R Z7458 u99 99),Z3108,Z3108⟩,Z4942⟩,⟨⟨(R u54 Z1104 54),(R Z6344 u123 123),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z2146,Z7130,Z2146,Z2146⟩,⟨Z3384,(R (R Z7616 u83 83) u123 123),Z3384,Z3384⟩,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5404,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1188,(R Z6440 u83 83),Z1188,Z1188⟩,⟨Z2201,(R Z7172 u123 123),Z2201,Z2201⟩,⟨Z3488,(R Z7665 u123 123),Z3488,Z3488⟩⟩,⟨⟨Z296,Z5723,Z296,Z296⟩,⟨(R u89 Z1499 89),(R Z6756 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2386 112),(R (R Z7266 u74 74) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3756⟩,⟨⟨Z588,Z5990,Z588,Z588⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6908 u74 74) u99 99),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2946,(R (R Z7371 u75 75) u116 116),Z2946,Z2946⟩,Z4743⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6202 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1990,(R Z7039 u74 74),Z1990,Z1990⟩,⟨(R u54 Z3163 54),(R (R Z7499 u83 83) u123 123),(R u54 Z3163 54),(R u54 Z3163 54)⟩,Z5063⟩⟩,⟨⟨⟨Z175,Z5462,Z175,Z175⟩,⟨(R u96 Z1242 96),(R Z6533 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2254 48),(R Z7192 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3522,Z7741,Z3522,Z3522⟩⟩,⟨⟨Z342,Z5776,Z342,Z342⟩,⟨(R u96 Z1547 96),Z6781,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2457 48),(R Z7295 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3799⟩,⟨⟨Z634,(R Z6052 u83 83),Z634,Z634⟩,⟨Z1834,Z6932,Z1834,Z1834⟩,⟨(R Z2995 u121 121),(R Z7405 u116 116),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z4808⟩,⟨⟨Z993,(R Z6254 u75 75),Z993,Z993⟩,⟨(R u48 Z2045 48),(R Z7060 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3264,(R Z7531 u99 99),Z3264,Z3264⟩,Z5158⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5573,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1340 89),(R Z6608 u116 116),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2306,(R Z7214 u74 74),Z2306,Z2306⟩,⟨Z3615,(R Z7775 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z379,Z5824,Z379,Z379⟩,⟨(R u96 Z1604 96),Z6819,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2485 112),(R Z7317 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3847⟩,⟨⟨Z693,(R Z6106 u75 75),Z693,Z693⟩,⟨Z1899,Z6958,Z1899,Z1899⟩,⟨Z3054,Z7431,Z3054,Z3054⟩,Z4891⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6300 u83 83),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u9 Z2087 9),(R Z7086 u99 99),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3335,(R (R Z7576 u83 83) u123 123),Z3335,Z3335⟩,Z5257⟩⟩,⟨⟨⟨Z276,Z5679,Z276,Z276⟩,⟨Z1437,(R Z6718 u83 83),Z1437,Z1437⟩,⟨Z2341,(R (R Z7236 u74 74) u123 123),Z2341,Z2341⟩,⟨Z3656,(R Z7820 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u9 Z463 9),Z5862,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1654 96),Z6866,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z7340 u75 75),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3871⟩,⟨⟨Z764,(R Z6146 u116 116),Z764,Z764⟩,⟨Z1942,(R Z6995 u116 116),Z1942,Z1942⟩,⟨Z3115,Z7471,Z3115,Z3115⟩,Z4981⟩,⟨⟨Z1122,Z6364,Z1122,Z1122⟩,⟨Z2156,(R Z7138 u99 99),Z2156,Z2156⟩,⟨Z3394,(R (R Z7632 u83 83) u123 123),Z3394,Z3394⟩,Z5357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5409,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u83 83),(R Z6458 u99 99),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2205,(R (R Z7176 u74 74) u75 75),Z2205,Z2205⟩,⟨Z3496,(R Z7671 u123 123),Z3496,Z3496⟩⟩,⟨⟨Z300,Z5745,Z300,Z300⟩,⟨(R u89 Z1509 89),(R (R Z6762 u74 74) u123 123),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2405 48),(R (R Z7272 u74 74) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3761⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z6004,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6914 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2958,(R Z7380 u75 75),Z2958,Z2958⟩,Z4758⟩,⟨⟨(R Z930 u81 81),(R Z6224 u74 74),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z2007,(R (R Z7044 u74 74) u99 99),Z2007,Z2007⟩,⟨Z3191,Z7505,Z3191,Z3191⟩,Z5068⟩⟩,⟨⟨⟨Z185,Z5480,Z185,Z185⟩,⟨(R u89 Z1281 89),Z6540,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2269 112),(R (R Z7196 u74 74) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3536,(R Z7748 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z347,Z5784,Z347,Z347⟩,⟨(R u96 Z1557 96),(R Z6787 u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2473 112),(R Z7300 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3813⟩,⟨⟨Z660,(R Z6068 u99 99),Z660,Z660⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6937 u99 99),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z3003,(R Z7411 u83 83),Z3003,Z3003⟩,Z4843⟩,⟨⟨Z1012,(R Z6266 u75 75),Z1012,Z1012⟩,⟨(R u112 Z2058 112),(R (R Z7066 u75 75) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7538 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5186⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5579,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1360,(R Z6632 u116 116),Z1360,Z1360⟩,⟨Z2315,(R (R Z7219 u74 74) u83 83),Z2315,Z2315⟩,⟨Z3620,(R Z7781 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z386,Z5830,Z386,Z386⟩,⟨(R u32 Z1642 32),(R Z6823 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2646,(R (R (R Z7323 u75 75) u83 83) u99 99),Z2646,Z2646⟩,Z3854⟩,⟨⟨Z706,Z6111,Z706,Z706⟩,⟨(R Z1919 u97 97),(R (R Z6965 u83 83) u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3073,Z7446,Z3073,Z3073⟩,Z4906⟩,⟨⟨(R Z1089 u81 81),Z6312,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2110,(R Z7097 u83 83),Z2110,Z2110⟩,⟨Z3352,(R Z7594 u83 83),Z3352,Z3352⟩,Z5277⟩⟩,⟨⟨⟨Z283,Z5695,Z283,Z283⟩,⟨(R u96 Z1446 96),Z6724,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,(R Z7250 u74 74),Z2345,Z2345⟩,⟨Z3665,Z7831,Z3665,Z3665⟩⟩,⟨⟨Z471,Z5870,Z471,Z471⟩,⟨(R u96 Z1658 96),Z6887,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 (R u115 Z2831 115) 119),(R Z7355 u75 75),(R u119 (R u115 Z2831 115) 119),(R u119 (R u115 Z2831 115) 119)⟩,Z3875⟩,⟨⟨(R Z775 u75 75),(R Z6164 u123 123),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1955,(R (R Z7003 u99 99) u116 116),Z1955,Z1955⟩,⟨(R Z3126 u53 53),(R (R Z7477 u116 116) u123 123),(R Z3126 u53 53),(R Z3126 u53 53)⟩,Z5014⟩,⟨⟨Z1138,(R Z6380 u116 116),Z1138,Z1138⟩,⟨Z2165,(R Z7144 u99 99),Z2165,Z2165⟩,⟨Z3433,(R Z7646 u116 116),Z3433,Z3433⟩,Z5363⟩⟩⟩,⟨⟨⟨⟨Z159,Z5417,Z159,Z159⟩,⟨(R u32 Z1218 32),Z6465,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2209,(R (R Z7181 u74 74) u75 75),Z2209,Z2209⟩,⟨Z3503,Z7686,Z3503,Z3503⟩⟩,⟨⟨Z320,Z5751,Z320,Z320⟩,⟨Z1516,(R Z6769 u75 75),Z1516,Z1516⟩,⟨(R u112 Z2429 112),(R (R Z7280 u74 74) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3765⟩,⟨⟨(R u9 Z619 9),(R Z6024 u123 123),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6919 u75 75) u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2967 u50 50),(R (R Z7395 u75 75) u123 123),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z4770⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6236 u75 75),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u119 Z2019 119),(R (R Z7051 u74 74) u123 123),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z3210 u118 118),Z7511,(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5106⟩⟩,⟨⟨⟨Z189,Z5505,Z189,Z189⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6568,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2279 112),(R (R Z7202 u74 74) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3572,(R (R Z7757 u116 116) u123 123),Z3572,Z3572⟩⟩,⟨⟨Z351,Z5791,Z351,Z351⟩,⟨(R u32 Z1575 32),Z6796,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2477 112),(R Z7306 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3826⟩,⟨⟨(R Z667 u73 73),Z6075,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6944 u123 123),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z3012,(R (R Z7417 u83 83) u116 116),Z3012,Z3012⟩,Z4862⟩,⟨⟨(R Z1036 u83 83),(R Z6282 u75 75),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u112 Z2070 112),Z7072,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7550 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5205⟩⟩,⟨⟨⟨Z261,Z5597,Z261,Z261⟩,⟨(R Z1383 u25 25),(R (R Z6668 u116 116) u123 123),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2330,(R (R (R Z7225 u74 74) u83 83) u123 123),Z2330,Z2330⟩,⟨Z3639,(R (R Z7796 u99 99) u123 123),Z3639,Z3639⟩⟩,⟨⟨Z405,Z5840,Z405,Z405⟩,⟨(R u96 Z1646 96),Z6841,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7329 u75 75) u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3860⟩,⟨⟨(R Z723 u74 74),Z6122,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1924,(R Z6973 u99 99),Z1924,Z1924⟩,⟨Z3078,Z7452,Z3078,Z3078⟩,Z4923⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6320,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2136,Z7108,Z2136,Z2136⟩,⟨Z3373,(R (R Z7602 u83 83) u99 99),Z3373,Z3373⟩,Z5298⟩⟩,⟨⟨⟨Z287,Z5705,Z287,Z287⟩,⟨(R u96 Z1457 96),Z6741,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2361 48),(R Z7256 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3684⟩,⟨⟨(R u9 Z516 9),Z5956,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6894,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R Z2865 u55 55),(R Z7361 u75 75),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3881⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6174 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1968,(R Z7016 u116 116),Z1968,Z1968⟩,⟨Z3141,(R Z7488 u123 123),Z3141,Z3141⟩,Z5023⟩,⟨⟨Z1148,(R Z6402 u83 83),Z1148,Z1148⟩,⟨Z2176,(R Z7152 u116 116),Z2176,Z2176⟩,⟨Z3451,(R Z7652 u99 99),Z3451,Z3451⟩,Z5372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25438 ok25438)
