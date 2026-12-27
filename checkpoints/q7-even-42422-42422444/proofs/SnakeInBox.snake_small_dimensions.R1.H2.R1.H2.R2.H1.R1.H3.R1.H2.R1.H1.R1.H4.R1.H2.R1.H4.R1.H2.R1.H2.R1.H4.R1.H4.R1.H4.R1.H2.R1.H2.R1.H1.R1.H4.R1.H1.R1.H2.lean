import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37283 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 127556637229126) (lf 1106053)) (node (lf 24741897609229) (lf 9372062984415078187066) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 111055640641544) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388457) (lf 9002893894868871446548) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 6420169578360718196752) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136852) (lf 141300800765960) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12470512453668972429395) (lf 1126035154961088520) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104664330421) (lf 13153894422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238650343447) (lf 7822131141761518780444) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 111061479538710) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 134149814779916) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084797) (lf 7748542328248197529636) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 160532187676709) (lf 9372062974519473537064) (lf 160532187676709) (lf 160532187676709)) (node (lf 7822338331541218279556) (lf 13556596769) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827037) (lf 9076689875064563744782) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 7748524317148222898218) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 9003056054142271029322) (lf 13356032135)) (node (lf 25841409253391) (lf 9371900864724097204300) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 765703198936973320) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 115458653700116) (lf 7181262891) (lf 7181262891))) (node (node (lf 113811198697607) (lf 7379472327789397770256) (lf 113811198697607) (lf 113811198697607)) (node (lf 65424633159703) (lf 1157552656979132428) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 747674506507763724) (lf 119311307530437) (lf 119311307530437)) (node (lf 113039213249465437307715638) (lf 1126010965704917014) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 972878685320454292) (lf 7379454321087469649950) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 17114325179) (lf 1157552658589745188) (lf 17114325179) (lf 17114325179)) (node (lf 14832853203) (lf 9224038647673139658766) (lf 14832853203) (lf 14832853203)) (node (lf 1056895) (lf 135250937036836) (lf 1056895) (lf 1056895))) (node (node (lf 96218610196615) (lf 9298276000423524368428) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 1157562558757945448) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 942183) (lf 9076897040647423164430) (lf 942183) (lf 942183)) (node (lf 3326251) (lf 9224317886243199926314) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 9076897078030818508882) (lf 13624270987)) (node (lf 11745419407) (lf 9150548947436481200212) (lf 11745419407) (lf 11745419407)) (node (lf 14966972615) (lf 909834881834975240) (lf 14966972615) (lf 14966972615)) (node (lf 1144046262452797646) (lf 882795691481792534) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 114910844559501) (lf 7600977371862391160848) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416639129) (lf 909805198712061966) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 6272640659568023879692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445145505848) (lf 6272640672762163413028) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164998020239958028) (lf 8855220874082240544808) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105535) (lf 1157560355305472038) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 7453223274187839537166) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678565896) (lf 9298113875234985246772) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 9395339272) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 6272631656766815633428) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 9076689904751377694788) (lf 3260741) (lf 3260741)))) (node (node (node (lf 86321394720901) (lf 963877534184423468) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 9372063014101892137072) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1107996566926999560) (lf 16174948559) (lf 16174948559)) (node (lf 8255348851) (lf 1098969576328445974) (lf 8255348851) (lf 8255348851))) (node (node (lf 46732801155093) (lf 7527046284777389129752) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845889723) (lf 1157518572655034388) (lf 16845889723) (lf 16845889723)) (node (lf 122609976631495) (lf 9224254819355742208012) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 9076563786369625047076) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14966579343) (lf 9298059825442386935848) (lf 14966579343) (lf 14966579343)) (node (lf 1613893) (lf 13154656324) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 8560054940210190172174) (lf 6376054815) (lf 6376054815)) (node (lf 3490065) (lf 9076843010646034153510) (lf 3490065) (lf 3490065))) (node (node (lf 58827026571307) (lf 8855401025763917086774) (lf 58827026571307) (lf 58827026571307)) (node (lf 12175328519692063703115) (lf 738671705165299720) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15503777959) (lf 9076545763175022510100) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 134153572876356) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 134153707094086) (lf 1597575)) (node (lf 103915460059301) (lf 9150512912042392404040) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 134148203397128) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 8560181044298291658772) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863667727) (lf 7600761199080276983824) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187381) (lf 2105352) (lf 16443187381) (lf 16443187381)) (node (lf 119860996235458) (lf 7748272099076415275020) (lf 119860996235458) (lf 119860996235458)) (node (lf 1135043461982617780) (lf 909835981346619414) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 5838725143) (lf 7600833263271384809500) (lf 5838725143) (lf 5838725143)) (node (lf 16980091053) (lf 141302814277654) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 9224479999337111142412) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606975676) (lf 9076707901557701165092) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125906229502117) (lf 7896017206044386557996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1157560357721391178) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 9076707889463073259534) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 9076689890457726533674) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 135253487173706) (lf 40134926016521)) (node (lf 11879702699) (lf 9298239989218691383372) (lf 11879702699) (lf 11879702699)) (node (lf 52232104534031) (lf 11140382728) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846250187) (lf 127553281785876) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600842271574581174410) (lf 8043555114444149587984) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 135802102669479) (lf 725160913396727822) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206611) (lf 909804095509020684) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775308983) (lf 1108000964973576214) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14698127499) (lf 7896026205547059920926) (lf 14698127499) (lf 14698127499)) (node (lf 12819226783) (lf 765703206922960934) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356819) (lf 882783596853772302) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 9224480012531250675748) (lf 2105597) (lf 2105597))) (node (node (lf 1035927981531660455) (lf 8855337970971087274030) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489704943750) (lf 1157560360539963508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925349) (lf 747678904554274836) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 9224416965435002257450) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 3187075) (lf 137454523727976) (lf 1155085)) (node (lf 7583703087) (lf 9372081013107238862932) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 1107993268392067080) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262184165550) (lf 1044925280483049494) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 936845490254913676) (lf 9372026932528314974224) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622837) (lf 10805690382) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 91268860657676) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 7748380198661611896868) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832345237) (lf 7600878305864728363048) (lf 14832345237) (lf 14832345237)) (node (lf 2105533) (lf 909820594022334506) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 9002749776382260445198) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 7748524314949199642662) (lf 3227913) (lf 3227913))) (node (node (lf 128104984289447) (lf 8855337975369133785142) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 78066802081800) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798663) (lf 7748371182666264117268) (lf 7986798663) (lf 7986798663)) (node (lf 3211591) (lf 111063828348996) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112710479126669) (lf 1144026468625399884) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 141296639508488) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1098993765584617480) (lf 14027432081) (lf 14027432081)) (node (lf 8255332435) (lf 891806189405683734) (lf 8255332435) (lf 8255332435))) (node (node (lf 99516339626117) (lf 7527091320773662916632) (lf 99516339626117) (lf 99516339626117)) (node (lf 16845856939) (lf 909815645347594260) (lf 16845856939) (lf 16845856939)) (node (lf 9076798002144061571270) (lf 7748542315054057996300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243696219) (lf 8560172045895129923620) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 270365) (lf 7896134297435675148328) (lf 270365) (lf 270365)) (node (lf 178126521434181) (lf 1157536168196784198) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 7305793436785970806798) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 9076897053841562697766) (lf 3408153) (lf 3408153))) (node (node (lf 102816082665643) (lf 9298239977124063477814) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 891794094777597960) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454243881) (lf 7453250299084138692628) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457357) (lf 9224471022924181962820) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 11074117765) (lf 3195235) (lf 9224471024023693590598) (lf 11074117765)) (node (lf 103915460010125) (lf 9150566955237920948296) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 765702099425329160) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 9224263830953043476500) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 87420906365063) (lf 6198817656675055681552) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148056213) (lf 725160913262510092) (lf 12148056213) (lf 12148056213)) (node (lf 46734814781461) (lf 6272559594774731063308) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 1098987168514752534) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 9371765730346996776988) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 2105366) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 7231790287708884205582) (lf 14564270233) (lf 14564270233)) (node (lf 69827243728991) (lf 9002956954059747770404) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1026919682362613892) (lf 7600977387255553949740) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468229558850879559) (lf 14094180434) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1810593) (lf 9002956941965119864846) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 111062083518506) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989886728896521) (lf 3309941) (lf 9224480033421971603530) (lf 1188989886728896521)) (node (lf 105015105904807) (lf 9372081008709192351820) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448519) (lf 909820588183601160) (lf 14027448519) (lf 14027448519)) (node (lf 16175161551) (lf 134150351650836) (lf 16175161551) (lf 16175161551))) (node (node (lf 9346855575561) (lf 7527055287578597376016) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 738678859104550926) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319253) (lf 1098955282677153804) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050661371723958) (lf 1108013059601661974) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 102265185861770) (lf 7600977379558972555294) (lf 102265185861770) (lf 102265185861770)) (node (lf 516157) (lf 1157533967026012198) (lf 516157) (lf 516157)) (node (lf 14698569931) (lf 1044913185855029262) (lf 14698569931) (lf 14698569931)) (node (lf 3219847) (lf 7748398214159633039398) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 9150548926545760272430) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 76967290437640) (lf 57729259987013) (lf 57729259987013)) (node (lf 128658297356482) (lf 909808493555531796) (lf 128658297356482) (lf 128658297356482)) (node (lf 3375425) (lf 9076897056040585953322) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217805837) (lf 3309947) (lf 9224480056511715786868) (lf 42334217805837)) (node (lf 3288670225) (lf 9372081014206750490710) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 13288128520) (lf 5436448841) (lf 5436448841)) (node (lf 1657395039200477232) (lf 1125990074983677974) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 150638596112404) (lf 7526974227183351070744) (lf 150638596112404) (lf 150638596112404)) (node (lf 1531963) (lf 1157559254183215118) (lf 1531963) (lf 1531963)) (node (lf 65426781003799) (lf 8560054939110678544396) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812360888) (lf 9224119724561060380708) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572181645) (lf 9297978760649094119464) (lf 121506572181645) (lf 121506572181645)) (node (lf 1450145) (lf 17248370730) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 7453232281387094294542) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 8560199068592405823526) (lf 3293453) (lf 3293453))) (node (node (lf 828759099802173604) (lf 9371864823832450269238) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1044949476249747652) (lf 891790796242665480) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577798375) (lf 9224110708565712601108) (lf 16577798375) (lf 16577798375)) (node (lf 3342663) (lf 8560235113882099269700) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112711552835717) (lf 5756068777307456864272) (lf 112711552835717) (lf 112711552835717)) (node (lf 1491124) (lf 141297176444936) (lf 1491124) (lf 1491124)) (node (lf 8855378520966094717072) (lf 1099005860212703240) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727597867061) (lf 11408850966) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810733705035423876) (lf 7822347312344609701912) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8389107765) (lf 17248190484) (lf 8389107765) (lf 8389107765)) (node (lf 1108007568621101254) (lf 8560235083095773691916) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067163835) (lf 9224254832549881741348) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1319069) (lf 8855401018067335692328) (lf 1319069) (lf 1319069)) (node (lf 112713432342661) (lf 17248600134) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 107761669537806) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 7453367404769078444074) (lf 3375389) (lf 3375389))) (node (node (lf 837765199746654346) (lf 8043699252721969889338) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634058124478226456770) (lf 1098959680723648520) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642281) (lf 9002776801278559600660) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195219) (lf 111063962566726) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 13221798021) (lf 3342691) (lf 9002956974950468698186) (lf 13221798021)) (node (lf 846773498580123788) (lf 9298276015816687157320) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769868) (lf 945846087204503560) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052578913616040) (lf 9002920916466635718676) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124972175) (lf 7527028265980833103888) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996881045) (lf 765700456734605324) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045637) (lf 9002677717688710758412) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975162455) (lf 1044946171204288534) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 101165808427156) (lf 7822347314543632957468) (lf 101165808427156) (lf 101165808427156)) (node (lf 8523341871) (lf 882795697723179044) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 8559955861018387841038) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114816735) (lf 9003056033251550101540) (lf 17114816735) (lf 17114816735))) (node (node (lf 1324114368627277863) (lf 9371864818334892130348) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 113812943986823) (lf 1157562557281550418) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105553) (lf 9076842997451894620174) (lf 2105553) (lf 2105553)) (node (lf 3162411) (lf 8560235099588448108586) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11476770955) (lf 3277175) (lf 9224416987425234813010) (lf 11476770955)) (node (lf 12819226795) (lf 9372026966613175435342) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 1098971775351734280) (lf 13893198023) (lf 13893198023)) (node (lf 16174932143) (lf 9224470996535902896148) (lf 16174932143) (lf 16174932143))) (node (node (lf 82209907429036952849055752) (lf 9371765723749927010320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 1157518572252381198) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 6272631652368769122316) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 16778215446) (lf 2039929) (lf 2039929))) (node (node (lf 119859250970762) (lf 9372080983420424912926) (lf 119859250970762) (lf 119859250970762)) (node (lf 1564861) (lf 1157540564095877158) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 1125977980355657742) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 9224137740059081523238) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241189) (lf 9372062977818008420398) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 882782497342062600) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1098959680723664916) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 7748524331441874059332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95117487743115) (lf 3359103) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702697) (lf 9298276025712291807322) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 945866977925742600) (lf 5436416017) (lf 5436416017)) (node (lf 16175145137) (lf 909818389160312854) (lf 16175145137) (lf 16175145137))) (node (node (lf 5704491029) (lf 6715326495137909162008) (lf 5704491029) (lf 5704491029)) (node (lf 16845873339) (lf 738678859507204116) (lf 16845873339) (lf 16845873339)) (node (lf 103367511432038939215052822) (lf 7305793435686459179020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 7748398213060121411620) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613844549654) (lf 9371783751342576058408) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1614019) (lf 1157562554597195818) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 9002758783581515202574) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 9224281855247157641254) (lf 3375377) (lf 3375377))) (node (node (lf 1044936280432255142) (lf 9150512902146787754038) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1663051) (lf 9529573384) (lf 1663051) (lf 1663051)) (node (lf 1892551) (lf 7453232284685629177876) (lf 1892551) (lf 1892551)) (node (lf 3539273) (lf 9224317900536851087428) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7527046280383705464964) (lf 7895891089861657165840) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 93469293232136) (lf 64325255864357) (lf 64325255864357)) (node (lf 6107603027) (lf 16509747208) (lf 6107603027) (lf 6107603027)) (node (lf 13724918087124272185396) (lf 891820483057057814) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 954862087519248516) (lf 9372080980121890029592) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685107381) (lf 141298384551958) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 9224317869750525509644) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663447738) (lf 108862657576996) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 29140078370853) (lf 9371927866530652176424) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 945866983227408458) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 7748524301755060109326) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 9002893906963499352106) (lf 3359007) (lf 3359007))) (node (node (lf 1053944579064422538) (lf 9150566947541339553850) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634058124478159274122) (lf 91262015422472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196222757367775272) (lf 7453367392674450538516) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424597) (lf 115462009143366) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1138821) (lf 3408225) (lf 9003056051943247773766) (lf 1138821)) (node (lf 11068316686594672459788) (lf 9372080998813587701818) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493458444) (lf 115454224023560) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835899593) (lf 9076680871163843870740) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 25840603766799) (lf 6715317483540607893520) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 115459526115336) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410953392339) (lf 5460875833932270125068) (lf 120410953392339) (lf 120410953392339)) (node (lf 134705544077493) (lf 1098986069003108374) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830836387863) (lf 7895918118056491204636) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 115459526115350) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 135249326424076) (lf 14564384969) (lf 14564384969)) (node (lf 68727329235005) (lf 8560199067492894195748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99517413531813) (lf 9372080988917983051816) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 13557309514) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827033) (lf 8560199055398266290190) (lf 1827033) (lf 1827033)) (node (lf 3260709) (lf 8560181056392919564330) (lf 3260709) (lf 3260709)))) (node (node (node (lf 108862792384647) (lf 3408241) (lf 9076843030437243453514) (lf 108862792384647)) (node (lf 11142112670088899674126) (lf 8855419052257054507084) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 44535523106831) (lf 882796790993436680) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056427) (lf 9002956945263654748180) (lf 2056427) (lf 2056427))) (node (node (lf 6420178585566483398790) (lf 7527046280379342618640) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437260579666835849238) (lf 10805673996) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 134704738771155) (lf 765688905285681164) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672215) (lf 1044950569250865174) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12550660253) (lf 7895963155152276619294) (lf 12550660253) (lf 12550660253)) (node (lf 12819292335) (lf 17248321572) (lf 12819292335) (lf 12819292335)) (node (lf 14832853195) (lf 738668406630432782) (lf 14832853195) (lf 14832853195)) (node (lf 1056889) (lf 137449960325156) (lf 1056889) (lf 1056889))) (node (node (lf 100616656707719) (lf 9372080991117006307372) (lf 100616656707719) (lf 100616656707719)) (node (lf 7896134315035445444742) (lf 17248977012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942187) (lf 9224470993237368012814) (lf 942187) (lf 942187)) (node (lf 3391789) (lf 127554758180906) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1400971) (lf 3449251) (lf 9224480037820018114642) (lf 1400971)) (node (lf 7010555477762724118670) (lf 9150566961834990714964) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 945863679390810120) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262452797614) (lf 891802890870751254) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 792721505079378060) (lf 7896125277042280857616) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16711622839) (lf 945844441963970574) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 7231871351402665394188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955257345633878072) (lf 7231871364596804927524) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736230924) (lf 9150368779262130241576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 1157562554328760358) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 7748371179367729233934) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 9002893904764476096550) (lf 3383707) (lf 3383707))) (node (node (lf 97318121824421) (lf 9371900851529957670964) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 1107962482066030600) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 7231862348601457147924) (lf 7986815079) (lf 7986815079)) (node (lf 3293509) (lf 9224263857341322543172) (lf 3293509) (lf 3293509)))) (node (node (node (lf 95117487743109) (lf 963877534318641198) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686381) (lf 9372081028500401651824) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 1126010965704917000) (lf 14027448465) (lf 14027448465)) (node (lf 7852679251) (lf 1107976775717404694) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339658901) (lf 7822194189957278826520) (lf 99516339658901) (lf 99516339658901)) (node (lf 1532075) (lf 882794047583322132) (lf 1532075) (lf 1532075)) (node (lf 135804653068499) (lf 7748524300655548481548) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732068443) (lf 9224137738959569895460) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 999903581619609742) (lf 9371846801737359360040) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 46734412161093) (lf 17248583748) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 93468018163726) (lf 8523604047) (lf 8523604047)) (node (lf 3522833) (lf 134151559610406) (lf 3522833) (lf 3522833))) (node (node (lf 1342130966160048171) (lf 9150548930943806783542) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1486246156383649867) (lf 747678904554258440) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1908841) (lf 9224119715764967358484) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 135253084520516) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 135253218738246) (lf 1597579)) (node (lf 95119232770189) (lf 8855401035659521736776) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 135247849242632) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789159081) (lf 108861583835156) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1216014782356914191) (lf 7822122127965194256400) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12685058213) (lf 141303619682312) (lf 12685058213) (lf 12685058213)) (node (lf 119861130453186) (lf 8559928838321111941132) (lf 119861130453186) (lf 119861130453186)) (node (lf 1117027413064843444) (lf 945864778902454294) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 5838921751) (lf 9371720694350722990108) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 270358) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 666610811652964366) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606779068) (lf 9224281854147646013476) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 810742502202318980) (lf 9371765739143089799212) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 47834058006599) (lf 1126010968322555978) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 9224281842053018107918) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 9224263843047671382058) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 137452510462026) (lf 40134926082057)) (node (lf 97318524477583) (lf 9372026965513663807564) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322848423588720623630) (lf 1125991174495322120) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16846250155) (lf 9003056024455457079316) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842271574581174406) (lf 8855211853688846254096) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819292327) (lf 1157506477624295438) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785941) (lf 945832893064855564) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204310192311) (lf 1126015363751493654) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14698373277) (lf 9150404802561591132190) (lf 14698373277) (lf 14698373277)) (node (lf 17114325167) (lf 1157518573862993958) (lf 17114325167) (lf 17114325167)) (node (lf 14967070931) (lf 891790796242731022) (lf 14967070931) (lf 14967070931)) (node (lf 2105593) (lf 7231889380094826070054) (lf 2105593) (lf 2105593))) (node (node (lf 1035923583082487942) (lf 9150485876150976970798) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 1157562559563251828) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 765693303332192276) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 134151828045866) (lf 3359031) (lf 3359031)))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 135256305746036) (lf 24740957921293)) (node (lf 3288703017) (lf 9150666042126304673878) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 1126007667169984520) (lf 5436465229) (lf 5436465229)) (node (lf 1144042963649282222) (lf 11006148630) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 188437) (lf 9372080975723843518480) (lf 188437) (lf 188437)) (node (lf 12416524441) (lf 9530515470) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254343) (lf 9076545758776975998988) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238745) (lf 8560036937906308562980) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12684861581) (lf 7896026211044618059816) (lf 12684861581) (lf 12684861581)) (node (lf 1515697) (lf 945849391041364010) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 9224110705267177717774) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 8560181054193896308774) (lf 3293449) (lf 3293449))) (node (node (lf 128105521160359) (lf 9150485880549023481910) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 738668406630367240) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 8560027921910960783380) (lf 7986798631) (lf 7986798631)) (node (lf 3227975) (lf 9002920942854914785348) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112711552868493) (lf 1080981571400237142) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855234388183685070992) (lf 88520215609352) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948553) (lf 1108000964973576200) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 909820588183601174) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 9371765728147973521432) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124077) (lf 945844442366623764) (lf 4094124077) (lf 4094124077)) (node (lf 999917878962176198) (lf 111060070252556) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827243499579) (lf 107763145932836) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270361) (lf 8855364989270316662824) (lf 270361) (lf 270361)) (node (lf 178126521466949) (lf 945864784204152902) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 7453367389375915655182) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 9224471006431507546150) (lf 3424537) (lf 3424537))) (node (node (lf 129204361732267) (lf 9372026953419035902006) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813212455051) (lf 945837291111350280) (lf 113813212455051) (lf 113813212455051)) (node (lf 66527500755017) (lf 7748398204264028389396) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490125) (lf 9224480030123436720196) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221601413) (lf 3228003) (lf 9224480031222948347974) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 9371927884122838220872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 882795691481792520) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 7748542319452104507412) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96216999387271) (lf 6346391609265000529936) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443154597) (lf 1157506477490077708) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158293) (lf 7748299120674179547148) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511255) (lf 1107994367903711254) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210772) (lf 7527172387765978988572) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 141303619682326) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 7305577264003856629774) (lf 16711884953) (lf 16711884953)) (node (lf 69827243728959) (lf 9076743930354720194596) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1026919682631049348) (lf 8855355984270085161004) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229559387750471) (lf 17248698450) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1777873) (lf 9076743918260092289038) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 9002920928561263624234) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989886728962057) (lf 3162487) (lf 127557442535506) (lf 1188989886728962057)) (node (lf 96218744414351) (lf 9150548944137946316878) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 945849385739436040) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175161519) (lf 135249863294996) (lf 16175161519) (lf 16175161519))) (node (node (lf 44531361882121) (lf 7527091316375616405520) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974287311014) (lf 1157515273717448718) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704738771141) (lf 1107962482066112524) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371592886) (lf 1126027458379579414) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 119857371906186) (lf 7896125284738862252062) (lf 119857371906186) (lf 119857371906186)) (node (lf 516145) (lf 909818394999078950) (lf 516145) (lf 516145)) (node (lf 16846119123) (lf 9529638926) (lf 16846119123) (lf 16846119123)) (node (lf 3252619) (lf 8560054953404329705510) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663461) (lf 9371909855430677545006) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 738667307118723080) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 945837291111366676) (lf 16443580645) (lf 16443580645)) (node (lf 3440961) (lf 9224471008630530801706) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1207006483456327693) (lf 3342715) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7583703081) (lf 9150666044325327929434) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 1098987168514752520) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161131920359472) (lf 765703198936973334) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1220629) (lf 7600761203478323494936) (lf 1220629) (lf 1220629)) (node (lf 1414197357364871227) (lf 1107974028549603342) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 65427317907527) (lf 93467883945996) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812229816) (lf 7231889378995314442276) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117414157133615890572) (lf 9371765736944066543656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105521) (lf 1157559256062263338) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 7748380186566983991310) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 111061815083046) (lf 3211535) (lf 3211535))) (node (node (lf 8560118009301034123428) (lf 7896134305132256542774) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874296258756) (lf 909805195020582920) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257863) (lf 6272640663966070390804) (lf 15638257863) (lf 15638257863)) (node (lf 3424585) (lf 115461874925636) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112711552966797) (lf 5829855753602429288464) (lf 112711552966797) (lf 112711552966797)) (node (lf 1523892) (lf 10804707336) (lf 1523892) (lf 1523892)) (node (lf 1728595) (lf 1108013059601661960) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 1098971775351734294) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954848893111279748) (lf 9150539907251877609496) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4094009373) (lf 1157559254585868308) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568553951430) (lf 115458116829196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067032763) (lf 7453376408669798318116) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319065) (lf 9150548923247225389096) (lf 1319065) (lf 1319065)) (node (lf 125908377215173) (lf 1157559257941311558) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 9002893891570336563214) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 7748515309948968140842) (lf 3391773) (lf 3391773))) (node (node (lf 1053944579064430763) (lf 9298077849736501100602) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8043708269824413548682) (lf 1107966880112607240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129453998121) (lf 9076563777573532024852) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277139) (lf 9076707920249398837318) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 882795696851353733) (lf 3178857) (lf 9076743951245441122378) (lf 882795696851353733)) (node (lf 846771849111306380) (lf 9372062992111659581512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 11006148616) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1925227) (lf 9076707892761608142868) (lf 1925227) (lf 1925227))) (node (node (lf 113811198713999) (lf 7895963147455695224848) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322458773) (lf 882794047046451212) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 9076464693983683182604) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 13556596758) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118757994471572) (lf 9372026939125384740892) (lf 118757994471572) (lf 118757994471572)) (node (lf 12819325111) (lf 1157533966891794468) (lf 12819325111) (lf 12819325111)) (node (lf 12765570287955625001034) (lf 81373390077966) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17114783935) (lf 9076843009546522525732) (lf 17114783935) (lf 17114783935))) (node (node (lf 1324114369164148775) (lf 9298086849239174463532) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 127008023060679) (lf 17248878696) (lf 127008023060679) (lf 127008023060679)) (node (lf 1712289) (lf 134149948997646) (lf 1712289) (lf 1712289)) (node (lf 3195179) (lf 115460130095146) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624254603) (lf 3309943) (lf 134154512400466) (lf 13624254603)) (node (lf 11745452175) (lf 9298276019115222040654) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 1107978974740693000) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114685647) (lf 9224480003735157653524) (lf 17114685647) (lf 17114685647))) (node (node (lf 97316511015053) (lf 9297996761853464100880) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 1157533965415399438) (lf 8120639513) (lf 8120639513)) (node (lf 134704470204565) (lf 7748371178268217606156) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393833) (lf 1108019656671526934) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286173) (lf 6715389554328785485864) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 1157552658723962918) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 6272631653468280750094) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 7453367402570055188518) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 9372080992216517935150) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 891789696731021320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 1107966880112623636) (lf 16443547813) (lf 16443547813)) (node (lf 3178821) (lf 8560181070686570725444) (lf 3178821) (lf 3178821)))) (node (node (node (lf 95118293049483) (lf 3383707) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702673) (lf 9372063002007264231514) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 1044946171204288520) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 945847186716147734) (lf 16174948529) (lf 16174948529))) (node (node (lf 5704687637) (lf 7526983234382605828120) (lf 5704687637) (lf 5704687637)) (node (lf 138001394393259) (lf 747686058761961492) (lf 138001394393259) (lf 138001394393259)) (node (lf 119311441748167) (lf 7748515293456293724172) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979507) (lf 8560054952304818077732) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 10551960982613844549646) (lf 7600959370658021179432) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630403) (lf 1157533969039278148) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 7231889366900686536718) (lf 6376087639) (lf 6376087639)) (node (lf 3408145) (lf 8560235097389424853030) (lf 3408145) (lf 3408145))) (node (node (lf 1044936280432255140) (lf 9298086854736732602422) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 50033081294923) (lf 1098956382188716040) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892519) (lf 7748380189865518874644) (lf 1892519) (lf 1892519)) (node (lf 3162443) (lf 127556503011396) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7527046286980976582794) (lf 9371630615761105649680) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325524299813) (lf 141300398063624) (lf 64325524299813) (lf 64325524299813)) (node (lf 7718215763) (lf 16778215432) (lf 7718215763) (lf 7718215763)) (node (lf 13724936101522781667380) (lf 909834881834975254) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2080579607) (lf 6346391615862070296604) (lf 2080579607) (lf 2080579607)) (node (lf 12685107373) (lf 93469293232150) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 127552744914956) (lf 8120901717) (lf 8120901717)) (node (lf 1135045110511911098) (lf 9002902910864219226148) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1315079681447624741) (lf 9298239969427482083368) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747289221) (lf 1157540566511796298) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 8560181040999756775438) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 9076680883258471776298) (lf 3490079) (lf 3490079))) (node (node (lf 1417261) (lf 9298239979323086733370) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 93461307113480) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 7748515297854340235284) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359063) (lf 9002956972751445442630) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1597573) (lf 3440993) (lf 9076843028238220197958) (lf 1597573)) (node (lf 97318390292645) (lf 9371864833728054919240) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052440094493409292) (lf 127550328324104) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835899561) (lf 9224254823753788719124) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43432789811215) (lf 7379400270195359711248) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622757) (lf 141301337702408) (lf 12416622757) (lf 12416622757)) (node (lf 981902380739748034) (lf 6124958620587021942796) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1135043461982748884) (lf 1107993268392067094) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 47832447000599) (lf 6346436651858344083484) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091061) (lf 141301337702422) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 137448349712396) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025498824769596) (lf 111061680865316) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 99517145063557) (lf 7527055302971760164908) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 13557047370) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827025) (lf 111060204470286) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 108863060230186) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 9224416983027188301898) (lf 22541666230281)) (node (lf 97318524510375) (lf 9150566957436944203852) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104534087) (lf 909818389160312840) (lf 52232104534087) (lf 52232104534087)) (node (lf 1925323) (lf 9076743921558627172372) (lf 1925323) (lf 1925323))) (node (node (lf 7600770206283894702214) (lf 7600833256674315042832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416639143) (lf 17248124940) (lf 12416639143) (lf 12416639143)) (node (lf 119311307530389) (lf 882782497342144524) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204444672183) (lf 14093533206) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14698143901) (lf 7527046288075924013086) (lf 14698143901) (lf 14698143901)) (node (lf 12819292319) (lf 1125990077601628196) (lf 12819292319) (lf 12819292319)) (node (lf 16846135515) (lf 747675606019391502) (lf 16846135515) (lf 16846135515)) (node (lf 1056881) (lf 9076897052742051069988) (lf 1056881) (lf 1056881))) (node (node (lf 127004935774343) (lf 7896026214343152943150) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486430125394151096454) (lf 17248993398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 194621209395302) (lf 9224480000436622770190) (lf 194621209395302) (lf 194621209395302)) (node (lf 3359023) (lf 9003056036550084984874) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1663115) (lf 3473785) (lf 134155988795496) (lf 1663115)) (node (lf 3288719405) (lf 9298140914424935563348) (lf 3288719405) (lf 3288719405)) (node (lf 13893165199) (lf 1044942872669356040) (lf 13893165199) (lf 13893165199)) (node (lf 1080992568866095278) (lf 909817289648668694) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 7674638256168252850316) (lf 9150503874056812068880) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 1157552657113350158) (lf 12416622761) (lf 12416622761)) (node (lf 9003002017000365523092) (lf 7748380185467472363532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554793) (lf 7305658340891777351716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312397) (lf 9371729708147047514152) (lf 10537312397) (lf 10537312397)) (node (lf 1548465) (lf 882798996258062378) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 8560027918612425900046) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 9076680881059448520742) (lf 3178761) (lf 3178761))) (node (node (lf 101716168335525) (lf 9372026952319524274228) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 1125976880843948040) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 7305649324896429572116) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 7748542345840383574084) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112709673787525) (lf 1144021519950659638) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879653521) (lf 9372081032898448162936) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 1044950569250865160) (lf 14027432137) (lf 14027432137)) (node (lf 8255365235) (lf 1125991174495322134) (lf 8255365235) (lf 8255365235))) (node (node (lf 117108525703317) (lf 7895990173451506008088) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845856939) (lf 1157532866306408468) (lf 16845856939) (lf 16845856939)) (node (lf 135804116164807) (lf 8560181039900245147660) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732068411) (lf 7453367401470543560740) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1318945) (lf 9298077839840896450600) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 1157559257807093828) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 9076563774274997141518) (lf 6375989279) (lf 6375989279)) (node (lf 3391763) (lf 135251071254566) (lf 3391763) (lf 3391763))) (node (node (lf 1342130966965354539) (lf 9371909859828724056118) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246157188956235) (lf 765693303332175880) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66528037642343) (lf 7231889370199221420052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342667) (lf 137452107808836) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 106661890015364) (lf 3539297) (lf 137452242026566) (lf 106661890015364)) (node (lf 103915460059277) (lf 9150548940839411433544) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 137447140933640) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 9002902902068126203924) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1216014783430656015) (lf 7895909104260166680592) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12685058197) (lf 141303753916424) (lf 12685058197) (lf 12685058197)) (node (lf 1744981) (lf 78074720927756) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 1044943972181000214) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832447049751) (lf 7527055294175667142684) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 1318934) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 6051198666989325418510) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609204125884) (lf 8560235096289913225252) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1026919682631073957) (lf 7527172396562072010796) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 56630151028807) (lf 1157562556744679498) (lf 56630151028807) (lf 56630151028807)) (node (lf 1810641) (lf 8560235084195285319694) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 7748542331546732412970) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188972293469110281) (lf 3178869) (lf 9076897073632771997770) (lf 1188972293469110281)) (node (lf 11879702695) (lf 9298276018015710412876) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300615) (lf 882798990016725000) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 9076843000750429503508) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574514024582) (lf 9150359758868735950864) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16577454263) (lf 88520215674894) (lf 16577454263) (lf 16577454263)) (node (lf 134704470319301) (lf 1044912086343401484) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805189939383) (lf 15570108438) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14698373279) (lf 9371765731446508404766) (lf 14698373279) (lf 14698373279)) (node (lf 17114325151) (lf 882796790993436705) (lf 17114325151) (lf 17114325151)) (node (lf 14967070923) (lf 909805195020648462) (lf 14967070923) (lf 14967070923)) (node (lf 2105585) (lf 7305676356389798494246) (lf 2105585) (lf 2105585))) (node (node (lf 1035927981128999046) (lf 9371864819434403758126) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535120453701) (lf 1157562559697469558) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 882786895388655636) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 135251339690026) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42333143965709) (lf 3244411) (lf 137455329034356) (lf 42333143965709)) (node (lf 3288702993) (lf 9298239994716249522262) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 909835981346619400) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 1098968476816801814) (lf 1974385) (lf 1974385))) (node (node (lf 679957) (lf 5829873772398985314328) (lf 679957) (lf 679957)) (node (lf 16711622825) (lf 17248141326) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 7231889365801174908940) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 91270471270436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14832345229) (lf 8855256902879259574312) (lf 14832345229) (lf 14832345229)) (node (lf 1515681) (lf 1157540564364312618) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 7231871352502177021966) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 108862791794726) (lf 3326217) (lf 3326217))) (node (node (lf 128104984289445) (lf 9371846809433940754486) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 765690004797243400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 90169885884436) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 9076707919149887209540) (lf 3260743) (lf 3260743)))) (node (node (node (lf 95118293049477) (lf 1144046259834699888) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856885) (lf 141296773742600) (lf 12550856885) (lf 12550856885)) (node (lf 14027399313) (lf 1126015363751493640) (lf 14027399313) (lf 14027399313)) (node (lf 66528306159669) (lf 945849385739436054) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 117110136348821) (lf 7896125281440327368728) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124061) (lf 1157552657516003348) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621101266) (lf 9002920912068589207564) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 114248065300118170422165562) (lf 9002893903664964468772) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 270353) (lf 9150512894450206359592) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 1157540566243360838) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 7748515294555805351950) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 9224480013630762303526) (lf 3473689) (lf 3473689))) (node (node (lf 129205167038635) (lf 9372062982216054931510) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 1044916484389896200) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273269289) (lf 8560054943508725055508) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457359) (lf 7748542346939895201862) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 11074183301) (lf 3260771) (lf 8560235117180634153034) (lf 11074183301)) (node (lf 846773498580123812) (lf 9298239987019668127816) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769924) (lf 891802890870751240) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150634525732254580904) (lf 8560199058696801173524) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113809185431687) (lf 7526983229984559317008) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154581) (lf 738678858970333196) (lf 16443154581) (lf 16443154581)) (node (lf 64327403610181) (lf 8559955859918876213260) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827109511223) (lf 1126008766681628694) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107210760) (lf 7600977378459460927516) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 141303753916438) (lf 8523341879) (lf 8523341879)) (node (lf 9150562459341049888920) (lf 7453151216593801478158) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14093889002893308837950) (lf 9224317882944665042980) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 1468229559387799623) (lf 1157560358258262098) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 2105561) (lf 9224317870850037137422) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 9076707904856236048426) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597722763) (lf 3211639) (lf 9003056058540317540434) (lf 9597722763)) (node (lf 11745452199) (lf 9371909873022863589454) (lf 11745452199) (lf 11745452199)) (node (lf 14027448463) (lf 1044928579017981960) (lf 14027448463) (lf 14027448463)) (node (lf 17114734799) (lf 137448886583316) (lf 17114734799) (lf 17114734799))) (node (node (lf 82208726765350394861289480) (lf 7896026197850478526480) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 1157516373229092878) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 1125976880844029964) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117028512710705334) (lf 16375513110) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 119859250970780) (lf 9371864810638310735902) (lf 119859250970780) (lf 119859250970780)) (node (lf 466993) (lf 1157536166049300518) (lf 466993) (lf 466993)) (node (lf 16846119115) (lf 1098956382188781582) (lf 16846119115) (lf 16846119115)) (node (lf 3318163) (lf 93469628776486) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174565) (lf 9150666020136072118318) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 747674506507681800) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 1044916484389912596) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 9224480015829785559082) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1207006484530069517) (lf 3391869) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703057) (lf 9298239996915272777818) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 1107994367903711240) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161131920359472) (lf 882796790993436694) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1946361877) (lf 7895909108658213191704) (lf 1946361877) (lf 1946361877)) (node (lf 12685107371) (lf 1157560353694859278) (lf 12685107371) (lf 12685107371)) (node (lf 65426780905495) (lf 9076563773175485513740) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302006923448) (lf 7305676355290286866468) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636696838159) (lf 8043618178033072422952) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105505) (lf 1157560355573907498) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 8560036925811680657422) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 9002920926362240368678) (lf 3244303) (lf 3244303))) (node (node (lf 1044931881915957412) (lf 8043708257722201391158) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044953874766045382) (lf 945833992576417800) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638257831) (lf 7231871355800711905300) (lf 15638257831) (lf 15638257831)) (node (lf 3457353) (lf 9002956971651933814852) (lf 3457353) (lf 3457353)))) (node (node (node (lf 6346382602072256233604) (lf 6346364587667236257808) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1523894) (lf 17247158280) (lf 1523894) (lf 1523894)) (node (lf 63227757764691) (lf 1126027458379579400) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329169461) (lf 1107978974740693014) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087519273109) (lf 9372026936926361485336) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8389107757) (lf 1157560354097512468) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 9002956940865608237068) (lf 5973401685) (lf 5973401685)) (node (lf 140204578660539) (lf 7748524313849688014884) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319057) (lf 9150566937645734903848) (lf 1319057) (lf 1319057)) (node (lf 117111478853765) (lf 1157560357452955718) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587343) (lf 9076680867865308987406) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 8560172049193664806954) (lf 3440925) (lf 3440925))) (node (node (lf 1053937981860438154) (lf 9371864826031473524794) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8634004080183119200394) (lf 1125981278890524680) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 9224137730163476873236) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293523) (lf 9224281872839343685702) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 11208351879) (lf 3211625) (lf 9224317903835385970762) (lf 11208351879)) (node (lf 846773498580074636) (lf 9372081006510169096264) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 1107975676205760520) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8255266891) (lf 9224281845351552991252) (lf 8255266891) (lf 8255266891))) (node (node (lf 96217938911367) (lf 6420241635954756255760) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 1157533965281181708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 9224038646573628030988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113039213253971786519593014) (lf 1098989367538040854) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 972878685320454292) (lf 9372080982320913285148) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325103) (lf 909817295487451172) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 9002677718788222386190) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099733975230) (lf 9224416962136467374116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1324114369164197927) (lf 9371873825534146887724) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 118210990497927) (lf 1157559260223012968) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445732885817342951584) (lf 135249460641806) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244331) (lf 9002956957358282653738) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1171595) (lf 3375481) (lf 135254024044626) (lf 1171595)) (node (lf 105015105872015) (lf 9372062995410194464846) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966972619) (lf 1125993373518610440) (lf 14966972619) (lf 14966972619)) (node (lf 15772278959) (lf 747687700647411734) (lf 15772278959) (lf 15772278959))) (node (node (lf 114908697059469) (lf 7527172381168909221904) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639157) (lf 909805195020738574) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 90169349013516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440393785) (lf 1126034055449444374) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10478020867438799912972) (lf 7379481348182792060968) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564849) (lf 17248337958) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 7231862345302922264590) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 7748515307749944885286) (lf 3482023) (lf 3482023))) (node (node (lf 57727112224777) (lf 9371765743541136310324) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 945832893064773640) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 1125981278890541076) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 108864805060676) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112710479093899) (lf 3506559) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686383) (lf 9372081016405773746266) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 13556596744) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011328954544) (lf 1044926379994693654) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 29139004497941) (lf 6346436649659320827928) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325099) (lf 1157516373631746068) (lf 12819325099) (lf 12819325099)) (node (lf 135804250415315) (lf 8560172032700990390284) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979499) (lf 93469494558756) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 86441664369572614550765582) (lf 7896107275837910876200) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 945863684692525124) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 7305676343195658960910) (lf 6376087631) (lf 6376087631)) (node (lf 3440913) (lf 115459861659686) (lf 3440913) (lf 3440913))) (node (node (lf 1400875) (lf 9371873831031705026614) (lf 1400875) (lf 1400875)) (node (lf 58829174317131) (lf 1107963581577674760) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781959) (lf 8560036929110215540756) (lf 16577781959) (lf 16577781959)) (node (lf 3195211) (lf 9076843027138708570180) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7527046286980775231620) (lf 5829873768000938803216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 141300532297736) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107619411) (lf 1108019656671526920) (lf 6107619411) (lf 6107619411)) (node (lf 136905641205941) (lf 945863679390810134) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691192343) (lf 7526983236581629083676) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 141298653020182) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 9076842996352382992396) (lf 8120901705) (lf 8120901705)) (node (lf 1144052309766652090) (lf 9076689887159191650340) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 160531650773029) (lf 9372026945722454507560) (lf 160531650773029) (lf 160531650773029)) (node (lf 125907840311429) (lf 1044946175029739594) (lf 125907840311429) (lf 125907840311429)) (node (lf 778321) (lf 108861181181966) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 9224254835848416624682) (lf 3178789) (lf 3178789))) (node (node (lf 26941055131685) (lf 9372026955618059157562) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 107756703105032) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608430249) (lf 8560172037099036901396) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424599) (lf 9076743949046417866822) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1138823) (lf 3473761) (lf 9224416980828165046342) (lf 1138823)) (node (lf 97318390292621) (lf 8855365006862502707272) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 180232) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 7748524305053594992660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43433863553039) (lf 7526974222785304559632) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622741) (lf 141302814277640) (lf 12416622741) (lf 12416622741)) (node (lf 117661972979906) (lf 6272532573176966791180) (lf 117661972979906) (lf 117661972979906)) (node (lf 1135043461982748852) (lf 1126007667169984534) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3691241495) (lf 7379472334386467536924) (lf 3691241495) (lf 3691241495)) (node (lf 12684992669) (lf 127554154201110) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 9076897039547911536652) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606975708) (lf 9002920925262728740900) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99517413499013) (lf 7379508371979579588652) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 17248632906) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105567) (lf 9002920913168100835342) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 9002902914162754109482) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 134153975529546) (lf 40133852274697)) (node (lf 97318524510351) (lf 9298140910026889052236) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 945847186716147720) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925291) (lf 9224317874148572020756) (lf 1925291) (lf 1925291))) (node (node (lf 7600842263877932630150) (lf 7895981161854204739600) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577405111) (lf 1157559254048997388) (lf 16577405111) (lf 16577405111)) (node (lf 121510330785989) (lf 891789696731103244) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775440055) (lf 1098993765584617494) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12550643851) (lf 7527091324072197799966) (lf 12550643851) (lf 12550643851)) (node (lf 17114325175) (lf 1157562554194542628) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 765690004797308942) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 9224471005331995918372) (lf 2105599) (lf 2105599))) (node (node (lf 100617059360903) (lf 9150404811357684154414) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 17249026170) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 738671705165316116) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 9076843012845057409066) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624500363) (lf 3506553) (lf 135255500439656) (lf 13624500363)) (node (lf 3288719377) (lf 9372026969911710318676) (lf 3288719377) (lf 3288719377)) (node (lf 14966972559) (lf 13153894408) (lf 14966972559) (lf 14966972559)) (node (lf 1144046262452601006) (lf 945846087204503574) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 936845490254913678) (lf 9371864802941729341456) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416622745) (lf 9529729038) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 8560036924712169029644) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775456473) (lf 7453232293481722200100) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12684861589) (lf 7379517376979811090472) (lf 12684861589) (lf 12684861589)) (node (lf 1548449) (lf 1157533967294447658) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 90169483231246) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 9224254833649393369126) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402149) (lf 9372080995515052818484) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 666610811518697480) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 7453223277486374420500) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 8560199085085080240196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 95118293082253) (lf 963877535123947578) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 2105377) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 14093533192) (lf 16174948557) (lf 16174948557)) (node (lf 7986896979) (lf 882798990016725014) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136316053) (lf 9297942723055982067736) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056379) (lf 1157533965818052628) (lf 2056379) (lf 2056379)) (node (lf 135804653068487) (lf 108861046964236) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727731871803) (lf 7748515306650433257508) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270367) (lf 9371864816135868874792) (lf 270367) (lf 270367)) (node (lf 178125984563269) (lf 909835987185123398) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 9224137726864941989902) (lf 14967070935) (lf 14967070935)) (node (lf 3375385) (lf 137450094542886) (lf 3375385) (lf 3375385))) (node (node (lf 1342130966965370923) (lf 9150666024534118629430) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1486246157188972619) (lf 882786895388639240) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129454243913) (lf 7305676346494193844244) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391821) (lf 9076897070334237114436) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 10000375941) (lf 3162467) (lf 9076897071433748742214) (lf 10000375941)) (node (lf 97318390243469) (lf 8855419050058031251528) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 747687700647411720) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579048063176) (lf 9076689878363098628116) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1216014783430770703) (lf 9371648630159615164432) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16443220149) (lf 725157614727577612) (lf 16443220149) (lf 16443220149)) (node (lf 64327135158341) (lf 6124985642184786214924) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040562678857908) (lf 13288128534) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1253401) (lf 7600842270470639566876) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 1056790) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 6272559595874242691086) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 115459727441956) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284316102788) (lf 9150485875051465343020) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1468220762757857351) (lf 1157552661676752978) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 115458251046926) (lf 2105565) (lf 2105565)) (node (lf 3260711) (lf 8560199070791429079082) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989885655154697) (lf 3277173) (lf 9224471026222716846154) (lf 1188989885655154697)) (node (lf 11879702671) (lf 9372062994310682837068) (lf 11879702671) (lf 11879702671)) (node (lf 14027448523) (lf 891806189405683720) (lf 14027448523) (lf 14027448523)) (node (lf 17114734827) (lf 9224416953340374351892) (lf 17114734827) (lf 17114734827))) (node (node (lf 1187857) (lf 9371720687753653223440) (lf 1187857) (lf 1187857)) (node (lf 16577388711) (lf 141296773808142) (lf 16577388711) (lf 16577388711)) (node (lf 117112149942421) (lf 9395421196) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050661371723990) (lf 1099005860212703254) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14698373259) (lf 9150485867354883948574) (lf 14698373259) (lf 14698373259)) (node (lf 9371806279240076607646) (lf 882796795087323174) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 945833992576483342) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 7453250308979743342630) (lf 3187075) (lf 3187075))) (node (node (lf 1035927981531652230) (lf 8855401021365870575662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 666609712007053320) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 891794094777614356) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 137450362978346) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217707533) (lf 3277179) (lf 137455463252086) (lf 42334217707533)) (node (lf 7583703085) (lf 9372026971011221946454) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 945864778902454280) (lf 5436465169) (lf 5436465169)) (node (lf 1657395039200673872) (lf 1107975676205760534) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 679959) (lf 6346382606463792283672) (lf 679959) (lf 679959)) (node (lf 16711622809) (lf 1098966829294845966) (lf 16711622809) (lf 16711622809)) (node (lf 47834326425623) (lf 7748398199865981878284) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360920) (lf 9076545771971115532324) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14832607389) (lf 9150404808059149271080) (lf 14832607389) (lf 14832607389)) (node (lf 2105529) (lf 1157552658992398378) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 7305658328797149446158) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 9076689888258703278118) (lf 3244301) (lf 3244301))) (node (node (lf 128105521160357) (lf 9298077847537477845046) (lf 128105521160357) (lf 128105521160357)) (node (lf 972891882211819716) (lf 882783596853706760) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1908967) (lf 9076536755975767752724) (lf 1908967) (lf 1908967)) (node (lf 3293511) (lf 9224281871739832057924) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112710479093893) (lf 1144052856904466556) (lf 112710479093893) (lf 112710479093893)) (node (lf 12483739828) (lf 88520618311688) (lf 12483739828) (lf 12483739828)) (node (lf 16174948497) (lf 15570108424) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 1044928579017981974) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136283269) (lf 9371864807339775852568) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107771) (lf 10805739540) (lf 8389107771) (lf 8389107771)) (node (lf 1108004270019068102) (lf 9224281840953506480140) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114248139087094465260372026) (lf 9076680879959936892964) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1319071) (lf 9150539916047970631720) (lf 1319071) (lf 1319071)) (node (lf 125907840344261) (lf 1157552660871446598) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 8560172033800502018062) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 7305793452179133595690) (lf 3490073) (lf 3490073))) (node (node (lf 102816082649227) (lf 9372080996614564446262) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410282221707) (lf 9932275720) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642313) (lf 93468420816916) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162451) (lf 8560199086184591867974) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 13221666949) (lf 3309923) (lf 115462277578826) (lf 13221666949)) (node (lf 792728653582860428) (lf 9372026963314640552008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936861435992506508) (lf 909817289648668680) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9150666052579047833768) (lf 111060607123476) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938927759) (lf 7895918111459421437968) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 1157516373094875148) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 81373255860236) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440148023) (lf 945866977925742614) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107194376) (lf 9371864809538799108124) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 1157518573728776228) (lf 4228243487) (lf 4228243487)) (node (lf 1794139) (lf 7748299121773691174926) (lf 1794139) (lf 1794139)) (node (lf 17114816759) (lf 127554355527716) (lf 17114816759) (lf 17114816759))) (node (node (lf 1324087980348211239) (lf 9298077842039919706156) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 1126015366369067090) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 127552879132686) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 9224281857446180896810) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1155211) (lf 3252619) (lf 9076843034835289964626) (lf 1155211)) (node (lf 105015105904783) (lf 9150666037728258162766) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439695047) (lf 11408850952) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114734767) (lf 9076897043945958047764) (lf 17114734767) (lf 17114734767))) (node (node (lf 82209907429036952849072140) (lf 9150404794865009737744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 765700456868823054) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 6125057699778824273932) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050110474928310) (lf 16509747222) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119859250954378) (lf 9372026940224896368670) (lf 119859250954378) (lf 119859250954378)) (node (lf 96718788214909369626001440) (lf 945847192018108454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675210) (lf 1107963581577740302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 9076563787469136674854) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 9372026949020989390894) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 765688905285599240) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 9932292116) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 7453376426261984362564) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1207006484530167821) (lf 3416479) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879702701) (lf 9372026973210245202010) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 1126008766681628680) (lf 7583965257) (lf 7583965257)) (node (lf 16175145169) (lf 891803990382395414) (lf 16175145169) (lf 16175145169))) (node (node (lf 5704458261) (lf 6198817661073102192664) (lf 5704458261) (lf 5704458261)) (node (lf 1548475) (lf 1125988427059118094) (lf 1548475) (lf 1548475)) (node (lf 103367511432038939215151126) (lf 9224137725765430362124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854496202495295672) (lf 7453250307880231714852) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52228882882575) (lf 9297996775047603634216) (lf 52228882882575) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 1125993376136511530) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 91268994875406) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 9076707902657212792870) (lf 3293455) (lf 3293455))) (node (node (lf 1044936279962468516) (lf 8855364996966898057270) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874766045380) (lf 1044913185854963720) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2023655) (lf 7305658332095684329492) (lf 2023655) (lf 2023655)) (node (lf 3490121) (lf 9076743947946906239044) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7526974222789667537028) (lf 7526956208386795044880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 141298384551944) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 16375513096) (lf 5839167571) (lf 5839167571)) (node (lf 13724936103172250681428) (lf 1125993373518610454) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 954862087250813060) (lf 9372062965723380514840) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8389107741) (lf 90170758299670) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 9076743917160580661260) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663447770) (lf 8560181053094384680996) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1351717) (lf 9298140890235679752232) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 1157562556476244038) (lf 125907571875973) (lf 125907571875973)) (node (lf 14966972575) (lf 9224254820455253835790) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 107763548586026) (lf 3473693) (lf 3473693))) (node (node (lf 1053944578930204810) (lf 8855419042361449857082) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634058123378647646346) (lf 90162369576968) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282160193960348811304) (lf 7305793440084505690132) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391829) (lf 8560235114981610897478) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 13355835527) (lf 3309929) (lf 127556905664586) (lf 13355835527)) (node (lf 1433647) (lf 8043735291414593568844) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1125990074983677960) (lf 1695823) (lf 1695823)) (node (lf 8255266859) (lf 8560235087493820203028) (lf 8255266859) (lf 8255266859))) (node (node (lf 113810124955783) (lf 6715389541134645952528) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 945844441829752844) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 738667307118805004) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113038991888536552793096246) (lf 1107996566926999574) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118759605141657) (lf 6715371534432717832222) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819325087) (lf 945846092506480676) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 9076464695083194810382) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 134151425392676) (lf 2105473) (lf 2105473))) (node (node (lf 100617059377319) (lf 9372026947921477763116) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151111) (lf 1157560359734657128) (lf 118211393151111) (lf 118211393151111)) (node (lf 876647) (lf 137448483930126) (lf 876647) (lf 876647)) (node (lf 3309867) (lf 9076743933653255077930) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 137453047332946) (lf 11476787339)) (node (lf 12819226791) (lf 9372081009808703979598) (lf 12819226791) (lf 12819226791)) (node (lf 13893197967) (lf 891820483057057800) (lf 13893197967) (lf 13893197967)) (node (lf 17114456239) (lf 765702099425329174) (lf 17114456239) (lf 17114456239))) (node (node (lf 114910844559503) (lf 9150485859658302554128) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639145) (lf 909815644944941070) (lf 12416639145) (lf 12416639145)) (node (lf 8117540287063797563540) (lf 9076536751577721241612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643749955258445950812216) (lf 1126035154961088534) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958036) (lf 7895990182247599030312) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564833) (lf 1157559255793827878) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 7305649321597894688782) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 8560172046994641551398) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678582280) (lf 9371864822732938641460) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614661) (lf 1044912086343319560) (lf 114912455614661) (lf 114912455614661)) (node (lf 1099005867796758692) (lf 6125057704176870785044) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227973) (lf 9002902928456405270596) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112711552835723) (lf 963877532305375248) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 9298276037806919712880) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 1098989367538040840) (lf 14027448521) (lf 14027448521)) (node (lf 7986913395) (lf 11140382742) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 6715371531134182948888) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564859) (lf 765700457271476244) (lf 1564859) (lf 1564859)) (node (lf 135804250415303) (lf 107761535320076) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 9002776810074652622884) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12819095695) (lf 8043681228427855724584) (lf 12819095695) (lf 12819095695)) (node (lf 1728707) (lf 1157552660737228868) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 7453250295785603809294) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 127554489745446) (lf 3457297) (lf 3457297))) (node (node (lf 32438747504683) (lf 9371900852629469298742) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 81365337014280) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 91269397528596) (lf 16577781927) (lf 16577781927)) (node (lf 3244363) (lf 9224416979728653418564) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7527046286980976582788) (lf 6346382602065745772560) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11363716799950966136868) (lf 111061479538696) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7718264915) (lf 1126034055449444360) (lf 7718264915) (lf 7718264915)) (node (lf 136905641074869) (lf 1044942872669356054) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5838675991) (lf 7600770212876601507868) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 141300532297750) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 9224416948942327840780) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 9224263839749136498724) (lf 2072701) (lf 2072701))) (node (node (lf 160532187643941) (lf 9298275998224501112872) (lf 160532187643941) (lf 160532187643941)) (node (lf 8412670172896167502018) (lf 1157552661139882058) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194915959185433296928) (lf 9002902898769591320590) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 7453376411968333201450) (lf 3195173) (lf 3195173))) (node (node (lf 33538124898341) (lf 9298276008120105762874) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458688581) (lf 108856348950536) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789388489) (lf 107762072190996) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359067) (lf 9224317901636362715206) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p37283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe740b1912516222794496810311d50176544872710ca1cb439585990b2a163c1aa8353069e0d241a0805d12a61a3c1b6914b082a10741eb90ab007618442d984c7001e003400f80c7224a22e401288ea8d1f1ca439389ef0e5627b44ef866f0e5a27ac02e89530be22e6c1b7cba306cb16cc397405d8e4e219439587290b3216542c7835506a60d3c1a491b117460d942f183d707aa076c0ec836d06de0dc401089df0d1e0a6c578812111d6037c488805d02a50d968d88ba30b32163c5cd86070e5e0db41b2841c8e5f1cac394868486cb06c41fd8a8907561c9c2cc85950b1e0d541a7848d06da452c5b1841506ca00ec3dd87bd0e5e1cc43c4874713ba46d48dccaf1024223ac8dbc111162146d639388652367003c00649dd95120eac393801f00420e640188acd167a27740438196a3631c9c39589ed0e5227bc43285990b2a163c1aa8353069e19ac337867113be26f41b6914b098e03b420a841d001e00ec006801f0042031c8ab807489ef1c9c39589ed10ca13dc4f2839d00191cfe39f882b0ca145c6393886506a60d24552804f131645c410c51af883246b6022800ca357060c10e405d80ba00328d4c7290e4e05044f751a78b661a128cdc04900d622e40b6919aa34b17348d1c39323430da48cfd0810f8d46762ca834f220d466e22d80b8a33309548cbc45b0ca9465617b85450d861c1441f885710a9418683081e4a26716641aa835300d6032224ec49d226620fa8c8d19106d5464e2e78610a3231f143c38180a31f436c0cd518d8f0a462e40087c2a31317f42d851878bc216c28c2c36d0d0905062a282f70281460e2d4872b0e52460614d8686a2ff12ec342517d93ba1594496517b8a8a050a8bcc36722ef16943dd91759092203a324cb51154a080459146478c9216b432351738b2a0d541a7811ca2e3010c006516f85ce09d28b6c6650b4945ae2dd909ca2d300f409c51678bae19028b2c2e70261458e2ec83a8a2c31cac39385d70d5d457e01b800ca133100484c50cf8b32165400983d68e8b21243a247938f26433c1c9515d86a60d04010801f0485456e01e800ca2b31cb439385a70b5219028abc25f030607421d4c35b0751452e232914aa26f161c3939136824f049c00651558b6a0e1a8a9c03700f145260b8854d2291216642c8714a2a305c417e831b06ad453e2db8190a29b095c10c514b86da0f3a8a4c5690b3944ee1ac845f0ad2450c89d859d07d214241c3465d8e5a11ac32e5147834207428a2c72d0cb9450e2a38549070d45061f48448a277117c89d859c8017001c0058045089217641d3513f86b20e1242cc859066d44f60c181daa2770f04224513986b60e640065137889218943215135806e01d2406c741101944ce42b87f690131cfc404857ea2630e6401147eb90161faa42cc7b110b62162897c1d900420f52896c50f0da944ae2c583d6a25316d41c2512785c22c9e15582748c1b183436b4b25964a2c9c1ab512582e6441c2ca8356a247050c141877510861ea2890c5d50b61447e180825f06ad44762de8414823305cc08c4b2b8a1211941b683d695b72b6c56e835696532ca45958356a2370b0407851198042003288bc623220943ce1ac90f2a22b196432251138a1a441a888c6211bdd443e14880f0a21b2b7c5708356a2170f8c84ad09503c944260b98511023d441e0b9811e90a3200442850b58b4a42d40cc51058bb216c2881c6272203175c2d8478d811e1e343aac8370ea943fe2de85b0a1fb0d7431683f8a1f71c5c2eb86b6a1f318ac17281f8a1ef188c2d843a186b60e8238ac7210ac61c5287ac7250ca60cdc41388290f6943ce2578488a1e3215c41150ef906e2132876c35907860e82875c5bb0b6143a614d8192a1cf175c35a50e58cc21692836c35306920064009821c8f9f20043e747338e6641b2871c21f03cd438611081e6a18b43141c850df833243760bf90dba14a1e22858c0352161292e396872b14951cde39b87a0a1b30f9c86bd09503cd43568448390a1a71cdc3c950d18f260e54867c7370fa11d4e4258752a19b1734396872b0c1e18441d581b10722432e0cc87cf10021e42864c5cf0c1d431e00a800ca18b0ed454649e78e5a1cac2f985f513cd1fc63f88394949717cc2fa8a4a8fe31f2442587f0a137426c2d250c3906e1f7a3c3c7370f0d43060c090bfa14a1e623f7d0810fdd42f6077800c8feb20043fa50bb809e2a923f9c8210fe542e61e1860ea16f169485ac78b10962042859c4c90d5d42c6009800ca15f038457950ad802a03e2855c5a70e5a1cac2cc85950ba60f3c30c50a98b2a163c00a8019098d429e2568684a14b21243be50a3a1220f9282ed05d0fbd428601a80a6a13f1a6c4dc4a3d8d2e28f284ec72b0e520a4c343509b902e424c1f3509987ca425e8418366a12b1e7c849c8010fc542463f185a50e6a205a847c035211b007c006508b872a422683787dca10f0f94842c36b21071f6c840c8490f7541fe395872709ca1aba83ec1b1033141ee150819aa0f300d400650778cbe169283ad05b03cd41ce2d2839520e32044837c84b0f9141b63ce81e4a0bf169482f81e6a0d720dc3ce50698e66419e40985a4a0cb1cc43c5819ca0c713ac35750618b4a417e3ce905d906e204a82dc79b20b3212c3c550578e5a1c9c11a8642a0ab0abc829c5df0d61) (ReplayFast.packedGroup 6 0x259a13fc7270e5628bc3968a2b0e5e004413f89670be21ea40c785b7173522e683885a48f531cac3938a2f0e5a28ac13f89670be22e6c39587a903121cb413f91928f531cac3938a2f0e5a28ac13f89670be21cbc0088729146226fc0c886710b7616dc5ce427f8e5e01240bb87270e5628bc3948a310e5a28ac38f87a9140a13f422b85ef040626640c189bf0ce20bc415a86c304fe20fa3d1c72b0e521a1a101c24f05ea080c32a90f10f451ea639780110e4e1cac5178729146216541aa834f0f5219c433789bf1442060c544892d01da22e2496c59906aa0d4c03f807d006a031a3d4c72f002201240bb872b0e4e28bc3948a310b3216541aa8353069e1ea446380c7006a274448b807d0a8a0bdc0c189bf056a277406980dd125927760b4912293a30d5439780110e4e16541a7806717462a242dd8193053622e60908af1236e23ba3d4c72f002202bc3d4818322a51ea6393816d0e5e01240bb872b145e1ca4518859506aa0d3c4df82f1056a22e4477812101a60a0c3d4873b0eea05148bd891691731cac3938a2f056a1ca451882f10e5e00440bb84ff006e22e413fc7390f4e09fa45cc72b0e4e28bc15a88690e3e20fc36185e3137a0032397c72b0e4e28bc3968a2b0b3216541a9834f069222e42f185ef0be228144b3872f04320f540ec85e1139b189c82b49bd8b3216541a9834f225d262e01081d88e5f1cbc3938911118e163c1aa834913322a945d1804b0b76245c0a9829b002a064a397c7270e5628bc3968a2b117217c44b38911118e1ca4518858f06aa0d24338866f137e28840c1818513321cbc48b80ed02a524462cc835506a6032245cc72b0e4e28bc3948a310b1e0d541a488b9137e262c4de8911122e054c5d180ed0cde28824decb9b0e5a16dc395919293172e6c39388b9137e16dc395872d0b1e0d541a4829b02a6245c4889192925b048447749118e4e22e44df859906aa0d4c0c181851332032439788c691d716dc396872b0baa071c30848b9973616dc3958727145e1ca451882770ce221963438ba290ab1ca4393884585ca1be2411c5a520ba0f8a3e9c01d00191e5e1b3875ba31a05f23a0c3530692087401c82148e5f04ec0fd804b00fe2a9230cc2a114e9185e30c85a70c2d1c1639587270bae1ac2327ca7d14f60ec4543436f8d860ef442288290fa9094e00c81da83830d4c1a781d880bb1cb439587270e3e16542c789eb13da01744e6845709fa17bc1b787050e5e23ac0b582bb0382262c1278655104a1cec3b587d30c9e045c12983bc8c9f193c02487270e5e23ac02e89cd0b320d541a98027019222e2327c7270e5a27ac02e89cd08ae1cac4f685ef0e5227bc0e0898b0e3e093c32a88230e721e8c3b98705174619c44de82f50e5e23ac0b5836f069e0d241018177053a03b48d4891083831c9c39788eb0e0a0dbc39689eb0e5627b402e89cd0bde1ca44f788650b320d541a9834f069224b433889bd038227445cd8741053a085410e80ef01da00e4327800d00ee00ac0638953003a455a3a0c72d0e5606240c186188c9f1c9c39689eb0e5227bc39589ed00ba27342f785410e5e23ac15d870506de13f422b871f0092193c0b585950b1e208c41287390e761f9c3b58405022e094e1b080d3098d0706393872f11d605ac39689eb10aa0704024807300d6244445c825523361d6c39c87732351070642a87270e5627b439489ef125a19c44de872f11d60aec39689eb00ba27342f784fd08ae16642c783530692107410e836102ee060c1de89530fb2094c0e087410f2d24b63828ba290ab1c9c39788eb00ba2734013913311711cbe1b787270e5627b4397917301ce03944de8911056a24b2397c36f0e4e1cac4f6872913de19c44ee89bc8e0b0dbc393872d13d61cac4f6805d139a17bc27e84570e5227bc38f859506aa0d3c335872f0b661a1c4ef898b049e0bd432a8823104a1ce439d885510821c1436185450576244447580ed0239277e39785b30e561ca4396805d0c1e1a1c2ea8619069e455a4eec0e722e524b6393872d13d61cac4f6805d139a17bc27e872913de1c7c8ca436f8e521c9c4f7872b13da277c337836f0e5f1c9c39689eb00ba273439589ed0d1f17bc5cd405d8e4e1cac4f6872913de16642ca805d13be19bc5d18097234e0f5a04bc72b0e5216e4342405d8e4e1cb44f5805d13a2114c39489ef0a821cac4f6871f0b3216542c7835506921cbc1b0809707aa178c34787bb1172095432a88230e721f9c2028049009a24440a980ed097626f43388ba28f771c9c39687318b320d541a980c701260254323468f8b32165404b83d50bc61cbc1ba83610e4e1cb44f5805d13a2114c39489ef0a82219438f835506a61cc402484050fce1ce4411865504aa22e427bd0b1018d025e397837506c21c9c39689eb0e5227bc02e89d114ce114c2a0872b13da1c7c1a9834f07861a3c5cd85f112a607642f081af0e62012401b840509ee1f9c39c8803104615fc04b88b904aa194204bc7270b320d541a980c70136025c8be47318e4e01744e8859906aa0d4c064917111711cbe393805d13a216642ca835506a60f3c34787310e5e032455288b9009a45c407589108e5f1cc401b872e8e632a242ca872706aa0d3c8dc472f801e16542cc83cf0d1e1c9c432800c8d1f1c9c2c3835506a60d3c1a48341003e)) (q (ReplayFast.packedGroup 6 0x127400f801d16ca178c35686c10d861a4433586bf22451ab606987270e5a467447a816b00921ca453186ad107d43c652380ed13892d962cc859506a60d3c0ec83d5104d1afe39687270b2a161c1a7834109e20acc527810500b91276393872d233a23d42cc85950b1e161c1aa834102c624dc24e86bf0206293c897844909d628e45b28483095e295c20a817907b62e1a5b2c001233a21a60a280f28d7f034c393872b0e5a29848ce88f5057613fc0b580490e52298c08987690d5b1ce43b9814321551276393872d0b0e0d041aa8163126e034c3958a61233a23d415d84ff02d61ca45318869081a1274527810302261da439c8b6521551276393872d0b0e0d041aa8163126e034c3958a61233a23d415d84ff0e3e165489784eb09e211cc34886ad0cd612c435f849d148d1ab62c385950e4e1cb48ce88f506820d540b18937225e13c400385992246040402e90f10d5a44cc89b81a7004544ce393872d10da18941fc512f8e5a1c9c2cc835506a60e7c1ce8a39018e285c4648027010a29b2434c7270e5a161c1a0835502c624dc003919d11ea21b43958353069e21a48918103149e44bc1f983f521e216a42d68021073a209c30781d8a25f001c393872d10da0e7c878862507ed448e06987270e561cb4530919d11ea0aec27f816b00921ca45318b13022619bc3388769148e271439c80ed0ee6050c48d50f18b0e165429884eaa1d71c9c396859906a60d5406388c90b2a161c227845908aa28e450b8179089210341e750af8b2a0d541a7800f024142ae0a2891aa0bb441c47a4b658b32163c3b98143009210725afc4cf149d1956124865496b72a2c1d98b648fa701043e949dd8be62772477c6b116e9050e17b8142856b0ad4361464f91de193c5ad83b516bd258e14880f681cb1cb439380e50bde258a072c72d0e4e039450b505786a60d3c89e47a98be21ea2517c48d01e528ae3bc815a9443011c0064a058e521c9c52485990b2a2d8c1b183cf143923de00b8386906b005c8aa4703909620d202dc70300b5016602c800c80b7016c0bd872b0e520d4c1a788f703b60a6c4fac5bb0d0d23be32783b911dd26665b88741972613345d2417b8b2a16641e7872d0e561ca42d9861723021cba02dc05b0b66174c396872b0c22183c1d5835b16c60d4c0d885b310d205e439587290e4e16641aa86870d0a266413b829b091a03bc0068741125a03245918aa502f60144027888e93db1cac39482950d0d27ae13b868693cb003c4efc03b001905ee0bd918d06d1274606488c880b721a48ce805a91ef16642ca83d70e5a1cac39388f71736298450b89638bea25f248bc5bb0321016e1ad8353069e0d2448b81db053600542dd8193001a03c402d80430431245e2cc859507ae23dc4134735930617bc39a48f78b3216541eb872b0e4e2e6c5b18a890772039450d48698e4e16642ca8353069e1c0c4e883d710d200840ec8b9b16c62a2459e81bb0772258a434c0090e06274448b80e306a60d3c43481db03b206948c190ea90d316642ca83d70e4e209c43488f7173603962f8896281c71cac39480e501c61a224eec029150d27461b28916937f1ca4393872b14ca1cb453185990b2a0f5c50e85ef004e2a1a4d6c72b0e521c9c532869714a1266639587290d0e03b434249678e521c9c2cc835506a60d24064821d119624d685d89a2922f000414a919d01e123de2f7864f16be23be1d98b6e90d31cb439585950b320f3c30b8727143623dc4c0802b0c9d209e396872b0c2e1c9c53088f512fa285c2fa873580562a1a1b2c5b30e561ca41b280ed0d0d1cbe396872b0b3216541a9834f03a20f3c2ea860e8e0712ec04b42b98ce242ba13fc6c30f4e215c41f420386d607ae8c6817e82f307b40f581790e4e21a48af41eb83d6007410141eb951209fc591872706a60d3c0f542038e5e178c3968727145616641a98355018e231c12a871f08b61954413873d100e1ed4412873b10822b34533872b145e1ca45188587069e0d241a08b11224a058c477893509fe0aec0ab81550d8615fc381833683db05e413f872706920d4c10e89990c922444463804310d200345528b23069e2a240588acd003a07ae0e88b3d036e259a0bcca890e5e178c13f872b0e4e28bc3948a310e3e16541aa834f06920ae4007812111de13fc15d8179118e018448b8af1232a0374335829d137d05e63958727145e0d541a785950572003c09088ef057613fc0b5801300921cbc1a9827f02f2259c0e885d50bc61ca4518872d1456095422d8027140a181c101899900da245c17b81eb137e1e8c33880dd15e507ae1a4835304fe085439785e30e4e21a43958a2f0e3e0d3c14e866b0d8616c442081eb03da1cec4d689f50f660c3419b42038e3e080c32a8b63104a0d9c39d87c310821cd436187850ce205fa15cc34f06a609fc393817912ce074400180010b320d541a4821d019226644638649154a012c0588917159a08cc0f88123014505e613f87270b3216541aa8353069e0d2415c821d01922664463802516462a944778179009604844df80e9122d0ae63958727145e0ae40d8872f0bc609fc3948a310e5a1c7c2ca8355069e0d240078013024242ac477861109fe00942d988c7053a01844df89170ce246523d4c025150d1cbe13f87270e5628bc3968a2b06a60d3c5cd85f103b6) (q (ReplayFast.packedGroup 6 0x19c406e82808167145c022813b026e145c0228b11027602d4396872710da16542c38355069e0d0409981630666047405988f501ba037c4e28a4704da01740828a4f05de1cac39385990b2a163c2c385ad0d6213c421d801f07e60e94006837508390cce28b8045027604cc17183d916221ca4393872d14c60bdc2a28169016a21b41a9834901a604fc3b887430ffe146c2398219133e0bbc2d682f5001a005432442f58b0e0d041aa81630e5a1cac3938595233a007c00e88f509d61abc35f42ef8b0e0d041aa8045027604cc0b180b50e5a1c9c43685990b1e0fdc1fc841d013e0bbc00640b3816a1cb4393859506aa0d3c08e8a9311ea1c9c395872d14c20aec27f872914c60bdc2a28169016a1c7c2cc835506a604fc3b987390ed2200c08b857f01662742177c72d0e4e005c1b8837b142e291c17a82ee862f00fc00643138b7a0e12188c04100190bbe393872d0b320d4c1aa80b5019223242ca834f024229c401388f482871c9c396859906a60d5405a80c911921fdc3b9872914c615140b4872b14c2163c33784fb05ea050c24f804d06c20bba17ac72d0e4e16541aa834f01a6037c09088f485df10740f642b989761072151c05b174509fe395872720a9050615786b0816b050405a87270e5a21b48af42478e521c9c3968a630a8a14fc48d80ed148d09163958729214d026e2cc835506a6026c06341418e4e1cac3968a61233a23d4008800f0026091c33582bb09fe1c7c1a9834f0622076c2f186c310821cec3d9883d0e861eac2d987a3028224dc15c8195048a017408083130545091e39487270e5a298c3958a610b2a163c1a7834904fd050605a872d0e4e21b401b800d001e00dc05a87270e5a21b400680130022467447a872914c61cac53085950b1e0d3c1a4827f05ea45ac33587270e561cb4530919d11ea0aec27f871f06a60d3c18881db0bc61b0c41f88410e721cec3b987b3048a09d4393872d233a23d40b580490e52298c09181411235091615c87270e561cb4530919d11ea0aec0b5872914c61c7c136819f13fa26dc177830d066e091c12288c900c6267a188c013233a1cb439585990b2a209c86783cf0ba616cc30842f5a2d600dc05a919d0e5a1c9c436872b0e520d4c1a786870b66003486781db104d0bc65ad8b72857302d4396872710da457c393872d233a23d43948a630e5629842cc85950b1e0d4c1a783490022003c00981d1104e433c1e785d30c2216cc13fc4c7053a291c15c89c4834b16d430740b58e4e1cb439880b482bb16641aa8353018d045639687270b3244dc32340b5822a1c9c39688c9233a23d42cc8353069e06fc05a8a17004e057412681d90342069489b82f0849b1cb4395872706a60d3c2e7860f0b5216dc8a3864282bb1cb43958353069e00740e08a7503a21afc2db85d10c1d02d608a87270e5a23243958a61233a23d415d84ff02d61ca4531871f069e26f42f184590102007405a8a39089e09fc4db809d126e15940ae8333049a267c8ab89c50ce21b0c41e874314550576393872b0e5a29848ce88f5057613fc0b580490e3e0d3c1a080b70eba0bd439d831302b909fe393872b0e5a29848ce88f5057613fc0b580490e3e0d3c1a08247016e1d7417a873b06220576420805d0d821a4415940b588b200740408115137a178c393872d233a23d446481bf04fe1cac53082bb09fe05ac024872914c61c7c2ca809f014224dc4db8317048e0bd405b80b50afa1154088817902ba452c3bc8a470e8619bc41e86c285eb1c9c395872d14c20aec27f816b0e52298c38f834f0eba1d7c39d873d10821ed436183370ce20bd44e29157133d1166393872d233a23d44648115037e16542cc83cf137a17f400380010b0e0d4c1a7834105e2112489b840d0342090c03c820b03a10bc608a87270e5a191c128c72d0e4e0d4c1a081a10486189c32041bf800e000439687270e56161c1aa8353069e0d0400f802102c607640e889370ba616dc897860f149e44e40818a39010a2aba08ac7270e5a23240038001233a23d40b5804912fa00941288827022a1cec3ae80b9016a113c0408a39227243aa08ac251004a1c9c395872d14c20aec27f816b0e3e16642ca876b0f2a210408a828307aa178c0df86c1032a1a4435f4283800e000439687270b0e0d541a09139003e28e45368163010a24da13fc7270e5a232424e919d11ea09fc1418455089e11640bc8a39142e0bc44be802514e10bc6000872d0e4e001c89c849d0e52298c3958a610b2a26f48a58607148e19bc3428af284ff1274393872d233a23d4126899f04fe29c2141c7270e5a232424e800700021cac530919d11ea0aec27f80490e52298c2ca858f06a60d3c3568027004a285c4be90ab03a209fc03c82830cd619bc523836d098d0a0e8b58af284ff0d3c1a987270e5a00944be90ab03a205dc0138a17137a178c3958a61057613fc3948a630e3e0bc48ab89c50ce209fc14150ab8e5a1c9c2c38355068200740d08aab02c626dc041893685e31ca4393872d14c60d3c17b82f105de246c4e289fd22ae048c00e81a1126e2aac04189b6893b1c9c396872914c612742a290aa8d5b05ac08b80b90ed6210c3ae43658e521c9c3968a630e56298407689c50ce223d42ca801f003a452c5b28a1706ca009c545449d8e4e1cac3968a61233a23d415d84ff0e3e) (ReplayFast.packedGroup 6 0x23e414083610e56299415d866b01661c7c2f7828315da0dbe0888b0885031ca439383550b3216541a983d7137e2874465864f003e031a02cc7270e520a044e3805b0e56299443780b306aa16642ca8353069e016409083d711f228744df85ef0c9e232c54380b5018e00ac01a898303b6061400640598e4e1ca402d8059143a02cc39487270e5629942f7886f06aa16642ca8353069e048454388f9004e232c27b80c880b31c9c3948281138e016c3958a6510de02cc1aa85990b2a0d3c09083d511f202d40098333125a415c4c187a900b2232a199c0e90e561ca48c2428388ae17bc27e836e850303a4395872913d503a62dd85b305060e140748280850716e402d87290e4e0d542c7834905060ccc0a989a314622a94028891c870b1ca4393872b14ca02cc1a9834f219e42bc50e88f903b61cd2074c5b30b761ca4393838501d21eec46543858e521c9c2d985b90b3216541c242818e521cac2d985b90e4e299443780b30b3216540068281079a1a3c50e4281806e02d2071c7290e4e21bc8af80b480b71ca4393886f0b32163c02d80e313da169c2d485b90502279420a413d899e2942071c13d0e521c9c1aa859906a60d3c00080e3089e008400f81d1018e232c07485b3030d113e39487270b3216544f685b90b660e161e6864f14390dc635982b8827b04f414189ec866316cc0adc5d10b6104f602d813d081a02cc393872900d6232c22d825500e6003c02480d30e56299443783530692467447c80f101e60aec27f829b0d061ab410a8025004e18b44df89832312287209ec0b30e4e1ca402d806b1196116c12a8073123a017c007804901a621bc1aa858706820dc48d983850b66056c0bd8a3f027a058c49c417b8e5a1cac2cc85870892173c1cc860e82b70d542ca834f003e047c0bd84bb01e504f60b680850aca02dc3ac875f10b620a43bc877702b60cc409e438581d20d921b8c72b0e5216642c7829b082a12ec344436581661ca439385990b2a0d4c1a781db07aa260c151c9dd143903a639487270e56299405983550b2a0d4c1a7802103a6047c4c187a911f1038e2dd90e8816b1cac39480b500b60ccc2dc917e816b038c05a835b01d20ccc2dc872b0e520a8c34240e986aa0d3c2ca811d0692163c0a987270b320d4c0bc8af116222a9407480c91512044443d43338b320bde2c7841c848b16e412242b98e521c9c4d682b914a10bd6246868485df174c1eb41878e5a1cac17740e3850602d41ad80e3030e0032177c5d30c21061e0c387a28573041458a42a386f60032140c5990b1e0a042d8428386a60d242dd821c850316e420e424786b610e41fa41ed843e191a0dfc0b30e561c9c50085f112b1050e2dc85b081c70d4c1a4821c818b176432040b58b32163c1aa83530692011401e8043018a02d40a980e3027f05e4393835306922a9410c80eb81d2223c02888ae81d30134027890a81c7163c022813e816b16642c7841900b502ce0f680b501660a0455340b3828602d4393872d0166246c1a4858f06aa054c394872b0b32038c15c868881c71c9c39680b312360d2405a858f06aa054c07480e3028621b42cc80eb235e1c9c39688f50b320d4c1aa80b5019223240df897d104e009414140eb8e5a1c9c1a480b50b1e0d54059891b02a603b4523824701d21cac53080e311ea0aec27f814303da034c436871f0b32165420e83610b72127c1c287f707aa1ce42f1883f0d8503a6395872901d203ac344428182861c9c396859906a60d5405a80c9119207b42c783490166246c0a98a8b01622b44140801708390a06393872d0b320d4c1aa80b5019223240f68a8b0b1e0d24059891b007a467447a802512fa050c0a9886d069e003400e836512c607420a1c7270e5a16641a98355016a032446481ed0b1e0d24059891b02a616541a7805b1516050c4be802520b907b61a480b50b1e0d54393872d0166246c0a9872914c61cac530866f0ce243c20b4c03d2119050e393872d0b320d4c1aa80b5019223240b4872914c61cac5308143138a19c42c780b506920d54393872d0166246c151815282d305e405a872d0e4e42ec4cf40b3816a1c9c396859906aa0d4c06488c9016605e40268aa482870d4c1a491aa8167163c05980b5027f166420c40b38e5a1c9c09f80b3148d04fe393872b0e5a29841a9834106920d3c89288f5057613fc2cc8355016a0324464872914c60bdc2a281690e3e165433780df028604fc39c87750ed220fc39d81170d861fe401385e3093e285c1b083d681671c9c396835306820d241a78b11224a23d42cc8355016a032446480b314ae14c4022886d0b2a161c140800d05de07b4012897d137a06fc2fe84eb05ea293c081893683db1c9c396859906a60d5405a80c9119216545348283009a452c0f642ef8e4e1cb41a9834106920d3c89288f50b320d5405a80c9119216542c38a17104e009c0df8a8509d62d7c53e42818e4e1cb41a9834106920d3c588912511ea16641aa80b5019223240598a570a6203bc50b8027019e2a12077c72b0e5216642ca858f06ea0f5c25f84bd01de16cc34340b3808a1ca4393872d14c60bdc09d872b14c21c7c2ca858706aa0d4c1a783490682145c059857b0aba157c2ad8a39126e293c0b1843b09e21a4409b827f224a23d45b282bb0bc6174436086b1107e09b439c89c50f4e)))) (q (q (ReplayFast.packedGroup 6 0x16542c7834f06920a740908283098e271c47c8af301c22922071c0e30e521c9c3958a6501660d4c1a78b9b0be2076c4c1406d822602cc39487270e56299450e85ef00da2a1a0b5c059173a2c843948727069e0d24176406d81661ca43938a1d08ae1cac53284fd016a0e242f783bb0fae202c42380e300b21cb438f834f0692174c30785b500da0a7414182b5138d01b639580b50ba601b4394872710de0e9c0598a1d08ae299427e83890bde0eec3ea88290eda1f5c405882b108e01641aa85950b0e0d3c1a080d302c624e40b3816b09ca2a2c08f8a8d11f21af408b416b8e521c9c3958a6501661c7c2ca858709da1a4436083350ca5044e3948727143a0d542cc859506a60d3c06388cb004e047c47c40e382d61c9c394859906a60d5406388cb02da061c00a80d3016a0e24036886f0b2a161c1a78341023e058c47c8939004e009450e898302260e5c51f80e3010a2abc08089ef033e0a44121800d03de09ca089c7290e4e1cac53284ff057601641a7834114a2040c2b08b1302261d9c42d87fb09b21a4435d89ad161227bc47582b282d71ca439383550b2a0d3c08f88f901661c9c394859906a60d5406388cb04aa061c069810f02d5061e394872706aa16641a9818705010a8e2ee907e830f01b4394872710de061c008915e81731c9c3948355069e165409088f900b21cac53280b3004e02e454580ef14e1061e393872906aa0d3c2ca812111f202d402c80b30b1e0d240a98453123a037c06e8a49138e131c2de8aa5009601344d18a3103060db44c18187054502d639387290b320d4c1aa80c7119602d41b2844d0baa0bc41a489cd042619244d1444d88aa1c9c394859906a60d5406388cb06ca16d4396872b069e07448c940b5889a1c9c394859906a601b4437872d0b2a161c1a080b507aa23ac2e781150486189c3208a21089102d617887270e5216641a98355018e232c3958a65016628742f780b5158a2a1c0588aa0816b11542de80b488ab0bc439387290b321cb43958595079e115450e864f0b6e4322226c2f1089a005c00a84558b321ca4393858f083a259c518444d85e21c9c394859906a60d5406388cb0b2a163c1a783490242054c47c891d089a00641c28453952629c40588aaa85e301b4394872710de00dc8af91b305e10ef6206803b00ed02e627f845b04aa05b42f7802701720ef43b187b90fb11136393872906aa0d3c2ca812111f201642cc858f079e131c50e8a49004e037c53842f180b21ca439385990b2a004c00883cf05060bc450e416b8166116c39487270e56299447c84ff057605ac38f81170e7e1dba1c2c0590e521c9c1aa858f069e0d240698153053a247406e89c6861b1c9c3948a0514610bb6576829d04fa271a077c0590e521c9c2ca858f06c2126c077428380b21ca4393872b14ca16542c7834f06920a74263824d938e19cc524424997462c8c13e8af082bb1124121864681df131c524406d81661ca4393872b14ca01b450e85ef06aa16642ca8353069e031c465811f11f2009c54380e98e5a1cac126861680db1cb439487270b3216542c3815d119601b420f839908920f542e79137043e0574396872b0b3216541a9834f06820f541e785b50c2206840e8824301d203bc12490cd14ee02c454b424994fa02c454e40ef8002001c105840d00f103a655d90cd1569038e393872d0c8d01b63948727147e0574465872d06aa16542c3834f0682047c0b188f91272021453680250c8e260c4de85fd04a1016e415880b0ec1016639487270e562994059871f0cd6016c02c85e322e623e415d84ff0d862104421882500da05748cc88ca80db038c02487290e4e1cac532866b00b601b48b988f9057601642f1871f09fe1b0c4208843104a1d740b580b3010203a44658093012a26ec51f8249089a194a074c25508b602da071c7270e52244446580b304aa1c7c39487270e562994335805b22e623e415d80590bc613fc3618841108620948cb40b58e561cb4864406d850616642ca80e300da0f3c04bc375012d01b607182830e521c9c3958a650cd60d541a7805b0b2a048447c82bb00b2178c38f84ff0d86210442187b3100a05ac07480b306a602d40c380110f46074413f868501de0e1415c89ef04da067c50189bb04920c3419b82ed05d6247403689a2870b02cc39487270e3e0e5c2418a3f14ba11342ae857f0a7614e448e806f1461038e0718384889f1c9c394886f22bd0e1614187290e4e1cac532866b06aa0d3c02d8595024223e415d80590bc61c7c27f86c31082210c41280e901661cb42cc858706820f3c12284eb0d0a0db4518845306660ae44f782b30baa18440cf865513750cce39587270ba21aba141c72b069e0164074872d06a6185c30785d5213a074202cc05b0e521c9c3958a6510de02cc1aa85950b1e0d3c1a4805902a600dc141812111f20ccc50e85ef150e009c465806100190cce394872706aa016c14183490b1e01640a9803710de433c00642838e4e1ca402d917311f21cac53280b306aa16642ca8353050628744de83d51306007c3d48281818e232a02cc05b0e521c9c3958a6501660d542cc835300b245cc47c82830502287406489bd11961ea44c142818e4e1ca402d805922e623e4000800706aa16642ca835305020a0c50e83d50666007c063807685071c9c394805b22e6) (q (ReplayFast.packedGroup 6 0x15ee5d08b9f0c3e41d40ce82a1161115962ed85d7069e0d0415985d90bae176c55a85cf0ab62b122b0c72d0e5625344a785ef128d156e55d8ad50e5a1cac2ca8587155e13c415084d513c627842f885ef0669151685b819a87770eec29fc5db0bb2175c2e78b4f03822d1c5aa835306820d3c1a48b290e5a1cac2ca858715fa13c415982a109aa14ee4f0894b0be2278a28dc6e10dbe436227ec96b12da17bc4ad44fb8e561c9c072898082a71cac393815309f61a5434989a489f71c9c395815300ba1a5c4d9445581962bd2202c41f07cd0f46868819c8777173c2ed85d7080a087c1dd8b8d166a2e2430f866507a1114e2f7897287a3170422a90b48777101410f83d10c42175c2ed85c10776079c3ce88371026114a26cc66517490f4631085d70bb6173c2e08353069e0d241a08ba116862eb422682d103ce1e6c3ce884b106e1e2c409819920ee06e41e88baa893f20642d244058bb2175c2ed85cf0b821cb43938647083e10145c68b8916d2187c332849f09b241ca27bc8110b4913662d784c9099a122c5bd449f971a2e24332861f166a170428b83bb08aa169433288111026212c41b87c90f1621341ca819b0d361bba22acb7f03762a021ddc34f06820b441dd44058e5a1c9c323841f0bb2175c2e085af0c422e9c20284551022205c42588010f921f8c1f3851916e22e4c24584c90729127652f897b0bea285222cc5990b2a0f5222ac6210b82114e8b68ba4889f1bac3738024889b0d3c1a083ba880b18842ec85d70b9e170428b83e70fba1f7c42588370f92204c5cd916d0b8243145ba43d38022063a1e8d16b16490eee1598274870b1ca40bc89f30dbe27c21b8c62122150d961b280810086011415d436586ca2b340208b8686df0ec41b34365807a0f6402182ba866722c4460808911290c360668ae085ef16948388390857716b42cc85870572176422442b98e5a1c9c1a983410c8e1904126c5db0485054e4d3909f136104f61af8139091615cc0b1412188de09a4063411f87a2164c1e9411788ba4502089c4650a921672077c17302c5037e0b8815281bb07a48a640b98b02161420c406d8a0615bc22f859c80d30d8c228840480b300548a7402786be12c424440258e4e1ca42cc835306aa01a406488cb02da03743958a650e3e16541a7811f11f20aec27f89bf0bc6037c42188410ed61b0c0128a1d004e29ec08b80d301dd0096393872906aa0d3c2ca811f11f2037c421876b0b320d4c03480c9119603744df872b14ca13fc15d816d0e5a0f3c2e980591306184401285b7070a045a02cc7270e5216641a9835500d2032446580dd069e165408f88f9137e0f3c036801f0e56299438f84ff0576178c06f884310821b0c05c803f10de044c02c800c82270d4c01f834f0692074411982e301d308740f8405980b21ca4393872b14ca0614854824c81bf1c9c394859906a60d5403480c9119603744df85e301661c7c412919880d301b405c803f0e521c9c4378113001a01a408980b901ba01b439487270e5a1cac2cc859506a60d3c00f801d079e2874327861703a216dc1058291032502e606e806d0e521c9c2cc85950172007c1e78a1d01d2193a05cc13d0226113a034c7290e4e01642ca80dd0b1e131c524811300da00d443783550b320d3c09088f900d2247406f800d15ca29c400f83cf15ce0ecc50e406980b21c9c394859501ba163c263811300da00d4024886f0b32003400f83cf143a02e446580690619044e06e8011001e044a09ec7290e4e0d542cc835306920324465813d04321c9c3948935146104f62cc82f701bb01b406e803d027905ae2cc858f083204fa06ec0590e521c9c3958a6506aa16642ca858f06a60d3c1a480130032005c0a980c9053a048448e88cb138e23e406e8af314e219cc0138a4906ea287209ec7290e4e21bc00682b90e4e1ca41aa834f00da165408f88f9003a04f414185b50e5a1cac1a0816b053e0acc2e886110c1e0ccc0d883ab09920d941b7833515f2044453b436f95fe044453e436595ba2b9c19ac5cd0f26066a15cc355069e01b42ca811f003a04f414185b50e5a1cac2c38353068205ac15985d10c220ccc0e884eb05220ad625780f682d71c9c3948355069e165408f88f9027a0a0c39589ef06e21cac39385950b0e13c42e886b0827b1ca4393872b14ca02cc2cc8595056a0d9419a82b50e521c9c437813d15da005c006806d0e521c9c1aa85990b2a0d4c1a7801d150e0f540ec811f143a260c01588f8827b1c9c394813d056a21bc2cc859501a605ac00c83d5062504f6394872706de04f4576917305722a1a09ec2b506de2dbc39487270b2a161c2578b8f161213ac09e436f856a1ca4393872b14ca02cc2cc859506cb17bc1ea8a1c866b00f403642f188320e0215ac06d0e521c9c437801f22b6006415a42ed846607e215cc36f11f10ad603687290e4e1cac532886f01660d4c1a7834903b6260c2f88b2102d6005c00690b1007e2a841098b4f0402268a141c72d0e560a062e981a5878606920f7c75b06d101b656683550b2a0d3c08f806c81c7003c8af40b5801e00e4006406d8e521c9c47c87270e5216641a98355016a01b407180c71196161c1a7834102c624e40418085137628fc1cb8a510666040c15c8a7513de0094159819f1305061e00780f682270164394872706aa) (ReplayFast.packedGroup 6 0x99c8a2486d837a05f242ec4c9083e0ea242dc0cf1d19215e12081aa90a70eac1b34851835e06b410f81b11099213e1d5841f074921360f1884ba17e05f2326c21f0c9a1912420c7850f3e2102424d09707c5211e2e087db0fca4294421c737108305f40f1883f8362087c0d5483d806e004c1ac800c82870d640a148398d7620de27b87030d3d20d614f882f852209c2416c80910b920a616881e6904f0a4c4104825883e0f8a410c2e704e520761f183ab07f60e0a40dc7ef06d5206601b8145026d202e0f282d11015205e32584058a2e1012408c2d11021205615e82b29027033c72e481184ee09ca405c27304ee0602400c42707291ebe0a2800f01f11eae2e387aa85e30d64178400b807a002a39fc153226d1c96022873e80d314f4034425182a60942306c2c5223d05b6395860c816f05b405b46518e4a19423bdc80b0ef51d363d7874c8ea320043a8474b90021d2a3f6c8290fd91fa641487e88ffb210c3fe40d190ae03423f3c8570fcd203e410882e8e9f20dc3a7480d909620723a3c84b0e8d201e424882c900b212440d45a5902e16922bfc8070afd200e402857e8ecb200c2bf40d18eca03423ffc72d02a61c9c320416786b242c20acc16702b103be2b980ee822f15a408b47fb8b9a06723fcc72b22590ef600983bc8627006418940dd85f603723fbc35911ed04560a981148fc70d6441a47df86b2450a3ecc50922951f5e16291568fab0d6489440c982ea0322061c1750185031e0ba80c687070d641c143f586ba0fd20b1c16f02c50e061ac8380870f0d641c3448786be121a242c35f09091f2631083e486ff0d641bf43a786b60e9a1d1c35b07450e961ad83a489130d7c24443f186ba0fc21fcc35d07f1046e0b9811a823b05cc08e43f386ba0fca1fbc35d07ed1c36394870c8daf1cac36b46d58e561b52369c72b0da51b4639586d08d9f1cac367471d8e4e1c72385c7290e151c2639487088e0f1ca4383412182ea04823e1c04721f91eee3b78b468f73176c4e647b78dfe1bea19bc3370afe20343db47b18f620cda3dac5d9088a1ece00f83a88f5706e40cd47a98c3a187c7c847a7891a0da2397c8eb02a61cb4395872f0c211e96394805d13b61b7c4ea47a184da03c23cec85b0f491e56837877e8f1b1cf40be478b901e16923bcc01700190bb601f82ec8bfb42441f385170ef2122e1af848a85770aec39587270bf91df637788510fc51de626490728eef42241f34775846600740d74773a3420e423b8c3b506691dbe0a987270e5a189c321823b0b3219042c384490ede011c1aa83410a620b8c09e42b98e521c9c15c476f8ed21db60a9872b0e4e16542c390628ed7123c1b4476982a60b8c4e6844c8ecf1e340ce475790021d5a1e8c5cd07a11d7640087c306d51ace26a83948af71acc07243659252021445a42bb8e561c9c15d8a3d00b90aee349869b13b1054e2ec875d06ca02040a985950b0e175c2bd82ba8ec71cac3948a190dbe28423aec5db0eb91d862f889608ebf24ac04288b68ebb0d042eb834f0eb11d6e35d869e8beb24bc04288be89fb1cb427e875b0bea17c4503475b8e5a1cac51b85f314111ace35983ba8e8306ec0cd473f8a620fe22bdc4f10af51b0641088388d7f208442746b38d3615820a9c5d902a51a0e13686868ca7206487241538bb6054a2fec6c1146914ee39585fc89fb1cb439584fc89d31cb4395853a857314d437b41538bae16542c384e902a62dd43ad836516822d5411083530682020412185c10b5a173c15c8b9f083e1d0434145fd8bfa194c4a185ef12791a0e396872b135e26c41ca85f12195114e4ba85ef12bd0eee39584530e7d054e3ad85950b0e13a41a7834105660d4c1a083650102090c0a986b30b9e169c39582710eba427414886bf04421a0c5a783bb16a51afe2ca858f09821cac1a9834f06920d0459d8b39167e1afc56d475d86a60d041b280810486054c2e7872d0e560d3c0e9875d13c2278c4a585f117351d761b28b3d0d070884341475b869e0d043acc2b309f70b8c13a44538e5613ec52584528e8724bc4d58083117d0d962ed83648e7f13ec50685f112b91cf62d291750ef90d962ec83648e771cac39380b314b617c44bc455b8e5a1ca40598a550dc227da1ddc6bb13c50d961dd83650ab51ce6424877d02f91cd682c87bc86cb0d942d6823b0e630b8c0fc46eba2ee0daa373c84b0f920e522adc5d70ab51b0e37790691099156e55a834f0682173c56282b30ab517f6396872b0bf91b064e9869514651afe24986bb14811ace3598b6d09a22bfa359c4cd09aa2c1227dc72d09f51ab6394868e83db107c0f643bb8e4e16b439483bb0d1f0b9c37c449d8e5a1cac394849c8d070a8457e46558f9e0e5227dc9711496282a072c72b0e4e02cc07284fb0be6286a2b2c72d0e561592329c5f10be626aa327c0cb15b517f64da89410bea26a22bdc5af0a62122a2b2c9b1127e17c44d7453f8f421bbc3d78852877714fc2ed85d90bae173c1dd83650b5e16b439687270aca10fc32383f9043e14c422682d10af62ce40678af88afb20542d2457b8b2a161c2748459038217042bd85fd16ea15f41508afe8bfb17045d3857d0c3e1cb439585fd05422c1426690750332292c50585f1141917f658a80cf172915f61a7834105661586396872b0ac2279c4e485f11395))) (q (ReplayFast.packedGroup 6 0x19de0a985f38c4e16c22f7c61d0e5a1c9c1f187c9083e113c22bd0e30c8d093e2f78b8714b2093c1dbcba505462dc41da8a88849f178c1d585ef170e17cc4d0804914b2179c432824f0e561ca43938a650c3a115c2cc858f0cca1c442be8651101e20ac1db8a2d082a26e4122848d0cee2e8a1dbc7eb14ce1c7c0348677174609145b183b707fe20224d0c72b0e5216642c78419154a28b4200906916c5219639587290bc60d4c1a489a113fe28b4432821d154a2c842008b6294b31b6439587290b1e161c5c985370a3229624ffc7290e5626842cc858f08322196395872906a60d244ff821516a2060c5c4866110c941a612983829713187424f90670e6e430c5c481ec93ff0d4c1a7820b13fd07b6396872703c607b41f35063883e191a5ccc8070f15094e1a9834f04a526e61ac89b892ff1884394872712fd05063308140908b1ca439386db108a2e6282ec1b9033125fe37b86f90a2e0b4486c45f387561cac394849d0be617bc4bf50578032003282ac27d02fd27fe3dc81d290ab1dbc151858f0b0e215429b497b8b1e161c24185368ab718842ad4977853e255e13b82708ab725ec1f141bf8ab606fa4aac29d04e506fe0df844f0e75156e396872b0e52156c22786df13f627fc2f889568ab71ca42ad89f90be225dc370895493f31cac3948a590dc227e27a5c3fb1091395e0a9872d0e4e0d4c1a08243087e19025d6c65f0cc61db45ca4ba982a61cb439384390c8114fe29f81e68283054c39587270cca05045d4475b8cbe1d6a51ec7f52316123c5d58a3d06d12eae331848f09012e665d5865f0cc62eb41518b989097212c0f24ba1854614da030c03d026201840514b9d891a2e3e8bb8368971b2e34350469d8d3a2e36360857c9713113c0f249b986a60d3c18981da928b0a0c3958727137202cc1a9834f0be207644a24b7f87d214da5bdc02103a12a1e2e18a8696db463c0be4b5989ee20342fc473984021ce25a9d0d507c50bde5ac8b530cc20bda5b4c39116cb1d343e84b5f803a059a5adc3d5070504be097800c968f1b6c36f909a8dd31b6c83346e38dc61ba4012478d84021e3257cc01d0381193e1a9834f06920d043278af8966b171417b4b2585861b52590c01907052c261838218960f00840d74b058a1214041d04af5899a0e52579ce5501963752572c5ab00192b865848b0706ad281e2468a0695bb12242458501098e16042784a8184422a0256dc29104e52b462468486957712342424aab8a66122a553c0c700f12a862c88414953b0d7c8af4a9786be456a549c30104ae0d5a545c5d90749287637e86f90a962872543c6bb0bf12a1628b87c88d031a0437d4a81a0ce13dc835905903c607ec83e818e94fb119c8a24a7b864609d253bc28b121529d672a848f1cc129c600285b094d3419c2d290c30f9e132a3c7c6c10f1d293e2ea8a4e949300642de8a4894c707ec0f24a618bb616c252ec0cd1a31295e266839294a311841d24a4f838e06aa525c5d90c460d6c87f4a49832609cc465c1fb1195291e16281d894830a4c13840578276015a51fc01120f11bc6378868c947b0eac26483a692f725ec3f2477b85421dea51cc5a7074928de2e983a4946b008400f8d5280ff370c0658e4080f701fc001807a9467122424384db0a5128c6218897894571bf437b82ff0e1928860cf8616943b0c143864a1781963802506c2c30da5282e50383e6941310c41e283a4940f145c244492f87f624ba502c4a90911132e21384ca903b038c6fd47338e661e02265c81d07210ebe2e583af09960e4a501d0670b4a430c8c583e51403145c244848d06d527f61e283c70a52122c24484e1095216724fbc2a1033a1a8443dc21f10f527ce2da83c3070527c6299848893df12ac24449eb8bb22502412c3ab1049279e0f282d104e5213e3cf906b2316424c833836707c6170442749e59a62032c68c49e39cae032c6eb49bf899226fa4f0c2cd0da5277631189db8b9e16c2294c51f0a5216724eac503090d274e2e485c31e9527462a88488939b172c2e18f3e9397129c24449c9a14a25ca4e3c4ad090d27161f389bf8a2e122a49ad0670b4a430c8c5893488f311e41b549bd817601d24ddc5a5136f109c32a49b5819a370a4d9c7cf072526c60678d22935f033c72149ad8c46050a4d4c0cf1cf1269e2ea822d134b07240d549a3826605c40a6859c933f1b4c30b49838b6616c23abc7570f3d2606369861092fb00844af497b8e6e078a4bcc3bf074925d62e983c3074925ce0db817c92e311741c1495f8ba6257a4b6c0cf1c8125ae00f8d2892cf08843d6c2a103391dee2e5819c85a70eac24687d482b30b4c0ac877b0f59258e110819c8fdb1fb42bf495f87860e9a4aec8b90725256e311894292b316d400987d5070614042a7859c929f184c30782cd129b14143694947819e38f24a1c5cf12830d642da85b0927f052400d493da0ce088449cd06b03c524de168829f04e924d61b5847907c924be28b83e4925b08840f1492b876a0e4a494c5ab22bd247635d86789237109c84583e292170b6413948f988d2031a47bc51301ed156614c81928617156418580de91eb1c6432048cb85a20792464c5db045a22fe0e181aa916f104c1c348b5864a058a458c0b100a922be13b868a911f0a54410486f88c221ba43dc70f0c95209641283a490df) (q (ReplayFast.packedGroup 6 0x163c3ac83970c2e16fc3b486b10546215425f868904da1ab23acc1c103a6003c05087b90ede054c3958727069e0d241a086af074e0acc86785b3053a09c20e9c1c103a60282356c1bf1735146e0e080a100721dbc39385a902a61cb432085ab0e56004c28d86af073e003228dc37d0382004c04d844d81421ee4226409b838202842d4872d0e4e054c321864103d2026c514437d8b521cb4393815301421ee43b786410e560d3c1a0837d073e1abc3ac437d81421664037858f082a0df40e081d380722b92050c1c100de16642c780a103a610541be892883a72d442d4872702a61cb4320841f0c86087c4bf8ba70d5a074c2d985b90e4e16a40a9872d0c82107c321821f16a2188405081c10e520d4c1a78b6317362c8c49490cf0e222a240ed851b037a0ee44b0471186a60d3c86781db01c9074e39385a902a61cb4320841f0c86087c5a886ad0c4202840e085ab0e5216542c7834f0692074c2da8b631746038c12484c715e20a7424d89c10a36270a0e9c6ad0382074c2df46ad81420704008892887c32a745c940a18b521cb439381530c86190403785990b0e4574050844883a70d241a985bd042a004c2d4872d0e4e054c32186410136454a0e0c5a90e4e1ab40e081d3174e29342dc8ba3149a16d430e866116462e6c1f08b510c9218742d4872d0e4e054c321821f0c82107c0f18b890f3e17142e1909316e22e941f382a30a322e4a1f0c5a90e5a1c9c0a98643043e1ee459e81b9043b171c85a41d38382074c5d3806f0b32163c20c81790b521cb439381530c86087c320841f0c3a19844c985b5043a1b7c28d8b6316a20f843b787b90fb62cf441190810b960dac5d2848f0e21087603785990b1e10641a48353043a16a43948997108a19224c9c9930c921ee45cd866114a5264e33085a90e5a1c9c0a98643043e190420f855b17362d443dc8a5283a7074c5cd85b31745074e0e0806f0b32163c20c81d313262e9a0e9c5e306920d4c10e8729069e25944cb81d30f7219224c9c61d00de16642c7841902f216a4396872702a6190c10f8641083e1b7c28d83e10fb642941a48353043a01bc2cc858f08321cb43958a55162e19244c989950be205f252ac5a9108b010c17181f6838316dc5cd81c100de16642c784190b7a29340bc85a90e5a1c9c0a98643043e190420f8965108a2e9c3d4851b16a121160e0806f0b32163c20c85bd149a25940bc85bb0b521dbc3dc8845174e294e39385a902a61cb4320841f0c3a2cf42e38822838316dc5cd85bd149a01bc2d4872d0e4e054c321872b14a607043dc819f0d622e9c3d486610e4e16a40a9872d0c82107c5d285c3104507062db81c094a716ec5d14a4d96c610045524a29807201e250dc78b143342940bf49ff8a362e9a337cb230e561ca43248aa502fa10043c28997132a462c337836a93f700840d649658e5a1cac3948a2912ca17c451649e9806e1cfe0a2807c827b0d4c1a78b7a80df01bc2d48ba90ede2d42037c5a917522dc4037876d133201bc2d4876d0e7e054c3968727174a190433385c9083e0e5483784f70c3e04f239fc06f17250d562e2839085730ec459a413d974e16a415c406f8b5201bc022853107ed01be8ac843f0b32163c8ac83e909120de420e848b07d616ac2d481530e5a1cac39383550b2a161c1a08163027a04cc0378127073e1dbc278873f0d62069c72b475783ce1d5c04749b9808e07da4c5c04703f1261e01d840d07e920ae10a80748e230a8c5c94459884e2d4a1e6c3fb16a509161228b87049e2dc45d185c5079a262c3b78b510c422dc42e2815306be0e4c83784f70cc220aa1e6c5950b32178c22c83cd048a2e8c5c3876f16a22dc42e2824f02a61cac39487270992261c1af86af174a1aec50d8a190b62115c3884459848a2e1c1278458934312bc24344598bc611645d1876f16a218845b885c502a61cac39389a10992261c3578ba50d76197c24384af09ee15f4246880d101e17e433c81b104ee064412449878eda266222cc76f069e0d2422c801320da005c00c864904920a744c349a186b2054c2d889a10cc21c424d0c76f16a218844ae8b7093171dbc5a8862116e22eb44ae4245931609145c989ed019a2bc24c5c24f0e561ca45b18685091a0da43e2878722d61cac394868704ee2c8c0bf81bd15110c363b7872b0e5209145a6868509760c32127c24f0d1f188c39487270d1d219601083a687a7082c1e944fd8bc60edc27e482b8b621c463118ba68dc3032c573424f849e2e9a341c35f21ed17ae24184ec893b2e8c35d8ba4876f054c1a9834f13160e92127c24f0e5a1ca45c385eb093a295428c844f172627ec1db87290e561cb452f80b30d761a545d1868313d11276394872b0e5a093c2f58a5f0756127405986d90dc22e9435d8693174629344bd86848dc3163c2c385370756178c0a9872b0e4e0a8c5b886af076225ec4dc8b628bd72e1c12780b30db21b7c2f584570e222d422f5c72d0e56163c2c385c50b8617ac5b88ba51742294a22bc6db0dc218743968727168e127c20f873708ad093e1d585e306a60d3c127882b0cca198436d8ba5174603948b5827f03a520ae5c383ab0bce1c445a8882b07f62e244328b6307722a22432cb210706004c324482b8c3a20262d29093093e1cdc2f747eb8cd219945c9871f85462e92388c76f06b6) (ReplayFast.packedGroup 6 0x1dbc1a982150b2a161c09e812d04fe122427889990492262209ec349069e255208ac0e50b32161c049844900ba2cf43b7806f11d61cbc0b386488127024c072c06f0279024e59e806f0e5a054c395860f075618443b78b870e4e23ac39786470ffe188c10f8241033e186c35880930f762ae45aa85c9084e0c3417b40938b320d4c063876f069208545c380930c922e940098b71159a172422c83fb22a5024e3b7834906a608545c380930e521c9c4ce89ff1335024e5c3805d02a6214458d84271565017603781530e5a1cac1a9834f06920d04049805d01ca1dbc1228b29169e007408a40e580ba024c1a9834f06920d040108b2901ca45841cf82ba81cb0174010801f156a16641a980c70b0e0d040b1806f02a61cb4395834f05662d040bd839f073a183c1db8b3b049e13f407285610d2a17d20bdc05d00420d3c1a082b301260d241a98b2900de054c396872b02f618440f68399057505ee010834f003e01bc396872706a607640bd825080bb01bc0a9872d0e561c9c02e86110c1e060c00f839904a30944323418380de1cb40a9872b00ba183c1d586110362024c3b787bb15fa04345aa91610e0a132414f8334821b1354150833480bb024c037805d0ede09145a7405d832a024c2cc85950b0e0d4c1a78341003e441c0b180c703b2060c1cc839d22c20acc15a805d155e29b456a81bb0542247c4a5810311bd01761a78341032a4584159805d09d204140dd8619151904164918969010a226a02ec34f068206541598595220e017458882a1021a041454681bb11ad0176396872b00ba275c4a485f113b1017602e872b0ebe1a4c5aa82bb8c4e1ffa15ac34f068206548b082b30b0e058c395835306922b145708b9f05760a8402e83650d261d7a0c1c195030645841cf8353003e002403781530e5a1c9c1a085b10c8e189c121418386a60d3c0ca81d90b32007c0638093001201bc0a983410566060c1cf8b9b049e13f407285610b620ad43138b54856b161c1a081630e560a8434a85f5155d060e1a9834f032a076400f85870682058c049800900de054c0c185f3169d060e1a78341032a0acc037824f077615ec2b08b15151a04340dd8920812701bc396872706a60d3c1a081dd08aa060c8ae801f0126191c0bd839f226207648b082b303da0884562857b15a907b659d857b1681024e22a8b3d170e024c0fd862103c61e6c82c818303ba457422a834906a60854000806f0b3216541a781ed03b2064415a851b0a76171c26483d7033206748b0894503761a6c54642b586a60d3c1a4834115c2032c1488aec83db060c00f81dd22ba01bc39687270899060e22a809303f62e1c310806f02a61cb43958727048a060c10f81e30f3641640f68b3116de18440d88199032e172c14f88ee83db07ec31081e30f3641640a9872b0e4e0d4c1a78349068207b459d8ae10ff60a7c15086b1173d07b60fd862103c61e6c82c806f02a61cb43958611036219dc59e41838b2a0d3c883806f048a11540ee834906a6024c10a81fb170e00040a9872d0e561ca439385990aca190c31181ed0f96193c5988aff16de2ddc308860f03060f3c3438b730cc22e242e58b750eda032c15a8ae68c9f01bc0a9872d0e561a6430783ab0c9e17341c8469982a61cac3938353069e0d241a08b3b15c21734359839521662e7a0f6c09303f62e1c310906b218607940f6844f174d193e0ee834906a608540fd862100de054c396872b0e521c9c2cc859516762d0c308860f03060f3c3438b3f0cc22e242e48b410d5e2924264879b20de0e3a2b2c72d0e4e418a22ac1dd06920d4c049821500de0084475813d848a2e6a049c06f027a0084122809302a61cb43958b9b022b18440d08114827b024c0ee806f02a61cb4395872706a60d3c1a08243027a132422a85650c222e6c122916105662e942bd83990c8d15961a9834f03a104f622a809300de04f41228698827b07741a9834104861cb4393813d0d32191c1cf91310775146e29d839d0ac911560ee809306a60d04121800100de1cb4393834f0a36063a049cb870c42000403781530e5a1cac39385950b0e007400f82450d32063c0c981b115f2024c30783ab08aa13c43588291053e193a22ad16108aa2dc459e85cb066a0e4c15087cf22d62c4c32f85a488ab2c5414884548d3301bc0a9872d0e560d4c0b5c34f1736074430840938126166400f859500de1cb40a9872b000e00040c78af90c1e0f3c00e84c922c226645c3862103ba1c9c2c783490c8e107c04a848709161f64257851700f20f9c06f8b3d0fba05ac82c8ba50b961a6c0cd4093803e00742649161133216642ca806f0e5a054c39580070002063c57c860f079e0d3c1a082b3170e18840ee858f0692087c04984870fb212bc03c80df167a09d40b582d103ce1e6c82c81990d3217345ba464f8c9e0cd43708afe8cef17340cc451b83b211360bd864686fb172435941d38cca16920e0c5990b2a24440b383ce81431dbc1ad806f0ced026e021813880df01bc5c380a1013616a439387290df22e9a050c09b01420ba45d3409b8382028401c806f0b5216642c781d3223a0044105809b03ed074e2d4872d0e4e054c050876f0c821cac1be81d300020e7c04d86af0899074e1a980a10f720d3c0e081d303a2003c28d85a90e5a1c9c0a9876f0c8201bc39587290b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x17963138235008607e22bbc5770af2192a2cec62d137116663e784fc8b2b097c17d817a8b1f126c1b44587838e175430a457b82de05c417181308ac305d40b785608acb00540b88173221d158611980a28ab7003c079453b93921e22294c3fb00ed146e00b80f289fb17241c944e982e205cc07944d98f9e207a24ec5e10749116628084578ade060a22ac6430c9621bc0d544538a5e0fda227d05920de0e4c34b819a889b1aa450643fd8a0a1b521f0c5010bd50eee31183b78b9e260a1c2c2fb04e505b6166816c86cb15c41b24375807a029a1b2c3270d561c721abc513059e04721a9c353009a01444504353920e013c442434f84d203221a4c00f01e10d062db818c861b14bc24442f7807207d418e81f685eb16342c58581000e000400e802109d60ad4151854d0577154c24442b58a92153c24442a380fa01dc13080c68507162c0a8827f895609e607c80f3058e441a129c6250076103c1fa425183960aa40d64025804a2a4a127c02513f909260128958848b00944d141ff804a28ca0fec0250a51044e012811280db009403641ed804a44ea0f5c02522910706012860c837f00948a84183804a16720bdc02506ad05e628b841f07f1054e1fd806f883e0fd2012c02506ba01bc0a9816b8c4a16c20aec733030105068c58830827f07ac1b4413d883204560098414814314cc0994097810a020c2ad40938c56017617481f6804b00943478ba6804b009402e916b170e2e4c28c858f0db2161c29b8093012e0a0c5b18599082a16545d184bd091e287c5268011022901765c38b930a32163c36c85870a6e024c04b828316c601bc39681530e5618440d887290b2a2c8c02e878502fe09dc09f8ba3097a123c5228671148501765c3872b0e5a054c03780970c1e024c1418b630a320eac02e8729231628f41b482f517450096049809705062d8c037872d02a61cac30783ab0c2206c45c3872905462e9405080250b962cf44758b23027a09dc0bf878523160d9c1b48a4d091a1a14049834f06b601741a480e3053904f61a48353012e024c1518ba50b962cf44758215170e0a0c037872d02a61cac5b185990b1e105430881b1027e2e8c3378093012e04fc1518ba50b962cf4475813c827f01bc3d1413d9646025c049828300de1cb40a9872b0c1e2d8c1d5861103620d6c02e8ba3027a05fc3c2918b06d2126c0718af0827b09240078114804b2e1c04b809305061fac037872d02a61cac30782a301422d445d28b6314ce0eac30881b10bc6187402e872920ce16943c58b8920d6430c8c590a50bde0da41fe8a4d091a04f44758b2303fa07fc0bf82770d122e8c33a867304f2009452f871321e904f61a9834f03a2004454e409781260d6c0378153012e17cc5a840e583760662059c019031d025e5c38b9b0166146407285c70b86025c5cd80e50b861c7c04940e5970e02cc28c86e3089e187402e80e520ce41ac0f2813d00260f8209ecb9b016616642c7841900de04f41a980c903ba0d2410c834f0c9200640c9818f070e07640a0813f01da037a0a0c1dd06a60d2410c806f0c92064c5c383db089e145c049835b00ba054c39587290dbe05741368141035e16c431e8a3a82bb1ca485d88ba828307741a98349043201bc324819301260d6c02e815304da09fc0d785b1174a18f434a87a4827b07741a983490432113c28b806f0e561ca41a78179070a1b7c4b28a2d04a6076c0ec819304fe09b45d28695139d039605986e3170e18740728a4d101103960598b870a320174072801107c103961a9834f03b6039208ac09306b601748af40e5973602cc28b806f049e024c1ad805d0e5a1ca401b800d219e1c443b186df0ec22852059cb9b170e187436c809300ba054c2c78587016614dc15180e5027a2e94332906721860f9c20f83a5022a29348678a9c822b02cc36c809300ba054c5c3861d1736163c2c385370546039409e8ba50cca419c86183e7083e0ea44bd83a507f6077403783870032433c3248b8881cb024c1518b870c3a136409e90a281672e6c5c3861d0e5a1cac39485990b1e02cc20a80e507ca05e45128a23144e430c2f286e881cb02cc5cd8b870c3a024c0728b630fd62e4c08a8b8701260174037815320ce169486187f507ce107c1d484c909022eac2488ba313da2bc209ec5c3174903965cd805d170e02cc526806f049e2a74396872b06a60d3c86780111422283c0ed85f108a502ce0ee85990b1e0d4c1a480b307f604f40a080c9091212bc06f80e5027d0506059813d00ba004c54e40b381ca01bc5cd824f170e187439587290e4e0d4c1a780b30e76296c0bc8a130bca0db485181d90d0a050209ecb9b170e1874049805d00de054c395872707f60394059873b14b61fac5c982530bca0e1c83385a5091a430c3fa83e710ba1202072cb9b01262e1c1a9834f0fd6039416881bf13f2076c0ec916b04fe1272072c0e5022b171c2e18b3d04fe2e92072c61d20ce115c87786ec812f2ce413f8b94812701bc1228b9b0126025c0724093812606543b7872d0e4e16642c3835306820572072c093032a0d4c037824502a61cb4395816a812f00f402e806f02a61cb439585990b2a183c1e7835920ad024e08a806f0e5a054c39580e50c1e16642c380930892017459e88eb0e5e09040e08359007a00340518375002e025c1a4834f053a) (ReplayFast.packedGroup 6 0x17346c28d630c42127c375873707f634cc13982d10196079468d81fb13d12a4e2d4803912ba2b245494b178c3a18846b34b15819e34c2589c5c507622e3a588cd9f0c3a3612583c20315ff06dc5ec4afd82e605c407a8aa885b70ecc0db813e841b083416d4ad5883e087c3254acd881e060a55acad504e20a9c55a8d2f01962b3468b4af984b601d257bc49b0f5e345a578cd630c3e367a576cd170936364248bc03b0a5e114c207891695ab0d842d3847315aa03340678d0b1a560514007843901f2094c573cb0509792b96883910915c3141c1d04ad58b560e2406680cf1a16008c0714acd801e0514562c0f1222603e255cc48f0922347255ac03b0b5214c439289ed091610f42f284dd04892ace1ca815306d52abe1538270954b033c69c4a9384e609c416e82d5054e05ea4aec207045207d2423c59f108d24762e2895c91df0c6c477453f8c3e14fa030c00100c1091601b8244908b176442245f18b7617c2189c359062518361df860c8c3318643494283801e0a0a12ac65f1239016e12a805a8fcf17243f344f3857e13ca546c6232201295e2e3905c8eb7170c3ad4a498b92295a522c5d1149128a62e88a449393007451449a38b7627220ebc5b9002e12ec89f41d583ae0d2c0ea49958c4626521e5c3cb134527a600789e8937300ec4dc4a89858204722fac5f50d650f862b383e084a3174412844538c52114a34dc5b70d35158601f85608b0f16dc2c34649846a192204dc2e3013529ce31083e28e63010c3984a238b9a0e4a4e9c5cb13a528262ec8a088e4b0d7c3924969860e288a33fc50b0cfd15e602089688837178420d432d865a15e245dc32d117521962f088648af7010c2bd416d8a1e05b2226c50508990d3e237834e8deb0c8437a498b8c5a262a227c44f0bf129b61dc836886130c24328c5510e15116e1ad918685b718ac16d40b7920e09c202dc45b016e016c32847e789aa0e4a12bc2570485100e3b287e70805299e01d83f694cb1c5c37e4a5f843e02a2509c03f1425296e272848a94b310fc4ce424d86a20cfc126465184aa194252ac4ad0911294e0b78171026929362cd859106ba0d6420a497b843e25ea524c5b30d8a183a522c5b30d8a1842521c519214528f631186fa9007289436947fd84ea1aac24544d790061ff426b4a3b855e45ba519c5cd033520ae1a8834702e205d44154a2d85ae09ca515c20102f925761d8895c945308cc0d54a278c4e1912512c3bb0e39288e03987048cff0b2433f86d6943f09840644a158a1a12f225bc4b3096e060a509c627047607e2508d1630c7a2a2a507c5c9072927fe1d3845f075127f62d1815c93f346841c749ed87ee11741fc49d9851609ca08ac07b00ea152408a49d785c62b6a4e7c2e30b3915e62bc871c93930a4c34642378a62122a113c237044e05ea45bc013116d270e13989c1857a09d24dcc40d07e50bbe2c1858507520bbc1d149178c5228aa2f8c31b032617c448b445988ba0ad4245845909110f762cf836707ba0e424d1c4a10fa9267631283f8933717444a049998ba60f0c2da8612932f05d40b883470b3616441a8841500f608540ba8171002201da4cac71722cd264e14989168fdf123c3f78baa93130eac0d8861492ff14c45b5497b887e02a24b4c17502de007c21d80a492cb436c0be496187661e5e0db879692b3003c03b494b94e606dc57b49498d8a1a1a4a2c7c90c424252494c1fb0301038684090a506d203840bf492381962a42490c48d01e9247e358862f8c5e183a488c2c10359241e16282bd035921461dc86bb06d221442fc40ab85220162054c0a9000e02aa477c2d702f523ae09888df8a9a037a46bc27104370be413a4217842e0d1410d44f386960d0c15e8219031513be279858309dd22ee2bc81629143197c5c6489b8e061a82442c5ad10df06bc0d6827104ea0c7412c82c5051e05ea42ec5090a020e9a42bc20f042205ea42ac25b00f11fbe3f7836890a3462c40f484587521914323862306c9208e32e8a512289202600e85db10ad1ffe2ea86128fd718943ecc43f07e91eee28286ce8f7311b406347a5835a0c8c15e80248f4716f40c8476f893a0ea428184ec8edb152c3854769800206140d5476388ca44ac20e476183ea000c0038761035511562ed84548ec3169c0c7475f8e161a320f4c205041217540e385b703d2293c0d480010636064415e817a8eb3118431c81f5040a451237ac56b0dea1c7239dc62d06460c6c4c5472f8aea0c9c38e472d8c821cae325872984ba4512189c06d0ade0c4c28081828c7b159c31e472788020d9a38fc21f03e91c4e31381f48e23176432247058aae037a374c55301bd1b8e1dc836687a7082c00883d3058a064a370c48b09121404278449d8042127236fc0b100611ace00e85db048206ba356c54f03051a6e0e385d5031e00040d6441b80420ea220bc41b0b1a105a34cc6b10d6e1a5e28286d68d2b1d343e246938bc22c1a347c111006519d626c85f88beb00fc119801d0c4e176c2fa82ec8ce314bc245466f83f20bec0fa464f844a099c13181ab000e07d2324c6270bb6192a31ec503022518662f080210c310b6e16d81f68c3306ac2f981f88c1b102c1e081828beb06ac2f9c1f5063617c615f85948bdf07e42ca81f48bcb0c942b981628aef189c11a85db0aee17942f5c31f02c5)) (q (ReplayFast.packedGroup 6 0x1f246b142f78b9a0e54588803903ee07d4168821f0ff60c5456b82f71a41158e30e891c85ef00e417b895d168607da19bc48d0a62122218ac6ef0dda1c842b183150e022b1c19b4b41968235f25a6c28705ca43e453d817a93830a7417289c0968f032c68d4b4385f20a1c0bd4b419a8e355c077827705b62f62114c22902f52cfe59f8d4f0b8e35ea59fc5cd0b8a3552590c3fb04052bde19180248f5b1eb4576cd17019634ba569c15100f90f8e1c683e2959b123c6d04ac19642363a553c215154d2ae66bf849b1a252ab66d0849b1a3d2a4e20a82a294230cac35849c580fa11a403a440988122b324d8c43709c20bba0f5c3b309f9061e5e3849b17b505e655c8aec81df05e434f80ef03d6061a303c31b0c0d267e2d3899e8c0f0c743494187830e03bc34f860702f1267e26d885d090d061e0bc80ef007600842d489b115822712077c99f0d3e05e450880ef1526061c35e85a50f9e35f469983610b7e121c252800f165209cc4508271054a283457b8d9d09aa0e4c1d5861704e20a94139865911dd061e01c81869527121c252848b001e2ca455685a90a4e2b4a0c3c00f165216a41398271054a0b7454940ef830e120c0078037028a04dc09980f1063e03ba22bc3f913da115a0c3c1870912141c2b388a109e12cf62c08583098d2ce62c68593098d1bde38b86f6942305e434f8a1106c216fc1398271054a121c56a85970a12142c59c4a1194221414281859706c216fc1398271054a2ce647781c90cb2185a302c03915250ca62d3816311760ca43588605035128461b08a1095bb0ca40b14a1191422ce456e499f8d3e05e450881eb133d2ab600784ab02a203e20f5c00f165207ac26d84e106c216fc0108aac965305cc0b880f095ef07240df8b28955b2824141818283d700842d38487083627fc24584ab10ba15a40f5818302e603c24cfc17914221a7c57b86068c6f153c2a484848c0f0d842df86370042169c13882a5155a267c15a8607082a11741d24aad86c22c6c5568ad5890e122c2a384c6955b09c4139831b054a2b542c8859b15592c6e26d83c710c92bde01083610b4e2bdc20482b5155a121c42e84c6955b138426d8183155a2bf60658aa895ef00ec2d4824695ab008450489a7018e05ec0df82fb00f518de01085a709ca219420d86030c0e1abc31f81aa8343068431b861695a7100c0c1499f856a267c20a4acb8cae119430b47078a961c1a560c0cb155919be11a866e95270b54549822502f5267e2c9865708ca267a508ca1102f12af655e8d810b8635ea55ec5c90b8a3662559c3b317ad11662d485a70cb2191432186f508b20fda549c2d503ea299e103817a942322844fbcd7d0b9236724e2c0210b5200ec48b49b19552245a4a5c2350355245e21c83f914220fd2450c2af04e120c623180788e3f127c3c385a9036e25cc38f90b48fe30ecc1b447ed9362350a3d8c6b90cf10ebe2a3854f07ed05e65498d4702f236746ab8d331b0a172c15087b1093e18841d78b108f63434c57f819a8f5b033468d479d8c420f9a3c7c36921060f9a35ecd850c42358a34fcb231b1d15062e582a103361e3c3ad417982f22a4c1b085a90b4e00ec2018541091a1a7c21c825307f216fc3d6855d0742159c3ce86bc8abb16a42d3855c8f5b1234567849b15f91e760c186dd89b6121a35ec6bd1636364235ec48d091e2bda34fc48d1afe123c24d8d791a26121c0c384890a0e149c278454182f22a4c1b08d570a82132434f8d7d0b9600ec1b085a90b4e10e41fc83f5074216fc1fd83c70bfe0dac32286410f7a087c2b590590332044c3d6894a8d3f16a4201803b0b4e2b4c6c0843904a60fe41d085bf0abb0f1c2ff81830ad619022a0cd571b3a00ec2d48d7d08720fd41fd836b0f7a41643818d330b9616a42d389f686332b541fb41799a8e2a4c0bc83191b36126c2468d8f0712121c244856709e2141c0c38d1a88570ec45114403807610bc20483f4863312343d78ab884470da48cf8a4882f3366c6ab8179044636742ae8318875f14e46b143198b9a16948c5909306d236146c7831909920e2c4e24319914234ca111cd9d075e363c11184d51a65088e01d85cd15661e44418883b044634ca13dc3b32349088e5638acb05421eb434f86a103360c6435e870f0366245c5788d9f03ba1b74111867b0f3a09ec3d843af80760f642e685a90afa1694375880f0f9e462c55983fb075e0da426484d509a60fd41d6842f085619ec5658ac70a82100a215c5a914ce00ec1fa856904fa34bc5568d0b090e1474252818282f305e46ce842b0abb361431084c51ac514e61728272885713342e6857d0b4a1bac3f987cf09020ebc52483950a720eb41ed855d08562b0455e87ec82f317342d4803b167613343f883fb06d61ef43e0906f0fe60e540bc84808fe300ec53383f50a2e107c3f884808e3f07ec38f4b3b819e34da59cc56709e1114e297845315ab11641fc48a18542172c2d485a70b4a127c45087cf21a61c3c1ca8ad50f592ace2d487cf23162aca59ac50b090d2cc62a3818295272a4c5918d8f1afa1394243848b04e609c41538d330196346c095800f094a2ca688380f09647033c6994b21891e2c6e0678d34898b0b8c13944c3898a162c2614ab589ca121a339c17f0ce617e2549cd9b156a355c5498b1b091a126c3d78d1a9637) (q (ReplayFast.packedGroup 6 0x6bc15f81da8ce706f43394a679dd616d478b49c187660e420f7c48f03dd25761d9858e9257171449548f9893640ea42ac5c5076a2da43f64831837a20ae08883b914da1a54019472b8b52169c38b872b13291fb61da81bd0d1d1e0e26783948e4306c4404471f8b86171c77e8ec50cf30abc359455b854a06ba0a8c235035d03be2c0858b09d50176077805d0ab60542302c48d027d156e01b855b0b4e008448385ab001a003c14e834506060c0417c8ab913fe031c08a81368c070eac26488648ab7169c01089070b5616a401d800d001e0a741a3891682a301740a880ee85eb016c2fb4187962a36320bcc1b9036e2f5a0a8c03702a205e4246848709ca0bd46a38277155a355c0c386bd0f16429457f817e830f05440bc848d05ea121c2728d4703422ab46ab81870a53003c43441878b52061c17b89c116221c7a17ac48709b6138424485a90a3a0684123834702e20d342ad829c848f00ec2048183085a0fd20bcc277048e351c0bc8d5717b206dc0bf877f214a41643c5819b0d7a00e417a82a11a6505e601b81511a8e0d842df82770b4e355c2e58d9d09ca0bd40bc88f907420e9c1fd8001156620c41a5860305390bd60a88d471b3a139424383610b7e16a417a800f01da14a41038af903e914a613b807503f61f5c0c087850cf2462c35c836b12ba14a217ac5a905ee0a7415e84fa848f09dc01d82471a8d054617a815104ee351c6ab8bd9036e05fc3bf90a520b21e2c0cc8b110d7a087c01c90f885eb2b043f6803b04ee091e2d4824682f30eac3c1813e82a300dc1b085bf04ee169c5838179001e1814390815106960b1416482bd042a257435a807905ea0fec47c87ec82a305e400787210b5600341b085bf0fda05445608603867a003c13b8acd11f20fec42a8ad70c06185c35c867902fe1e0e57f8d568cf31e0c40786791b35180e1cc8ac682a31c840bc800f0b4e0d842df8b07162e1fb4302882b042a05ec0e8807502a2299c30183a11062117420a4831842a20c45534b1782f2003c390882b0b4e0d842df8b070b52100c21c83f90742094c2ae4247848e23e2566c27703622c845664a678b4e09dc4ae807907f62c5c35a8a66962f09dc1568a6785ea23e2390c179050e1c824aec121018e0f1430b42f585ea172c4ae472186c205e400786050e4205e4007860509d215ec53389ce82f3169c583817905920af435a8aad9aae172c6ce417982f20d842df8277053a0d14181830115662ab43f64b0786c216ac2d387ad001e00341cf81a1028a003c0798b05097a16342a782a295af098c1348078959b1f5c1328078958f16a42d3911490ab095c42a4ab986060be413a85e502612ace0008604955b2824063807b07f623e65838d56848f0fec12347218e4223e24aecacd1b2523e62d4828709d225740bd47218b221c82274c5a905ba09d419181f885ef0b5418081f685eb35642478d52841b10dc204407580ea23e403e40b58602085202ec0ef016a01720d9c2c90dad02d601b80b483430b1c0da40b5816a068434f81b3091a121c0078287028a03cc0dac507220d06861b0869f03661234243848909922ae40d08aad0b92083435e81b4841b0d8424684870912068455685c9099214bc57881b58b4a061c3e781ea834316fc2b385a709ba0abc13a82f9053a0d2c1a681cb0592241c10a81a90d62000417a81a1030611942369152816b0d8434f81b3091a121c2d585a9036a003c05a82f5041a0bda0dac361036a16fa17bc72105ed083600784e904191c961dc872493ef344c0658d2a938b2c5c6c5861f1abd1c960de813e8aef05c40ba807485070ec455941b39afa00dc14181b30d3e11645ec83b306d2462c2d2814516221af42bb80a085ef0a1c17b428386c216fc22c8283000e169c483828d134e2b244fb817b055e2b5c13a428388b2003c0d983610b7e1a7c1418d470e42003c3028277050e169c4fb8bd9055e0ecc13a813f15ae06c419b817a8e43166c0b88a928c0b0c0c18089c50c0906d62d485a70cde06d218ac2a5035106ce6be869f007606cc22c85a915922f6422983b306d2462c2d2831515e1116668d8329819634ca0d9c69f007606cc00783610b7e1c84415803b001e16a42018605050e16a401d84530b56003c0068ac704ea2b5c0bd85310e4a0514099822d087a0ca422c4ad78b52169c11f8321035218043214ac78b52169c15581a7055e05ec32c86450c8610f438e4721862a06ce34f83610b4e06cc3908001120e0a7417c8275055e27da390c03b0b521c8429889ec8e4300ec302829d06962a9c20785310e03122424a848a8c0b0d141818301018e01d224ac501098d0836143803b0b5208342ce827503f20aac01243ad839606a21b1c2af03510cde11681a8862b00ec2d5800f001a16a41438ac905ef08340fc81a704e9083616e86048367169c1b085bf036606d614e81cb054a08d40d441b385aa0c042ce405d81de1a7c5a08d7d1b36355c19b8d47093606cc02e8d1b0d7a16a401c820d159225745a6405d891a351c0d985cd0912145c24384c904ee1e2c2d290a50f9e424c0c08a2306c601740da87c91b0906d68518d5e80bb07ec2d4803900b906ce24c84950936173424684890a2e121c26482770b522c443c5857d093e169485286bf21a61f3c849818102fe288c0fd81b3036a0d8c1d682f71b0a) (ReplayFast.packedGroup 6 0x265c8b1807114c2169c2db85bb03122ca42cb859106c2131c1a8859b228a265c8b18b030912045c3224b0395de45ac0668b02a2d7033c0658aeaa2c7165c2c4816f0b360fb41224a61949a29828b0c34706a208528afd0bf1259457625a84b903050506536814104a913062a784c0a2b30a1413851578b6a18528aac56f09d923de28588f6a2a312ec2dc868aa29f177c35a514b852616ec34547698802421a18fc31f0ed10476898811c84370abc10d88a086c7177c1b149d189161224280856f09e11c26384870d0a3e27428a4c4f115a9451e00081a303151a5e8a188a10cfe0a4c34b8486a2871b541fe8b34835b06b412c81aea283008408f513d804208b40d58267108944ee17f91398e121db4502870aa26f190c220871ca2670b1c13851318a0e1434243512fa0a643ac0d9c505036544b60e38058a2570994064512988be0e5c1ea51258a0215440c1512386ba46b288fc31b056544562de818e8417096c32340398072082c0f850d185264342584c25f1611444e13082650315443e136848b091203b409a8137007a1792885c13521ff0c0c37450f9890604ac07a81b5858206d257bc2c1220d2b4e23d84f68aef00ec2bb818308122b4a086c1bb076a0432437c5af001221ba45fc22b117d024e15e809315ee43e287ec2a7050e09c287ac74b231600cc1b4810f21e3123407b50db8ba616c2557c49b0d291e8e2da83c90c2519de2a3856b030518b60db817f21b619da11cc22d039206a2114c239045108c6316804705ba08c40fc445780321e8a1d7c3af08ad1d861428aae831b0a4c2dd818c844b08943b050eb855e177c35b481584ea205413950e982621da619282748ec3070c10287610b5a16a43b450e585c6010c0f850d985ba0b9438e4761840a08943b050d580020a4c13890d18be209ca867c745036e03860708032a19b121c00085b921510976191825d02f5432e0e385b7032200043198a4ea193071c2ea8633035123d62ec844111e9431603b8463012a0a8a18cc5ad0631115e28084568def188c37b50bb8a8e14042b38182a15342a489f50b388020f92858c14500ed42be15e82c30d0d42ae2e28392a1530e1c31e84888d5b44fc1c185010d5929461e28a510c1d429e82c8740a13f0a543d7507d8b8e41f2834c5bb0b6e3e9203ac14500e9356601b8d5880bb012402e48518b862142106c03704191c7e2e2871e92cf172c4b346cb8ba61b2a229c62908a500162db8004929316cc4a447418b8e1d026a9c5b320d12e8e00e8d528ab300542ac4b9f803e2e8a0a8c5db02a12e262e98b888cdf189c3374ab3808a2e7a2fac0451565100e31284028ac317d400e856086230d7400f8310848f2b84079420d848e14b41064ae18a222b8284ec3ab0741425e1e38112a12b05140984247841a148c123508f86b6423a848c2350bb606aa846c6211fe11d663ac8642a11700842f08d53101242261338822a1071cd4536507f90da013c018507d83722db283cc43922c51da60c68769031d41de20f83f0846700742b082328f4b16dc3d250759e0e188476f4233807e08ca002c00500121e92839c51713391f4e1ae87d28f6710ec3d94b9f8c522e7a559c62915651ae635c8614a0e3140435a506d8c4a44023d2c5d50f4941a636286849feb41a47fa86211f1541a630f861d1efd031e13280c6a0cb11b41eb50638c42187473b505da0ba3e3430e8fa0a0bb187c310901c8f53415c3d48faea0af187c310902aa00710046574ec5964a1a2a68ecd1d0cd2199c7da4e579a56199c75f46cb878e1b2c30748af8d7222ba2acc2090ab1186611a86270c313666362868a8d2b0ee40dd8a6d0d2a1a3a6bfc6c50d5d35ee26487b486131a2c18486869af34074332901a9ab310240c1852307e51e9652781c703221e940c74d55920e00926a9c445048221143594d4f8d1a1a1416483fc922f189448b4d2b9d5219947554d1d9f3e19947d0449d893a16ec2db90029a2f3ab42db8e4a9a271f7410f9064975b126c53647a787561e9a420c82510812ea61dc868e974f365c2d98d9a974b40042d990088887110c21981829747139c22183a897431e14412d18b212620941b34b9f8a6a0fda5cdcd510b8e360a106c3f9041a0fda5cac2430c892e4e1fc83e907e9127677b85b31df50fa61f4849d0c7a106a5c4c3c709be0e9a5c3c3b5022206ec0194b7b85861b5a3bbc4270eee2002563cfc90b7a3c1232ec9950e56196c32e4a6794ce16dc5634aa7954e16e42da904496e73c142dd902696e32dcc5b84b6996d23ab25bbcf5f0b663d8a5bacfa30b663eaa5b9c5b70b7641125b8cf1f0b663c5a5b7d01f0b6e3c1258acb1520652da62d98eb496c738c42d98e2896ab033c74d4b53a03e16cc8134ab98b8a2ae25a8c7510f092d3e65e85bd19bd2d3677585b91e3d2d0e2dc8cde96833f4c2dc903a96433e642da8f72962f2c5c7ea85b520692c5e2d985b91fa12c562d9903a92cb06e44b28a5695732ae43c54b078922123c7184af98b7632f2566c26322892b1e53385bd1fb51ede2e287b6958307640c54ab9a1020dba559c53507f12ab630f8f2280df0fec03783908f6f0ec43e887c50722054c1b7467b8f6e19ea553cfe10b663f6a4e4c0af01191dd613b817e8be716a42d3872c85db06e451942338b52169c1198775139217cc17641db8356)))) (q (q (ReplayFast.packedGroup 6 0x2e586817502e207740058097153601ec4a2895916c1025e00581dd012e2514586817502e6032c5718565163208041b880fb0af221d23ecc0cf16b90dc60ba816f02e2249447d804d1125084e586817502e205cc04291a901f61f6443a4097801600ae58680cf230a2d72005c1dd001605d40b7889d04262514517802b012e2afc01e83710146087c0f38799214a29fc58680cb15d2159458e820112e6090459943718b2e166c00f8b67079e25ec53f4097945e07744a2840106e2230453983530fca025c39b90e2918305d40b7841f118226340548517043e435c53048c184022c34558856515f90dc6586816f02e6238407d892486a705d40b888c11322012c48a409783ba2514586817502de107c1b88ac9230e00f40518001003a032c083826d1652261456c402b842628bc0ee8945113a002c2c4859b010200ac10f8221010611242ec809703ba25142cb859b166600840d581b10e662c745278a7f16fa0f5c1dc83528e6708043998a2a80572c340ee8945009205d40b8817303ce1d5c3cf87990196107c8c590a5012e2ba42b28b1d040224e4515827701ea123453f8369016200ac43a409782de05c42008096945f188430f8b8a8eaf2c340b8817303ce1d5c3cd80fb0ea602342bc804f235515e60b88173119e01344704213913a002c58682130af2079c3cd8753152a107c517808d0162033c8c28a82952b18944bfc04507e915e630f8b0d230a033c5cb4213843e15e444e8a9500922c340678213010625fa54ac89d00922c342cb859b0872084c0678a95230a0f3c4bd8a82952b46145b54a2f8af22c34067897fa30a2b0a4bdc3b306a5084e0ee834706a2084a3a4c5c30f19022e586817502e205cc3a4875520d6022c0f291a901f61f6602888708af32274005817502de1f644bd85788427084c2b291948fb3010430d87d88af328bc2bc8b0d019e25fc4c64a2f83ce1e64852879f23162c340b88173019e032c8ca9185163e08040c0827701ea12343f88a82913b2274487d19d161a033c8c28a9e913b07740ba8171128a01ec551400b961a430401b800b113a2a542b28922913b0b44529889d04e6430401b8003008646148c38517145e002c88c8945121e18842009197156215941498aa1210d465e0b78171012f46a48cb91a9161a05c40b980fb012e46ae02588d0a3532c340ba816f02e6225407d8876921f2c344878b1ca2332c3458c856516c3032c571400b85a2294c28b889d2182000c01b8043230a461c517827316c200dc13b8aa3230a145c586820103021e148498a61157e002c88c4a6188021f22005c20103021e148c591850006010c2c4803702e2166c0b980f314c21234241840106d22e2c1d5861f001624e2517c17102e62d145ab8a991692187420083e50fb642045178ade92730d1c1a881770402084c0c080830f02087c49c50c185a205bc0b88130924f430449648e981962c3244eca530b1205bc0b88591113a14da083cb0d02de05cc083892701f623a2083cb0d02de05cc08380fd11b525660ba8171007625628d3c48d210d46760ba81710076467403b51a5846a1c4a8cec00f2329466e1ad86272209466616889fca32f23f40258924a32b2c0c8c2c16f02e246128c3c16f02e2461a8c4c57b128a44d28c3c03d0261461629880450265460e3c2897294df032c5374a5f883e297a8c0c2e5142545fe1728274a2fb429482a4b1f963e159457551738c4e250a8b1c1b702fd1fee000913e8f271fec2e68792a0fb1e44519498d82de05c48b9437184020dc24c2c34d06a224c60c9818b0b6e0762486c20120f9230e3e686c10eb522368b190e0866708044fe4089911a229c02888c2810705d40b7817101120ccc041898500962432041c083010e24c2489c737117b258c49b90e086a705d40b88353122622f4025898ca2f7251403d491f8c421dda28dc17102e612bc28d48ff8a2e04ca452c3c30fa920e62e18838913b011409848818bae247a044c17502de229447f888100a2224c044889c910305d40b781711102022443e48ff82de05c40278085009a23ea452c889009a23fa444c17502e222940288888a2eb14dc0995173807a04ca8b8c1c70baa06a28b6c62103c52bee173853314a52b7e56f8afaa2c7416c4b151618892191288bc16f02e204ca487c565223123fe0b78171121e020c47f4b018f3641640cb499786b6445a4a2d16122c62c0457d8945132d458e8b0856522c62b7e0658adea2c7265c8b089452233032c5744997868e0d4410c8037132d25160fd817502de05c41a383510032086401b807722e204c41fd851705a22512567c5890b220b9c29b4aa1959e126c554496584422592174c58902de05c42c8813302620ba429b4a6182e205cc59480f304ee12348c8420384ee080a02fc57b00bd28be517836a949b166c550499385422db208bc0cf153d01c60678ac280bf0d1c1a8821922c2045c02f8361132e458c52680710b2e0d342c8835114c244648b683f90912122c263800d0b76264c1cf81d902b627428b8c5970b1205bc2cd8244a2db0d842988996a23315948b04a6186c22c0c2cb81710b2205cc59480f3053612f208bc05f06c2265c03887d3022d09362db85b0822f045c8b08a4d00e2017c1b08997049a00340d38a61031209c2530d1630b61045e02f8a4d00e244648b0805f06c2) (q (ReplayFast.packedGroup 6 0x42e44cc8001059a25344af48858a0603aa441c31b02e1002e0058a4084d312c4243420b84d2082a289c2cf0a26441a43fc54f08ca03aa015c469005521f6351894c87fb1a8c282857107f921e677c8f851007080467343fd90060ff243bc4e309150be617c831d014121d63348a4290e719a428c909a90df176c2ad4859888a0dd21f4c019004217840d589fb08ae445419183e885e7010c17941a1834203ca42bc00102fe0da413b90f0905b128407547f38b5216b44a741038002001c1fa810307ed1fae2e48667117229223ecc19d20b645b21a9c4ad06a5118e231912a8f9b15c432047a59b7e06ec6e547a183722f8a3c7c1b717bd1e0e2b785710c951d5e2e68e928e470f1407547158a122752356c43101d519de27080ea8c7b088402d46199b4e033c6e4460d84c61912303c07704c208522f8cdff160e38822f7c2011991166e00b84af0811165e299916f221e2082177c56905dd106e2f0841b13fe15a407545958ad2151c250824b01d6040c4b845918766109c3c74589840206022bdc0cb1bbd15962b68573091515763118a648a87117428dc3c9070513fe2b7838308ba0ef225bc4ad081105562da8383082205520c1c01503050f7e33188010f8e1f3483790810fe613dc1b583df17551026204848688a7117c2358994889709d4138860705f20282005c00b21a1112600590d48887002c4374409801642a21f4c00b1aa908a60058228877b002c35643af801645721bdc00b22490976005825c86db002c1d743538016433218cc00b0631024e005809286a3002c33b4347801642ea19fc00b212d0836005820c800b002c002431380161e92179c00b0c310ba60058d58856f002c1f4424f80162e4a125c00b088509260058452848b002c204422780161572109c00b122d07fe00584b683fb002c42b41ed801623ba0f4c00b044d0706005863c8307002c2f8417b801622120bac00b03d105ce00585ee82e3002c2ca416f80160c4a0b2c00b0c190096005802482af002c12741558016092208bc00b03fd044e00581fc820f002c089406d801601b2081c00b03d9040600581c081d7002c0c140a1801605ea04bc48f210d022e50e82728113002c2d383a90ad227fc243899f1661020e14f84c90eb501ae203806b00e3000c1fa404f8016013c03583f507f20db485d83a080a3002c027806b12ea15dc003805080d70efc20383f50706001c51c4051a1760fe2027c00306f60fd2026c04114b100ae0358a1e801705c40ba800b0056004c1de9188809706045a888b080572c340678b910056166c2c89185083100ae2bd800b161a0d4c01580710a362bf2015c02b00162c340458117005700ac1a985970b1205d40b7817100964614275804f00a21e0c4998903009a225a028c17502de05c40b98564809f05d40b9804f048a21e40b8817311aa0134476404f81f62c32025cb0d0b2e16240ba816502e2166c1a8833f128a112404b804f0106055c0aa80850486012c080808909e21a4402888a310fe227c22585430d521aac45680eb0e4613fc416871480a31a440448097161a012c080817502ca05c4028888711660bcc0cf86a90d56226446288c7056e092c391885880a305d40b88051055e220a044cb0d012e012c081817502e20222015cb0d019e002c586802b153e022e28d892280570d1c0058b0d0116146c53780a10a2e00ac4a28097068e2c3405880fb009705d40b9804b05d2041a045c0a10a2e00ac4a2809702de05c409a82d102e62c345bc8b4b15061884058821301161d5c10f82210bb22cdc3498021035606c4016811102662bac00187a0868f0d4c5478a6b0fd62b0c0058b0d02ea05cc8c2851b128a2aa4088834686a705bc0b8803d026615e48c38acf0af225140058b0d02ea05cc28d80cb1522025c07d8346809f05c41a98889009e0134484478381fe2c322bbc5d321d90dc62ee86ae848b042458640b38b7a02ca050c0a1161a033c8c28b9081430dc4050824486e309140b7817106e200f48b24371848a23a457d8b0d22d625140058b0d02ea05bc0b88173002e44d43f58b4b15862a7c54180b1163e080443a80fb1125091612288e90016146c577424582ea16242cb85910a6e05bc2cd857b131a09144a28b0301a601c43f58a9f16962a0c58f80b1040222a2038c0711619017e45c87828057011488b400b86e2002c015805f0b2e16242cd8591083a46540078576805700ac1b8ca4d00150d3625882950d190d1e0258107009a0ba60288874820f05d40b881730096233c02788708017002c0838b0d15f61f62083c00b1566041c00580a1128a2bec0ba817100f6045e08b8b0c814305bc0b880a0820f002c0b78171020e028602180a105d1041e5868945012e041c07d804a820f10045c14097812e0dc2025c17102e623440ba817311c2012c43b409782ea05bc0b8809711fa012c44a409782ea05bc0b88051009e21f2005c097121e025c005857b02ea05c48bd8a98812f002c439857b16ae2d2430e8097080205c40b983470a2e0f943ed9081069a461c56f810704da24841b5434d801621cc2bd8b49012e100455b91a9016229e21a3c57b161a0d340b78171068e0d4419f817314a604cc00180cb020e1e84886487380162c342bd9185019e2d2a3f5c0cf161915e602087ea8acb236c439804d1199025e005857b1689) (ReplayFast.packedGroup 6 0x80464651558402358a3e6c50308da03aa3d2c56f0f99111e05284470f49453e26f80eaa24b1a8c2785121819a373a6d3c43f0be935fe6e68201192d1e9621a80ea8f1f1e3c6d3431d863a0092228c4511afe1e9288cc5490ace03aa622c53d188a06e461151178bba13941d045998b32074a88acb4b0a5603aa886c8a1055e177c5b550f184e2121c87386b70ba219fa17bc627057a09b417b822903f143b602182e30e6222a40fb50db8a4212ac24250d78766288a86ac14705ae04c2158c2b1055202820d0c1a1090d0a26144828f01411a0629989f110420b9c3118680a19b4334868cdcd0196392a866d0bb1e1e433478f86610b2e3c8a866d0bb1e1e4316134829504e206d45ab50c1825603e25abc29504e609a45ab8026a177033c72550b98082007c109406f8762171403750ad8802025a854c29b21591676171859ca12f007c545457f8b0a18942bf507b8b9641ea83fc7c50f0e1ef482c90719466416e4bb817ea0a325748c69054926700842f081aa910f051489a44378a6201141f98437085a122424585eb0a02154c07546cb8ba60f0c2da860f0d961b1c285888690af1d1485290810066043c42b43af886e10b400b83af126605941c34a4d87862932569c5c506aa1dcc8378ad288ef14643ce84770b21401600184b78b7212da6bfc1b7037a37723d0cdaf0f4236ea5bfcb7f1b723a0c2488ea696ff2dfc6d9849b1cf92dfe249848f1b591fa62c1858b16fd1e862668db28aff10f4396453d98263ba40dd8ec289f31f9c3e781d288a32fb43d08be080d311440344325864a0282034c53d09f215fc3f480689ab306dc0dc8c3494eb29d472d4d559db23b7c2478ed28aab155438546f38de61db2639c01906252e662c2859309d52e5e036838282ab004c0aa4b93880e03aa598cb3115b52e462e381b9122d2e2e36285a90b5a29145c1c61504ce07425bec6690f152de61388b6b920e09d25b3c36d0b35074e2e481d280d710b40354b6594822c948a54b6187621f9a483c1ad035e241c17c4b5d8b6a166a5acc28d121528be2db8015145d0d260a2834896af120c09580f496a30d2c4a685ad0b521fcc133861489fb0da48cf84fc9697122c2448b4989c22d1625380ea966f197c5cc82549667005c2de8b3185222ca65178270963f189483c85d9000e0e8443f83f4963b16848d14b19876246842154b0d895a004c2dc8408960f169c34543eb890e13842448007133e0fac28e83bf01d52c0e22f846d014919ee2d4882105ce09dc33d4b018542151257ec3b111da10aa526c5b5074e0e942a185b514992bee1d3915507492aee1d983dd071e0f9c264851715760da2577c53111592bae295887695d30eac51148738c3a21ca356c4410d592b8e30e842710e52b7e2a984bc95b30a541384acf84422c048704ac9852a2b0e139827105a20a7c4464abf98ba188461b42fd956e29fc148827304e22b1418d8a2f05fa06fc2d38a9f044a062c0d5820f22992ae614a88a0956f0a444504ab38b9231ca558c23f08aa0c9c0d74aa9855e453a4dec03513792a8e3b081fc954302840fe81cd031d2a7e15981c301412a2653f832b151208b416b80a0953740ec54cc6690cce4142548ca911fd219a47ea4a918cc2198c7ec4a8f819e399a544c32b14fe08b4541c9d9014129fe152915894f30a1401243eb800e000c89f83810b4e0fac1d244778fba41bc23b838e94df0004535c5dd09ca15a62458487075227fc2b4854710ba03aa532c4e515a929662b4845d01d5294e10280a106420cac0fc450f8a1e1b4a526c56f077916561e185d30b6a13941d383a1000222942ca848a8aa31b146cc85510d0d00162db80052241290e1ad90da947300ec1244a2f8636064c0c882bf02e127562859070932317446bf411d823a14345449132918b197c462498d884e0e422cec2730b3a09d24c2c95f12ea0f0c4bdc56f12651fe624484870a3a137407546a78a621034203840b008a12bc25080eb0d4e1c162b982368d4f04e409982fd0e0917ee16186a70bf50b3e2dc868b002e075c07b82cf221117ee2fd87f892e309640e8833b048525662e1865f0d762d6242cc20122d91cee2228859069e21122cec2bd1316167439d8024929f17844fd40c384ca030a4a2c7170c462654396865b14f924e621c85f49267005c1c1913f08ba0eba017c10f005d249645c835492472d9401949218a5e43ca48bd18f02fd24562e18e92921f172475845eb826617ac09b4909806e003c0a28819211e17ac0994903801e05140d087ae91fb191444b80c491df23bc2d245fd884e17f247dc5c7200918161dc81bd0c0923be3e7918b072623b62648ad106d123a630e8fb291c3121c28b91a687c7462c84983e306cd054e3e7918b0722054c1b3406f89ee2ae4837806e91b706f43a290a520fd22ce00088b286db14c41b6848a91ab02f403b48d18a4227ba467c4af15690226044848a918f3a7c2728e88918b17242d248c18b4a0ed43e790aa86db16a4298804506d922ce0a290c4915b122c1b6c36d091122a613989c30049228e0218093a2de024c26247b984b61ee244fc267057e028244ec82106590b8617086fd064e09d244cc007000201f244bc32b0e39225619e871c91270fc41f985a900060e1a444c4390c4a01ac2ec84a70942013c075800709c241e2443c5b5114a))) (q (ReplayFast.packedGroup 6 0x32bc27483d90e1233cc0658c970b2e1ea43f287c5093e0da42e683ab19ce445c2028a5aa36b0a7c5b651b1876620ac41f81b720fe0da22b1c6610ac520ae4158bc0956b0db42cb87a89217043c680848d091e2ad4679482b8b8e043c68081bb077220ac3c887890f9e462c4028a6d0ed617e42468cf30d76121c57e8d0309ca339a415c1bb021e0d842f185bf1a021d0414f882f192e126c4158cae821f32bc335823317822be40de810f091a20ac64b84b11215043e5e0810f04ee43fc485516d921632ba89bc0cb192d442e27084a901d543fe24485b304e61bcc8a14b57837241c483f87d115f92d0e1508916954f0a248d54709819e32ba087c66b195e08cc3978af907721c2464b810f1217033c679410f95f219f43bf8747037a00cc0878b568e5f2d0c6804709846619f43bf8747037a2ea4657462f8b5218ba37bc709060a242a167c55d0dee0b6438442c5852a0b3a0a8c2af058a440c004815087530d941d442dd8b52169c050913d045a06ac44f9136858b08d42d482af06c605441388275058a001c16e817287531cbc1d4430b8b520b9c185803d154d2e9e1468a2c974b007c54b46fb891209d41398137221e43fa185c59705ce14cc37d830b026d2dde1b6906c96eb19945b8c61f231d2da60668c9495d313245744249808a09225b1c9c714aa2d4e26485170eed2c5666385cb19f92a9e244848b04ea09cc2f2910f221521062728088907f33ec2c8c5b719790f761d9876a846746d41198ba7107e2e948dc8b53084e0f748d88aa70c422da406580cf16c62c540a2800f034246dc24683b30b2226fc4fc483f87ba46c48dc8b5304662e9c5b8883f07f6210401091b716ee13a45ba8221237a2d8c4f481fb217f25cc85f916c907f46d45b891bf16ee21048db81b716d20004003883f03f60f748d88233154e46f40678b63162a051403a81a1069612341018ac4a37f0084420c3dd236216ac07191be907f46e45a9862116e22a9c2d3883f16ee0084420483fa3722d4c3108233174e2dc44968799214a25cc8db43dd84662e9c8dc8b53154e2dc420084e916ea08048db88b10ea24712119d1b916a62dc42d383dd16ee08cc00e8b7523921e143cf91c1236228ac41f8858a3830f745bb801d0b5647028e4d1b916a60f745bb801d154e16ac8e484012362470601a91c1001947268c591b723722d4c1ee8b7704662dd4310801d154e169c412836707662e928e3c21f10b10f761ee91b6a38b1e7c3c291b916a62dc48e1c6211017080440543dda36a0f745d2801f16e206dc8dc8b53154e47148d8908f16e22a9c8dc8b53036e470c8e2c6210b4e2e862008ba11455470e8d891c1801e46fe5b191bd81962da21eecb71036e41c42e68aa7076646e45a987d10f8a0f7486b8369093e13242468475090e2c52838d0d30f0e41c28ddc977146546e61b68b15019e2da28dbcc770b6631ba8dac4e916e946c668085b319f501d6007807489d316a402184e921d9241e00e8906a287121c138868905861aa48a151af802610441c040838b4e008405b8083011146b62839118804b0b1c01240ad807a02b2594c2bf058a09c2509c2bf16511c4e2d485ad03961b2435a89910c2a13ae28184ea8057011c0268579087e284c11d812d0e2600ac0545073883e41ca899c2c1226522ce45980e2a31f172c85b8962a12b00dc84a49df86ba277a36fc3b90dbd43662d482af21b243ee0f9810104e532162db900092f700f401b8c848d3b42840548001024601da225c5a7231d06b635d865f0d3902de01081ad016e112a358c0210bc20e944bd83a683671c5c87d8a8d03661ac28d5c90b04e20a9405051a984ea1bec1398305057a02828d3c3c109b60e9a8d1c40d0af110f621e80ea922340ec330903e85970b2c488472b888a1caa209c41307012e7e30f86211f9d14965cf909708a6157429280eaa343425c222865c969b2d342dd8fe0a33f053420a41a1834203e28cec51d01d51a1e343868d0a162c928cbc1bb077243d28b3c5dd07421aae3559166a32b137c1d0518f804222845b5c2af16d5113e1da81bb0b922034227518d836e245a8c4c6592325461e0e680a0965309640cf81d08837151c42e841a93f7071c4fd4883965209ca055c0150b6e0a4456d80ab04e2220c0c94b1f8c2a11ac1e747d5802e12bc3ea467d837a05fa0d9c67d03650f8e2cf83e287bf123c1ef48818b52220241cc65f10712b4e21c8b1e95630ec456949458bae251254fc5db1561294e15f8a9e8e77007c39d42098412294a459c037116521d630e8874a25f0abc8974317803e0c5a44ec2af11390b3e25d82ce8837008420d50e985be43a234bca7f0d2d44f62ed913c8fd31fa452c4887801e221a54cc663153115462d98550930b16d44c245438b6a150a0c1c29b030541b61ae906c9463176451848f58c4623d245fc01d117d454614a91508473175411c49d985aa27626ccc5b31b31220e15f8882a12f111484b46f385fe1bca52cc54914b121fe284887e973f17745cf4227878a089a8c2c6c50b661a141828d9893231ad42b886b086a3142427283c513220d442454b99814207f40e680b292470ed40dd892312551de61ac8778949b174c526434797320d1a077c6b70d6203bc5cc857322f71414075516b8c423d62072c5c701c945762348419082a019489f51599a8e) (q (ReplayFast.packedGroup 6 0x15fe36e8488809f013c1f5c57f0872176458283eb000e2674293848315a515fe49c84390bb218942bf858511122a2c88b800720b60fd2444c585127210e42ec862508d61914062848709ca225a2bfc57f09111b76293919c8aff149c28e857e809f013c752457f8dba03aa1f5c4390bb218941d2907909c2120c43f83f0809f10e42ec8625009e23f403583eb000e26741fa85270a3a059407584db07410fae4448d07087217641d2821320f20fac2bf838691fb24e421c85d90c4a273c1fa83f1000e00ec293851d074a41e428184e50be211ac47e49cf927210e42ec862514fa41e41d0800708ca2674293833f10fe1fe4396c9cf0e5929f649c84390bb2189427284e109b629f45458007133a446482dc46711f929f627081c110fe12222bfc5d90ff605942b8857e939f225c38e8645067a29f24b4c52d0a920fbc49c84390c4a0d744e784e922061cc41718897026203144b4814508ce1072027c4390c4a25fc21c86251fa601ac2ec87fb0e5a013c1d290790ae20592027cfd308161fec81984390c4a01ac2ec872d1a0e001c010899d009e3d74633856b0376059407583a1227e132426f8b410a8240f26eac6670cbe388a6cccdd51b5a2f9c6fe8e031c0206ec2a048f9819a37fa2f8c0eb083a159c1f844938be223e47e984931fc123e624888f89037123c40d8baa9a77033c7394ae5836e14f22fbc1bb0b8e17da163c2c715c9321e8ac8c8722aa34ea683c0030002084a5b5c3c701d51e9621c86250f4a15ac83c800713391fee21c83c30b6a2dac3fd8974993718944a1460da29a183410c4b6b8c4a10e402841c584420392074c32306360cf419c80e88387070c0e280a0908708043c38842969f0f0c84b4b158196389a42cc3b102a500a6100840100522162301c9590c0620e2366c293229629041398d990d9a447a57cc5b3004205ec4d382a505560284144827305fe1a324f3c36b23221efc13b906b13cd015614a827280531e7c3cc87512316429402a8367005205f2542c18123221e142469093150a122255ac00716d5294e208801322a5130689f84c1070523ce2668800907f197c54d482b962a170c2e38cca8e8716a42d38643144e15d438e4675837219943ca459194a6062a16ac5a905aa43ea261c6751965112e33086651a0d0bf665290031951020e0878b4f107e20ac6648743004232f40418119802a0bf2041c10f169e20fc5e083b921c220ac66487430896340c35d859115f232f453f86d1195e0d8464b8119093604442c788f30f7a130c38180828e8732bc89b810f0b222d3c1b08cbd107e20ac6648ce7195e43841d880cf19e6047c34b8a7f156e005417e829115b6340c00e8271158a1aec64681a7024606fc88987429187033c64f441b8042106a215c2a109aa230c215490b8f0e434c0dc905b0f5521460678ca48ce7201485285c3077206f433988509083187c41c47ed8c3a1e563c5849f214a434c0bf8977033519d60658c9a8b57199430e849e89fb09cc13a8815057a101619c829c86ef149c28e882d090d06b62e181ac821f10142f1817721c219ac2df810f0b5613f4646801f22b60ddc84b44fd8cea13a466990e1080a043c2d384fd19d618843978cc90042112c05b8d03195e0a7c41c84c909a20224679472f83721c262e38221216919d687086610cc619d468244fd89d2334c8708405021e0db4679866309fa33240dc85c7044242d430f89391a0913f6022802104251016657840519d6033c1b68cf2880b2f048db84fd0e1233cc119810f0e5e340c48584050cc20c2c682472f89fa32bc2e582a110824634310861d04ee334c29c8d0489fb32bc08784fd019e19d61858cf289fb33242258caf0b4e02dc15282ab0042032c64b8ba705b90c2e299830a844719f43ca892a821f043c8b6413f891e088a087c72f021e340409f8d030cbe1cbc67385c9195e13545e083b303d613f4837849b0cea13da397c13f0e5e32bc6738cdf1a0616d426a8cfb0d7606cc5e04675992e13a455a41b38b8a06f41da8675125504fe67381b3027e228413b872f195e05dc66f8bc10b6a33ec33e877f20de1d1c3f691b0a0e303fc019413f83662284157827505a209dc83884e906da0b9c09f51b981da1ba209fcce71782334c3d483b306d204fc3df81b120d6438c1b150718366123424490e109360abc8868c9704ea000457ec12b034106ce6648ce720e206cc17687910f9e462c8b68afd22da41c40d982ed0f1242943c887cf037205dc3979055236319ac2f185bf192e12bc24384c912562f020d9c1b320e333246738cfb0b6a337c3848cf3236213245e090d7036e41c43e851b18b6a337c243848d236106ce664882b0365286e330861f0f1506ce14f872f1436197c33085e30b56169c6818d05036609c250dc5c703720a7c138827709d245bc6698d050c3e286a8dbccfb0b6a337a870c72f021e340256fc0f701e2217456f4841995e172c1508841169e1cbc66f865f0b6a127c67d90d30f5521062e58caf021e20ac680883f0cbe127c869907b036e2f02202c3d90e1233cc65780cb192e13a42cb8cd30f52101468185cb054216948c7918b236232341b48ce70756425a202ccaf09d20f64415870919e6032c64b85970f52334c41f840521a61cdc8d88ce71082007c6468bc1044243840db8937032d46c68d88bc0880b) (ReplayFast.packedGroup 6 0x12fc4f9406b877e10b403583f50a99149e6138c650372306221ec7f90a4e1222217c3230c8d0fc631283f1085e10f22bfc2ff0ca1157e009807c8783129c1e0454d8b520e0a1e0c53106da122c5cb89b88737268400b83c1095e13841c083bf072e0e6c5a580eb0a9a03ca1fac00100060fd42d683a488170114298840b07e5147628e89ca8a7f18941fa83f7085e1b721e0c4a107820dfc1c08001133d14f62a7882c8a5b0c1436a834305921d7a182cb07060a1a12064c48b090e14ac416406584ca11a403280c8860b0c1438545238602086225fc00112bd10e626d824487df14045a242eb89b6138417584bf087216a41f744bf89b610b45a4857e87df138426d82eb087216b425f83bf07de25e225fc4e109b60bac5a486dd112510e603586dd07e110de67982011e1d106e1e2841380821b7407582b507e5102e21d843687df00041c143eb8b72353c2a58a54877b03ac1c383bd0b6a0f521dec013094e104a1c3c4a7116d0cfe8a2872904ce24ca19cc65b0c890c661df913f06fe000418c432b8592253218cc45d12f10c3e273914e85d7102c5c942c78a2e41da129c0c922560d3c1a5898080e30dfc1c3845f00e1093e27288e114b5056631082210fb2258c446876705d61e4418790930f3a157c0ac40ef917603ba121c5e1090e106c245420d8ba627fc5b583a6836b177c52d84e50836121a09dd0d31225014e0228531063100be21c802f0f8614b421c802f0f86011c195813a805f014c10685d90872341c017813b0486094c01d899d019a36ac1278e73052a06d43d7424f86c211cc3358ae7028a03ca121c4390c4a01141fa83fb133a145c09d8053005e176412183ab0742132415b83b9019e39bc40d824e856f033c5fd424f887201144ce85230a5a18941fa813b06c2014c01784730bb20d7419f841d0742164c27687b920d216c2121c4390c4a01141fa83fb133a148c2968517049e04ec1b08053005e11cc2ec8243049a0cfc20e83a10b26119c26484ed148a1fbc69d424d819e39ba121c3670f7a033c82c880d1ca619345fd413b805e033c09d421d843a311209dc439008a2674291862507ea14b409d80530b3a399a029c02f019e014a10ec53d15ca06f479f420d819e00ba029cd0700a6176421c8625041a2c145708869005e05960668db6820711cc3348e5680a710e41268d070872189410e805300d616e40818567077a05944bf41039a0e1f7c21c85d90c4a42e483c83a1020614b409d405388721764121854900a60e84232841c848f19a407cc0cf1d0d014e029802f11f242e421c82430c4a077415b85490ace03e41f7821d1a0e0a540da80f6848710e454a421d83ba00bc23984390bb2189485c80450a5a148c12783f50276087419f841d0742164c23384ed0c8a031438d86a304860964565421d805e04ec85c8053127211cc54880cf1a5239541108e871caa39fc0e2861f0439084e06781c59caa2ff40dd8e7e827710e42ec862500d61fec0b280eb0742137c1094107819a36b2029c02f08e6341c21c85d90c4a0d84022824f133a0fd428b852d0a460fec06680cf06720fac0298ae7020e36e45ef8b7f10360dac26487bd0742416419f81c51b69041e3128439008a0fd44ce852d0a461764683836101e604ac08385930839041e017847308721764312810701d60e8423384ed22ce09d207cc5d915c2441c075833b0696119c5ca40f381f20b1c079405387f6145c1b084731cc229d46508bf91b520dac058881b0f7e13243a783a100a6041c43f813b048d0fae01780cf019a10e4022899d0c4a093c683853f0cd212fc1f58da88a7f10e4022899d1272341c1f58dbc897f00bc06680cf0672088421c8625008a0fd44ce85230a5a145c1b084390bb218941ae8983083a1d8c1098467018a459c387827505a214fa19cc439008a2674296862507ea093c01789391a0e176485c8d0b1a723494334861f067234d41f5c055052a06d4860433987f6145c247836b1036462c26485a50742171c19f8d30805f10e4017824d808a2672027c60b211100be022804f07d600bc2ec8439160a18941fa854906c212fc25e81b5887218941fa8d070bb20d744c18055052a2cac13883a1036a089e09580f0805f10e431283f50a92013c1b085d906ba00bc36f824d0f721e94233841d0672089c2d843398c4a17641ae89830f4a196421c83f508ce093c49c8d0721720e842b391ad0c9621a419c833b05be25523dcc4390c4a0fd42a4824f06c2176485c852d0f720cfc20e83a108ce191406289710d462b2a126c02f0c4a17641ae824c8f7310e42ec86250a5a083419f91948e5b40fc30f8f9a8dbf013c296832b887218941fa836121721cc456e8968805f0fac017903284af032c70f4213927210e42ec86250f4a119c396402f87d6319c02786250bb210e41f5824f04260fd41fd88fd0a920d8468390b907721b8c3de874720b220343268a3514fa191406287a50656095c66286df016200ba12bd0b90a5a2b7402783eb0c4a10e412783f506c2176412284df07421ee44b48257139d29f60908467159a10744e7c8870196376a47ece5b18063a8c1dc86e30f7a4164406864d81ca19342fb46df8dc61efc3a787bd0e8e02c436f80cb00a606ec6ed813b01e5222682c81c48f4b24e421c85d90c4a191406287a5112d192e38e82430c95)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fb400f82e704a2172c292901a947b0b9c7b7801f04a2172c51e852597121492844c5cd04a1421606680cf17bd420e06680cf1b6d11f627b909b20de11f41ca5079926a41de23d847f210d41c60668df8a0b7033c651405784020b9c2008056a0ab34e47cd4c93a0aa324a828c0cd20a141560658caa80af29cc70f85170ea2015c09b5051819e36aa730c0cf1cf5396e0678e6a9caf3a5c0658e129c3f1e7c3c291c2968b2d14568c7cf23162b4486b4b45836e2d126eacdd51c491ee610f905e82af174c3dc8157074d1c362e5870c940f279c5038a729c1f152420a4d53899a133c7424d35845e0282539c62121661f6c3f290a50e6e202a4c2c01f130928f64ad8f7a902f06e42e385448abb3fe45ae8e0a857b23ac09c4159857a05620c3c6230bae1c5c40b855c82b320848b7868104ee0a7c0ac8b91030d05668b7829f104209dc3408b91206617d4410827722de0a7c5c8901f05ce1b6451e862102b240044cb8623046619ac3318a1d231e1c5c8234a3d9146208413b916f053e2e4412648f3a10a29ca3fcc7cf11890af651e86810d3e45bc14f868105ce228c36c82bd0b9a056431189431f36033c3fc805516b21be47d58f771f5a13341ef47f9819a36aa1e8c8f30cce22e20acc4270b9a08840ac83d102121d9a15ed16f053e208434082e71146178c3118d35057a18847fc89970ff208cc50e871715a640f215ec623057a06546a98f809a6b20848b782e70c460af40ca8d350c4601543fc8da7819a382a6a9c7f91a6934e60678e70947b34e4340c5330d021bde17386f7147934e62fa90170bea2d5269aca1d064e1c5c15941b38d7606ca568c4c915a21fc2692c3ab12b11c3632f88e08de318840f345fb8d5a445a0a1d1510de22b640eb85fb0285149e57285268df31c5c311855d0df2152c3864d0b840e0282683c5b506fd295e11081b90b8e2b0c52b827721b92e561108b948a4f18845bd4229832a06dc29341f3845207ca622c5bf132d2fe614f8277122d1cf685782b28c5304ec24f45f59b4e14d22bac6630e790946410825122dd14d62fa80450a6a18a41738ba30aea1bf25d1d16f05ce22d409c4b97914639a25cacaf904ee2b0a5c9c6f50c852e2e1d9815280a3005c2da805111492dee3c8879f11792dae0db90508c7b18f40184b458f0a1e4459bd1bb22c52c6610f80a6806700cc3a3877f22c50ebe264848d163101461d780509667198c7d84b31801e277a47dc5cb11f52c1e6498a2b1bd52be60db90de87e30de425383f092cb08044b24ae783720ed4111897706692b96849879c95c31cf482a498d897617e217ac6210b4a1f3c3c588050e8a06f41da80310f1a263417a49e78c42080420089e6869b0d34013805505fe1db2569c65f231d207e1d9881e8e87135441c464f8c9e1d0a3fbc6d3141a0b2413844cb8f9e424c26544bb8e961f3c1da81bd20e224aa1e6c5b90976075c3fb83ab07992b3628b90f2936f172426a89b703a5282e318845a934b170c59b494b803a08ac4d2404f8042425c5d1804f1011207e3b98a0b07210b5615582a5004208d44a582d505b917e60de8785103e17e433e451f8a3e27ba553c7b912fe1ab489e4a95852a12c487f4a8b89c2136c07580210d6e08ac05f837494fb04040f94a7b876613e253cc02114121fe458d824322162be253ac4010402213c0f2881115091df630e877d0f39294607583c5074d0d561aa877314171f2c24690c3141529261ac85b922011bc62dc84bb052a1bc402a456b8ad61532522c661122528d633088e084a30a7c12849bf85ca022a3f1c9bf100115563f184bb230a15546a94a118026423a501c01f149927fe1e1833093c314641c546558b4a11f41ed8654871716948c587f50ed6426c1c58baa8d1f0ecc34749cf8766433a4dcd1a1132d214e42990968fc712ec3f142d38cce13342cc82d309011ae60d886b88d9706ec2a241a59332069436589e092eb0a7c4ba44eba36a13aa4d0c1b70f190c6618c89c6933f1734470498193020e924cec401104926262e588e09303107c439497d84ee43d2414d06b105125d613b8b908ff710045014693806a46ca1d3c01f0ff60e9a1b7c1b920fe0dba275c27104ea09dc8cc44e7836e1512128c277231907fe36285df055e2aa44c884eb1101072636285b50bbe00844be897514a2094427381c90d2607fc8c24975804225d44998639133125fe8938aa68d27177c15880a114221a4a4b4c4cd03d5258e007908e92af0a24139493996662b6a489c5c7036e127c2a28787053e255c33e43318ba20d6436283311716455c15f888089b3136452448fd899a0ed449584d989b22a1a09fc3b3027d23860db84f70f164164852819b12ee458a0adc5b702b503760e38293001611240c682730022037452748b7a2ee2572457c0151661224e30f8794910b06cc457822290ff18cc308469ba2e20c7434d48698222248a416c5cd20de4164511898903350c6627284e109b616e425683eb063203aa40dca7701411cd684187408cdb29b439a80e48bf319b42fc47fb8d6e0e923fcc5b314851f0e251843c8f73147c50247a592ee20e23afcf3511463d9a3a7c0a103920aca394c56722f51b7e2b388848dab173470746b789b6092a328cd271cd2109c735411ba262046a325c5ff07ad15363578b7b0d6d12fe53d8a78885b) (ReplayFast.packedGroup 6 0xbd2389c2bf0e9d0f0600983c0860b169c18243eb895a0faa170c2e123510aa6154871280eb00dc03a437b8b020dea367c7710d9d07260e489fe956b14148924a798b922bd225fc4bf04e506962e981a480e3101c0384a2189422d22317c5cf0c5d282e89391aa85df159c17749fb8a0644a24f7c1031a55013e2f0804e91f7173447d45df8bbe2ad241fc691107d0d1e241834692bf17544fd406b880e01aa32ac3032371182e31e85690a7b136c32a403f8c4e00fa220c60b1cc910b64af8577085a0004220853d11491c8e1e283c709090e5e71f80cb1b8109fe13f83970e463ccc422c04305ef131417b84fa8fe713ec87683230e61101618c840510290b562f0862705aa16c2391c2f31f450e5e13f83971e6a18e631384e91485182e0658de28c03032c6f040c58ba600845bc8b1b036a03141214461819637d213fc46104fe3d7a2a5c0370e2a41948588ad48a1318841af8a75198e038c1cec0cb1bb909fe2308ecd08c20e7413f8487091614843568e5f094a15ea13fc461073a136c3568521047609fc24489ef0a110e760ee845b059a0f0c1ce42cd89ca138426d85d3146e001c166439d89c2136c1e2839d01d6000c290823b091214262468af313ce332222dc5d3090e122c1d085090a561484391437b8a960dec2444397804206d40cfc5e116f20ea412184db018b29e43fb80c5072e067c31c8a20833f0e5c2f08933033e1804505419f8fe6190a062c0210bc20e9406285ff0c16116c31981aa818b00842f08845018a067c2d486109527212c1008082944f34dc44bc0cb1a3d118612184db08c2225c7248a270d5a14844f78a1e944f1784724802116f20aac152913d01422e9c50fc0cb1b95225e2f0802116f20aac15282430bca138426d8a09112d283632f8f269153032c6e748958196370a230c0210486136c23088951152281651887fe9153090c26d86ad0a4208ec4f78489091a253c4f38cfa912b118401085e116f2090c26d83a5112a0f5c832846508d622a24e5ceb112f3032c716494f9cfe24fe0658dfc91530aac1528021227a21140f680a1043e22a4139830300f633ec7ed802918dd225612184db004217844bc87ffa22a14845a544618bc200845bc82a50486179427084db08c20e941e280eb0a4212242a98135134e07b2230c5e100422de415582a50486179427084db036a0e5c44b8461112a28342d987ff0e9e0a3c516489781d6269c29081ed0142053c09a4895883e118430b81b10e9e0b5c5168277060605fc09a87850a2e2b922fbcdbb01c632ca001c35f01c603ac2908149000617da3b8c6d3141a072c4a7427f8a42272a0a4c14904fd17de006893f0bd512160758521090a154c2f542cd8bee16cc166865701d618f62908a04859b183c30982cd12e2074444a86468bef17dc32b80eb0577148415d85ea8bef1fcc32288970c810c5e2c28a92847700dc2c0814d0a4217aa0fac6631e4903960dd877080c706ec1dc80e50c7a17da01fc5d906b60c5c2229097007e08ec00f8a27014e07d42358063143d294632f8f108df30154045443380ae3c3a088c43312f1043e088802c80af1a0402b810f0df240ca4bac6211d3513ae10085cd09d62e82128c6671601043e067810f0df2173402b825118091be6410897522dd043e37c810f00ae05644dc80571d1a171c1288bfe821f29445c48b971d1e03343108057021e3f346d58fd58b8e2e827e6c6630cce3aec0a18dba9b5736ac758410f82b2007c0b3810e9b57172c3338ba1a0ce1e2c83590a510152e5e066835902b239a400f8dab002e456a5c4c5f51d3529460668a50821f043c4cb420387f6080a528cb8914a2015c0ac89b91cf129465c48a51172e399c0ac8e7912c6329431080571cfe08040dc85c710961e3416886630cce01547f34b979bca380c31085cb0cce23845f34b8994a2015c0ac8ba11f9a2e5c7ea8b8920f2258c656507980ae3a327eacb9702b22ffc4b18bb09f9b015c5fd8b891cdd2e8602b8bdf171236d25cbc40114e7387c539918b08f12e262e3825094a3294402b85f504a2171c74c4a518bea300251ec5cb0b8e408a02bc0570df346040ac40578d02015a32ac5d309c22942292d0950122221a02bc95b00ad0b6e3108ba0830f123413b82da80af433c2fa8057030e3f147b98c4310420b9c5ac8621052a3f5438686f91fad061e0ac85f5056e14948448a3d0c4245bc14f882104ee0b9c0db825102fe1dfc3c290592126065c10f86550b96061c7e0452590420b9c5ac829504a2172c37c8fcc856f033c5fe4057a19e05642fa8057056e17341288c66856f319c5c485250c4206dc410916f05ce094413b829f0b96458c3bf878520b2424c0cb821f0caa061c7fe405780ae0adc8448159172e18840db882122de094413b829f0b96458c3bf8785019e41648498197043e195417381871d252e5e0db882122de09dc14f91630efe41640cb821f019e19545cb42b780ae422402b81590bea06dc410916f05ce2d641288277052a0a7c2e591630efe41640cb821f056e19564b1873a856f1be47f94057a1ba015c15b86210b9a208414a80cf20f2302433186550715015e0ac8c37007a015c62889631781437e4de80a0a1bb17d40678c00a19f420c85c50c197d6032c60150b99c423fb60658ea48a4b3e0400f82e704a2172c2928f9e9713)) (q (ReplayFast.packedGroup 6 0x2b4e310861d1dc52a9e150865f231e151476d81bb18212a561ec8f271dbe41d409d85aa8fdb1dc47588ebf037219843f64a21a08e171c0dc8a571f6a19843ca4a058b96463c2a281b91f490f163308e3a805301a41cf80291c9610b41e289eb81963732216c61d1e450f1679082a1032a3c7c32f918f15ca3b721cfc1a5085a27ac1e180010c6228da014c029078a0e7c45ec8bd1d0125be0658e02917b032c6ff43c587b2257a1cfc069073e25ba13fc5ad04fd0e7e0148069032a22f426d84e10626172c31c839f04760b3635680eb078a0b3245ec5d30916121c56a8517160a18e420f83e701961f743f28e331bde416439b85cb117900a60148a0500d116b632f85ac940b18dc4b7ceb71d6a1c34603402980d20f64467802912bf186c3f987a8805300a47f182a10c723f845698f768053174c31c80f300520e7a475c3e11f66197c7da43e18cca19847d8439f873e089e113904d0cbe413a113c665044d0e7e24f87fb21a61cdc45e8cd28053172c7d68d03044200a2079c4e1001e2a744848145073e0f840794029805231e2467c48b090e151c464c4a50d5a116a448c3531047469c50247bb8c3608cc2d847a58b96171c78d47718b96171c75847498c3a413a31bc61d1d710dce2728a5b090e148425083730bf508362c5858309b60832216c1a5114a10b432b8a20874318dc1d0442d834a195c21643a1882a119422e83a08d13032c5f94677819637ca1d4c0cb1bc90c4e0658e3285ff032c70242dd84be06aa112c22513b2028204dc2e30086275c04d89d911d509fe75f86611d7501a6034824309b600842f08b79062609fc55381b58bc206d40108b790486136c59282a505560ea416e8345051e208c13982ff0d0e1a242d484a90ee10b760da80212272028416e8685227a12a4356427f80d200842f08b79054a0aac189835b04fe43dc04485bf0a9b232440d44298cca368a13fc3d906b601a401085e116f206d416a87a9053e090c26d84c9074a09fc2148003140a15340658e8510723a0a2a6ce011072380a001c0210bc22de415282ab036a2e9c16e8677000510a60348021036a17845bc83a504fe0f641ad82d50f520a7c12184c906260d842df80030852032c2a645ad8cca3af22a6ceb710723ad2214c3d90f5200842f08b79053e090c26481b5085110c63328e38885338cc41c8e30874b0a9415588c903da2a0a113c6612095000e01085e116f20a94155824309c2136c5d388af014244f4218800280d31a0403441058bb2121c3d384a50d5901a61898069074a13940828af3138e0e72082ca5b0a561394243854714d6001c53785dd21fa233c13484a5220e39546a68c230a9a1ab424288bb222e1194832854b198602c40828adb0522089a082c1d5043a04140848890874b01a427283610626121c52d884513fe123428b824f0ed233241fd83190af50a8e59c89d505460a9c095814b12a90c6653784e506b609a4459854b222d01a618983a500d22e5c58d83190b7218f44e384ad09b614b2202c7f30b5a1012034c0690af50e762ec848b090e0e6c2a384a10d590e6e24584870742151c2958b0501d60efc56a4069874a257c1ce831314da01a428b8489091643cc24684c91e8a3d0c3d289a480d30e944af839d00d222bc2de8f4080d30c4c5368845152a1eec3a48f6503aa170c851909b07f60e6c6a68b2d165e3cac7a18ec3043a10a435d89590f1a01a44b7474989c20f8425789091e8a3cac7618cc3043a1d2254aca6d0bb2121c86d84af094a08747a28f430d5a42744ac439d86263974580839c874b0c4c1d28b9714da110433286018c02398a536c4b104d2136c53643a58bb20e92536ca9515b20a5476243a5969221144ff8a6d074a145c244848b091a13845da918b175216925dac36b080215ec4848cc89753170c7b243a59eca170c851909b0f1615ec200841f210222bc1488cc90b760e943d74a6d969221144ff8bb50a2e12242468ba90b861e2c8408a6d18512ea624584e1091212347318f371d9e032c4f38ba91bc12ed65a4884513fe3d942e190a30f1610045da857b199212c484f4bb59d9a3d8c3398c28874b1e9c2708361091a0f84536836907560e9400382bb0bd62ed40a284948f4f121c3d383a0975324246654b97972e3da43328f6a972f198432f8f6c97133b443328ece880b0b8c26284fb01d220544e18323007210125a5c1bd17512d261898f5e81d30b8c262804301d2205437d828b11be43a258dcf470cca3d12572c2e315ca205418f909496030c4c13f89391e7d2bd62e187fa95cb010c4eb80e985c613ec07488148cef00842f091a70d62005c25783bf029219da0d7c0210bc206bc0d5829f0362180a421ce4b195e210c73846778cee121a4ffc6210c3a3ce2044c6831462022451081168bd3188461e45e78bce17a4018495f8c3a3d9a37bc8270a661bda2bdc57b1cbd0c4e4ff825d06261b3e0658e5e862716dc4578dde84bb16dc2e9835b038e2c6c010895f03560c4c53780dd14fe16c4367861121960a2c12e43c78ba6112436684a9094615a4504867682b70d6c0ad8a6f09ca16dc457800b14ca1b1c1e3862f06e127fe2f1868104fd1dc635686408e9f17343b9469d806a1a7215dc581057505262c5814884a3172c12843d18b920f42114c17704510fc625083f0869b2a541a642f58b8a) (q (ReplayFast.packedGroup 6 0x21147b88b9f14ad03ce00180290d0203cc422810504763a6c3d482a1205619942f2d18f059b032c6f4423b9cb2066e0658dd8820b2114468819b09b6138416640f3800600a434085e5108a03cc8128f511d323e3c33282a116e103ce42280290b8603cc332810503721ea43ca41058cca170c4228e591e5e187c3c580cb1bb243147aa8673184903ce42286910bb200a47508f591f2e259c4b2879119de032c8c5823b1c3a03cc08245e58d0239ec79d8fc71f9e273415081b90cca15145cf88451ee1000e0148681004244342f28e9f000617ee0658e1a8bcb00a434080210bb22de41218365018a06d414f84c906b6443416a85e500061ea42fd8637819638522fdc839204d17967508e6b1d32210474e45dd8cc2317a2c8c65f205d06be2e187b9035d152e0178e6a8a1f3dc461887351f1d131e0de83b910ad1216287861082b335440ac8d40885f09d440a8365085d0fa62f0802116f20fa415581c2885310a413a42a38546008408c44298bca04d21dfc6211eed02362728a6b14b6121c00385210a56128424283bf0bf500a6014808d1a6501a614880150b2209c2014c08d005201a4537876114b60e845a34069811a00a4034819505462d1a1cec4291b4a19846d041918b7a166a046c6810119056e065824e811b01a401485d903221394537876114b6002c28b808d073a056c42283a10736107c4a785c70a4e3dda1d0c29115b60c660958ac4811b06442728487091a296c28b802914de002c3b085d900d20f641b0815b074221143d484310ed2020c18c8a650736275420f82ad07ce07f43ee91530ea602bc0468221032d10c60ad8a6f00161394243835b0b6222bc441839b0cfe18ec1b84191805201a40ca8191078f0f1c52082930b761a1c89d8272875325bc74243739fce19847f541978fda39c20c8c3d912be00a4034819503220a8c422819685470a4456d801504e20c6c1599133108a0d242794197832e09fc553849e832f032c0cb82979c66093e32f8430832f127c502813b0ced064603485cb0b8e411c03485cb1d6e01a42e580290b6e22bc18940c783222c240c9408f8bb2224202cc29700b100a63408029011e29bc272824f018e34f425b8372818f023c063802909ca121c1278bcb1a4635142468069032e1a541348d0c849f031c01484e507b2023c5358069049e0a8c13489c71a22032c4b542a3908a27141ce8d731ade35dc5228bce849f023c699808f005213941278269168d093e1ec8029018e023c27285dd108a2714127839b083e296c28b806907ce032c3f2890b1a31093e31b8068811f031c01484e5090e296c422854700d2023c569824f04d2271c25186ad00fe13942ee87a70f8a3c5c76e85c70275093e0638029108a023c5698069032a0e740cb8eed1dd23bc410e8ed30cc21c220cbc029073a139424385dd14b621145698547091a145c535800714de093c3b483fb032e32f2047c0c70052139424383d90bba296c422854700d2023c13489c709461ab43d482a3098e1e9c3de8c071d5a222473842a385460ea452b893e854713942ee87a701961ef45f78def111238a2047c0c700522114034839d011e418c15184c79cce295c73f42a380520e742ee8a5b09ca121c2a3848d0a2e29ac0038a6f049e1da41fd8caf032f0c64151408f8052031c1ce8069011e065a1cec4e506e70dcc2cd839c832f21140ca821d0d7e131c52b893f09ca121c52d88450a8e29bc2ee90fd094a1b5c35686b5222e0a7c595854b032d1afe310861d1ef9065e263822114ae065c66e87390f11131e7ba8f79185a29147be408f89ca121c2ee8a5b108a151c246806906c218dc263811d0736142c20f83710c7e023c310861d1f5230f434a8df4811f296c28b84e507ce023c06587e50442242c6f6463786c2139424385dd14b621142a3851714de43f425281050dae1ab43de87bf0d6a445c82c90c3053e2cac2a587ab19f642cc530861d1f51031e0148a5b09ca121c1a880c70b2a1afc31b8e408d7f296c27284870a8e066c4f543518a8e0d4425185fa8c733ae43308eb4811f0f9c3ee8753011e042407d88e4818f00a42ca80c71d0218de1ec80290c6e177427285950742296c243854714d6001c537824f2006066c151c2a3098d066e4648486818f0f6401485dd09ca16541d08a5b090e151c28b8a6b000e29bc0348195119e2cf42638b390e461b1c4ea8b050c720dc414f82a7083e1ea4387863507ce185c3ee87db0fc2032c0d881d1018e097c82c90a50d7e05fc0be8079033609dc6bf85a104e637d416886ee8853197c21440298052351c3a480291b391d260148d3300d2172c014874921a62bfc83d47498b56367a014c02900d21eec54a8a6d0e9221145728f2114ae411a572c6771ce92a5601487bb14da0f6442287a915291eee01487bb069a0c4c75b47bb8052174c1ad89830c4e0d6c33585d30bc61eec1a68a9580d22a5475c85cb0b562a9e09d8e70952b28143328a21819638d2502c2a1231e1fb60658dee885b1fb475d440595ca1012014c02900d228143d2842d14423c945808f289443281421687a5108a2a5432f8aa6940b2814422904b0e922882502c3d90b9621143d48a050b5a238424f813b17f528163d485cb0542281432f918f1ab21512502ca050cca4132580c661093e04ec4228ee0954f127c553813b1c7d) (ReplayFast.packedGroup 6 0x32c71f4117833e000c00f807b0ba615a429e858d059603ec0ca835b00ae055c28f811709fa12341688445212e277431183ab0bfe1c441b4821f0f7a1efc82c906b0ef638fc3788e44833f01ec001801f0ba615a429e82cb01f60dc40cf83a111a2023403f85cb043a1c341a888e0833f172c7b88ed31efa30b435f82d680f703ec0ca8003003e067c22290970f6a1c541eb846b0d0210bc232846d00f50b5e33288e080f700f454b82d71606029c00d8123045e085403d43778006007c4d88311003608dc21c840a86a319947f4421d97fa032c5f3419f81f6172c0ca8003003e29b44b18445212e17643da83ab0e2a0f5c23584c909c20e9c217819f043a0d442a0803d05be2c0c38e812d0c82122430d8b9c86a300bc1cc839b06a1087607d8a6d0006258c3da84c9074e067c01783770861067e2e58195033e08741d0839f07d219943c6859191c22ee21d3ca6d1889014e02983a68a831994506439f9dd239042a08eec833f0e7c02b8ed281f7000c00f80fb0ba615a429e819f11a215ea0cfc0fb0d02000c00f819e8a13056c2d6414f807a148416b814f026d0bfe17f8e86888f379420dc0cb1ccd03ee001801f01020d6c07d841b0d0203146078ed11d863b2c5c48e3d0c3e170c2d2918b0dc60fec223840b1d8d111e57a80cb196e25ec8d98dbe883700bc07d8003003e1a0420d80c50b22111c5cb803d088a425c3da83ab0e2a0f5c2358b03085e04b4244848d171e170c72e85091ea1164630f916a888f29b434080c50006007c01e8a970c7a006c27284db09c21adc07580bd212e176422380a708d60c7c196822f085e190414482d70b5209c42a6d1390d0d1396001801f0916121c17784a301d6092c05e80a5063e04b440a42438006007c2f08b7905560a94121863d1516116e0f6895688371a0407d8003003e0d6c1d080c5163608744e6878d19861a4c57940fb800603ec8458ec081f700bc00180fb2116394a07dc68101f6199432f841a81f7000c07d908b1e5d03ee001845b0d0213944b1850f21163ccc2e180fa89cb139400182cd0a1e422c7998dd30b862d2c3a6849e8a1f422c4ff44e58006422c610445b8006422c795443199723b6c21886650d023b8a218ced715ea1a04569439980ae187c3108cef04020e6220dcfb314da1182202d0631cd50fa67438fdf19c20a8448643a1805e2e7a1cfc5cb1eea3df47338ed30372199415085450d7e00bc7b843998b9640941cc8ea0873708041cf85cb0736199482483991d710e7e01790568737000c00f8a750f1a06e4017901e873306e44c943778b963e8c7d781b90cca1e5401787a886e3015c77543518b9633ec33a8d0485d700bc7a942d58b96127c86982a120f61ae441b42cb8006007c10685d308761ecc51b84e1083509765698ed6836b23a47c941118c7a000c029853108160e9c595848881f73cac3fd8cc0818b422c001408d8006007c3054089803e0442014c2cb220d000e01780291b0a000c014835b011200642de80c5096e220c04684091d3a09dc74f80fb091a3a644d2861b2209031600180890b7a00a42cd80c5011a17ea062c003011216f400c888305160fa434880fb080a031207dc003003212dc1cf40c5818a000c04485bd00321024441828b07d2123413b859b096e00a43d481b51eaa26947a840c58006292c044c0291d3603ec0628003011209742db85d3005210c445783c71486466c30d85fb036b0a840ac85e4823b032c6fc40fb8006022412e80291cb200a4001808904ba16dc457819a818b000c04485b70ba61a0a044c845018a0e2401480fb118e022473d8e991cd60884243848d0cda300207dc8450bb21a040628089000600a43d481b509ca29bc3b08a5b090e002c1d08707091a0474532839b13aa142c20f829f06e2143c31f82211f921b5c07d85c7203d03ee11087670276223424f86e501f6239a0dac0030f5206540148a3d1f2a40c41e3813b0ca640b2062c089032a000c01486910d020f1c42281590b961ea424f80c502760a8473541598cca1642062c7a9231e3e42047c6651d4102260148f530bb2000c01083a516f101ae53f854c8007000c03581b5000600a46a080c50b2a0f0c0478d8917a61f546c38d2d1a2a09f40448d510b9606dc5a140c5805206d46a080031b0602240ac8d511736362c04681b91b12199469682a116221512044c1b5000617840108089018906d6001806b036a00a478241b5800601ac0018029011a40a4001808d036a0b54001808d00523a6c02b85cb032a0a84202902b0f5219945ba854503723e3a16ac00305aa01ae03582eb06ee122a16ac2d500523d4a16ac0210bc2208c00141b5811e0e7a082c5c31d31000e017800281e714c402288ac800700a4782802900063612062c5d900520d6c010910d04862de46c484c9053e0b541b289c5018a06d46c188391b0d000e0148681000603cc31d8673108a04143d48f9106a217ec74f43518bb213945358a5b090e116c290835107321ab44ea850b053e0a9c1b886350c2e06c40e88acf068a0b444aa46738052041411d463b8d0218ec42286730cee088436b861f14ae407a36bd031204a1394243848d0cda318a33bcf951f1e1394243848d1862143c4bb87248ce739647a88f5709ca29bc52d8487091a3094392883104ee376413990fd063118ee3408f3b1f8e)))) (q (q (ReplayFast.packedGroup 6 0xecc62d4065803a029c03281aa89c3197c77d44db85c613ec26284c3a21e425429588b489530ec447690aa88cb004c20484a102aa122c29583bd0897104428d415589c60e9c0aa44398a0a0c12125c3b3049510c62e88612827704ec29387d10fc510be3e887e50f8a2aea216c3b311dd104e3fc89c088170dac1ca83fb083e0fca201c28904e10fa633486671e510f5e65d80cb1b920f1e4f488cb10310f1645c89c0875f173431443a787920fba1d1c34709e215cc09943a1803a456a1cfc6631e0d0e6e2dc859a873314c452a43778cc619a4793423b8c32033411d4371837623f2185c489075e122a177c9af1de90b6e1298f0485ab3c04165c0cf1c89094e85d8252858703346e642a38c4a00ec20188ad0f861b72129c62501e63c3a127c3b51249092e0a985a4848703346e5423d8196371211dc0cb1c8d08963308efa841b38140718ce0838b000c71040539c42014c6c7414f800639f208bc4011269029620085e10c420292088c41f0f3903ee10081e4811b127c3c6873703620232074cf930c3e40ba062cedd00ae3eba052c2db104a06c43cf808da38e24ca03dcf5d0b8e40ca031c6211f3500fe79b85c31e65000e001801f14d6176401f8003003e469c04487fe80a700f43bc403f80f63adc03d8313007e000c00f85d30ad2234429e403f800600fc031807b0006007c1ad8053147e0a8c05283a9038a2b94062808d0986100407480cb1d62302c3b88ebb029e3afa074ce2d17e638dc71d85c7029d031663090231d3e40b45578e1a814b014c151807b0189014e031807b014a03a40298111022e08341bb8c6120463a7c81680fb1c35083602b842d0c421a244bc80570b8e238408ec0cb078a38da08bcf1b1c9e373c60e8aaf1e49014e0018963022e2344205876300a5045e03d800312c603a405280630d02045c08e8c61147a3c24811902d206206f43308892823b01ec03180a501d2000c4b18681022e047478d8cbf183a3ca479287a50802053e37190811435047603d8063014a03a400189630d02045c310811d040210044f38a85091a09dc243848904e243e4139411d832a2f0c4158d090896238208bcfa71f2a33547da85c707c218743fd40e980f603a4062c0c50c0104467d38df3187639d47d88ee101f7126c41840e9814a01ec001896321163b3c79b8ccb140e00bc7ab40a580c601ec7bd8fdd1dde3f9c62480a50b8e015c7f583a11469029603d800321163d12031c003007e29b403d806305262904139829f0636031415982c30c02452c24683a913961cd43448c0a80c701ec75b8a6d0006018c00d8ba480c701ec53681110bf6000c01a804900f629b412186010752007c31e84e509b6138435b80eb017a4284052821f063e2054168812d0912123407486f10f36032c3a39059101a018a074cfa71be61a5461d40639be638b40318bf280f7000c01f80fb032a03a4001801f06b601ec51f811d0ba608342db85690b6222bc264853d022e1fdc01e86f70a42053c24486fb091a0b7c11b83ab0b62186c2e582250b5a2e3a11bcb510c2a2ca405042258b62186c28485cb171e066e1d582d4823b03ec2e580e90006007c1ad807b147e00f4863808d038a04740cd81590f52127c3c584f721a64204381822518023a646d88bad1d39089600182a1046e35ec3ad86368337047403d8003007a0d6c00f90c7038a28fc04680fb0b9603a43d4819b0b5a127c3c5874d21a64204402822519462ec40318cac844b10041128af506d6126c757419b80f6000c00f835b147e023401e90c7038a1ea408e80fb0b96066c264848b15aa145c38a83a3083e0f9c06590c3049e419a0cdc0e90006007c1ad807b147e03ec150819b0802172c065824f0f1642044294237a0421d0462f42259b72197c112419b8196066a112caf51b69066e64a8839193103ee001803f01d2000c00f835b00f628fc07d85d3041a0b2c2db85690b6222bc29e861b0b1a089408b8253047600f437b8521172e122437d848d05a2066c6508e53080208da0cdc00303361004065801f1ba608de42788f30de2107c58c419b8196323a08bc4a90d9903ee001801f06b601ec01e90c701f608dc0e28e59022e122c298819a822f045c0cd423780f6000c00f80fb06b628fc046803d218e03a4287811d172e08dc0658e5d15ea328211bcddd15ea323a08ec003003e0d6c03d8a3f011a03ec1e340e980f603a42db88af117903a603d80e90546047473d81c5822e08da08ec0e900f60a8c0e2848b0a6204720e2c11d022f138426d800308760444209853116721222074c117032a000c00f835b00f628fc18582a301d21afc11e8e7f038a425c1e383ab12b23a0a11ec003003e0d6c03d8a3f06160a8c08b819501d21afc01e82a1047a1324245821d0a2e148417783710496107c56a871507450dc61f3894f214e1f72125c4870916000c00f8293094609cc12580eb025a2c0c1d1423d80f60c2c1518117032a0f1c11e430b8006007c1ad807b147e023211ec19501963662112c5b714fe071c52788bf01ba1b4c308823d01420a2c865419f94fe0aac11241178006007c1ad807b007a431c57980fb803e178453f8b79117e07b41558a82811b0c2c4cb407b800600fc001801f01f6172c03d85d3059615a429e819f022e425c1d587a9011a1484244848d171e199432f904c82af) (q (ReplayFast.packedGroup 6 0x17242e28fdc80c7018c80b43bf877e3f220dac3d90c4206d22aac4371f35093e2e2824e875b171423e42b185620eb405044f593f20ecc5f7426984d22d4c01344d38d8a1a148c2913889330db40b543cd9c4e0f342e485c5208640e42aa8e2688cb0ecc42b44238b6a1192209c0450c4a2bba025c201009503461d985c90b3213e420988b7171e13d426980d1084612643b245958b7205aa209c5c90825017e1da805e82d70d742ed816a8afb16a42cd4573a262441a296cc7507663f7a133c267187d146e09987050bd5099e6278c5307362fa2061c0b1040200842f081bd10da1e343bf87810e8e41ac2f381e3043e24cc0ed80c304ce097c455450f837a180a267cff70b863ff21f8c5db13590e2e1c5852f07e20c3223cc401197910e61008cae87b717242e28f1a872717242e28fa683db40042e1900a838b07142d8406183da01821c5c5db0d050b6600183cb07790ae615c8ff30b863fba15cc5c90b8a408a0e2c4ad090e12b42d383eb087214b202fc1bd150d013e06581c48053013c2b0802880b717144c682f48053017c7cd8029147613bc02f8ff90052202435985db048228ec0408f0f05723a9481e85c909aa016c87b82d90b7e208406582951c410b662ed90f70bc60eec119865f0a1d0ae601485db04820074437895b135a0ae202fc05f00c90ae600e8821007a1de40ed8345053901960678e8e80bf019400e910d217600a415c82d900be199c599405f8c4600741208455221a017c387880903621acc14f85c9099a1a8441990a50eea1c3c359829f04822024505889d04ca02a420f839285b300a403288090d660074886912707161c4a15cc6b3053e176c311880904820074886897f0a4e099c22a86450e1e107c15c86671f590ae600e910d07263eb20efc0cf09b1019601490bb07b6007488685db09de146c31188090d660904040857305b212040ef82b900c9077e2df85b108f2016e43181df04be0994133886110be21ac100805a83bf282c05a826d10c2077c43344818c4240a2032c01d221a2d7c03285c5208d0b660148573101206c431186b3003a4434893852712b61c4c50582d916b209dc170851702fe1e143fa82b90902133c06687a0890312040678b7e8ae71acc14f851b0c46090400e86670b92133428784550e1e1a84360857d0c422d52287c80903621acc14f8623003a443489385270e26282c16c8277143a05fc387889b0efd0f6e40486b3053e176c3118241003a44344bf852704ce1154322870f083e0f6c11d4479899e3ada1edc6670727172426686a110761f3c507438b96b24142032c5a517421f3c0328cfd12562f0a15cc663019e3aea11dc0cf1d6d07d633381f482c3032c71041478b9223141c5918b08fa0f6c23c40f9840233ea070c6211e09019626684cf1965017e0678e748053013c01440539d4239dc0528cb48053014c07a801d221a158402f80f9057203840328f811ffe3ff4671866505ba17042e18ff7048200a40b0823a81c3146c82e4065803a158407a910d00ca03840a38c3314f63e7a0a3c01d221a03d42b0806501c20e4c28782dd0cca198454d8c6b00aa051c16885270e6606f481b450f8b9240f21c9cbbd14f633da070d10d1cda32ac75489ef01c101967d08eab18da33e482183b30402172426a83930f8e429403242b981f2017c02980f5003a44342b08ef51e2a3b647238f130c3e09042ed866509aa247411d8f0d02c200a207cc05f00a603d400e803d0ef244342b08fb91ee63b9c7ec8cdb1fae1994070c5c905b9017e029801d221a03d42b0805f0a3603e415c8ff50bb203840678e891cd2329c28c82dd0402211c85942b980a603d400e910d0ac20ae412085db101208ec0b0832d0052076c13386430c36033c33484d91086127a26cc5c5121d0fa66188a7b1f290ae640481b10a1e0ae45e28cef1a120ecc31087ea81f3146c02f8053003a00f43bc89a90bb60074029803d0ef2158407a80f9048219a411d81610052033c73d8bfd1cce0bd473f42dd8c3e2e8215cca2b0efe41bc0678c0d12d23afa115c3b5037a13620a3c0550c162b6202fc05300be03d601e801d01c6003c0a285af21d22de45d382a5014208ac16e89bc80bf007488683e900a600f43bc82410bb6202411d8161065a25b401481db04ce191c321841f0c3626bc300805f05723922014c6b30556090400e886f1012176c886803d0a4e1c4c0f6828d028e00a409b40658e4205f2014c01d0482156c56280650a6e162c2a3802901e9118e0b08536847700f400e80ad0146118c0d540538ac2013c02985ff00a6369a070c0cf1d29014e00e910d101206c411d851b2106417402980e101962c547128dfb14f62faa070c9ef1d563aa46d98c031cfa17240e983b30f161d2c0704053a0ba20240d8801d01022d7c2b980cb00a515ce4f78ea90b9215ca221c0cd019e36f20bdc17b0b2a110a308c0cf1d41180638f85c91e35179630080cf0bc905ee2ea89830b2a05ea305c2a503d918066d780cd1d1517fe74585e58196381a2ecc6670cd2404a2d6c665207d165615582a508b515ce736878d195515a60668db88a7b20fc54d86612085149e2ea894a890b1214309451f945a028228dc7d300cb176c03244b38b7212ca032c041087e090403285788a1f033c73b45099c1613f60658e8e896712cc1bf44e58762) (ReplayFast.packedGroup 6 0xd740b589830d2214f426a85c903ba1cb42d287cf03d6319a0b5c1dd09aa172439685ad0b4a24743e781eb18c904fe037802f1ff103be016806f01de05cc0ff8f9b0bb6011c118823502a2469409f816b131606a404381cb02e107fe51d80931f3d05ce016806f01de1a442e485f502d639b4348802d00de03bc2fa85c902d63e840b984f9076630ca0b9c02d00de03bc34885c90bea1cb40b5c6250bb6011c1188235234a07ec09f81a9036205cc0be81cb0f0a1e1c5c587b718c904fe11a80470cde08c431285db054a0284327816a81df00bc0828f8080df03bc2fa802d036604fc02280cf00de123c33181ff0c3e2c4c066816d07660f743e0880f041a3adc26482af04e22aa413b87b0841b123c3f7907313f105b66058c0502da2f7a0ffc0cf1d7101be0678eb90cd2187c06680450c4a176c1ae806f03fe092c106822b13062ae426c422b9d763abc0b6c2af21fa09d446b816c841b36e44c18db4827f033c31285c9099a199c106848f027e303430f88c50dd61f3c3fa83fb14f20b1c5d5420d8cce133406786250bb63ae430f87eb123a0ecc1ae81ff980a260c60441b3819e041473840ef819e00bc747402d805a03bc7e9416d85be03fe11c80a081df00b419f40c3a036197c80c40878b92171481b402d818600b41c485db020a06cc04382af01de03fc6c7410b89922aa207fc72d071205b475281ff041a405c21390330b8a03fc0858ab921822154710410b82120ed402d903a821331b43308c6881ff0abc4dd84c9021603fc0848aa90a262362106cc331f1a3e64106842710aa2ae46f541ff871205b4752872d02d6319c81f8b4103fe40ca106cfa118663e747cc81ff8cc2171425d85a4810f030c6c780c31d4a00b4061810503661cb4043903d202e13542e4842703fe26ea043c02d071213bc06181050366176c2ca8f9b207a189439685c909aa20fc24f85a50e6e1f3c1be841f130e155410b81e3043e021c3228121114d06ce2ed835921ee28ec31183f1128208345ea8d931a5e36440d98d8c841b3a94106853505ce018c0459017117640f421382e70b9213541be80cb13761f3c6ea865f1c3e425467a420d98663e7c5908f9d036713540d941ff907e199406583cc818700b41c48105018608340b6822b164505b615785b513360aa411c81ff221a0004138827511ae0be40508363064243ac829816d0c1213fc323422b94761ea45aa8427019e3ab475c8669075908360168105018608ac59d86bd060208346c286670b9216943fa80cd1a36367c00b851905a5083635e820c86030fc44ad8300845700b408280c31a7208ac061823b07a22d52115c6210c36176c3d48481157e0fc44a090270456407a061c0c30b2a18944cd82af04e209dc51d83bf019e3ab46038eb50b8a15d433e43bf819e0efa106c0cf04190c066cb8bd91b3a08ac6cd40c381860c021dfce710c3e3ae2180c595019e3ab46038eb704563ad2137c6690cc63eca106c7eb17920ed46984103820618742f4410398c6187c618402d8d3e00b40818ff8835b15b40b14107847201d410a82fb060209ba082c2350c4e1cc2081c02d00c9030e2da816a811b3e242e18f82805b00848868103005a04147e9402d805e0bcc08181ad20ba00841ad802d1fa23f647e28fd71ee6170c332808d19b639f4065881c805b041c016903f005e417406181bd8cca40f2061c021037a40dc41e8cf7018631aa0decea5004220f481985c30b5602343c38bbd019606f45838083058a1ac46928cf4805b00bc82e8f991a3a3e7c2e1878b0e8a3e7c0108e6d107a032c6678deb18660b140de80b11f3a00b407e8602820f00bc82e8d791f1a4054010883d19d2030c62c410382060cfc082c0210bb60f0c57d8a4d07862824017858b10ba04f4683410385e6040c08280cf041a1874334802106b639fc7428e670b86023465280e3020d083610683bf019e187433480211d6220f465980c318150efe06783bf0b863ab21dfc61d0cd20084046883d195d08360678e75019e008441e820d0b8639ba106c61d0042176c43a8b7d13020eac7378ca311b62fea082c10305e600bc73080cf0a9600bc74f802f004220f4082861f005e2df48528e99195208044368c0082070bcc010835b035a0efc0818fdf1fd63df435f86670b860234066820c8207033c0814455819a3272081c0211d7e040c7598e7720c6170c046883d19690efe0178610835b17d40d681af80ca3fe2049c093000e06ba0d6d1270bb6188c51d835b004202dc15281af035a256c1dd89a7077e282c050827704da28745ac82e10e32145c300841f0c7e24cc0d8817f0f0a424c1f390711f8906b64cb81ad067e39f42df80cb111e37ea19fc0cf1d0106be8938623046a0b948488a7d0a7106b631185db016e0a7c4cb8021224e28ec1f88a31067e23d422a860b0a1e018c819903d168206b432f870f035e0b44045450f819e3a6c3108eb51d5a3adc2878c068c17176c51d802114620cfc47a8623224e265c05b845507e20a7c73880cf16423e7c0318f9d0a1e30ca300c0210edd115611a909121b211522ffc9a91f710d562e283b106a9179e2f383c50b923c242008cbe8bcf305c2008bb289531f143e884a88bc701bc78645af9e3a16bc78545e1955a3b72070c0e11db917661278f0c84bb2b4c12e861f1e1516be2e285fc8b33))) (q (ReplayFast.packedGroup 6 0x126416f813f1476012c0ad85a10b8a05cc213910d06a62284897870f055e09d416880cb209238a4566877c82e7171480f415b805a023c45082af04ea176c08381dd221a126416f813f02d6132451d905706a6012c052815a82db1774631415b835240ac068c661204d023e083802d0096126406886811d6e415c2e4808f0bfa199475c408f9d6e1724340808f02e503460ad802d020e012c24c80d10b921a0482b81dd02da109c7f18a071a0600dc63c83b30196212471983fb174e003c0a2860713d105b62e484992051034634080d1069a415c0b685fb084e3f8c40f8c7882db415c510866503650346340905708e6089c2fe8b81170a40a48138fc92056034462e415b805a12643408107009607b40ad827f093205b40b9415b805a1a04083804b093207b40ad85c903fe2d7418941ff8b8a172482341ed800607ae31e8b0d14aa271c29584f10397164c38a84190965056e82b815b16ba04740d9c5fd0357032c70b415b8352047425790f3090e145c264891f02b30564814411d82b604720d4d0570bfa169480f84bb18b905ce4ba85fd1d3505b62e48eb6820f041c0a88e71005a041c15782750436228416f816d099203fe24390e7059203fc33f41718576122c24485eb01da12520b6c04b005a041c10d88a102a21264157827505be05b42ef8a3b0f5205c42e28fa30472028487e87ec82e31ddc28b848910ee17ac07687ec82db05447c8416b890e19fc873413fa21a0d4c157821b1142176c4cd8b5d0b6a08e414e82b116521b2443f40a5884e44341a988a10bbe086c40087770f96145c3aa848b091221dc87985eb07de0a7432a834b014a085410f89c914a5041e016804b0d02126408281071cee39d42028e6b0b92024a083c1050096041c26a8fac820f041402581070b923eb2083c13f020a00b424c8681009605ac0b6842710021f3c083881f1876074c7d7416d827e041401684990d02012c7cb83e91ee105ae0b588010eee2d8c837851709ee43cc1f0846082d73e5c7ca84f902d63e3c5ae82cc82d70ed4618413f820a00b424c86810f51041e7bd81d31ef9023e0478e9e81df0b2414e40938cca17f2025c02d0006012c747406f80063a3a025c02d0006024c02580ef03ba04fc450910d055e09dc00080cb00de281c673802d000631447058107028a400430281a081df024c077802c809700b40b6809301de01bc310800314764034157827505a2228413b910d08e63ef4628835320121984065816b0aba382c02482dd01f6012c800859b152617b446d879882db00b4049813f8006402a077c00301de05447c240ef800604147c44093805a000c049813f01de07743108a0702da199467381710196382c0078145020e0a94562826d098505c61af800319ce1a4406581ed2002382c628878b098e038a0b6c6810006403209fc093005a1a040778003201a11cc09f8fbd02c3032c2ae413f8cca000c0b085ab05ba1e1c065813f02d633646fb800f028a30fc0d0867d094a09dc1388af7069105ae0018ce70186382a0b0c69103d9050615582a503464624050413f80063eec70480c319c903be00181051f09030e25780b79206121a052cb290629024e016806f800612647f840638c46000c297830d147219c41c586e113a214042c085850be1014e0018e78805b014c6c78053005a3a92027c66105e900b6027805300de00b480b8063055e09d416f8093055e235c0b08c6721fa2ae41d980a12076016c11c9032812705447cd406380a640f4052804f0b92014c03784d500c603bc40087cf020a41740e9903e80c7013c26a85db0b92014c0378623012602dc40087c7214a2084173827702fe06c403187770a2e0b8437e822d0e3206ac0038ba2816f01bc029804f09aa1a4405b882122de0b9c13b829f027e40540a080c312fe0eec00489a68283188c26a85c9171a395c38786f8816f01bc02980b6827f088c62c404f809e02960298ea4809f014c7fc80ef027e014c0168021014a0d6c67980e3009d04fe02982f31f3503be029806f202d02de049806280a72c8c0168053016e04fc21380cf01de18840668ab1028228ec0b683b308ee3ae20a0c053047503be06780ef02a239c2077c0cf00a603ba05bc0cf016e44340108e8e816f014c0678e93005a014c05b8141019e0d6c01080a5019a17da0a0c053019e03bc0a8910d004239a2077c1051ce902de029806f019e03bc744405380de00b408280530b92133409f83df07a2033c310840505ce414402a8e7280a7033c74781b3016e033c2ed8667004204fc310805316f20aac152845b1d7244f44d38519083e3ab42e1909a80a700b405b806f020a033c0d9813f0282123c3108021014a0d6c1b080cd00a614648438db701c60bf2029c02106b6014c071844282830084052835b1962038c2b4413f80de2d5205bc0cf1d1e033c082802d00de0d6c010899705ce208413b813f016e029404180e302c902de2ed80b7054a008489380cd1b622d6402a80a118023a744d3848f02823a6209fc82104ee0b9c2ed80b7054a0084893905116b201540508bfb1ce6269c24781411cdd03be010910d1d3d01be0378ea5005a01bc0778361027e05ac157823904ea235c1388161050e0b7c050416b80de03bc81e413fa07a41b42df8ab902c103be077806f1d4903be016806f01de04fc2fa86250bb6) (q (ReplayFast.packedGroup 6 0x146090862500a104860ca812082e31b2443e86468243005c45284b9096a0f0c0eb89f3130a05c41a5834321fa08540d284670242221c20c417193e60bcc0b8854308ce15dc140899910fa092c32342f38ba60f0c2da81a50da62e0a170c5cb0b9a402a16cc5c70b9a3bda047c1950b96023c77e42d38cc219a478842cd86b2440a164c0c715890b1e2e585cd1f1107b630e81ec858318ac4df42b180260b62154c003084509a600183bc82d705ac138425da222385a046c3930119018e51d8062836b000c37040e9836a03a2127c40d0781092e02589708473000c4e842318e3e024a115ca990a79088e2c6837a843715c455a41cf80523b2202cc1cf00b100b60bb802c805300a4025420d8b4217e2049c0931a8d0716313835f0b7245cc52481c483ff173c08241ed8cd227820a8c1511b9106ce2c083168127024c0d4d0bb1e1d066e1608ac482e7188c38b808b85ce022a0b8c6ad061e15da0aec625076d056e2e7835d0c4a260a0a8c0cb01fd04fe274859a82770d7c31285d70b6204ec21e8593080e14fa09dc4a106f214fa038c35f0b7212b452a85b100e214741828729138d024e04988451db9041626a819b09f102c630e85fc8127024c02580b10b9a3b32058c04b05b63b34052c621084e04ea047c5cd0b923b3a025c04b005a351a025c08f009600b405280030d02041424c8ee30bc23b5476b842701620abc886827506a6304416f8edf027e19841278eda81633b5c0018ed51c7e1a042f081ed01623b82076c8c509aa0ed44d940a5805a392c01680031df200b424c8f05005a012c07688a1055e09d416f813f02d613248868353225e1c3c1688681155a12640ee85db084e02942d085c50b5e1df428b90f3143d03b6340849903da3c1455680b11e523c9433085fd07b62d7445440b18b9213542a089ba809700b46a3808f009600b4049c0031df1012e058804b005a03b47738e4102b63bbc2e4868109323bc47728b9f012503b60168e4b005a02c4076815102b71a04082849904ba3b8c77089b71dad05463408151084e12640ee825d02b61cdc0658f210b92135448f891b0a2e0fec6e68269078e15042f3415b8fa210bc1be8c1c82a3126478240ed805a012c07681051db103b601680b100963c4c26a85c901da3c043108801123e246c3e5851707f6100483583d681db00b4058804b1e2614d478a861f09f20ecc60c40b1809600b40588d431a7a00b40018d3f0932350451d8d4b055e228469180cb1a1a056c55c8d4502d6352426485628163012c01680b101da03fe72380031c8503b605882af009600b4450910d04ea177c00080211dea032c6e2815b157205ac271817109062bf2058c2af009600b451d815101da391c7208e511c7e443413a84990c3e001c0008bf705a239141d98427085e1d3439b86f103ca087c0fd8363036200c405780b1193e3d2c03c40ed805a012c0768ee7055e09d416f889502a21264772842718263b4c51d8ef10c3e086c15790fd1572028477682390cc2093c77440ed805a054476e802d009603b4310842701fe032c0ad83551e2d056e157827505be235c11c80a121fa373207fc2af04ea0b7c46b80ed0c42109c51d8f151832032c6e490fd1572028478882390cc21762076ca3b055e228413a88d70bbe0b7c076862516ee3c5430f80cb1b9243f455c80a11e2208e433085e281db0abc13a82df11ae054451d8f0104ba3c2c60b80cb1b8e43f455c80a11e0e08e43308f030b8a10b2047c04b005a3c3a025d0bb005b00b404788a104360abc13a82df01fe00b4025808f055e09d416f8173035222842ef82bb1476054424c89c505a2443400082770436138c26e80eb01da08e40508403042a2ca43648171159604ac03e8c8702b903b604788a10992056c025827701d906a60a88d6282e700b404782af04ea0b7c4508277009604fc0b584c9020e03b65ec82231b2d030e6ae8bcd110a3582047c02d0096023c34084991ae236740838105138a172406186651b3d030e2168bd8811f012c699802d011e0774025800302b603b4578849903da0e7406185c9157a2d7444b40c3805a419c835878b214a202c02580cb191a030c68d415b805a012c083c0031af903b6340802c81a3199416e408f8096023c0828d26811f012c0168003011e1a040828af11ace35746b281d309f20eac84980cb1a1e12bc00b90f3125e0e02047c04b005a12640828d5e809700b404782af04ea0b7c0ad82d1020e126451d821b0bb6012c82b80d11d36109c0768e81180e17142178ead0e6e08e487182b081db3a0440f8c0681a300b404782af04ea0b7c0ad8107009603440768427055e09d416f80ed0b8a0b4410d85db019605cc11c82b10142087c87e86f11bfe2fbc39b842e82e722842ef82af000605ac7ed8e2909c6281c862817119f60d1c48140ed855e126410d81730472032c05090fd1c2d0346025802d020e023c0ad80d1084e28ec24c9057055e09d416f88a10bbe086c06580ed0472028487e8dff103e2fba076c42702d61324271891f0a2e12242f5848d01da13d46ff40d19476126482b80cb1f9240ac62e8e17085a4314068415b805a023c157827500960b7c09f815b0352171475641a982b600b404788a1055e09d42ed810703ba126416f813f02d6132451d90570096029474d415b805a023c1578275020e) (ReplayFast.packedGroup 6 0x1ec148819283330a440278f7b185a399c08681931ee9044e0278195002a00340cc405980f6016408985c70b9a00bc0558ff6822701ec0178059002a002c148807b009e044c0558307001a0c3c0e98c4f1ffa3fdc74582a105b1074e0e98c6b18ca10ac60141d3802a0a4409f81d30626187c821810d20710c4e1d984f70b4a41bc8cb87e7206d074e00a8291027e3aac7548ea30c3e465c0e9430f9ff631a47539041021a40d2006c291002a09cc87e831900190c1e00a830700f5044e00a8291186602ac7cc883505b1016603d8113005e18942e385cd05220c3402c885a861b0054183c19503310c060bb849d115d083e0678300801b0d7400a8041001a0a444418273105e43f42d48ac507f227b41fb81bf012a155c20e820f110d064e3128058822704fc1df8d39052209cc168811280b300542db805903262b141838579087e173c039860c860b00bc7c04301805e39a217ec3b3186901ee00a800b00f60a661488015028a0d248998ac48423434c7e387411881050e00a82990422064a03dc13f009e22bc3d482fd0602050c04780830b6e0654182807b0b4a462c39390330772319a182c3050a3221d404b85c720890c1609f81170b8e41220a1d01702ee050c2e38b6e828705dc2d2918b16e600540bb876b16de0ec47f881431b0a0a445614301809e04fc45782fd0f520c047e9813f02ee013c7f283050b8e299a182c5190b52169c439841f052209cc168905f10f61b0a180c177158d0bf67bb8f9b0f523e440478faf0a3221d404b85c720d10bc628c876885b31d048cb8790858b462c849818a844b12c4854418b88022804530414386b605a209fc2911041044e1488271053e005424f85450e6e06c4531818a822302ac7dd408f8802020a044c1fd031d013e02780570112166c2de80932302013c02b80890b3616f45ae8003002e12bc1cd848721e6023c16d80930a2e169c264857d0226306c08884e11df9044609f865f1e32044476f413f9dc23c6c088c92b076a1f1c3e587d1100a430c86981110c99044e26e8113086a114c4a28380811f013c02b80890b3616f404990f30a2e24842d384af090e13245ae857d0006005c16d918105b2038424f84f72136428c869906f101a107c1fd83810756288c77b864d1829022602780571272024c1ac8017028602240b48ef50cc60b1477d4089809e015c00b83591272024c09f85c1011e0b643d280890e562a32047c05701260d642da8a03151a023a09fc04f00ae24e40498359002e05a409f804f00ae24e404981432302013c02b8ef70bea3bcc76a8621093e434c02b916f053e1d0460a41c1a11a3e120a1c04f1272050c219817300ae188c4a180cf1c92393c726837117ed069601a841111a906660119122827f256c02740f98b9a28cc0cc829f043e0cba027c04f0322013c257801701f205140d040f981f2013c2cd813f05fa1ea42da85a7095e121c244857d0006005c0d0812b024a09d4139829f06ca09dc02884890a42121c2b385170006069416d82250e2a01b41ea846b0c8106962648003231a06940e08225075601b43e680a9043e1e4c43c87d8844b0e0417883fb08d211741f28d13015107066ac8916834b2e4462d4129844a3bfa07cc04f0b3616d425784870912000c00b80f902521c540e083d508da00dc8584129895e005c1c091af235a14a207cc2fd009e12bc24384c90b3616d42448517027e0e6c0018195025223ec04987a901f205641ce8777034a0f847c54129895e121c26e812881f3238407c8c3685fb2d9c0274129895e000c00b802304f21de40948488827f04fc02742f38f0613c2125c24b0cd2198c817417d837205f2027c845009d07de021873105c6087c0fb819903f614ea0bec17f12ee205a027c93920aa05f402741a98b7241b2027c1a905e60b14027872d206640fc81d8a4518cd013e1df82c50352013c179828105fa0c046378fd517810c063c590a512e6033c21c42fd858a0a0417e8c6f0e5e468c5ec42fd858a0a0447042f39936013a0bcc5c70b9a3e0a027c04f20a901462e385cd2001013e162817900a206a4179903318ce3fe481d9017009e40fa179c2c50f520a0403282f3203e244c62e42f38502033c60382f51d5905e6162817920a909be1378fa10cc23e720bcc05102f217340d741a590f235f48af81a482f305e43d481a905e640fc81d8c6719e619844d042f38f520a040678c070f16429421c8972834b21e44b98c5082f305e40bec5cd00a206ba0bcc7a900a206a400b8179034a24440be424ba03a198480c417d8b6a127c2d28737212605f480b41a5834a0be45ca8108834b16d480b8d8f14d23fe20bcc17905022d542d29093093e1cdc2da817d82ce00d40a2817d05a207940fd89e9110e0fec04888ff0f9105f600b8819212a1f7c231417985020692028c02f20aa0bcc0d480510f5205e42aa817c845340d4330903882fb0654114817d0f0241ac0f282d100f646d413a41d78b8e075a0bcc01706b205a412540f981f205e43c68c8c81f324f439780f885e706a402882c50f520bcc17e8fa11f323e74330891318650bf669c82f3802e423c16287a900a206a4179903f1b1e40cc81d86610e5d0be66c886611b290bce00b908f049706a402882c50f52092c140c6630cd24132125cb230e5e075e0678eac834b18a4090c8e117b1))))) (q (q (q (ReplayFast.packedGroup 6 0x191c3e387cb20de0b4410f908120d613dc64b858f024508461458a2c83e706140e6851e831f16dc4418039001a062407cc7a9001a063c59c8b3d056a16dc1af85cf0b620a1414585cd00721c54285862f0c1e185432c86330c6206c489580f90141063e145800d0912121c295832b031e1c5415a418f8b6e0d7c2e785b10f52173401c862f0c1e185411b86330c620d3c0d880f9863e0b7c05480f905b242da0c4c5b711060a14145800306be066405081cd0cb2063c8c48431229a1b1c56a83fd0c8e117c1e7405980b221da0a5c6570792183a058c661016104e653b862b05ca45fc29c8293050a0b0419380a1040a07ca04ac62713b501ee2db844d055a461c0e94073845e082c05440678432291c0c74039832a00e4033801105fa00442de8883050a0a2c0398b9908960bec1584039806e004427482e313b20f4c27d803900f60c8c05040678d020254008800b000600340a582c7031214c429587a9056a23ac7c2819500222a740018023012a003409c85b700ce0a2c441413989ee1d1c1808de5185a399c5c38f7480cf00dc09c831f21d20b7c13a829f00cd052e008800b032a2a740018023001a1d840cc81fd04b20c4c2988521082a02f489a814b1a6a0842180c02711dd074e2e78b1f23250256008800b001a02544ef803b03a614c41b687011106103c0a68285113243a40fe424f8c4a276a0e9c0110b7a093c204419d860e3f3a04ac681012904e600885b711060a14550410d9bfa2f9c6d6810d1c05025600880950b6e220c1458285154204e40ccc2ad033904e6008819505fa003409c806e8313122459e81b48273415c01a831f21d20b7c17d8275053e0034008800b03a60ad404a819903fe019a089c65f06e5019e38a85b7002215140d8818f00ce044c26485cf090e142c30a409586be074c008800b001a0c0451f81390b52025412c852103121d840fe830f06264474233845d0b261aac56a43139132454c0a580bb01410c3e13a88d70256437a183c6611f95062600681d3060204e404a82590a4214ac82b801106be28fc0cc800b032a2054168812b056a164c0c442b5800645220c4d11d113207ec0ff9060812b00340e98301027200d4008835f147e002c87482df04ea09cc19383230312084405e80950be50966008835f147e002c2448701167a0ad42a981b51546226209cc30103a60044005800d11060a2c142813903fa02840c780bb137a0964108c14d006a01e41838415091211740ecc125015104e60088883050a0c0401a800303a60664005800d032a0cf418f90e905be076413a8139031e0a7c15683230a2e019c82b80a9083e08440ff85a521261e747f786cb189908460ff85a5093e1f3c84983910f3a1394108430d942e3a0a183cb39226a467c8a941d38d0206540e98073060300440ca82fd8006008c54e4073802216f4441828505161024250838700e602840fe80bb0166294c12c8269019215942b780a880e700442de8883067a291c059831f006a16f40088409094243a416f82fb00ce01cc25f82690152117c1c142fb863e0b7c29591688537032c75c425198fe199463e41ff85360a5a0f8c65f0cc232020e9c1dd0b7a0044204888305160a145cc81d303e21ea40cc800b001a07fc16c8a8104a2346a16cc39d014a0562128c1dd0f5216f4540832883ff004400585bd081212840ee888305160a145cc81d30fee07c43d48199001a094414b84f705b238cc0ff8db685b336f471d84d50b9e0a844164251802216f4204888305160a145cc81d30016094414dc0cb04fd094600885bd11060a2c1428b99063e07743d484090942066416f85cf04ea45a414f852b0a8a09a40d882298cae1e8a112c5d7055a1c6c34c42138cbe198480941f1801a01ba0e9c155055a1c6c878419d85be09d20ccc00d0b9a01be0018e0b019601ba09fc7d72312148a093c019096d009e1d882fc801b00344578003004e171c2e68c848247079c0c940e59aee19846b940c78cc24022013c9d705320034001804f004e3ef4013813f001a22bc56d829104e20c6c0ca80150b6e13cc063836d0f520284889829f00060d7c0278177158a049c09581230046122c2648113169a198462580e51fbd064e7be86611ef1044e24f84f721a641bc0ce8a5f0729009e09f800d115e2b6c1488271002a16dc279836d0f520a7c0138003009e2b140958489091a044c0c9819905b2314c3308c5683330c04330900683273fc42d2808f0eb9044e244848d091613243d4811306162c741d9852d0cc231c2089c42d123a31ba063c34505f62b02013c5bb0226009c0634143875623ba013c559004d044e0a18027804e1db4258829b0d190446298804c818f005414d80c7044900364eb800c80f708140c7825903e101662c185670ad5003609f8015001a002c140800d027e0054005829104e209cc14f804f152228bc11482d902110036027807b00b200342e385cd005e0442006c07b005e0164148807b027e013c0898f731fb23ee430f8ac31ada39f4621800d1fae04340c98fd0822701ec02c8113002a002c148813f009e06647df8f6f1f8639e47e0861f0542134456188391ad2064c7dd419980f601640898015001604fc027830d0332074c109861f1fd2312c7ef83711fd5084e0278d53060e065427b821304a22ff42278e7e860f31244608fdc83a7) (q (ReplayFast.packedGroup 6 0x46e87e835f0d2601042988199174e0514245881910ee028409984dd0176027404f82450d3903f6006825280a32ddc340805081df08040778b6c81f316e425684d281df24dc425405180a203e407780fd001e22f207ec00d218a006a03fc00d218a01fa077c05101f2079c00780ef01fa08740e688e081f3013c009811b138e12b42dc8a5501d3134c26481d105a21bcc346827703e603a40ff891301f107fe4fe83331006221467d41f3801a306c0068dcd1c963be44348f1683a309d413986a9051e44e4342411b8026013c08d81e902c207cc0db800d03ba085c0ca88e10b9a21e442582d104ea09cc153829d06060d140e888dd120a035470541f3809e06242e68c5082c318e40658e310cc238d207fc23d01fd016e7df86611f85014602881f300b503be006807e80b7063c07e8fbd133e311a028c0ef161a03bc0f4805b009e11cc02881890b9a0584747405180a2062647080e880b7013c15481890cc2412463d8eb9201a40ac1da805a83d3013c00690d081df03bc0f481f3a18a22f20f4c0ef03cf03f466f8fe5031e0b740e6c5cd1f79063e0068eea81fb063c7f040bf845e196c05f826a81df003402784b701fa16d41e58409094e03bc0e680eb09c603220e6c5b50bae195c1e484350452183c50986a50c8d03be2eb827111ae03bc0e640fd83ce013c08d80fc83cf12dc02781e681fb03f40068e4b195e3f5475640fd832a00340ea81dd042e032c228813f1afe151407e88dc83cf00340c486611d7219840658e2f17ea38446e884bb076a08320e6c99b11021ad44c883a68113004404441bb819639aa0d5c5bb0c4629c4005418d852609cc52085bb0d0e15fc385858b16c9062e30e8519215905c617184fb13860c92021c2e3008604da0b5c6630cd238e20b2c5cb0b9a3f020a5c6690885050e3318da2827f171c2e68e08826b172c36a412f8b8e36d205cc4930dd5026e12b8ea280f7389c3308e22804f0334690400d804e0032039c5cd09962dea006c00d00e605947524073801a032c0678e20807332240668c82804f003401c821100e6009c171809b13860c7c2b280a1040a43940f4816280e70b9c4f8853315561bec374816a80cf019c706406d9c22032c74a406781963a42013c00d00de009c2de80190812129c0338531008a1a9c245838300da0fca033c0270b7a006420484a1001601ec3fb8883050a084401c800d0dd2129c0ca8067027e173c05981cd01420c7c16f81350a56052c075406780f6009c2de8019081212842538883042200e4001819500ce02e400184f100e502e62c280b916b501ce19e881500060d7c24580c90dea04b40978073004501ee0138019001a00e400587a900f6050c14f817103133ad40658e3082e3173407481891c5205c471a418981960a6c75681718cc21b2a0b5c03d0851050e0b584c9028605c40c481bb076a248c19a80fd1d69062671580cb1d5d05c65f880cb181105be0d58e9a8287173407480f903760ed449188c1066a198407e8eb881f338a40658eac81d3301c0658bee80f716f42eb82110032220c142819901421024253800b039a196405991890f464534064816f02e1009e2098211007201ec07480271f560a4c52085bb01f1009e006803900f603a409182930c7a290410881990ec2028400184172272268c4fa8949091a128c35486a5023e122c29580eb0cb6111c013820b0e9d048e73980cb1be103a60748039052616ec5208143042203e62a6829304e60b7c2dd8a4100160844001835f0b9e44e485789a3014207cc2518659031a184c8a683cf0b0a117c512864681d301ec074814301f2003418681ff031103e60a18039032a03e4091414382860a4c0c585cd042200e43d491391586252411b414380f603a40c581e70b9a086410881990ec202842db81cd0cb2050c21841e780f6173401c85a30316079c10c8293158608de14982730006047c31e8a41042206643b080a1082e44e44d189f5091a128c35486a5091614ac09680eb0cb601cc14187730417107c105847080e710d403942198072003410c8e1901963a7210cd04507620c2c28b90991932032c65841e7842206643b080a10b6e07340f382930d8a0c240c641e7842206643b080a1039a17442db85a30006003432c91890c261b1c1e783ab15aa117c264844d0436191c5118275043e20a43e5418b801a22f203dc41300f506262e680390b4a424c8c5842d11de0ec4272818b177d044e335811280f701ec3d485cd0312079c21688ef076231ba0f3c00d0cc20a6c71a4189801a01ec0c4418f8cc23f920c4c1890b9a1ea427b8747129e311c7408b871bfd062633082fe830b032c743407b86be16dc127807b0b6e19ac01c81950312048c1428185031e074e3fb894d1669063e2e780030c2a1c540e9418980f6173400681890cd61ea447585a5231630dc2168de512ba106a0c4c66b031d01ee03d87a90b6e19ac1088003001a1d840cc80a1039a19648c484310d8e0eac1e7845f15aa132410d844d1446191c13a87c70f96087c168908120d6079c7bb87271f2101ee01c87a90cd61734006819500f6048c07c8ccd11d6324445b8bb682470844139827105be1c4c15983410696086203dc0390f5216dc33585cd0422000c0068761033206240f980a10cb2462421886c707560f3c22f8ad5099201ec10d8a2304ea) (ReplayFast.packedGroup 6 0x3262fa85cd0192189442c81528193462c3e785cd001a06dc86b87f116da11d421b40a5974e011420985f50b9a08ac87e80a5028a43a405080c90286088456182770c5a0422064c00f137a02ec08481fb00ee0fec4b040a5882617d406480a502870be43348142814b17d40528108819317d42e68ac304ee249c10080c88067009c02d803300e505be0db8b3682db0d742bc815d07f60dbc6324033882600ca0a9c35d06c218940ae815318ca19a429640338bea00cc074416582ba322a0b0d18b0f9e0114298848b09121324246840a821b0574678866919fd036e3cf8785101500ce01980cd218102960db80410bea17343128b8b0f0a28ac0644073801a094c02dc02700b601cc06d85cd021a1e2c85285a502c2003c0528c5c82c30584086c057021a19a4308410d82de003c0868ad9052a0a7c0b28186821b015c0ac90fd00ae092c007810d02d905be0b7805505a2061c0db8b450e6633a20c3d0c518b105be02b816f09d606dc0b6416f99de198467641618b9a015c81582dd19d5036e0b78073804e016c06d80730b9a43140b088e118ce05ce0678c0682c301cc56c829f052a015c0b08669028e341400781650cd231ea0b0c073218a2b6414f829502c2003c0b28c6682d706f481f4165836e0ecc87a907c82c31734006843716da06dc63340a5836e0ecc4be916280fb06dc232407380e601f405280570b9a18a46c78d9b03da367a052c5cd06c2077400680a5140e2d5c4778795191a365c1d581b100ba173c30986570cb202d44f488d1082901f6039807d00ae17344708c7718f607b4633407d8b9a07740068a07085a2f040078035028a068424686eb07f601f403b80bb0169051e200907680e7015c14080571222015c11390fd140e03240078073021b05140d081871589036e013805b021a036c2e688e117dd0436013805b021a015c074802700b6036e0868146806706dc1d9907f06d2035c06d803282ab363c3348d9e828f03347f6410d821a051c2e68188828f051c33580571c6a19947198bef036e0ecc83f8369091a121c2648ae71c5208cc269414788e6015c2e680cb180e3ae45878b0b036e0ecc40f89cf0cca41fc1b38369084a10843e383ff092e135c86b4109821219a43318c7e821b17340c4805702c101ce63b866118f5019e0fa8a511e25016e006802700b601cc03382db001a173478782c300aa223c1688f23012600f408b906110ea32f40fd83fb001e1cfa033c00d0b9a019a039c05b001a009c03982d5001a17347878f1f028e07b479081731e4501ce2e6805b004e0034033c42d1835016e00690cc80a737243348dd080a30e7c780402780a2019c01380730bfe35c4029862916ee0592029c00d0126015c7e185a100b619a45648fb91bee032c029407380a2009c6b883af00a2019c013800d0126015c20980731fc9009e033800d00a2024c02780270826043409a872f19363fdc0668e08826b015c7fc8669201904361d785cd044200340498ac304ee18b4027805701d2033463340e99c6a19a471040c99a0a198468040279afa104c013407b94ba3632013cc9b004e173400680930f1642940be8d96804f013c006809300ae009c006809300ae19a433282f90352364a033c05100ce01ec7db8d6b0b9a003404980571cf6032c6fc8ac9033a18a203dc00d012635c47de80570b9a109c052807b1fb203347028ac9152211f203dc5cd014a2b8c7e940738cd23f4a036c2610169019e028807303d6013c006809300f6019c397806d002618a427e81351c1216d4225838708120554064406d809e382c03d80670c52013c006809300da271c52a84ad0b7203a4170406d99ce0804493827d2011019e027800d0126015c2d08ac304ee0434586806d0cc2019a086c2210b422be44938201177501ee02789f680e701440868073075e013c3d64073809e0034049805700e601ec009802702d6033481f416b809e389c0b582131c3901ee2e6800d0126015c0138ac304ee249c100845519f1009e0138d9480e7003404980570cd21984102801303fe01ec0658a57162e01cc74b407b809e384c03d82138b7201ca102c6690b9a003404981ff158609dc21b892683ff013c3348aec821b04341d7804f08b104360ff8b0d021a1734006809300ae0812086c661021907fe2e6800d0126015c0ff8205a05602946cf41ff8b9a013c3328661021a271c52a84ad0b7203a481480a51b3903a6006809300ae03a2086c5cd204e02946cd405180a204340ff82050bfd02d610a80b50709083616e8590840b3f4c102820b80ae091a102c5cd11c20ada0ffc00d021a0144773800d12d907c602b814a821b014408641eb809e1792086c10d023b013c841410d809e42e207ec00d058501fe16983771e29014608e805101fa01fc02b8165021a3f0c7e082d7187d0436862807f0752015c08682ff0b66173c33281051d0106160db8bfc821b015c0b2810d03d6061433281f083d7032c74240fd81fa015c0f581f38c4a01c207ec0fd03d5063e2508d06823b014408e818f00ae044c0b288e1188d07c6470821c82270dcc0898350823b014408e41e984264044332900e823b07a40f88681023907c60f9868103e207a20f9c5cb0b9a31520f8c1e7009e06220f3c1f104a1047608e827f11c2172c3ab411d809e047447080cb026907365d882dd1819))) (q (ReplayFast.packedGroup 6 0x346e38dc10c4200ca036c0cf00d901ee0678e5280eb015c8c0809280e7003476a80571f1501b62fa8e6480cf033c72a40658c3a0bc202dcf5d00a7033c72f40518cc23eaa022c05100a6172c022802700e6019402d806703ae08ec0178b5500ae2c8c11090bf019e03340fd8eb91b6e27a403a88870a320fec32c8265012e28a475a4067804e0114029805100b60194039802f0006405c1b0802f0006363c11090bf03f601b40078037028a27a403a888703660304707890880b701cc2e585c100b6019c03d80cf019a3a140278dba80f701ec19f406780e6016c06780cd00cd016e2e585c10006016c81e80031fa601ee001800d009e004c1e1899b0b6a072445284c10a16137c31786ae80e7000c032807b00e501960b9806480f7033c21c89730f0241ac4968d3280e7003421b89730f0241ac4968d8e80b7171c001805a80cf171c097804f1cfd016e7e8804f01350146013802f00a2009c022805b003e019c01a835b2366420c00f803506b646cc036c0032171019e1b081b706b6003484b83ab00ce033c0b4801b0872212c3cb81ef05a2400c02a8e9c80cf06dc001800d086e25cc425878105a241ac13a81e3043e1cea02dc04500a2009c029801f00b600d41ad91b300ce033c06681671b59016e0db85c7212e016c036807307862142039ccdd009e2da202dc5c700b601b6100806d1096087c168873b04e90146013802f00a60114013805100fa01cc00f85c11782033c03d8c0080e7033c0668bfd009e2f7a028c027003e014c022835b00e600d48d9805080e7007c2e380730b82000c62c8bbd00f7267406d4073800631945a78c4280a70114029807300f618a403d80cf11c22f2203dc05700f6052c564828080f719a402b8aa480e7014c02280270006363c1108ac304ee2be46334053808a009c029807300f6238403ec01f06b600d48d9908480f7015c1ad801f006a46cc0a54073804e014c022807311c20192039c057003e0d6c01a91b300063fb40744053804e0114029802f00ae01cc03d80cf11c22ec408b8c0080f7033c23d8669196a036c0a3918b06d63a841b483fb08760c441d583f480e7000c6338003036e03bc6794053808a009c029807b00e6082c03e80cf030a42d41108d7080fb01cc01a801f06b646cc47c4073942201cc02780cf019a01f4027800d0f1d01f606690b50442346a03dc04500a6047415b81b701de047402b8ce10cd20832039c04f03e1014e01380450006014c0398fd3000601ec0db807d216a08846c7407d80ae000c0069033122207240b5407b8006013c860407380a6000c039872f1b1d01ce02b8a5702a9014e029806786b6007c01a91b31422000c6fd80cb029d01960018c6680b7000c02d40538006015c029804f19b6310c10081b716da1e3414f8ad91521014e028800300a5016e66d8b4f19e1014e0db80ef1925014600190c0808b009c028802f001a024c00f835b008a00d48d980fd001a000c1c48150808b17042e380530006003402282cb06b6000c0068093212e0eac02288c3213214640678d1721ee3942029c00d0b8e014c032800d0b8e014c006809300b62d3c4da405b801a090a029c09300063c345a78ee680a3009c017805b001a024c0139097075601cc028805312c600345c784911b99014e0068f0500a200340499097075611e48bc405186c200340498445212e0d6c334866700a201ec4b1806700a6265c1dd865d2241019e04990970f6a140c222800300fe019c4cb899508a6192a028c09300060d6c0288f0b1e120eec4dc407b801a11e4049909707560d9c3df90c308fe1f22039c05b01fa0034032c04f12d9014e0068003019a014a02dc027000601160068f0e804f00cc03280270066016c022405d887e08bc322405b9ff22ddc17040458066016c0228072804f009c019804500b601740d7406d8402213202ec06d00e601741af81951d1e032c7058037033246cc87e8145174e0284011800f017631440d08ac500ee06dc246820280e72384628406d9fe2281c673405d8b96402a02dc033001a3be2022c033008a04d400682ee808b00cc022805b218a142202dc057018e4032022c033001a011423990c501fd01160068681025101065689182807300ec0a285310a3500ce2e6802700b617d4039803320ce1e2c83590a500720114564805511c205f416880fb008201745988195004501761ae816480831e2c8528041218a029402e40458b9a16943c5816100f602e4598807d03ba00343148145001e01145ea8bdb091e1bac1fd89e900da01da05cc07b0b9a16940b085f50b9a18a45918c8905ba365203dc5cd008a1e2c852807b014b05140078ba721d20294143911b04e102960078ac5014209dc49489bc80f717342d281610bea238402ec05d019e073202ecbbd05ba31b201cc03300e6016c013803900ba1734314878b214a05f42d2816106ba057403d405d8072009c039803300b602942e6878b214a23840be835d02ba05b40668bec8073009c039803300b602e401c85cd0b4a05843c590a5001a0d74314817d00ba093c03d40398b9a16940b085f50c52363c066803905ba348205cc0270066016c2e680a506c215e41fd80b8814b17340b085a4806701cc02d80270066104c0528ad9053e0a5402280c90213003c0a2819b069103262fa835d01921e4406d82ed0219) (q (ReplayFast.packedGroup 6 0x42542b688b504e903f614682870bea051c022826f05be028408d83fb01fa04cc0858c38826717340178f8681fb3ddc7cd848f01fa17341074109852a0422073d09505be00dc0a2813321aa003c14380a1023626f405d87e9063a02a205bc7af142a0d2204fcf53008a3e42012c02301ea0a640a28037009e3d4c206814e804704240a28037050e0a3487480a102360cf405b802301ce0f640a28037001e04dc2c585930b0614440a58163137a00941318415107a44fc04f85a70b5219120a5c5830b1645948ba41378046039c0a28136816f008c07380b680470a341438037028a052c87480a102360fec0078529095612bc24680f5004609dc1ec8299082a030489a81fb1d9a46447a0414f8abe046c10a414b8046051e07a805a80470f640a28037009e008c5d390e902120a1c14a80a10236051c294854f097a164c20a414787b204240738ba7006e051487482870142046c0a3858b026d051e0a2804f082a164c09bc00f04f1046e0a28037001e01dc13089e8821304241384041828a228c1718043212a15b429b85470a921ebc4f4828d040e05c2011c04f008a0a64001859701c643140118f6f1da6064c2e6810b1859008e05b8041001e2a7400180f50045010625288d101c6000c0228299028a003c08d848b0a5603ac05e913503f63b7461b80411f09046e24680e3000601142648c3704f63e12071c037028a43a41af80e3026e136a07ac29901ea012a01cc4a5028a00dc00185310072122c08d83a282872d14618409b8006026a0a0c48f0cc603f209cc907009504862478120826f2e9c26282e3050e342c29241298252036a09ac533059d0026004817c808b002402240db8012036a013c009004d041600481048263002440f412f801217f207dc00901f504a6004899c822f002408b412180121da208ec0090ff5043600484e6821700244704107801242ca081c009118903fe004906081fb002437540ef8012426a076c009093d03a6004878a81cb002483340e180120f9206ec00907cd033600486ec819300240f240c780120f12061c5ef1e690256004842c811704dc0d6813080d31a8c282821b000613b2024c28b05260124897806904e9020600485c501d901d600485a480d7002427b40639292154451688210e1500160048019000a018c6ab8045108a358a031c04b0093071c0244005800a018c6ab4067895a271c52a83c90d0a088c36f40058032000c0258a7f018617540e380050b6e12140e985870e2a11ac1e790cb219231cc145814080c71a040018063073a019c004800d012636044c48bd080cf00243408063073a003404985cd0241018e00c835f010216cc04a40198032355c006809300c6013c03381b913c9019e00c8d5700062cfc04580090032355c006809300c6013c0228003167e1a040408d611ace343c6cd81b90cc22b8200cc0630096030c00c85bd11060a2c0338049225e1c6c0e140678012012c03180190b7a220c204848d04ee000c55e80c31b361a041ce89390f16365c4038255144d018e340800300ea355c02580c31b36041c031827104ea235c1488067050601ac1ce8abd001210b45c7849b178d019e00480751aae012c08380c30d2e1a040728d6f179e1714460810b00cd018e004810700ea355c0618d9b053e0abc0318d6f1a521d0c6ba4063801201d46ab800301861a04157839d157a13dc8378107085a018a061c04b0102067c5204075908a0024022800300ea3572045c00d0126020e27d8bf90989020600486810006020c6ab800d008a024c6ae808100ea12b44e385b90992030a040c0090d02020c6ab80450006357400680930102002434080831aae00340498045000635742e68d6701f22f3416b8d648107012c06e85bb05261a5c13989f50afe1a2a040cd5b168a2f3203ac009001a024c0228d5b16ae3582036ca41052628b406e82af031901ae897806995120c840e1836280cf35d400486811aee35bc1da84f91a51018e5e48bdd17a22d845eb404994fe443415788a106c6112413a8a890d3644ba023c0671e7900ae0398f2c801300ac004861b0092011c079805a808f025c02380c6805701240158063036e186c2cf81f68057003400480490056024a024c06d0bea0026064806900121af440486b3057e00742ed895f0c3601ac45f8049103501ae034895f0d0200a2034c0c900ea01a43108f3480d301d47a94049847e293c54f40098102012c0168049011603242ed895f00c6186c51d8a7f035629dc8938005019a01ac05086d10012008411690f7038216f40418b7316de0ed48a081fd0d7626ac4c7806903c206ec12e408b80920324040804b12be18846698a3b14fe29dc8938e7103fa01a4065825c8093186c4af80810092012c41388210422022c8b782e7074a0a4445d80070579033606484811f290326064813912bd032604b807503ba257c36c875e80eb257c006805701c2003403a40c7a34a031c53f8208818f025c8d2823503f205d42ed87590c91018e031861b0fe5018e031800d00da17d402b80e080db1ea430d80f3077e1cb2031c063186e187c63d4063957e01b40b9806318cd02e6359804a814b19e4025406d9e6a01b43108f5280db3cd430f806d1ece09247ae406d80da3cd204dc07b1e6101b630f806c812f1584025407f9856040c0228c3c80fb06e40db8c748067) (ReplayFast.packedGroup 6 0x2b5c06040278bb6010c00d8049074a00040d382a50ae60094003801d05760aac10880a10346104c0368273110601a422b85a904c62e4c380402580062b6c14888af01e203dc2d4812b094a0bcc245401b882601b43408049054a0aac021835f009600944048241007a0e840d8806101aa15941968273036a09dc28b801b014e191c057889f08de44ac5d38b5f00de009c018811300ea01043a58dc31826043c7204031a1a205fc020877f0e8e037a013c5c91e4217240bf90290f0a424c3bf87470b92009c1c6803118f1009e422879d1f59006e0218049054a012c012880904820d7c1d080610aca06d415580d504e6040421a803d024a104c04c8115083e145c13b81b100da1a04422800300360d14293829d0ef242f424384c900d607a443c8027008203bc779402780860124152804b004a2024120835f074201842b281b50a2e104c4228003011a035c15c802701b901ae0358085071e0e541d983b1156502163e387cb214a430c0bf80dd07b605640638c1680d7044c2cc806a8037010c2ed8049054a012c012880904820d7c1d080610aca06d4290843501d61c5415580d504e6040401e81250826026408a813d014202145d3818f0035018601e80ad014610d4132806122550126359827111ae012c14280490d66012c2ed81c3066e0282070c8451e69037e14b827f0d1e079a062c00d108a031206cc589102203ea06bc2311ded03562b2812d0369012616f8b268087443415788a100920092015c845000600ac6178de71f0e06dc0214033806636fa060c25b01824582011c8fb00450346151806c817f43bc072406d81a2431403680bf01a901b6340806d01ab01142bd40d1a18a21140cb40bf8bb6012c12080250ab62024359835f074200f400c90c50cf20aac22d825f04ca006c1ba80a3086a08e409281148173011472f40b79d86011476940a5808a281c664406b8dce01aa021c6610085027e07490a5001102762c28593056901360268ade80b3016407584a52262137447b8514812f36a40078ca08047274c0118f4e812333140078dda80670e24019408b80020c4a013c027108d021601281da809b013488340838676089203ec00d1cbd008e2e6802280ef004c225407180260692034d1470049019e02a8ad903064314014405d8cca0412026d1090a0e2192021d17d01d1010650c80e8807300a471e4037801e278a016c007003a0af404581630b02037a013c01d0059009600e804a80470e244e985c51ec1006601186d9038a009c2568039051e121c01186d90b720d4c00c910d1a9e0fac3854019804e049c0ea8025095a12241cd8b0d00720a3c46f848700461b6480285b9000644e410b86851a9e0d5c28281d1025a0e6431e90e90e520a2405f8019012616e4065804106fe457452c80368083032c4fd846d006f00dc02080d9119a234c0428870808323c447184390ca100de06b80d51202222c0428918804b009401b4039895a12242dc868d0de609ca01bc039004f009c0938353006d00e61b0800308e619ac1338b0d07362ebc0938be100460d4c5f685c50072443404b8bf301a22f9201cc39b024e2f845f68361000611cc33582670b8a2f8c228804501062f92012c12700461b641cd8003004a0a7c01c80410086013416d8dbf07b20714019404d824e0e6c22884ad090e13242dc8003110a3774022813f010637b2021c0031bae011427d8de68083049c05c4039853e09d41388127004e175409c4025824e0d4c0128027006f012c293817a804f12b424484870ace12dc2dc800306b2009c278858b0b261c541bf824f0279009e09385b906621b14033402580461b640f98127004a07541cd8451095a12242438567161a008c2dc800306b2009c2788489090e159c36c80032206085c0e886f322861a14136806912a224ec4a98d7f0db637046e981790215009e5868026804b12b424484870ace008c36c85b906a6000c8868024804712b40018023073229542438b0d024e159c05284f1004f18f40e5402380460e6c22084ad13e1008e25689f1032a40140018023008a0bdc0154023804600dc0118027032a45cc03f40238b7212b403880230fa212241f689c715d20dfa01bc037004e17340ca807d010601fa01bc027001a307a013c037007206dc25684870912132401187d114460eac68383fb004e0fb4038402780461f9425684890a2e000c013804101c23e5a020c5cd010500e60db85cd0b7212b402289c7099222140418fa8806f12b42dc80230fa2122428b87e5001a0d6424384c91256288c78e83ab049e341c78583fb01c1008e0118045007200dc8b98c3c8073011400681c51dc500de869878702dd008e01185b9095a000c24384890ace00966a784f1095a121c2dc85050d160a3c89c4023800603e4013800d095a121c2648023187a3ea45738ee2804716e4166400f853203d4011800f0006038c0128f53008a013c76b8f7102863dfa012c00f0a6200e4244400f828a003c1718043008242542b6898b1662027456e400f801e2e9c012400f804603d404f810906ba003c3d78349016e14342c0858d081e22cc174400f8bea051c022826f05322cc40a28037001e09dc143828d01fa039c048815f226a01dc05081fb04c60fec02683ed00ba03b403a8787231606046aa836b1da501762e0805c81fb0a6404980fd1032)))) (q (q (ReplayFast.packedGroup 5 0x3e4200dc0450001004600080110002173405840018002104c7a9802b0036004c7a080a5001e15ea00dc001003a008c00d800100063d347a08f5f003217147b180270cc20092013c001000e355c0018f4d108a3cd400980ed025e3d4c09d80270076030a011c01b0026000400180231e9a3d047af8f6500323d8c32f80e9100a017c614402780261e1c39b81811022032200dc0010d9e00040018f4d002600044228f351bbe3d7c25487870e6e03640078cc8802700040038093001a006c0038093127200040068f4100063d3445780ab0b523d7c2e2801301e63d4a009c001000e00346ab80031e9a109c0988c28800f004c0068845000e011476e40078026001c422800300ae009c6698f851f5e17340168f7702223e440368051023900b601388450026000c7c285cd00ae3ebc00c8fab0cc2042c61b4027808a004e0008013004b1a047b34013804e004c0008ecd000e211479a8025014a3d02012c00100323d8c3308001004e21140098ecd00063d3479a8c2905ea0092013c001004d00ae00080e08027004c2de80010b36006a009c0010026009e0888f528027001c000884500060f640368f631e6a3d346648f41058a040c7b2857b0ec215cc2eb800315b60a444578015105e02ac07885a90292047c02c81bf086a08bc19c40078002004c003800d0322006e6ef80010d9d001e08880010036001c009806d1ec6000c01b8f651852397c04080259ebe00765ae857a803704440368013009e01144228003000e0b1c01380010036055c019401b908a000c0038045058e004c000811100da015c475809f021630ec61a8bfb00fe173c2da805c802704440368007108a000c007801b002601141638025003a009e0008845000600ac76a4025908a000c02282c7000202dc7bd8f791cce30b4150865f021900764228003008a0b1c036801d0d0223aa00ec845012a30da00dc00d0027003c000857a8023011406240078222001c03680110b7a006c3b08aeb04d202f403b8a53010607f2008c00f0332001c036835f147e0044000876103fa004c050822f017626f4045814d082a11740ec870080270d141458930800f001c575801b002609a200dc4dd0942121a009c013006a211421a80bd00e2104403c80b5045e098c054869d0c8e04943fe400781a204d40078001108a001c79a80010036032c05c401b8002377a003c04501a2211400183970246001c0658e6917f62dac7334007908a000c6f38df517ca1734330810a8003176c001804300920aac152841300da006c1d28211000e000400e81a70346028415d8573004a009c136802d03fa022405985a9013a1c0420a852b22a6) (q (ReplayFast.packedGroup 4 0x1144228f6f00123dfa012c3e301b5008e0028f408033034c00c401d8002005c02285cd003a1674182401d802e01142e6859d041d006e06980910033033c04b40139026004a00bc00100b500160028017009e014a00bc001009e3d72009c0011eb617147a4400f83be021a001c00101a6003c00c804f002e004c0018029156e16f4148912d0035004e49c801280370a4401f8a7f0591004e000804f0025006654780068013006c008800d001237040858be480130064003800f111e002408b8cd680130044006800f000e146400e80e501da430c3c3810719720024668401d8022065400380190a32007402a82df15b216cc16880bf019a1bfc39e401d852a018a00dc0190022001c82885c70b960a547d180631f590066008800720a2003c5478d3b20b6123c200812100ca05041b585170b9a1f04039880f019e39dc33d89968023001c54780071bde00040088013805201ea008c00f05222084008912d00f5004600a82910022023c4414011802a002c03d8ab70026004412640139f6a33540c58fb08023170c43a81411f65001e0008f9a800b000449c8028800700046f5804f1e6100060008845000600140228f84800b001c002800100262114008801d0032006c7bb806d16ae056c7d1401d800221140228faa80232114008801b0826) (ReplayFast.packedGroup 3 0x640098f530036000c0058401003a29cc049401d8006006c0098f53001600442e0801f0252251a00cc0190037004417580010016073c06980910402000c200801b1aae036c3a888b1184d006e00080d30122002c0e780030022170400f812880170004069800b01220064005c01105d60a444108001002a002c7b180031ece062c7ae4003804621140228002802700bc008c001004e001402380010026006c002801d004e3d3442280d31ea60044200802b004a073a015c01b003a009c7a98401000a004c7a6884501a6004406783e301b638f2009c0271e9a171405580128037000400d80278b42034c002801d0b9a))) (q (ReplayFast.packedGroup 2 0x40e780cf0071001e0228005908a34e4003400380120004002800300522adc148912d0016033c267400b922a3a32004c001000600a455b8291225a003a002c0050006170400080210052005453f806705220132001c00b008a00440178003108a001406985a1000e002472d400b908a002c04d80108017) (q (ReplayFast.packedGroup 1 0x1684180038002001403382910086000c08c827104e601a416882e703f608ac07f400b80120034000800a801b033c03e8008801700347ae4009800e) (ReplayFast.packedGroup 0 0xe005c00180010051000e0bb80090016000400280032171)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37283 : (runProg 6 (evenMask 217) (s37283,get4 s37283 0) p37283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h54 h68 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37283 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7782 u54 54) u118 118),(R u65 Z19 65)⟩,⟨Z1101,Z5751,Z1101,Z1101⟩,⟨Z1931,(R (R Z6771 u68 68) u75 75),Z1931,Z1931⟩,⟨Z2667,Z7254,Z2667,Z2667⟩⟩,⟨⟨Z300,Z4754,Z300,Z300⟩,⟨(R Z1330 u25 25),(R Z6000 u68 68),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2104 u33 33),(R Z6883 u68 68),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2991,(R (R (R Z7357 u54 54) u75 75) u118 118),Z2991,Z2991⟩⟩,⟨⟨Z518,Z5066,Z518,Z518⟩,⟨(R u96 Z1556 96),(R Z6262 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),(R (R Z7028 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3165,Z7539,Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5416,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1760,(R (R Z6609 u54 54) u118 118),Z1760,Z1760⟩,⟨(R u112 Z2472 112),Z7143,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,Z7653,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7805,(R u65 Z130 65)⟩,⟨Z1160,Z5801,Z1160,Z1160⟩,⟨Z1978,(R Z6806 u68 68),Z1978,Z1978⟩,⟨(R u49 Z2700 49),(R (R Z7273 u54 54) u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z345,Z4803,Z345,Z345⟩,⟨Z1380,Z6080,Z1380,Z1380⟩,⟨Z2164,(R Z6919 u75 75),Z2164,Z2164⟩,⟨Z3025,(R Z7376 u75 75),Z3025,Z3025⟩⟩,⟨⟨(R Z617 u68 68),Z5198,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1602 96),Z6380,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2328 77),Z7052,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7559 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z968,Z5506,Z968,Z968⟩,⟨Z1812,Z6672,Z1812,Z1812⟩,⟨(R u49 Z2496 49),Z7170,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3525,Z7672,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,Z7830,(R u65 Z233 65)⟩,⟨(R u119 Z1193 119),Z5840,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2020 119),(R Z6840 u68 68),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2834 119),(R Z7310 u75 75),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨Z395,Z4868,Z395,Z395⟩,⟨(R u96 Z1445 96),Z6139,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2185,Z6959,Z2185,Z2185⟩,⟨Z3077,Z7489,Z3077,Z3077⟩⟩,⟨⟨(R Z695 u13 13),Z5336,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1647 96),Z6444,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z7087,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R (R Z7592 u54 54) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z1015,Z5636,Z1015,Z1015⟩,⟨Z1846,(R (R (R Z6726 u54 54) u68 68) u118 118),Z1846,Z1846⟩,⟨Z2575,Z7203,Z2575,Z2575⟩,⟨Z3637,Z7739,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z284,Z4348,Z284,Z284⟩,⟨(R u96 Z1241 96),Z5870,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),(R Z6861 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2898 49),(R Z7329 u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z475,Z4957,Z475,Z475⟩,⟨(R u89 Z1505 89),Z6188,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2226,Z7000,Z2226,Z2226⟩,⟨Z3109,Z7510,Z3109,Z3109⟩⟩,⟨⟨(R u77 Z765 77),Z5380,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1712,(R (R Z6550 u54 54) u118 118),Z1712,Z1712⟩,⟨(R u48 Z2408 48),Z7112,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3397,Z7621,Z3397,Z3397⟩⟩,⟨⟨Z1046,Z5694,Z1046,Z1046⟩,⟨(R Z1892 u33 33),(R Z6750 u68 68),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2617 113),Z7225,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3666,(R (R Z7760 u54 54) u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R (R Z7788 u54 54) u118 118),(R u65 Z27 65)⟩,⟨Z1126,Z5765,Z1126,Z1126⟩,⟨Z1954,(R (R Z6776 u68 68) u75 75),Z1954,Z1954⟩,⟨Z2672,Z7259,Z2672,Z2672⟩⟩,⟨⟨Z320,Z4760,Z320,Z320⟩,⟨(R u89 Z1337 89),(R (R (R Z6012 u54 54) u68 68) u118 118),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6894,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2995 u121 121),(R Z7362 u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u9 Z525 9),Z5094,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1560 96),(R Z6272 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z7036,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3206 u118 118),Z7544,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z927,Z5437,Z927,Z927⟩,⟨Z1765,Z6624,Z1765,Z1765⟩,⟨(R u112 Z2476 112),Z7150,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,Z7658,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3830,(R (R Z7810 u54 54) u118 118),Z160⟩,⟨(R u119 Z1178 119),Z5812,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1992,(R (R (R Z6813 u54 54) u68 68) u118 118),Z1992,Z1992⟩,⟨(R u113 Z2724 113),(R (R Z7278 u54 54) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z350,Z4808,Z350,Z350⟩,⟨Z1395,Z6102,Z1395,Z1395⟩,⟨Z2168,(R Z6924 u75 75),Z2168,Z2168⟩,⟨Z3035,(R Z7381 u75 75),Z3035,Z3035⟩⟩,⟨⟨(R u77 Z653 77),Z5252,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1606 96),Z6402,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2333,(R Z7058 u75 75),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7566,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z984 u81 81),Z5547,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1817,Z6704,Z1817,Z1817⟩,⟨(R u113 Z2507 113),(R Z7175 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7677,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z3866,(R (R Z7836 u54 54) u118 118),Z247⟩,⟨(R u32 Z1210 32),Z5852,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2025,(R Z6846 u68 68),Z2025,Z2025⟩,⟨(R u119 Z2838 119),(R Z7314 u75 75),(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨(R Z405 u68 68),Z4900,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1452 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R (R Z6966 u54 54) u118 118),Z2189,Z2189⟩,⟨Z3087,Z7494,Z3087,Z3087⟩⟩,⟨⟨(R u77 Z704 77),Z5355,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1651 96),Z6462,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z7092,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3353,Z7598,Z3353,Z3353⟩⟩,⟨⟨Z1022,Z5668,Z1022,Z1022⟩,⟨Z1856,(R (R Z6732 u68 68) u75 75),Z1856,Z1856⟩,⟨(R u49 Z2589 49),Z7208,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3644,(R (R Z7743 u54 54) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z288,Z4620,Z288,Z288⟩,⟨(R u96 Z1247 96),(R Z5956 u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),(R Z6866 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2910 49),(R Z7334 u75 75),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z502,Z4993,Z502,Z502⟩,⟨(R u77 Z1512 77),Z6202,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2236,Z7009,Z2236,Z2236⟩,⟨Z3117,Z7525,Z3117,Z3117⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5391,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6572,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z7128,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,Z7630,Z3433,Z3433⟩⟩,⟨⟨Z1070,Z5703,Z1070,Z1070⟩,⟨Z1899,(R Z6755 u68 68),Z1899,Z1899⟩,⟨Z2635,Z7230,Z2635,Z2635⟩,⟨Z3675,Z7767,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3767,Z7795,(R u65 Z67 65)⟩,⟨Z1138,Z5780,Z1138,Z1138⟩,⟨Z1963,(R Z6794 u68 68),Z1963,Z1963⟩,⟨Z2676,Z7264,Z2676,Z2676⟩⟩,⟨⟨Z331,Z4768,Z331,Z331⟩,⟨(R u89 Z1341 89),Z6034,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2145,Z6905,Z2145,Z2145⟩,⟨Z2999,(R Z7367 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z567,Z5137,Z567,Z567⟩,⟨(R u32 Z1577 32),(R (R (R Z6276 u54 54) u75 75) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),Z7043,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3223,Z7549,Z3223,Z3223⟩⟩,⟨⟨(R Z933 u81 81),Z5473,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z6634 u54 54) u118 118),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2480 112),Z7155,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3505,(R (R Z7662 u54 54) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3848,Z7817,(R (R Z164 u2 2) u3 3)⟩,⟨Z1185,Z5816,Z1185,Z1185⟩,⟨(R u119 Z2009 119),(R Z6821 u68 68),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2816 119),(R (R Z7284 u54 54) u118 118),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z354,Z4817,Z354,Z354⟩,⟨Z1404,Z6114,Z1404,Z1404⟩,⟨Z2172,(R Z6929 u75 75),Z2172,Z2172⟩,⟨(R Z3047 u121 121),(R Z7386 u75 75),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5277,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u32 Z1627 32),Z6416,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u77 Z2339 77),(R Z7062 u75 75),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3320,Z7571,Z3320,Z3320⟩⟩,⟨⟨Z989,Z5574,Z989,Z989⟩,⟨Z1821,(R (R Z6715 u68 68) u75 75),Z1821,Z1821⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7180 u75 75),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3614,Z7685,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z267,Z3871,Z7852,Z267⟩,⟨(R u32 Z1218 32),Z5862,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),(R (R (R Z6851 u54 54) u68 68) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7319 u75 75),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u13 13) u25 25),Z4912,(R (R (R u9 Z429 9) u13 13) u25 25),(R (R (R u9 Z429 9) u13 13) u25 25)⟩,⟨Z1466,Z6160,Z1466,Z1466⟩,⟨Z2205,Z6976,Z2205,Z2205⟩,⟨Z3100,Z7500,Z3100,Z3100⟩⟩,⟨⟨Z715,Z5361,Z715,Z715⟩,⟨(R u96 Z1655 96),(R (R Z6476 u54 54) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z7099,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,Z7606,Z3378,Z3378⟩⟩,⟨⟨(R Z1036 u68 68),Z5679,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1867 u68 68),(R Z6739 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2603 113),Z7214,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3651,Z7748,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z292,Z4733,Z292,Z292⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z5964 u68 68),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2079,(R Z6871 u68 68),Z2079,Z2079⟩,⟨Z2959,(R (R (R Z7338 u54 54) u75 75) u118 118),Z2959,Z2959⟩⟩,⟨⟨(R Z506 u73 73),Z5029,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1532 32),(R (R Z6216 u54 54) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2240 u75 75),Z7016,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3140,Z7530,Z3140,Z3140⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5404,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1751,(R (R Z6584 u54 54) u118 118),Z1751,Z1751⟩,⟨(R u112 Z2433 112),(R (R Z7132 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3451,Z7644,Z3451,Z3451⟩⟩,⟨⟨(R Z1089 u81 81),Z5720,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1918,(R Z6761 u68 68),Z1918,Z1918⟩,⟨Z2646,Z7235,Z2646,Z2646⟩,⟨Z3699,(R (R Z7771 u54 54) u118 118),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3774,Z7800,(R u65 Z71 65)⟩,⟨(R Z1145 u118 118),Z5786,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1974 u118 118),(R Z6799 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2680,Z7269,Z2680,Z2680⟩⟩,⟨⟨Z335,Z4790,Z335,Z335⟩,⟨Z1350,Z6054,Z1350,Z1350⟩,⟨Z2153,Z6914,Z2153,Z2153⟩,⟨Z3016,(R Z7371 u75 75),Z3016,Z3016⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5165,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u32 Z1581 32),Z6362,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,Z7047,Z2312,Z2312⟩,⟨(R u119 Z3251 119),Z7554,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z5480,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1798,Z6652,Z1798,Z1798⟩,⟨(R u112 Z2484 112),Z7161,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3517,Z7667,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3855,Z7822,(R u65 Z226 65)⟩,⟨(R u119 Z1189 119),Z5834,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2015 119),(R Z6826 u68 68),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2823 119),Z7291,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z379,Z4848,Z379,Z379⟩,⟨(R u32 Z1431 32),Z6124,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2180,Z6947,Z2180,Z2180⟩,⟨Z3052,(R (R (R Z7391 u54 54) u75 75) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5312,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1643 96),Z6424,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),(R Z7067 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,Z7577,Z3331,Z3331⟩⟩,⟨⟨Z993,Z5585,Z993,Z993⟩,⟨Z1834,(R Z6721 u68 68),Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R Z7185 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3620,Z7734,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z276,Z3880,Z276,Z276⟩,⟨(R u96 Z1232 96),Z5866,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),(R Z6856 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2873 119),(R Z7324 u75 75),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u9 Z466 9),Z4925,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u89 Z1499 89),Z6178,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2214,Z6992,Z2214,Z2214⟩,⟨Z3105,Z7505,Z3105,Z3105⟩⟩,⟨⟨(R Z747 u13 13),Z5372,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6492,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2390 112),Z7104,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,Z7611,Z3392,Z3392⟩⟩,⟨⟨(R Z1040 u68 68),Z5684,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1871,(R (R (R Z6743 u54 54) u68 68) u118 118),Z1871,Z1871⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7219,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3660,Z7753,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z296,Z4745,Z296,Z296⟩,⟨Z1322,(R Z5982 u68 68),Z1322,Z1322⟩,⟨(R u9 Z2090 9),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2970 u50 50),(R Z7353 u75 75),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R Z510 u73 73),Z5056,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1546 96),(R Z6244 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z7021,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3153 u121 121),(R (R Z7534 u54 54) u118 118),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z894,Z5411,Z894,Z894⟩,⟨Z1755,Z6602,Z1755,Z1755⟩,⟨(R u112 Z2437 112),Z7138,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3460,Z7649,Z3460,Z3460⟩⟩,⟨⟨(R Z1094 u81 81),Z5744,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1923,(R (R Z6766 u68 68) u75 75),Z1923,Z1923⟩,⟨(R Z2652 u50 50),Z7249,(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3710,(R (R Z7777 u54 54) u118 118),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7784,(R u65 Z20 65)⟩,⟨(R Z1121 u54 54),Z5752,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1948 u54 54),(R (R Z6772 u68 68) u75 75),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2668,Z7255,Z2668,Z2668⟩⟩,⟨⟨Z308,Z4756,Z308,Z308⟩,⟨Z1333,(R Z6002 u68 68),Z1333,Z1333⟩,⟨Z2110,Z6884,Z2110,Z2110⟩,⟨Z2992,(R Z7359 u75 75),Z2992,Z2992⟩⟩,⟨⟨Z519,Z5067,Z519,Z519⟩,⟨(R u96 Z1557 96),(R Z6266 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),(R (R Z7029 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3177,Z7540,Z3177,Z3177⟩⟩,⟨⟨Z920,Z5417,Z920,Z920⟩,⟨Z1761,(R (R Z6610 u54 54) u118 118),Z1761,Z1761⟩,⟨(R u112 Z2473 112),Z7146,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3493,Z7654,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3827,Z7806,(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1172 u55 55),Z5807,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1984,(R Z6808 u68 68),Z1984,Z1984⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7275,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z347,Z4804,Z347,Z347⟩,⟨(R Z1381 u25 25),(R (R Z6082 u54 54) u118 118),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2165,(R Z6920 u75 75),Z2165,Z2165⟩,⟨Z3031,(R Z7377 u75 75),Z3031,Z3031⟩⟩,⟨⟨(R u77 Z647 77),Z5202,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1603 96),(R (R Z6384 u54 54) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2330 77),(R Z7054 u75 75),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7560 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z970,Z5508,Z970,Z970⟩,⟨Z1813,(R (R Z6680 u54 54) u118 118),Z1813,Z1813⟩,⟨(R u49 Z2499 49),Z7171,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3528,(R (R Z7673 u54 54) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3861,Z7832,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1195,Z5844,Z1195,Z1195⟩,⟨Z2021,(R Z6841 u68 68),Z2021,Z2021⟩,⟨(R u119 Z2835 119),(R Z7311 u75 75),(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R Z400 u68 68),Z4870,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1446 96),Z6142,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2186,Z6961,Z2186,Z2186⟩,⟨Z3078,Z7491,Z3078,Z3078⟩⟩,⟨⟨Z697,Z5337,Z697,Z697⟩,⟨(R u96 Z1648 96),Z6448,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z7088,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3341,Z7594,Z3341,Z3341⟩⟩,⟨⟨Z1016,Z5637,Z1016,Z1016⟩,⟨Z1847,(R Z6729 u68 68),Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z7205,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3639,Z7740,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z285,Z4400,Z285,Z285⟩,⟨(R u96 Z1242 96),Z5871,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),(R Z6862 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2901 49),(R Z7330 u75 75),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z497,Z4959,Z497,Z497⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6194,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨Z2227,Z7002,Z2227,Z2227⟩,⟨Z3111,Z7511,Z3111,Z3111⟩⟩,⟨⟨(R Z775 u75 75),Z5381,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1723,(R (R Z6552 u54 54) u118 118),Z1723,Z1723⟩,⟨(R u48 Z2409 48),(R (R Z7113 u54 54) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3399,(R (R Z7624 u54 54) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5695,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6751 u68 68),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2628,Z7226,Z2628,Z2628⟩,⟨Z3668,(R (R Z7761 u54 54) u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R (R Z7789 u54 54) u118 118),(R u65 Z30 65)⟩,⟨Z1127,Z5775,Z1127,Z1127⟩,⟨Z1955,(R (R Z6777 u68 68) u75 75),Z1955,Z1955⟩,⟨Z2673,(R (R Z7260 u54 54) u118 118),Z2673,Z2673⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4761,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1338 89),(R Z6020 u68 68),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6895,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2996 u121 121),(R Z7363 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u9 Z528 9),Z5101,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1561 96),(R (R (R Z6273 u54 54) u75 75) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),(R Z7037 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3208 u118 118),Z7545,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z930 u81 81),Z5453,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1770,Z6626,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z7151,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,Z7659,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z161,Z3831,(R (R Z7811 u54 54) u118 118),Z161⟩,⟨Z1180,Z5813,Z1180,Z1180⟩,⟨(R Z2001 u55 55),(R Z6817 u68 68),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u113 Z2725 113),Z7280,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z351,Z4809,Z351,Z351⟩,⟨(R u89 Z1397 89),Z6104,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2169,(R Z6925 u75 75),Z2169,Z2169⟩,⟨Z3044,(R Z7382 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R u77 Z654 77),Z5255,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1607 96),Z6404,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2334 77),(R Z7059 u75 75),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7568,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z985 u81 81),Z5548,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1818,Z6708,Z1818,Z1818⟩,⟨(R u113 Z2509 113),(R Z7176 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,(R (R Z7679 u54 54) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z261,Z3868,(R (R Z7846 u54 54) u118 118),Z261⟩,⟨(R u32 Z1212 32),Z5857,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),(R Z6847 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2839 119),(R (R (R Z7315 u54 54) u75 75) u118 118),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4903,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1456 96),(R (R Z6151 u54 54) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2197,Z6969,Z2197,Z2197⟩,⟨Z3092,Z7495,Z3092,Z3092⟩⟩,⟨⟨(R u77 Z705 77),Z5357,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1652 96),Z6466,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z7094,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3357,Z7599,Z3357,Z3357⟩⟩,⟨⟨Z1024,Z5669,Z1024,Z1024⟩,⟨Z1858,(R Z6734 u68 68),Z1858,Z1858⟩,⟨(R u49 Z2590 49),Z7209,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3645,Z7745,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z289,Z4680,Z289,Z289⟩,⟨Z1250,(R Z5958 u68 68),Z1250,Z1250⟩,⟨(R u112 Z2073 112),(R Z6867 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z7335 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z503,Z5001,Z503,Z503⟩,⟨(R u32 Z1521 32),Z6206,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2237 u75 75),(R (R Z7011 u54 54) u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3121,(R (R Z7526 u54 54) u118 118),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5393,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6574,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z7129,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,Z7631,Z3434,Z3434⟩⟩,⟨⟨Z1072,Z5704,Z1072,Z1072⟩,⟨Z1901,(R Z6757 u68 68),Z1901,Z1901⟩,⟨Z2636,Z7231,Z2636,Z2636⟩,⟨Z3677,Z7768,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3769,Z7796,(R u65 Z68 65)⟩,⟨Z1142,Z5782,Z1142,Z1142⟩,⟨Z1968,(R Z6796 u68 68),Z1968,Z1968⟩,⟨Z2677,Z7265,Z2677,Z2677⟩⟩,⟨⟨Z332,Z4769,Z332,Z332⟩,⟨(R u89 Z1342 89),Z6036,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2146,Z6910,Z2146,Z2146⟩,⟨Z3005,(R Z7368 u75 75),Z3005,Z3005⟩⟩,⟨⟨Z588,Z5148,Z588,Z588⟩,⟨(R u32 Z1578 32),(R Z6284 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z7044,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3224,Z7550,Z3224,Z3224⟩⟩,⟨⟨(R Z934 u81 81),Z5477,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R Z6636 u54 54) u118 118),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2481 112),Z7156,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3506,Z7664,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3850,(R (R Z7818 u54 54) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨Z1186,Z5825,Z1186,Z1186⟩,⟨Z2010,(R Z6822 u68 68),Z2010,Z2010⟩,⟨(R u119 Z2817 119),(R (R Z7285 u54 54) u118 118),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z366,Z4840,Z366,Z366⟩,⟨(R Z1411 u75 75),Z6116,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2176,(R Z6930 u75 75),Z2176,Z2176⟩,⟨(R Z3048 u121 121),(R Z7387 u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5279,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1629 32),Z6418,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u77 Z2340 77),(R (R (R Z7063 u54 54) u75 75) u118 118),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3322,Z7572,Z3322,Z3322⟩⟩,⟨⟨Z990,Z5576,Z990,Z990⟩,⟨Z1822,(R Z6717 u68 68),Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R Z7181 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3616,Z7686,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3872,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5863,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),(R Z6853 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2865 u55 55),(R Z7320 u75 75),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z459,Z4913,Z459,Z459⟩,⟨(R (R Z1489 u13 13) u25 25),Z6162,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2206,(R (R Z6977 u54 54) u118 118),Z2206,Z2206⟩,⟨Z3101,Z7502,Z3101,Z3101⟩⟩,⟨⟨Z723,Z5362,Z723,Z723⟩,⟨(R u96 Z1656 96),Z6484,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z7100,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,(R (R Z7607 u54 54) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z1037,Z5681,Z1037,Z1037⟩,⟨(R Z1868 u68 68),(R Z6740 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2604 113),Z7215,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3654,(R (R Z7749 u54 54) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z293,Z4734,Z293,Z293⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R Z5966 u68 68) u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,(R Z6872 u68 68),Z2083,Z2083⟩,⟨Z2962,(R Z7340 u75 75),Z2962,Z2962⟩⟩,⟨⟨(R Z507 u73 73),Z5039,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1533 32),Z6224,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2241 u75 75),(R (R Z7017 u54 54) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3141,Z7531,Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5405,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1752,Z6592,Z1752,Z1752⟩,⟨(R u112 Z2434 112),Z7134,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,Z7645,Z3452,Z3452⟩⟩,⟨⟨(R Z1090 u81 81),Z5723,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1919,(R Z6762 u68 68),Z1919,Z1919⟩,⟨Z2647,Z7236,Z2647,Z2647⟩,⟨Z3703,Z7774,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3793,Z7801,(R Z87 u68 68)⟩,⟨(R Z1146 u118 118),Z5787,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z1975 u118 118),(R (R (R Z6801 u54 54) u68 68) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2681,Z7270,Z2681,Z2681⟩⟩,⟨⟨Z336,Z4793,Z336,Z336⟩,⟨Z1353,Z6062,Z1353,Z1353⟩,⟨Z2156,Z6915,Z2156,Z2156⟩,⟨Z3018,(R (R (R Z7372 u54 54) u75 75) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5189,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u96 Z1599 96),Z6368,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2317 u13 13),(R (R Z7048 u54 54) u118 118),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨(R u119 Z3255 119),Z7555,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z5486,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1799,(R (R Z6656 u54 54) u118 118),Z1799,Z1799⟩,⟨(R u112 Z2485 112),(R (R Z7164 u54 54) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3519,(R (R Z7668 u54 54) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3856,(R (R Z7824 u54 54) u118 118),(R u65 Z227 65)⟩,⟨(R u119 Z1190 119),Z5835,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2016,(R Z6827 u68 68),Z2016,Z2016⟩,⟨(R u119 Z2827 119),Z7292,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z382,Z4857,Z382,Z382⟩,⟨(R u32 Z1432 32),Z6136,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2182,Z6952,Z2182,Z2182⟩,⟨Z3054,(R Z7395 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z671,Z5315,Z671,Z671⟩,⟨(R u96 Z1644 96),Z6428,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),Z7083,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,Z7589,Z3333,Z3333⟩⟩,⟨⟨Z999,Z5586,Z999,Z999⟩,⟨Z1843,(R Z6722 u68 68),Z1843,Z1843⟩,⟨(R u113 Z2557 113),(R Z7186 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3632,Z7735,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z281,Z3881,Z281,Z281⟩,⟨(R u96 Z1235 96),Z5867,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),(R Z6857 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2876 119),(R Z7325 u75 75),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u9 Z469 9),Z4928,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1501,Z6182,Z1501,Z1501⟩,⟨Z2217,Z6994,Z2217,Z2217⟩,⟨Z3106,Z7506,Z3106,Z3106⟩⟩,⟨⟨(R Z748 u13 13),Z5374,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),Z7108,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3393,Z7612,Z3393,Z3393⟩⟩,⟨⟨(R Z1041 u68 68),Z5685,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1873,(R Z6745 u68 68),Z1873,Z1873⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7220,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3661,(R (R Z7754 u54 54) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z297,Z4750,Z297,Z297⟩,⟨Z1325,(R Z5992 u68 68),Z1325,Z1325⟩,⟨(R u9 Z2093 9),(R (R (R Z6877 u54 54) u68 68) u118 118),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2971 u50 50),(R Z7354 u75 75),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z513 9),Z5058,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1547 96),(R Z6246 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R (R Z7022 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3156 u121 121),Z7536,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5413,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1756,Z6604,Z1756,Z1756⟩,⟨(R u48 Z2457 48),Z7139,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,Z7650,Z3465,Z3465⟩⟩,⟨⟨Z1095,Z5748,Z1095,Z1095⟩,⟨Z1924,(R (R Z6767 u68 68) u75 75),Z1924,Z1924⟩,⟨Z2662,Z7250,Z2662,Z2662⟩,⟨Z3716,Z7779,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7785,(R u65 Z23 65)⟩,⟨Z1122,Z5760,Z1122,Z1122⟩,⟨(R Z1950 u54 54),(R (R Z6773 u68 68) u75 75),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2669,Z7256,Z2669,Z2669⟩⟩,⟨⟨Z309,Z4758,Z309,Z309⟩,⟨(R u89 Z1335 89),(R Z6004 u68 68),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2130 u121 121),Z6888,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2993 u121 121),(R Z7360 u75 75),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z522,Z5073,Z522,Z522⟩,⟨(R u96 Z1558 96),(R Z6268 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),(R (R Z7030 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3184 u54 54),(R (R Z7541 u54 54) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z923,Z5422,Z923,Z923⟩,⟨Z1762,(R (R Z6611 u54 54) u118 118),Z1762,Z1762⟩,⟨(R u112 Z2474 112),(R (R Z7147 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,(R (R Z7655 u54 54) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3828,Z7807,Z158⟩,⟨Z1175,Z5808,Z1175,Z1175⟩,⟨Z1988,(R Z6810 u68 68),Z1988,Z1988⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7276,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z348,Z4805,Z348,Z348⟩,⟨(R u89 Z1388 89),(R (R Z6084 u54 54) u118 118),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2166,(R Z6922 u75 75),Z2166,Z2166⟩,⟨Z3032,(R (R (R Z7378 u54 54) u75 75) u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u77 Z648 77),Z5213,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1604 96),Z6398,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2331 77),(R Z7055 u75 75),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7564,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z972,Z5526,Z972,Z972⟩,⟨Z1814,(R (R Z6684 u54 54) u118 118),Z1814,Z1814⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z7172,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3536,Z7675,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3862,(R (R Z7834 u54 54) u118 118),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1203 32),Z5845,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2022 119),(R Z6842 u68 68),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2836 119),(R Z7312 u75 75),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z403,Z4873,Z403,Z403⟩,⟨(R u96 Z1450 96),Z6148,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2187,Z6964,Z2187,Z2187⟩,⟨Z3080,Z7492,Z3080,Z3080⟩⟩,⟨⟨(R u77 Z702 77),Z5339,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1649 96),Z6454,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z7089,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3351,Z7595,Z3351,Z3351⟩⟩,⟨⟨Z1017,Z5649,Z1017,Z1017⟩,⟨Z1850,(R Z6730 u68 68),Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z7206,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3641,Z7741,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z286,Z4512,Z286,Z286⟩,⟨(R u96 Z1244 96),Z5872,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),(R Z6863 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u49 Z2904 49),(R Z7331 u75 75),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z498,Z4973,Z498,Z498⟩,⟨(R u89 Z1510 89),Z6196,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2229,Z7003,Z2229,Z2229⟩,⟨Z3112,Z7523,Z3112,Z3112⟩⟩,⟨⟨Z777,Z5388,Z777,Z777⟩,⟨(R (R Z1734 u2 2) u33 33),Z6560,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2410 48),Z7116,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3403,(R (R Z7625 u54 54) u118 118),Z3403,Z3403⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5697,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6752 u68 68),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2633,Z7228,Z2633,Z2633⟩,⟨Z3670,(R (R Z7762 u54 54) u118 118),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3764,(R (R Z7790 u54 54) u118 118),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1129,Z5776,Z1129,Z1129⟩,⟨Z1957,(R (R Z6778 u68 68) u75 75),Z1957,Z1957⟩,⟨Z2674,Z7262,Z2674,Z2674⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4762,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1339 89),(R Z6024 u68 68),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2136,(R (R Z6896 u54 54) u118 118),Z2136,Z2136⟩,⟨(R Z2997 u121 121),(R Z7364 u75 75),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z531,Z5106,Z531,Z531⟩,⟨(R u32 Z1574 32),(R (R (R Z6274 u54 54) u75 75) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),Z7039,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3210 u118 118),Z7546,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z931 u81 81),Z5464,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1771,Z6628,Z1771,Z1771⟩,⟨(R u112 Z2478 112),Z7152,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,Z7660,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3842,Z7815,(R (R Z162 u2 2) u3 3)⟩,⟨(R u119 Z1181 119),Z5814,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2004,(R Z6819 u68 68),Z2004,Z2004⟩,⟨(R u113 Z2726 113),Z7281,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z352,Z4810,Z352,Z352⟩,⟨(R u89 Z1399 89),(R Z6106 u75 75),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2170,(R Z6926 u75 75),Z2170,Z2170⟩,⟨Z3045,(R (R (R Z7383 u54 54) u75 75) u118 118),Z3045,Z3045⟩⟩,⟨⟨(R u77 Z660 77),Z5257,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1608 96),Z6409,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2336 77),(R Z7060 u75 75),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7569,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z986 u81 81),Z5558,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1819,Z6712,Z1819,Z1819⟩,⟨(R u113 Z2511 113),(R Z7178 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,(R (R Z7680 u54 54) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z262,Z3869,(R (R Z7847 u54 54) u118 118),Z262⟩,⟨(R u32 Z1215 32),Z5858,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),(R Z6848 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,(R Z7317 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4904,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1457 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,Z6972,Z2203,Z2203⟩,⟨Z3093,(R (R Z7496 u54 54) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u77 Z706 77),Z5359,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1653 96),Z6468,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z7097,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3359,(R (R Z7600 u54 54) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z1028,Z5671,Z1028,Z1028⟩,⟨Z1865,(R Z6736 u68 68),Z1865,Z1865⟩,⟨(R u49 Z2591 49),(R (R Z7210 u54 54) u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3647,Z7746,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z290,Z4720,Z290,Z290⟩,⟨(R u89 Z1281 89),(R Z5960 u68 68),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2074 112),(R Z6868 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2950,(R Z7336 u75 75),Z2950,Z2950⟩⟩,⟨⟨Z504,Z5023,Z504,Z504⟩,⟨(R u32 Z1522 32),Z6212,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2238 u75 75),Z7013,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3130,Z7528,Z3130,Z3130⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5394,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z6576,Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z7130,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,Z7632,Z3436,Z3436⟩⟩,⟨⟨Z1077,Z5706,Z1077,Z1077⟩,⟨Z1905,(R Z6758 u68 68),Z1905,Z1905⟩,⟨Z2638,Z7232,Z2638,Z2638⟩,⟨Z3684,Z7769,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3771,Z7797,(R u65 Z69 65)⟩,⟨(R Z1143 u118 118),Z5784,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1971 u118 118),(R Z6797 u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2678,Z7266,Z2678,Z2678⟩⟩,⟨⟨Z333,Z4775,Z333,Z333⟩,⟨(R u89 Z1343 89),Z6046,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2150,Z6911,Z2150,Z2150⟩,⟨Z3006,(R Z7369 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z590,Z5157,Z590,Z590⟩,⟨(R u32 Z1579 32),(R Z6288 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2292,Z7045,Z2292,Z2292⟩,⟨(R Z3236 u55 55),Z7551,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z936,Z5478,Z936,Z936⟩,⟨(R (R Z1791 u3 3) u33 33),Z6648,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2482 112),Z7157,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,Z7665,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3852,Z7820,(R u65 Z221 65)⟩,⟨(R u119 Z1187 119),Z5827,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2013 119),(R Z6823 u68 68),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2821 119),(R (R Z7286 u54 54) u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z374,Z4843,Z374,Z374⟩,⟨(R u32 Z1426 32),Z6120,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,(R Z6931 u75 75),Z2177,Z2177⟩,⟨(R Z3049 u121 121),(R (R (R Z7389 u54 54) u75 75) u118 118),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5284,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1636 32),Z6420,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u77 Z2341 77),(R Z7065 u75 75),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3326,(R (R Z7573 u54 54) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z991,Z5581,Z991,Z991⟩,⟨Z1828,(R Z6718 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R Z7182 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3617,Z7687,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3874,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z5864,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R Z6854 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2866 u54 54),(R Z7322 u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u9 Z460 9),Z4915,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u89 Z1497 89),Z6164,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2209,Z6980,Z2209,Z2209⟩,⟨Z3103,Z7503,Z3103,Z3103⟩⟩,⟨⟨Z741,Z5368,Z741,Z741⟩,⟨(R u96 Z1657 96),Z6488,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z7101,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,Z7609,Z3385,Z3385⟩⟩,⟨⟨(R Z1038 u68 68),Z5682,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1869 u68 68),(R Z6741 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2605 113),Z7217,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3656,Z7751,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z294,Z4736,Z294,Z294⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z5968 u68 68) u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2086,(R Z6873 u68 68),Z2086,Z2086⟩,⟨Z2965,(R Z7341 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z508 u73 73),Z5053,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1534 32),Z6228,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z7019,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3147,Z7532,Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5409,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1753,Z6596,Z1753,Z1753⟩,⟨(R u112 Z2435 112),Z7135,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3454,Z7646,Z3454,Z3454⟩⟩,⟨⟨(R Z1091 u81 81),Z5724,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1920,(R Z6763 u68 68),Z1920,Z1920⟩,⟨Z2648,Z7237,Z2648,Z2648⟩,⟨Z3704,Z7775,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3794,Z7802,(R u65 Z126 65)⟩,⟨(R Z1147 u118 118),Z5788,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1976 u118 118),(R Z6804 u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u49 Z2698 49),Z7271,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z343,Z4799,Z343,Z343⟩,⟨Z1359,Z6068,Z1359,Z1359⟩,⟨Z2159,Z6916,Z2159,Z2159⟩,⟨Z3021,(R Z7374 u75 75),Z3021,Z3021⟩⟩,⟨⟨(R Z614 u75 75),Z5192,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1600 96),Z6370,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,Z7050,Z2326,Z2326⟩,⟨Z3260,Z7556,Z3260,Z3260⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z5487,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1800,Z6664,Z1800,Z1800⟩,⟨(R u112 Z2487 112),(R (R Z7165 u54 54) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3521,Z7670,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3858,(R (R Z7825 u54 54) u118 118),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1191,Z5836,Z1191,Z1191⟩,⟨(R u119 Z2017 119),(R Z6828 u68 68),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2829 119),(R Z7307 u75 75),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z383,Z4859,Z383,Z383⟩,⟨(R u96 Z1440 96),Z6137,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,(R (R Z6954 u54 54) u118 118),Z2183,Z2183⟩,⟨Z3056,(R Z7396 u75 75),Z3056,Z3056⟩⟩,⟨⟨(R Z692 u13 13),Z5330,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1645 96),(R (R Z6432 u54 54) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),Z7085,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z7590,Z3335,Z3335⟩⟩,⟨⟨Z1005,Z5597,Z1005,Z1005⟩,⟨Z1844,(R Z6724 u68 68),Z1844,Z1844⟩,⟨(R u113 Z2558 113),(R Z7187 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3633,(R (R Z7736 u54 54) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z282,Z3885,Z282,Z282⟩,⟨(R u96 Z1236 96),Z5868,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),(R (R (R Z6858 u54 54) u68 68) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2892 u118 118),(R Z7326 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z471,Z4937,Z471,Z471⟩,⟨(R u89 Z1503 89),Z6184,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2218,Z6995,Z2218,Z2218⟩,⟨Z3107,(R (R Z7507 u54 54) u118 118),Z3107,Z3107⟩⟩,⟨⟨Z749,Z5376,Z749,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6542,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),Z7109,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3394,(R (R Z7613 u54 54) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z1042,Z5686,Z1042,Z1042⟩,⟨Z1874,(R Z6746 u68 68),Z1874,Z1874⟩,⟨(R u113 Z2615 113),Z7221,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3663,Z7757,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z298,Z4751,Z298,Z298⟩,⟨Z1327,(R Z5996 u68 68),Z1327,Z1327⟩,⟨(R u9 Z2096 9),(R Z6881 u68 68),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2987,(R Z7355 u75 75),Z2987,Z2987⟩⟩,⟨⟨(R u9 Z515 9),Z5064,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1548 96),(R Z6248 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),Z7025,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3157 u121 121),Z7537,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5414,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1757,Z6606,Z1757,Z1757⟩,⟨(R u48 Z2458 48),(R (R Z7140 u54 54) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,Z7651,Z3488,Z3488⟩⟩,⟨⟨Z1096,Z5749,Z1096,Z1096⟩,⟨Z1925,(R (R Z6769 u68 68) u75 75),Z1925,Z1925⟩,⟨Z2664,Z7251,Z2664,Z2664⟩,⟨Z3719,Z7780,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7786,(R u65 Z24 65)⟩,⟨Z1124,Z5764,Z1124,Z1124⟩,⟨Z1951,(R (R (R (R Z6774 u54 54) u68 68) u75 75) u118 118),Z1951,Z1951⟩,⟨Z2670,Z7258,Z2670,Z2670⟩⟩,⟨⟨Z310,Z4759,Z310,Z310⟩,⟨(R u89 Z1336 89),(R Z6008 u68 68),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6889,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2994 u121 121),(R Z7361 u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u9 Z524 9),Z5092,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1559 96),(R Z6270 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z7034,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3205 u118 118),Z7543,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z926,Z5433,Z926,Z926⟩,⟨Z1763,(R (R Z6612 u54 54) u118 118),Z1763,Z1763⟩,⟨(R u112 Z2475 112),Z7149,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,Z7657,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,Z3829,(R (R Z7809 u54 54) u118 118),Z159⟩,⟨Z1177,Z5809,Z1177,Z1177⟩,⟨Z1990,(R Z6811 u68 68),Z1990,Z1990⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7277,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z349,Z4807,Z349,Z349⟩,⟨(R u89 Z1390 89),Z6092,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2167,(R Z6923 u75 75),Z2167,Z2167⟩,⟨Z3034,(R Z7380 u75 75),Z3034,Z3034⟩⟩,⟨⟨(R u77 Z652 77),Z5249,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1605 96),Z6400,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2332,(R Z7056 u75 75),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7565,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z979,Z5529,Z979,Z979⟩,⟨Z1815,(R (R Z6688 u54 54) u118 118),Z1815,Z1815⟩,⟨(R u113 Z2506 113),(R Z7174 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,Z7676,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3863,(R (R Z7835 u54 54) u118 118),(R u65 Z239 65)⟩,⟨(R u32 Z1209 32),Z5849,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2023 119),(R (R (R Z6843 u54 54) u68 68) u118 118),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2837 119),(R Z7313 u75 75),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R Z404 u68 68),Z4875,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1451 96),(R (R Z6149 u54 54) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2188,Z6965,Z2188,Z2188⟩,⟨Z3086,Z7493,Z3086,Z3086⟩⟩,⟨⟨(R u77 Z703 77),Z5353,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1650 96),Z6460,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),(R (R Z7090 u54 54) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3352,Z7596,Z3352,Z3352⟩⟩,⟨⟨Z1019,Z5652,Z1019,Z1019⟩,⟨Z1852,(R Z6731 u68 68),Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z7207,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3642,Z7742,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z287,Z4532,Z287,Z287⟩,⟨(R u96 Z1245 96),(R (R Z5934 u54 54) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z6864 u54 54) u68 68) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2907 49),(R Z7333 u75 75),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z501,Z4977,Z501,Z501⟩,⟨(R u89 (R u77 Z1511 77) 89),Z6200,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨Z2232,(R (R Z7004 u54 54) u118 118),Z2232,Z2232⟩,⟨Z3115,Z7524,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5389,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6570,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z7117,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3432,(R (R Z7626 u54 54) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5702,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6754 u68 68),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2634,Z7229,Z2634,Z2634⟩,⟨Z3672,Z7766,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3765,Z7794,(R u65 Z66 65)⟩,⟨Z1133,Z5779,Z1133,Z1133⟩,⟨Z1959,(R Z6793 u68 68),Z1959,Z1959⟩,⟨Z2675,Z7263,Z2675,Z2675⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4767,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1340 89),Z6030,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2144,Z6904,Z2144,Z2144⟩,⟨Z2998,(R (R (R Z7365 u54 54) u75 75) u118 118),Z2998,Z2998⟩⟩,⟨⟨Z565,Z5107,Z565,Z565⟩,⟨(R u32 Z1575 32),(R (R (R Z6275 u54 54) u75 75) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z7041,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,(R (R Z7547 u54 54) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R Z932 u81 81),Z5470,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6632,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2479 112),(R (R Z7153 u54 54) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3503,Z7661,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3847,Z7816,(R (R Z163 u2 2) u3 3)⟩,⟨(R u119 Z1184 119),Z5815,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2006 119),(R Z6820 u68 68),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2815 119),Z7282,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z353,Z4812,Z353,Z353⟩,⟨(R u89 Z1401 89),(R Z6108 u75 75),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2171,(R (R (R Z6927 u54 54) u75 75) u118 118),Z2171,Z2171⟩,⟨(R Z3046 u121 121),(R Z7385 u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u77 Z664 77),Z5274,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1624,Z6411,Z1624,Z1624⟩,⟨Z2338,(R Z7061 u75 75),Z2338,Z2338⟩,⟨Z3318,Z7570,Z3318,Z3318⟩⟩,⟨⟨(R Z988 u81 81),Z5573,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1820,(R Z6714 u68 68),Z1820,Z1820⟩,⟨(R u113 Z2513 113),(R Z7179 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R (R Z7681 u54 54) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z263,Z3870,(R (R Z7848 u54 54) u118 118),Z263⟩,⟨(R u32 Z1216 32),Z5859,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),(R Z6849 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z7318 u75 75),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4906,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1458 96),Z6158,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2204,Z6975,Z2204,Z2204⟩,⟨Z3099,Z7499,Z3099,Z3099⟩⟩,⟨⟨(R u77 Z707 77),Z5360,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1654 96),Z6472,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z7098,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,Z7603,Z3375,Z3375⟩⟩,⟨⟨Z1030,Z5678,Z1030,Z1030⟩,⟨(R Z1866 u68 68),(R Z6738 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7213,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3649,Z7747,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z291,Z4732,Z291,Z291⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z5962 u68 68),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2076 112),(R (R (R Z6869 u54 54) u68 68) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R Z7337 u75 75),Z2958,Z2958⟩⟩,⟨⟨Z505,Z5028,Z505,Z505⟩,⟨(R u32 Z1523 32),(R (R Z6214 u54 54) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2239 u75 75),Z7015,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3131,Z7529,Z3131,Z3131⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5400,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1750,Z6580,Z1750,Z1750⟩,⟨(R u112 Z2432 112),Z7131,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,Z7643,Z3437,Z3437⟩⟩,⟨⟨Z1082,Z5707,Z1082,Z1082⟩,⟨Z1906,(R (R (R Z6759 u54 54) u68 68) u118 118),Z1906,Z1906⟩,⟨Z2645,(R (R Z7233 u54 54) u118 118),Z2645,Z2645⟩,⟨Z3697,Z7770,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3773,(R (R Z7798 u54 54) u118 118),(R u65 Z70 65)⟩,⟨(R Z1144 u118 118),Z5785,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1973 u118 118),(R Z6798 u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2679,(R (R Z7267 u54 54) u118 118),Z2679,Z2679⟩⟩,⟨⟨Z334,Z4778,Z334,Z334⟩,⟨Z1347,Z6052,Z1347,Z1347⟩,⟨Z2151,(R (R Z6912 u54 54) u118 118),Z2151,Z2151⟩,⟨Z3009,(R Z7370 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z591,Z5164,Z591,Z591⟩,⟨(R u32 Z1580 32),Z6356,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2295,Z7046,Z2295,Z2295⟩,⟨(R u119 Z3248 119),(R (R Z7552 u54 54) u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5479,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1796,Z6650,Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R (R Z7158 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,Z7666,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3854,Z7821,(R u77 (R u65 Z225 65) 77)⟩,⟨Z1188,Z5832,Z1188,Z1188⟩,⟨Z2014,(R (R (R Z6824 u54 54) u68 68) u118 118),Z2014,Z2014⟩,⟨(R u119 Z2822 119),Z7290,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z377,Z4846,Z377,Z377⟩,⟨(R u32 Z1430 32),Z6122,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,Z6946,Z2179,Z2179⟩,⟨(R Z3051 u121 121),(R (R (R Z7390 u54 54) u75 75) u118 118),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5309,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1642 32),Z6422,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2342,(R Z7066 u75 75),Z2342,Z2342⟩,⟨Z3328,Z7576,Z3328,Z3328⟩⟩,⟨⟨Z992,Z5583,Z992,Z992⟩,⟨Z1832,(R Z6719 u68 68),Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R (R (R Z7183 u54 54) u75 75) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,Z7733,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3875,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z5865,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),(R Z6855 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2872 119),(R Z7323 u75 75),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u9 Z463 9),Z4921,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u89 (R u77 Z1498 77) 89),Z6166,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2212,Z6981,Z2212,Z2212⟩,⟨Z3104,Z7504,Z3104,Z3104⟩⟩,⟨⟨Z742,Z5371,Z742,Z742⟩,⟨(R u96 Z1658 96),Z6490,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R (R Z7102 u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,Z7610,Z3388,Z3388⟩⟩,⟨⟨(R Z1039 u68 68),Z5683,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1870 u68 68),(R Z6742 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7218,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3658,Z7752,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z295,Z4742,Z295,Z295⟩,⟨Z1307,(R Z5980 u68 68),Z1307,Z1307⟩,⟨(R u9 Z2087 9),(R (R (R Z6875 u54 54) u68 68) u118 118),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2967 u50 50),(R Z7342 u75 75),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R Z509 u73 73),Z5055,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1535 32),(R Z6238 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),Z7020,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3152 u121 121),Z7533,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z883,Z5410,Z883,Z883⟩,⟨Z1754,Z6600,Z1754,Z1754⟩,⟨(R u112 Z2436 112),Z7136,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,(R (R Z7647 u54 54) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R Z1093 u81 81),Z5743,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1922,(R (R Z6765 u68 68) u75 75),Z1922,Z1922⟩,⟨(R Z2651 u50 50),Z7248,(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3708,Z7776,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3799,(R (R Z7803 u54 54) u118 118),(R u65 Z127 65)⟩,⟨Z1148,Z5797,Z1148,Z1148⟩,⟨Z1977,(R Z6805 u68 68),Z1977,Z1977⟩,⟨(R u49 Z2699 49),Z7272,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z344,Z4801,Z344,Z344⟩,⟨Z1360,Z6074,Z1360,Z1360⟩,⟨Z2162,(R Z6918 u75 75),Z2162,Z2162⟩,⟨Z3023,(R Z7375 u75 75),Z3023,Z3023⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5196,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1601 96),Z6374,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,Z7051,Z2327,Z2327⟩,⟨Z3264,(R (R Z7558 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z967,Z5505,Z967,Z967⟩,⟨Z1809,Z6668,Z1809,Z1809⟩,⟨(R u49 Z2495 49),(R (R Z7166 u54 54) u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3524,Z7671,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,(R (R Z7826 u54 54) u118 118),(R u65 Z232 65)⟩,⟨(R u119 Z1192 119),Z5837,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2019 119),(R Z6839 u68 68),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2833 119),(R Z7308 u75 75),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z389,Z4865,Z389,Z389⟩,⟨(R u96 Z1444 96),Z6138,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2184,Z6957,Z2184,Z2184⟩,⟨Z3075,(R Z7397 u75 75),Z3075,Z3075⟩⟩,⟨⟨(R Z694 u13 13),Z5334,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1646 96),Z6440,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),Z7086,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z7591,Z3337,Z3337⟩⟩,⟨⟨Z1014,Z5624,Z1014,Z1014⟩,⟨Z1845,(R Z6725 u68 68),Z1845,Z1845⟩,⟨(R Z2574 u118 118),Z7202,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3635,Z7738,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z283,Z4028,Z283,Z283⟩,⟨(R u96 Z1238 96),Z5869,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),(R Z6860 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u49 Z2895 49),(R (R (R Z7327 u54 54) u75 75) u118 118),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z472,Z4940,Z472,Z472⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6186,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨Z2223,(R (R Z6996 u54 54) u118 118),Z2223,Z2223⟩,⟨Z3108,Z7509,Z3108,Z3108⟩⟩,⟨⟨(R u77 Z764 77),Z5377,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6548,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),Z7110,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,(R (R Z7618 u54 54) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z1044,Z5692,Z1044,Z1044⟩,⟨Z1879,(R (R Z6748 u68 68) u75 75),Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R (R Z7222 u54 54) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3665,Z7758,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z299,Z4753,Z299,Z299⟩,⟨(R Z1329 u25 25),(R Z5998 u68 68),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u9 Z2102 9),(R Z6882 u68 68),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2988,(R Z7356 u75 75),Z2988,Z2988⟩⟩,⟨⟨(R u9 Z516 9),Z5065,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1549 96),(R Z6260 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z7026,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,Z7538,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5415,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1759,Z6608,Z1759,Z1759⟩,⟨(R u48 Z2471 48),Z7142,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,Z7652,Z3489,Z3489⟩⟩,⟨⟨Z1100,Z5750,Z1100,Z1100⟩,⟨Z1929,(R (R Z6770 u68 68) u75 75),Z1929,Z1929⟩,⟨Z2666,(R (R Z7252 u54 54) u118 118),Z2666,Z2666⟩,⟨Z3733,Z7781,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37283 ok37283)
