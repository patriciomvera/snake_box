import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s23762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822104113566684741648) (lf 57349) (lf 57349)) (node (lf 999887088878010510) (lf 9150539936938691559502) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1486237360156401674) (lf 666609717912698892) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 17114734799) (lf 7305712385186817523750) (lf 17114734799) (lf 17114734799))) (node (node (lf 24740152582149) (lf 6198817663272125448220) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879653521) (lf 1157562552718147598) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 9530015758) (lf 14027432137) (lf 14027432137)) (node (lf 1153060609606779068) (lf 945853783786160178) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10134659219) (lf 8043600158137004769310) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 1318980) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 9933062164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490073)) (node (node (lf 963870386017198226) (lf 9150503893848021368884) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516145) (lf 5460866824533992112136) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 7748542320551616135190) (lf 14832738461) (lf 14832738461)) (lf 3260747))) (node (node (node (lf 10000343173) (lf 9150296708473952649232) (lf 10000343173) (lf 10000343173)) (node (lf 1384581) (lf 9298276037806919712880) (lf 1384581) (lf 1384581)) (node (lf 59928820162629) (lf 97865930522636) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329169461) (lf 91267250585638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552868493) (lf 7822194192156302082076) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 88520618999828) (lf 1482805) (lf 1482805)) (node (lf 120410953375891) (lf 78072573886478) (lf 120410953375891) (lf 120410953375891)) (node (lf 1056889) (lf 9076743938051301589042) (lf 1056889) (lf 1056889))) (node (node (lf 10182836931263069331460) (lf 8855419026968287068190) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001528610995) (lf 1319028) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384969) (lf 891794097059708948) (lf 14564384969) (lf 14564384969)) (lf 3424553)) (node (node (lf 6789122479188201341064) (lf 8855274924974350483510) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515681) (lf 675614715459846152) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 91267250044954) (lf 17114587355) (lf 17114587355)) (lf 3424599))) (node (node (node (lf 40133315338247) (lf 9150539902853831098384) (lf 40133315338247) (lf 40133315338247)) (node (lf 11342766217) (lf 141296371925000) (lf 11342766217) (lf 11342766217)) (node (lf 43435743043599) (lf 9076599801972504543244) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144050661371592886) (lf 14093533252) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 81605370651179753903570950) (lf 9297996768450533867548) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 65424633258007) (lf 141298384551962) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530389) (lf 6567716511551922028564) (lf 119311307530389) (lf 119311307530389)) (node (lf 3514795) (lf 137447141605444) (lf 3514795) (lf 3514795))) (node (node (lf 6641530511650192507012) (lf 9372080988917983051816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685107381) (lf 17247862852) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 909809593067192342) (lf 67626072694811) (lf 67626072694811)) (lf 3506485)) (node (node (lf 10404369013426501148682) (lf 7527172404258653405242) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 5839069255) (lf 9127657480) (lf 5839069255) (lf 5839069255)) (node (lf 1827037) (lf 97864319909914) (lf 1827037) (lf 1827037)) (lf 3482023))) (node (node (node (lf 900803498022609028) (lf 7822131139562495524888) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819226791) (lf 747686058359308302) (lf 12819226791) (lf 12819226791)) (node (lf 8191291231262545068174) (lf 6567716508253387145230) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1702428837122097210) (lf 13556940874) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 927837191354310794) (lf 6862963501421172195358) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 135801968320663) (lf 135250735710234) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 747678906567671828) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522833) (lf 1126035154961088616) (lf 3522833) (lf 3522833))) (node (node (lf 10256632915856673923078) (lf 9298113870836938735660) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228309023) (lf 111061479882826) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 10067279894) (lf 1810525) (lf 1810525)) (lf 3227973)) (node (node (lf 8117414157133615890572) (lf 9298140900131284402234) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259986953) (lf 909801898499457032) (lf 57729259986953) (lf 57729259986953)) (node (lf 860231) (lf 115456506216474) (lf 860231) (lf 860231)) (lf 3244411)))) (node (node (node (node (lf 1138821) (lf 7822122127965194256400) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 9372081009808703979598) (lf 1318945) (lf 1318945)) (node (lf 120410282221707) (lf 675616917704327180) (lf 120410282221707) (lf 120410282221707)) (node (lf 17047617710) (lf 945847186716393510) (lf 17047617710) (lf 17047617710))) (node (node (lf 42334217805837) (lf 6862900449926877265948) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 747686058761961492) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 9530310670) (lf 14027399313) (lf 14027399313)) (node (lf 115457138711704186634616894) (lf 7453376416366379712562) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14161207443) (lf 7600896314765679738910) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 13556596769) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 7305712375291212873748) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 13745439023113) (lf 8855364995867386429492) (lf 13745439023113) (lf 13745439023113)) (node (lf 401441) (lf 78074452492296) (lf 401441) (lf 401441)) (node (lf 6376087639) (lf 9224281846451064619030) (lf 6376087639) (lf 6376087639)) (lf 3490125))) (node (node (node (lf 1220741) (lf 8855247882485865283600) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 88520216551438) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 115458116829196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69827109511255) (lf 1125991174495961126) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6346382602072256233604) (lf 7822230220953321111580) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593337364) (lf 1107974028952256532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119860996235410) (lf 9076689875064563744782) (lf 119860996235410) (lf 119860996235410)) (node (lf 2105593) (lf 1107983372787744818) (lf 2105593) (lf 2105593))) (node (node (lf 10182981059645553156100) (lf 9372026940224896368670) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 137451705696443) (lf 16778215457) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 909808496374530068) (lf 16711885013) (lf 16711885013)) (lf 3506477)) (node (node (lf 32437673631771) (lf 7896134305132256542774) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 9127018504) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 13556596762) (lf 14967038111) (lf 14967038111)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 9298275985030361579536) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524425) (lf 747686058225090572) (lf 12416524425) (lf 12416524425)) (node (lf 12322848423588720590862) (lf 1107962482066489356) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 113643749955258445950812216) (lf 16509747268) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 96216999387275) (lf 7896161312436369653788) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407757334) (lf 97867339808794) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990910679573217428) (lf 675621315213967380) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3326217) (lf 108858899759174) (lf 3326217) (lf 3326217))) (node (node (lf 7822230220957683957892) (lf 9150395803058917769260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058221) (lf 141304022384708) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 82471156924438) (lf 121510733439179) (lf 121510733439179)) (lf 3522871)) (node (node (lf 51129237069845) (lf 8855355991966666555450) (lf 51129237069845) (lf 51129237069845)) (node (lf 5839052807) (lf 801715505026449416) (lf 5839052807) (lf 5839052807)) (node (lf 1826977) (lf 6979878938) (lf 1826977) (lf 1826977)) (lf 3277173))) (node (node (node (lf 1006739467) (lf 9297870665461944008728) (lf 1006739467) (lf 1006739467)) (node (lf 3288719377) (lf 17248141326) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 801718802353176590) (lf 7583965263) (lf 7583965263)) (node (lf 139654890217690) (lf 14093746258) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 82209907429036952849072140) (lf 7527082316872943042590) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076626847213796245654) (lf 17248337958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 747678908983590932) (lf 135804250415255) (lf 135804250415255)) (lf 3293461)) (node (node (lf 10256777044239291965446) (lf 9372080991117006307372) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341855) (lf 1108000967859552338) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 7453286328980669349910) (lf 8389369941) (lf 8389369941)) (lf 3162439)) (node (node (lf 52228882915351) (lf 9372026955618059157562) (lf 52228882915351) (lf 52228882915351)) (node (lf 99135754527527676485861384) (lf 74774576168968) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 581671) (lf 135247849947162) (lf 581671) (lf 581671)) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 6346391609265000529936) (lf 1089541) (lf 1089541)) (node (lf 270353) (lf 9372081013107238862932) (lf 270353) (lf 270353)) (node (lf 113263389532298) (lf 76973598785548) (lf 113263389532298) (lf 113263389532298)) (node (lf 13577380161132188794928) (lf 1125991174495567910) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112709673787531) (lf 7895918118056491204636) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619602099) (lf 17248190484) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 137448483930126) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114816735) (lf 7748542335944778924082) (lf 17114816735) (lf 17114816735))) (node (node (lf 15944596496389) (lf 9150422816960100646942) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622825) (lf 14094180434) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 801722104780570644) (lf 5973401625) (lf 5973401625)) (lf 3375389)) (node (node (lf 84628054252200188107210772) (lf 9298113875234985246772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564849) (lf 666607513386516488) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 82471157563414) (lf 6376054863) (lf 6376054863)) (lf 3227987))) (node (node (node (lf 1543626759) (lf 7896026197850478526480) (lf 1543626759) (lf 1543626759)) (node (lf 11678318759) (lf 1157506477221642248) (lf 11678318759) (lf 11678318759)) (node (lf 121509793849485) (lf 135249326424076) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826975031351) (lf 111062620389426) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7527046286980775231620) (lf 8043600157037493141532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915996995733) (lf 17248206870) (lf 103915996995733) (lf 103915996995733)) (node (lf 46734814781461) (lf 945833994858676238) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 1126010965704917060) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 8043618178033072422952) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124085) (lf 1157533967831318578) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 81371645935636) (lf 16711884953) (lf 16711884953)) (lf 3227955)) (node (node (lf 32437673615371) (lf 9150539923744552026166) (lf 32437673615371) (lf 32437673615371)) (node (lf 46734143692805) (lf 74774038659080) (lf 46734143692805) (lf 46734143692805)) (node (lf 778333) (lf 950298) (lf 778333) (lf 778333)) (lf 3473761))) (node (node (node (lf 92918464454789) (lf 7822122132363240767512) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068532865974057410572) (lf 141296640262156) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122609439695047) (lf 1107962482066882572) (lf 122609439695047) (lf 122609439695047)) (node (lf 140754200477880) (lf 13288407110) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 96217938911371) (lf 9150566931048665137180) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669479) (lf 141300800765978) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 81368424071188) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 115455969525842) (lf 3211535) (lf 3211535))) (node (node (lf 47830836387863) (lf 9371765739143089799212) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 141300532576326) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 9224119716864478986262) (lf 138003676356819) (lf 138003676356819)) (lf 3375425)) (node (node (lf 85837127663781805736230924) (lf 9150512904345811009594) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13826064583) (lf 9076599799773481287688) (lf 13826064583) (lf 13826064583)) (node (lf 1810593) (lf 108858631045146) (lf 1810593) (lf 1810593)) (lf 3408249))) (node (node (node (lf 5033287691) (lf 7822257240352062128152) (lf 5033287691) (lf 5033287691)) (node (lf 3288670225) (lf 891801246435426318) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 91268994875406) (lf 5436448785) (lf 5436448785)) (node (lf 139654822838458) (lf 884840) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 114908697059469) (lf 9150395795362336374814) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655833) (lf 91270270582822) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 9224119715764967358484) (lf 135804116164807) (lf 135804116164807)) (lf 3227927)) (node (node (lf 100615985504407) (lf 9297978767246163886132) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325179) (lf 135250735710312) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 801723204829069334) (lf 14832853205) (lf 14832853205)) (lf 3342663)) (node (node (lf 34636696838159) (lf 9371864833728054919240) (lf 34636696838159) (lf 34636696838159)) (node (lf 972891882211819656) (lf 6567680478356856487948) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642313) (lf 111061815083046) (lf 66528037642313) (lf 66528037642313)) (lf 3539325)))) (node (node (node (node (lf 1409392645) (lf 7526983229984559317008) (lf 1409392645) (lf 1409392645)) (node (lf 1319057) (lf 9372026973210245202010) (lf 1319057) (lf 1319057)) (node (lf 51132458688581) (lf 747674510937079820) (lf 51132458688581) (lf 51132458688581)) (node (lf 140753663295664) (lf 945847188461338662) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 95117487743109) (lf 9297870667660967264284) (lf 95117487743109) (lf 95117487743109)) (node (lf 102266796671155) (lf 891801246838079508) (lf 102266796671155) (lf 102266796671155)) (node (lf 185823505596499) (lf 801718806782558222) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445881521099733975230) (lf 9076707909254282559538) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46732801155093) (lf 7896134291938117009438) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450011) (lf 884769) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 81370840334356) (lf 8120901705) (lf 8120901705)) (lf 3359007)) (node (node (lf 119307280507029) (lf 9372026952319524274228) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548465) (lf 666607518621007880) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 91264028819482) (lf 6375989279) (lf 6375989279)) (lf 3391829))) (node (node (node (lf 4764917767) (lf 8043618164838932889616) (lf 4764917767) (lf 4764917767)) (node (lf 10920724719606218145800) (lf 141296371531784) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 990906280989769868) (lf 7453286323483111211020) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140204310192311) (lf 11946328114) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 25840603766799) (lf 7896044218846057807900) (lf 25840603766799) (lf 25840603766799)) (node (lf 846777897163571348) (lf 88520753250326) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 64327135043605) (lf 1125977980356329486) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326211) (lf 1108000964973576260) (lf 3326211) (lf 3326211))) (node (node (lf 117110136316053) (lf 9371864816135868874792) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107765) (lf 141300532297796) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195859) (lf 1107966880113393684) (lf 67626341195859) (lf 67626341195859)) (lf 3375413)) (node (node (lf 10404224882845128286218) (lf 9372026953419035902006) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1459212463857246212) (lf 9127362568) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 761937) (lf 909824986230177818) (lf 761937) (lf 761937)) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 9371648634557661675544) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 1157506477624295438) (lf 1433647) (lf 1433647)) (node (lf 13893197967) (lf 7453151216593801478158) (lf 13893197967) (lf 13893197967)) (node (lf 69827377979483) (lf 137452242026566) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 783713206245908618) (lf 9372080982320913285148) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135801968418983) (lf 17247830042) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 81371108425748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408145) (lf 1108000964973789266) (lf 3408145) (lf 3408145))) (node (node (lf 30238650327047) (lf 9150422824656682041388) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228341807) (lf 1157560357452955718) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051474) (lf 111060741341206) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3506497)) (node (node (lf 121508719730829) (lf 8043744288718243676218) (lf 121508719730829) (lf 121508719730829)) (node (lf 44535120453701) (lf 74774039003144) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105553) (lf 111058459639834) (lf 2105553) (lf 2105553)) (lf 3506553))) (node (node (node (lf 13624270987) (lf 7896134288639582126104) (lf 13624270987) (lf 13624270987)) (node (lf 11879702697) (lf 141296774479886) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 747675610448707598) (lf 14027448525) (lf 14027448525)) (node (lf 114852675792889672658419772) (lf 950380) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6493974569610265067656) (lf 7527091324072197799966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 11945787425) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 111060607123476) (lf 122609976533143) (lf 122609976533143)) (lf 3375385)) (node (node (lf 118209782145171) (lf 9297996781644673400884) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226783) (lf 7785512993) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 82470620397590) (lf 14832804045) (lf 14832804045)) (lf 3539273)) (node (node (lf 86441664234464075638292494) (lf 9298140910026889052236) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 118761216090248) (lf 6567707499954620760076) (lf 118761216090248) (lf 118761216090248)) (node (lf 68727060930637) (lf 11141021734) (lf 68727060930637) (lf 68727060930637)) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 7895891089861657165840) (lf 90117) (lf 90117)) (node (lf 999903581619609750) (lf 9298113889528636407886) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1486237360290619402) (lf 9076464693983683182604) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 17114734767) (lf 7453286337776762372134) (lf 17114734767) (lf 17114734767))) (node (node (lf 24740957921293) (lf 6346391615862070296604) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 725162013311025172) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 108861181181966) (lf 16174948557) (lf 16174948557)) (node (lf 140754468700348) (lf 97863514751026) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 12013707411) (lf 9150404802561591132190) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 2105412) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 135249863294996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522841)) (node (node (lf 963870386419859607) (lf 9298077846437966217268) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1056831) (lf 76974940848136) (lf 1056831) (lf 1056831)) (node (lf 16980353181) (lf 909809595080851478) (lf 16980353181) (lf 16980353181)) (lf 3293515))) (node (node (node (lf 1122437) (lf 9150359758868735950864) (lf 1122437) (lf 1122437)) (node (lf 1482925) (lf 9372063014101892137072) (lf 1482925) (lf 1482925)) (node (lf 44535388872717) (lf 9395798028) (lf 44535388872717) (lf 44535388872717)) (node (lf 1675405039931916340) (lf 1125991174495862822) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 112710479093893) (lf 9371720694350722990108) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 141297177133076) (lf 64324987412501) (lf 64324987412501)) (node (lf 119861130461395) (lf 1107963581578117134) (lf 119861130461395) (lf 119861130461395)) (node (lf 1056881) (lf 97863783481394) (lf 1056881) (lf 1056881))) (node (node (lf 10182981046451145187332) (lf 9150566932148176764958) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 104466222637234) (lf 16509747233) (lf 104466222637234) (lf 104466222637234)) (node (lf 16711885015) (lf 891794097865015316) (lf 16711885015) (lf 16711885015)) (lf 3457321)) (node (node (lf 7969822190145161576596) (lf 9371846809433940754486) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2105529) (lf 7748308125674411048968) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 11945787418) (lf 14967070879) (lf 14967070879)) (lf 3539287))) (node (node (node (lf 40133852209159) (lf 9298113855443775946768) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318121824393) (lf 1107974028146950152) (lf 97318121824393) (lf 97318121824393)) (node (lf 12322848423588720623686) (lf 9224173754562449391628) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139654554370230) (lf 852036) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 81605370723237347941498886) (lf 9371783744745506291740) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65425170161687) (lf 270362) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510330785941) (lf 7453160227091591118868) (lf 121510330785941) (lf 121510330785941)) (node (lf 3547567) (lf 7785513028) (lf 3547567) (lf 3547567))) (node (node (lf 7822122132367603810436) (lf 7527082324569524437036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685107373) (lf 10805477444) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 945838390623027222) (lf 67626072629275) (lf 67626072629275)) (lf 3359031)) (node (node (lf 1286173) (lf 8855337977568157040698) (lf 1286173) (lf 1286173)) (node (lf 4899528711) (lf 9127690248) (lf 4899528711) (lf 4899528711)) (node (lf 1827033) (lf 108856349327386) (lf 1827033) (lf 1827033)) (lf 3506545))) (node (node (node (lf 900812294115631236) (lf 7895918115857467949080) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11745419407) (lf 1157516373229092878) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 675618013994729486) (lf 1712209) (lf 1712209)) (node (lf 1702429936633724986) (lf 135253487173706) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1187857) (lf 7527046288075924013086) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 141303753916442) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 7305658332095684329492) (lf 119311441748119) (lf 119311441748119)) (lf 3178773)) (node (node (lf 10256777031044749778950) (lf 9298140892434703007788) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8523341879) (lf 1107996569813041226) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 135249997512726) (lf 8389369947) (lf 8389369947)) (lf 3260741)) (node (node (lf 1302559) (lf 9371927876426256826426) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 9224281838754483224584) (lf 57729259970569) (lf 57729259970569)) (node (lf 860199) (lf 7248609306) (lf 860199) (lf 860199)) (lf 3309947)))) (node (node (node (node (lf 1204357) (lf 8043483056850111528976) (lf 1204357) (lf 1204357)) (node (lf 270367) (lf 9150666041026793046100) (lf 270367) (lf 270367)) (node (lf 120410416439435) (lf 747674506507796492) (lf 120410416439435) (lf 120410416439435)) (node (lf 16107815086) (lf 91266444984358) (lf 16107815086) (lf 16107815086))) (node (node (lf 81000833945388945089052676) (lf 7526983236581629083676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 168228903354419) (lf 1157516373631746068) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 9530343438) (lf 16174948497) (lf 16174948497)) (node (lf 14093889002893577273406) (lf 891810589734125618) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 14161436819) (lf 7896044219945569435678) (lf 14161436819) (lf 14161436819)) (node (lf 12416622745) (lf 13557309514) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 7453286327881157722132) (lf 5973401685) (lf 5973401685)) (lf 3277083)) (node (node (lf 31337759301653) (lf 9150512901047276126260) (lf 31337759301653) (lf 31337759301653)) (node (lf 96718788214909369626001440) (lf 6567680476157833232392) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 945838392099880982) (lf 6376087631) (lf 6376087631)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 9150395787665754980368) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 17247928353) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947084) (lf 9396092940) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147479) (lf 9224480013630762303526) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 9371756723147742019612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363716799950764785684) (lf 1157560354097512468) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119861130453138) (lf 909805197034340366) (lf 119861130453138) (lf 119861130453138)) (node (lf 2105585) (lf 909835981346619460) (lf 2105585) (lf 2105585))) (node (node (lf 86321931657363) (lf 9372080983420424912926) (lf 86321931657363) (lf 86321931657363)) (node (lf 137451571470514) (lf 16778535034) (lf 137451571470514) (lf 137451571470514)) (node (lf 14564368537) (lf 945837292588253204) (lf 14564368537) (lf 14564368537)) (lf 3506479)) (node (node (lf 50029859676187) (lf 8855364996966898057270) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 74771354304520) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 14093533210) (lf 17114587343) (lf 17114587343)) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 9372080975723843518480) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 9395511308) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912858300615) (lf 9076743917160580661260) (lf 114912858300615) (lf 114912858300615)) (node (lf 113643749955258445145505848) (lf 16778215492) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 96217938927759) (lf 8043735265026314502172) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107957927) (lf 108862456250394) (lf 101717107957927) (lf 101717107957927)) (node (lf 118761551708308) (lf 675621315750838292) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178765) (lf 1107994367904022598) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957885309060) (lf 9297969755648862617644) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685058205) (lf 945864784204152902) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 91269531746326) (lf 138003542139091) (lf 138003542139091)) (lf 3391803)) (node (node (lf 33537051025421) (lf 9150503897146556252218) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027664488512367419398) (lf 7305712368694143107080) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1810649) (lf 7785185306) (lf 1810649) (lf 1810649)) (lf 3309941))) (node (node (node (lf 1812045835) (lf 7896026202248525037592) (lf 1812045835) (lf 1812045835)) (node (lf 3288703017) (lf 801729253887852558) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 891790796242763790) (lf 5436465169) (lf 5436465169)) (node (lf 139654890217658) (lf 14093811794) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 82209907429036952849072136) (lf 7822230222052832739358) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 891803996489564198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 747678909252026388) (lf 122609976631495) (lf 122609976631495)) (lf 3326229)) (node (node (lf 87421443301523) (lf 8043618181331607306286) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819325111) (lf 1157560358258262098) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 7748434234160559046678) (lf 6241820701) (lf 6241820701)) (lf 3211591)) (node (node (lf 34636696870927) (lf 9298276008120105762874) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912455614601) (lf 1107960283043528712) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121098345) (lf 97867675353126) (lf 8121098345) (lf 8121098345)) (lf 3441021)))) (node (node (node (node (lf 872488965) (lf 6641539514444890226704) (lf 872488965) (lf 872488965)) (node (lf 1319071) (lf 9372026971011221946454) (lf 1319071) (lf 1319071)) (node (lf 119860459298954) (lf 91268860657676) (lf 119860459298954) (lf 119860459298954)) (node (lf 13577380161131920359472) (lf 891803992664358950) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 95118293049483) (lf 8043492070646436053020) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617462112403) (lf 801729254290505748) (lf 100617462112403) (lf 100617462112403)) (node (lf 1522266157846528083) (lf 7305712371992677990414) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 17114816703) (lf 909824988243640370) (lf 17114816703) (lf 17114816703))) (node (node (lf 29139004497941) (lf 9297996769550045495326) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 852001) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 801722105317441556) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 84628054252200188107210760) (lf 9298122882434240004148) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564833) (lf 81372987424776) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 1107967979624923158) (lf 8523604055) (lf 8523604055)) (lf 3277139))) (node (node (node (lf 2617368583) (lf 9150404794865009737744) (lf 2617368583) (lf 2617368583)) (node (lf 12215189671) (lf 88519813054472) (lf 12215189671) (lf 12215189671)) (node (lf 120960239378634) (lf 137448349712396) (lf 120960239378634) (lf 120960239378634)) (node (lf 140204444672215) (lf 115460666966066) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7527046286980976582788) (lf 9371765730346996776988) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12148170901) (lf 801729254424723478) (lf 12148170901) (lf 12148170901)) (node (lf 64327135158293) (lf 78072574181390) (lf 64327135158293) (lf 64327135158293)) (node (lf 3260675) (lf 115455700910148) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283283) (lf 8855274917277769089064) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124061) (lf 909824992068845618) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1107966880113295380) (lf 1794139) (lf 1794139)) (lf 3277107)) (node (node (lf 50029859659787) (lf 9298113876334496874550) (lf 50029859659787) (lf 50029859659787)) (node (lf 1459212463857270853) (lf 91268592222216) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 16509747226) (lf 778329) (lf 778329)) (lf 3490145))) (node (node (node (lf 110510650499205) (lf 7895909108658213191704) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686285) (lf 141296640294924) (lf 11879686285) (lf 11879686285)) (node (lf 13893198023) (lf 666610811921399822) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315055288) (lf 13288439878) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 113810124955787) (lf 9298140883638609985564) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841255) (lf 115459526115354) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 891794094777647124) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 115456506396754) (lf 3244303) (lf 3244303))) (node (node (lf 30238247673863) (lf 7527109346167288709164) (lf 30238247673863) (lf 30238247673863)) (node (lf 16980091037) (lf 141300532609094) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 97866601611286) (lf 138003676356811) (lf 138003676356811)) (lf 3408193)) (node (node (lf 103914386137229) (lf 8855392020763685584954) (lf 103914386137229) (lf 103914386137229)) (node (lf 14362935495) (lf 9224173752363426136072) (lf 14362935495) (lf 14362935495)) (node (lf 1777873) (lf 1107994367903711258) (lf 1777873) (lf 1777873)) (lf 3424633))) (node (node (node (lf 5033385995) (lf 8043618169236979400728) (lf 5033385995) (lf 5033385995)) (node (lf 7583703081) (lf 909815644944941070) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 747675608032788494) (lf 7583965257) (lf 7583965257)) (node (lf 68727732084845) (lf 950376) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 114908697059465) (lf 9297969747952281223198) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639543) (lf 141298385190950) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 97866467393556) (lf 118211661586583) (lf 118211661586583)) (lf 3277079)) (node (node (lf 118208171548823) (lf 9371765743541136310324) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292335) (lf 141303753916520) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 9076599807470062682134) (lf 14832853197) (lf 14832853197)) (lf 3424585)) (node (node (lf 52228882882575) (lf 9372026963314640552008) (lf 52228882882575) (lf 52228882882575)) (node (lf 114362699792520) (lf 639588120148426764) (lf 114362699792520) (lf 114362699792520)) (node (lf 66528037642281) (lf 115459861659686) (lf 66528037642281) (lf 66528037642281)) (lf 3359103)))) (node (node (node (node (lf 4630618117) (lf 7600770206279531741200) (lf 4630618117) (lf 4630618117)) (node (lf 12148121769) (lf 9298276025712291807322) (lf 12148121769) (lf 12148121769)) (node (lf 59928551710789) (lf 747674511742386188) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867093) (lf 945847188998209574) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112709673787525) (lf 9371657643955939688476) (lf 112709673787525) (lf 112709673787525)) (node (lf 100067639189650) (lf 909815645347594260) (lf 100067639189650) (lf 100067639189650)) (node (lf 120410953392339) (lf 9076599803072016171022) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105473) (lf 945853785262669874) (lf 2105473) (lf 2105473))) (node (node (lf 29139004465157) (lf 8043708244528061857822) (lf 29139004465157) (lf 29139004465157)) (node (lf 67623924949019) (lf 1319020) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973286937) (lf 81371108769812) (lf 5973286937) (lf 5973286937)) (lf 3522847)) (node (node (lf 119307280507017) (lf 9298276004821570879540) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548449) (lf 666607518889443336) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 909818389160312858) (lf 8523603999) (lf 8523603999)) (lf 3424597))) (node (node (node (lf 4765048839) (lf 8855274904083629555728) (lf 4765048839) (lf 4765048839)) (node (lf 10920940896786848227336) (lf 891801246032773128) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 120960038027404) (lf 801717706465624076) (lf 120960038027404) (lf 120960038027404)) (node (lf 139654621749462) (lf 135251876560946) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 43432789811215) (lf 8043618171436002656284) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 141297311449110) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9224480000436622770190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3416479) (lf 1126015363751493700) (lf 3416479) (lf 3416479))) (node (node (lf 117108525670533) (lf 9298140890235679752232) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 111061479538756) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195803) (lf 10066542614) (lf 67626341195803) (lf 67626341195803)) (lf 3391797)) (node (node (lf 10404368998033204142090) (lf 9298276005921082507318) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1630279) (lf 108860778528776) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 945853783786012698) (lf 729169) (lf 729169)) (lf 3408241))) (node (node (node (lf 110512261177481) (lf 6641539518842936737816) (lf 110512261177481) (lf 110512261177481)) (node (lf 11142112670088899641358) (lf 1157507577135939598) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972615) (lf 7748299121773691174926) (lf 14966972615) (lf 14966972615)) (node (lf 69827377979451) (lf 115462277578826) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 927828394321764490) (lf 6862945487022662680606) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135801968418967) (lf 7248027674) (lf 135801968418967) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 81371645296660) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3440913) (lf 1108000964973854802) (lf 3440913) (lf 3440913))) (node (node (lf 47830836371463) (lf 9297996777246626889772) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228341791) (lf 1157562556476244038) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051466) (lf 115458787917846) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3522881)) (node (node (lf 990879889489035404) (lf 8855401027962940342330) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166964805) (lf 1107960283043233800) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 1107996566926999578) (lf 1712289) (lf 1712289)) (lf 3539321))) (node (node (node (lf 111060205011083) (lf 9150539907251877609496) (lf 111060205011083) (lf 111060205011083)) (node (lf 11879702673) (lf 88520216444942) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 747675611254013966) (lf 14027448521) (lf 14027448521)) (node (lf 114852675792889672658288700) (lf 16509747308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7674638256168252850316) (lf 7600878300367170224158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 11946696754) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 115458653700116) (lf 135804116066455) (lf 135804116066455)) (lf 3408153)) (node (node (lf 118209782210711) (lf 8855337974269622157364) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 17247928428) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 82471157268502) (lf 16980353237) (lf 16980353237)) (lf 3162443)) (node (node (lf 86441664369572614550798358) (lf 9372026965513663807564) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663051) (lf 666609715228344332) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 135251071254566) (lf 68727060930605) (lf 68727060930605)) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 90119) (lf 5829873768000938803216) (lf 90119) (lf 90119)) (node (lf 999903581619609742) (lf 9372026966613175435342) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 120410416455883) (lf 82472767504396) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114456239) (lf 891803990382641190) (lf 17114456239) (lf 17114456239))) (node (node (lf 42333143965709) (lf 6420178592157042720796) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 88520618360852) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 111060204470286) (lf 14027432081) (lf 14027432081)) (node (lf 2089087) (lf 1107983372787417138) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 9297978755151535980574) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 13288874054) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 137448886583316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162395)) (node (node (lf 963870386419851410) (lf 9371864822732938641460) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 466993) (lf 630578719186059272) (lf 466993) (lf 466993)) (node (lf 9298154428528259072156) (lf 909809595349286934) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 9371720687753653223440) (lf 10000375941) (lf 10000375941)) (node (lf 1482885) (lf 9372081028500401651824) (lf 1482885) (lf 1482885)) (node (lf 51132458639373) (lf 108861046964236) (lf 51132458639373) (lf 51132458639373)) (node (lf 1675407238955171892) (lf 1107976775717978150) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 112711552835717) (lf 6862972507520915324956) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363464596172608782356) (lf 81371108483092) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 981902380739747986) (lf 891790798524825614) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2105599) (lf 97864320352306) (lf 2105599) (lf 2105599))) (node (node (lf 10182981059645553180693) (lf 9298140884738121613342) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1126004373065261234) (lf 16510099574) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384921) (lf 9076689878363098628116) (lf 14564384921) (lf 14564384921)) (lf 3522857)) (node (node (lf 7969822190145161576584) (lf 9150503894947532996662) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1450145) (lf 675614717875765256) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 557082) (lf 14967038159) (lf 14967038159)) (lf 3490139))) (node (node (node (lf 13745036271621) (lf 9150666003643397701648) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168335497) (lf 1157560353292206088) (lf 101716168335497) (lf 101716168335497)) (node (lf 100948774286038799349235726) (lf 76972793823244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2039929) (lf 884804) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044522893318) (lf 7822338307344378200092) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 65424633159703) (lf 1318938) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960776315090) (lf 7748308132271480815636) (lf 120960776315090) (lf 120960776315090)) (node (lf 3383707) (lf 137447141703748) (lf 3383707) (lf 3383707))) (node (node (lf 7822230220957885309074) (lf 7600869300864496861228) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685107357) (lf 17247928388) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961290) (lf 82470351618070) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408183)) (node (node (lf 15944730714125) (lf 9298059835337991585850) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839118407) (lf 9127755784) (lf 5839118407) (lf 5839118407)) (node (lf 1827025) (lf 111055641018394) (lf 1827025) (lf 1827025)) (lf 3539313))) (node (node (node (lf 900812294652502148) (lf 8043492068447412797464) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 855780697969049742) (lf 9529729038) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465229) (lf 675618016410648590) (lf 5436465229) (lf 5436465229)) (node (lf 140204713140443) (lf 137452510462026) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 9346855575561) (lf 8043555122140730982430) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 11140382753) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 7453232284685629177876) (lf 135804250415303) (lf 135804250415303)) (lf 3227925)) (node (node (lf 10256777044239291973655) (lf 9372026947921477763116) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4228243487) (lf 115459526295634) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 137449020801046) (lf 6241869853) (lf 6241869853)) (lf 3293509)) (node (node (lf 17044242358287) (lf 9150666026733141884986) (lf 17044242358287) (lf 17044242358287)) (node (lf 99135164195684672269221896) (lf 945830695518486536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 974919) (lf 7785480218) (lf 974919) (lf 974919)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 9150287701274697891856) (lf 1204363) (lf 1204363)) (node (lf 270365) (lf 9298239993616737894484) (lf 270365) (lf 270365)) (node (lf 119860593524939) (lf 9395453964) (lf 119860593524939) (lf 119860593524939)) (node (lf 139654084542638) (lf 91267250290726) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 86321394720907) (lf 7600770212876601507868) (lf 86321394720907) (lf 86321394720907)) (node (lf 168229171789875) (lf 9932382228) (lf 168229171789875) (lf 168229171789875)) (node (lf 8855378520966094717072) (lf 9530408974) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 14093889002893308837950) (lf 891810590539431986) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 945853788350218387) (lf 8043618172535514284062) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16711622837) (lf 17248632906) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 7748434233061047418900) (lf 5973401673) (lf 5973401673)) (lf 3293467)) (node (node (lf 48929945346069) (lf 9298086853637220974644) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 639585918440816648) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 945838392368316438) (lf 8523604059) (lf 8523604059)) (lf 3162451))) (node (node (node (lf 1543577607) (lf 9297969740255699828752) (lf 1543577607) (lf 1543577607)) (node (lf 10846928735012546469894) (lf 725156514947497992) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 100344827939109294114897932) (lf 9396125708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147447) (lf 11945934898) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 6863008536317934354460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363716799950966136852) (lf 10066599958) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1744981) (lf 9224281842053018107918) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 945866977925742660) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190675) (lf 7896026211044618059816) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451705688242) (lf 17249026170) (lf 137451705688242) (lf 137451705688242)) (node (lf 16711885001) (lf 945837292856688660) (lf 16711885001) (lf 16711885001)) (lf 3162419)) (node (node (lf 32437539397643) (lf 9150512902146787754038) (lf 32437539397643) (lf 32437539397643)) (node (lf 46734412161093) (lf 891787497707880456) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 851994) (lf 14966972575) (lf 14966972575)) (lf 3408225))) (node (node (node (lf 79791760605869319544422404) (lf 5829873772398985314328) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 10805673996) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1107962482066784268) (lf 14027448523) (lf 14027448523)) (node (lf 113643749955257345633878072) (lf 111063962566726) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113810124972175) (lf 8043744272225569259548) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107957911) (lf 141300532297754) (lf 101717107957911) (lf 101717107957911)) (node (lf 120960574963860) (lf 9932324884) (lf 120960574963860) (lf 120960574963860)) (node (lf 3244301) (lf 945866979402203210) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 7600878308063751618604) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 1157540566243360838) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 747680006079299606) (lf 138003542139083) (lf 138003542139083)) (lf 3506491)) (node (node (lf 51129237069837) (lf 9298077849736501100602) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393167559) (lf 7453286321284087955464) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 135247849619482) (lf 1810641) (lf 1810641)) (lf 3342709))) (node (node (node (lf 5033271307) (lf 9150404799263056248856) (lf 5033271307) (lf 5033271307)) (node (lf 3288702993) (lf 88520216051726) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 78072305106958) (lf 5436448841) (lf 5436448841)) (node (lf 1144052860663316666) (lf 135254024044626) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 82209907429036952849055752) (lf 8043591150937750011934) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 945847192018108454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068499) (lf 747678909788897300) (lf 135804653068499) (lf 135804653068499)) (lf 3162391)) (node (node (lf 100615582834835) (lf 8855274920576303972398) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325103) (lf 17247862888) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 801723204023762966) (lf 8389369933) (lf 8389369933)) (lf 3227975)) (node (node (lf 52228882915343) (lf 9372062984415078187066) (lf 52228882915343) (lf 52228882915343)) (node (lf 119310502125705) (lf 74774576201736) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032777) (lf 11140628518) (lf 8121032777) (lf 8121032777)) (lf 3473789)))) (node (node (node (node (lf 1409359877) (lf 6715326490739862650896) (lf 1409359877) (lf 1409359877)) (node (lf 1319069) (lf 9372081014206750490710) (lf 1319069) (lf 1319069)) (node (lf 119860593516682) (lf 6567788564747913576460) (lf 119860593516682) (lf 119860593516682)) (node (lf 111225898279994892218925104) (lf 9076689888258703278118) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 112710479093899) (lf 8855148809891132719132) (lf 112710479093899) (lf 112710479093899)) (node (lf 102816619585683) (lf 88520618704916) (lf 102816619585683) (lf 102816619585683)) (node (lf 185823237144659) (lf 7453286324582622838798) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114783967) (lf 909824988512075826) (lf 17114783967) (lf 17114783967))) (node (node (lf 46731190542357) (lf 9371783745845017919518) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1319016) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 9076599806370551054356) (lf 8120901717) (lf 8120901717)) (lf 3440925)) (node (node (lf 84628054252200188107194376) (lf 9150666023434607001652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105535) (lf 666607516205088776) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 1107967979625021462) (lf 6376054815) (lf 6376054815)) (lf 3293523))) (node (node (node (lf 4764852231) (lf 9371765723749927010320) (lf 4764852231) (lf 4764852231)) (node (lf 12215238823) (lf 9127075848) (lf 12215238823) (lf 12215238823)) (node (lf 990906280989769868) (lf 801717704049704972) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140204444672183) (lf 11946229810) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1171471) (lf 7379535384781250838556) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 891801246972297238) (lf 12416622741) (lf 12416622741)) (node (lf 64327672045637) (lf 78073111052302) (lf 64327672045637) (lf 64327672045637)) (node (lf 3293443) (lf 115455969345604) (lf 3293443) (lf 3293443))) (node (node (lf 99516339658901) (lf 9297996775047603634216) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107771) (lf 945853789087875122) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 81371645968404) (lf 67626206978075) (lf 67626206978075)) (lf 3309875)) (node (node (lf 50031738740763) (lf 9371900852629469298742) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459208065542299652) (lf 747672309497905160) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778321) (lf 97861098684442) (lf 778321) (lf 778321)) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 8043483061248158040088) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992653) (lf 141296640360460) (lf 12684992653) (lf 12684992653)) (node (lf 113813078204559) (lf 81373390077966) (lf 113813078204559) (lf 113813078204559)) (node (lf 140754200232120) (lf 13288505414) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 113811198697611) (lf 9371927859933582409756) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015642841239) (lf 141301337702426) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426781003799) (lf 909808493555564564) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326223) (lf 1108000964973756498) (lf 3326223) (lf 3326223))) (node (node (lf 47830433718279) (lf 8043618180232095678508) (lf 47830433718279) (lf 47830433718279)) (node (lf 9298010295745849426076) (lf 108862456627270) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003407855819) (lf 10066886678) (lf 138003407855819) (lf 138003407855819)) (lf 3440961)) (node (node (lf 121506572181645) (lf 9150539925943575281722) (lf 121506572181645) (lf 121506572181645)) (node (lf 14362984647) (lf 945830694041976840) (lf 14362984647) (lf 14362984647)) (node (lf 2105561) (lf 945866977925742618) (lf 2105561) (lf 2105561)) (lf 3449251))) (node (node (node (lf 9597722763) (lf 8855274908481676066840) (lf 9597722763) (lf 9597722763)) (node (lf 7583703057) (lf 945844441963970574) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 7305658328797149446158) (lf 5436416017) (lf 5436416017)) (node (lf 68727732084797) (lf 16509747304) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 97316510998665) (lf 6863008537417445982238) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639465) (lf 1107976778603741222) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 9932668948) (lf 135804116164759) (lf 135804116164759)) (lf 3293463)) (node (node (lf 118209782161559) (lf 8043618184630142189620) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292319) (lf 137449758998632) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 945838390623371286) (lf 16980353243) (lf 16980353243)) (lf 3457353)) (node (node (lf 52231030431767) (lf 9372081006510169096264) (lf 52231030431767) (lf 52231030431767)) (node (lf 118760746303624) (lf 639588120685297676) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129453998121) (lf 11140923430) (lf 62129453998121) (lf 62129453998121)) (lf 3383707)))) (node (node (node (node (lf 4630683653) (lf 7822131135164449013776) (lf 4630683653) (lf 4630683653)) (node (lf 1417385) (lf 9372063002007264231514) (lf 1417385) (lf 1417385)) (node (lf 42336231399437) (lf 9076545758776975998988) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867061) (lf 9076743931454231822374) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95118293082253) (lf 6862945485923151052828) (lf 95118293082253) (lf 95118293082253)) (node (lf 102266662445202) (lf 945844442366623764) (lf 102266662445202) (lf 102266662445202)) (node (lf 118211795902611) (lf 945833992576860174) (lf 118211795902611) (lf 118211795902611)) (node (lf 1056895) (lf 945853785531105330) (lf 1056895) (lf 1056895))) (node (node (lf 46731190509573) (lf 7896161313535881281566) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751533025091610) (lf 2105452) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901657) (lf 1107966880113000468) (lf 8120901657) (lf 8120901657)) (lf 3309863)) (node (node (lf 101715094446217) (lf 9372080995515052818484) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105533) (lf 82472499068936) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 91266444738586) (lf 14967070935) (lf 14967070935)) (lf 3490133))) (node (node (node (lf 1122313) (lf 9150422809263519252496) (lf 1122313) (lf 1122313)) (node (lf 11879653543) (lf 1157533965012746248) (lf 11879653543) (lf 11879653543)) (node (lf 120960239378572) (lf 801717706734059532) (lf 120960239378572) (lf 120960239378572)) (node (lf 139654621749430) (lf 13288128580) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 43433863553039) (lf 8855274910680699322396) (lf 43433863553039) (lf 43433863553039)) (node (lf 30239992635415) (lf 1107974029086474262) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 675621309711040532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3449251) (lf 7248609348) (lf 3449251) (lf 3449251))) (node (node (lf 117110136348821) (lf 9371927866530652176424) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107757) (lf 141301337702468) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 801723200399687702) (lf 67626072694859) (lf 67626072694859)) (lf 3424565)) (node (node (lf 85232590957989897477251082) (lf 9372062982216054931510) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 47834058006599) (lf 111059801817096) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 97863514603546) (lf 1056857) (lf 1056857)) (lf 3441009))) (node (node (node (lf 110512261243017) (lf 6862900447727854010392) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 88520215707662) (lf 11879702695) (lf 11879702695)) (node (lf 122609439662223) (lf 666610817155891214) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727731871803) (lf 13556842570) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 927837190414786698) (lf 8043537107742221467678) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 105015642742935) (lf 10805411866) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1107966880112656404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3457297) (lf 135247849947240) (lf 3457297) (lf 3457297))) (node (node (lf 47832447049751) (lf 9371864818334892130348) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 141300801011786) (lf 8523341883) (lf 8523341883)) (node (lf 1126020867820241098) (lf 10067181590) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3547567)) (node (node (lf 990895282853224596) (lf 8855419042361449857082) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 57729259987013) (lf 891787499989942280) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445732885817342951584) (lf 115455700910106) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3187075))) (node (node (node (lf 1155085) (lf 9372026936926361485336) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 141296774578190) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 9076545759876487626766) (lf 16174948559) (lf 16174948559)) (node (lf 114852675792889672121417788) (lf 16509747316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7674638256168252850312) (lf 7822239229252087496734) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 17248436274) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 9932963860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424537)) (node (node (lf 819742003801809042) (lf 9298059832039456702516) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325151) (lf 137447141638177) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1107967979624628246) (lf 14832803997) (lf 14832803997)) (lf 3195211)) (node (node (lf 86441664369572614550765582) (lf 9372062994310682837068) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 50033081294923) (lf 7305577262904345001996) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 137450094542886) (lf 62129722466349) (lf 62129722466349)) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 141837671120900) (lf 6862891436130552741904) (lf 141837671120900) (lf 141837671120900)) (node (lf 8191210140627843072142) (lf 9298276019115222040654) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 113813212455051) (lf 7305586270103599759372) (lf 113813212455051) (lf 113813212455051)) (node (lf 17047617742) (lf 909818389160558630) (lf 17047617742) (lf 17047617742))) (node (node (lf 42334217707533) (lf 6641539521041959993372) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 141297176494100) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 115458251046926) (lf 16174948553) (lf 16174948553)) (node (lf 69827243728959) (lf 1125997771565334578) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 12013723795) (lf 9371765731446508404766) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 17248600134) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 801722102096216084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195163)) (node (node (lf 1253401) (lf 7822347327737772490804) (lf 1253401) (lf 1253401)) (node (lf 466977) (lf 5460875831733246869512) (lf 466977) (lf 466977)) (node (lf 1826911) (lf 9076707893861119770646) (lf 1826911) (lf 1826911)) (lf 3457357))) (node (node (node (lf 1155205) (lf 7822230214356251344912) (lf 1155205) (lf 1155205)) (node (lf 98967590600836) (lf 9372081032898448162936) (lf 98967590600836) (lf 98967590600836)) (node (lf 59928551661581) (lf 111060070252556) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 1107976775718043686) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 7822203199355556839452) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950966136882) (lf 141297177231380) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 117661972979858) (lf 891790799330131982) (lf 117661972979858) (lf 117661972979858)) (node (lf 2105597) (lf 97864320385074) (lf 2105597) (lf 2105597))) (node (node (lf 10182981059645284720644) (lf 9371927861033094037534) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1126004373065261234) (lf 17248993398) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564368585) (lf 909808495569223700) (lf 14564368585) (lf 14564368585)) (lf 3391789)) (node (node (lf 7969822190145161560200) (lf 9371864823832450269238) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2105521) (lf 747672307484540936) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 13288128538) (lf 17114587351) (lf 17114587351)) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 9372026932528314974224) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653513) (lf 725160913262510092) (lf 11879653513) (lf 11879653513)) (node (lf 12322848423588720623630) (lf 76973062258700) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 66528440393833) (lf 950340) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87420906365067) (lf 9371864809538799108124) (lf 87420906365067) (lf 87420906365067)) (node (lf 93694038668630720082395158) (lf 2105370) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990910679573217428) (lf 675621314945531924) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3211529) (lf 1126035154961088580) (lf 3211529) (lf 3211529))) (node (node (lf 7822230218758660702340) (lf 7822230229749414133804) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980091067) (lf 141303753916484) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961242) (lf 82470620053526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424567)) (node (node (lf 33537051025429) (lf 8043699252721969889338) (lf 33537051025429) (lf 33537051025429)) (node (lf 5302181895) (lf 135249057988616) (lf 5302181895) (lf 5302181895)) (node (lf 2105567) (lf 115454224400410) (lf 2105567) (lf 2105567)) (lf 3178869))) (node (node (node (lf 1138699) (lf 9150296712871999160344) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 10805690382) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 9529671694) (lf 5436465225) (lf 5436465225)) (node (lf 140204578660539) (lf 14093713490) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 44533509398537) (lf 8043564129339985739806) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 11141390374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 7748380189865518874644) (lf 119311441649815) (lf 119311441649815)) (lf 3277077)) (node (node (lf 10256777044238889312262) (lf 9298276000423524368428) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8523341871) (lf 141301337882706) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 801723201607843862) (lf 6241820749) (lf 6241820749)) (lf 3342661)) (node (node (lf 34636696870935) (lf 9298239979323086733370) (lf 34636696870935) (lf 34636696870935)) (node (lf 99135754527527676485877768) (lf 945830695786921992) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 974887) (lf 135247849914394) (lf 974887) (lf 974887)) (lf 3391869)))) (node (node (node (node (lf 9799024772) (lf 9371648630159615164432) (lf 9799024772) (lf 9799024772)) (node (lf 270361) (lf 9372026969911710318676) (lf 270361) (lf 270361)) (node (lf 981897982156300426) (lf 76973061914636) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17047339182) (lf 1107976775717650470) (lf 17047339182) (lf 17047339182))) (node (node (lf 95117487743115) (lf 7822131141761518780444) (lf 95117487743115) (lf 95117487743115)) (node (lf 168229171806259) (lf 10805739540) (lf 168229171806259) (lf 168229171806259)) (node (lf 1728595) (lf 135249460641806) (lf 1728595) (lf 1728595)) (node (lf 17114816759) (lf 9076689894855773044786) (lf 17114816759) (lf 17114816759))) (node (node (lf 1220629) (lf 8855274911780210950174) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 14093533217) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 801722104512135188) (lf 8120901719) (lf 8120901719)) (lf 3326235)) (node (node (lf 48932092846103) (lf 8855392017465150701620) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564857) (lf 639585920856735752) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 82470620692502) (lf 6376087583) (lf 6376087583)) (lf 3195219))) (node (node (node (lf 4764803079) (lf 7600878292670588829712) (lf 4764803079) (lf 4764803079)) (node (lf 100617059377319) (lf 725157614459142152) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082829) (lf 9396191244) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528440148023) (lf 108863597101106) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7527046286980976582794) (lf 7822239228152575868956) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12685058227) (lf 10805755926) (lf 12685058227) (lf 12685058227)) (node (lf 64327135158341) (lf 945833994053369870) (lf 64327135158341) (lf 64327135158341)) (node (lf 3195139) (lf 111057922768964) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235091) (lf 9371765736944066543656) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 891810593559330866) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 81371109064724) (lf 14564270233) (lf 14564270233)) (lf 3195187)) (node (node (lf 50031738724379) (lf 9298086854736732602422) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336097181701) (lf 74773770223624) (lf 42336097181701) (lf 42336097181701)) (node (lf 17114587295) (lf 884762) (lf 17114587295) (lf 17114587295)) (lf 3440993))) (node (node (node (lf 84122371432581) (lf 6862891440528599253016) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532865974057410572) (lf 88520082128908) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448519) (lf 1125976880844734476) (lf 14027448519) (lf 14027448519)) (node (lf 140754200477912) (lf 115462009143366) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 113811198713999) (lf 8855419025868775440412) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107859607) (lf 111061479538714) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960776315028) (lf 801722100888059924) (lf 120960776315028) (lf 120960776315028)) (node (lf 3326221) (lf 1126010965705195594) (lf 3326221) (lf 3326221))) (node (node (lf 30238650343447) (lf 9150404810258172526636) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 108862456528966) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 747680008495218710) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 8855364999165921312826) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661570236615) (lf 801715508247674888) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105565) (lf 137447141310490) (lf 2105565) (lf 2105565)) (lf 3252619))) (node (node (node (lf 1812062219) (lf 9371765728147973521432) (lf 1812062219) (lf 1812062219)) (node (lf 7583703085) (lf 141296774184974) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 78072573542414) (lf 7583965261) (lf 7583965261)) (node (lf 138555311210682) (lf 137453047332946) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 79724190736521) (lf 8855247890182446678046) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 91270270484518) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631447) (lf 9076545763175022510100) (lf 122609976631447) (lf 122609976631447)) (lf 3211543)) (node (node (lf 118207768879251) (lf 9372026949020989390894) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325087) (lf 17247928424) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 801723204292198422) (lf 8389369885) (lf 8389369885)) (lf 3260743)) (node (node (lf 52231030431771) (lf 9372080998813587701818) (lf 52231030431771) (lf 52231030431771)) (node (lf 118761216090310) (lf 78074720927756) (lf 118761216090310) (lf 118761216090310)) (node (lf 8121032745) (lf 108862791794726) (lf 8121032745) (lf 8121032745)) (lf 3506557)))) (node (node (node (node (lf 4630585349) (lf 6862900443329807499280) (lf 4630585349) (lf 4630585349)) (node (lf 1319065) (lf 9298239996915272777818) (lf 1319065) (lf 1319065)) (node (lf 1679437) (lf 747674508521160716) (lf 1679437) (lf 1679437)) (node (lf 16174948529) (lf 945847188192903206) (lf 16174948529) (lf 16174948529))) (node (node (lf 112711552835723) (lf 9150296715071022415900) (lf 112711552835723) (lf 112711552835723)) (node (lf 837769598330101906) (lf 141297176838164) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 185823505580115) (lf 801718805977251854) (lf 185823505580115) (lf 185823505580115)) (node (lf 17114783935) (lf 909824989048946738) (lf 17114783935) (lf 17114783935))) (node (node (lf 29138736029701) (lf 9371864810638310735902) (lf 29138736029701) (lf 29138736029701)) (node (lf 67624059232283) (lf 2105448) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 945837291111743508) (lf 5973385241) (lf 5973385241)) (lf 3490077)) (node (node (lf 84122774184073) (lf 9298239976024551850036) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548473) (lf 7305577260705321746440) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 11140382746) (lf 8523604047) (lf 8523604047)) (lf 3342675))) (node (node (node (lf 2617434119) (lf 7600896307069098344464) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 10805641224) (lf 1384489) (lf 1384489)) (node (lf 114362968260748) (lf 7305712370893166362636) (lf 114362968260748) (lf 114362968260748)) (node (lf 136905775308983) (lf 11946262578) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 17043571204103) (lf 7600896313666168111132) (lf 17043571204103) (lf 17043571204103)) (node (lf 12685058197) (lf 141297311350806) (lf 12685058197) (lf 12685058197)) (node (lf 51132995510293) (lf 1107963581578412046) (lf 51132995510293) (lf 51132995510293)) (node (lf 3318163) (lf 115456506216516) (lf 3318163) (lf 3318163))) (node (node (lf 117108525703317) (lf 9371783751342576058408) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074909) (lf 1157560356110778418) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 1107966880113328148) (lf 52232909905995) (lf 52232909905995)) (lf 3326259)) (node (node (lf 50031738707979) (lf 9150666024534118629430) (lf 50031738707979) (lf 50031738707979)) (node (lf 1459212463588810756) (lf 747672311913824264) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 778273) (lf 891810587452260378) (lf 778273) (lf 778273)) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 9150287705672744402968) (lf 92919001391241) (lf 92919001391241)) (node (lf 103365905588364) (lf 725160913396727822) (lf 103365905588364) (lf 103365905588364)) (node (lf 14966972619) (lf 7305577264003856629774) (lf 14966972619) (lf 14966972619)) (node (lf 2056315) (lf 135253218738246) (lf 2056315) (lf 2056315))) (node (node (lf 113811198828687) (lf 9372026939125384740892) (lf 113811198828687) (lf 113811198828687)) (node (lf 100617327796375) (lf 10805379098) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 81370839990292) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375377) (lf 115456506429522) (lf 3375377) (lf 3375377))) (node (node (lf 47832447000599) (lf 8855274919476792344620) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 1107994370789785670) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253867210) (lf 108861718052886) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473729)) (node (node (lf 121508719730837) (lf 9298113878533520130106) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 74773770567688) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 111057654333466) (lf 1777825) (lf 1777825)) (lf 3473785))) (node (node (node (lf 13624254603) (lf 9371864807339775852568) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 88520216346638) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 7453232281387094294542) (lf 7583965201) (lf 7583965201)) (node (lf 68727732019261) (lf 16778215528) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 114908697043081) (lf 7379517371482252951582) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639449) (lf 1125991177113255974) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 108861583835156) (lf 135804653068487) (lf 135804653068487)) (lf 3326231)) (node (node (lf 100615985488019) (lf 8855274923874838855732) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325175) (lf 141304022384744) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 82470351962134) (lf 14832853149) (lf 14832853149)) (lf 3490121)) (node (node (lf 52231030431759) (lf 9371900864724097204300) (lf 52231030431759) (lf 52231030431759)) (node (lf 972891882211819656) (lf 81373255860236) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500509225) (lf 11140956198) (lf 66527500509225) (lf 66527500509225)) (lf 3506559)))) (node (node (node (node (lf 9463472261) (lf 8043492064049366286352) (lf 9463472261) (lf 9463472261)) (node (lf 12148088965) (lf 9372081016405773746266) (lf 12148088965) (lf 12148088965)) (node (lf 59928551710733) (lf 9224119711366920847372) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528305913909) (lf 91266713714726) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112710479126669) (lf 6862963500321660567580) (lf 112710479126669) (lf 112710479126669)) (node (lf 102266796662930) (lf 1157540562887917588) (lf 102266796662930) (lf 102266796662930)) (node (lf 120410819158163) (lf 78072305451022) (lf 120410819158163) (lf 120410819158163)) (node (lf 1056893) (lf 945853786067976242) (lf 1056893) (lf 1056893))) (node (node (lf 46732801187861) (lf 8043744273325080887326) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 950305) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384981) (lf 7453376399873705295892) (lf 14564384981) (lf 14564384981)) (lf 3408169)) (node (node (lf 119307280490633) (lf 8043618185729653817398) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515697) (lf 6567716504954852261896) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 91266713174042) (lf 14967070927) (lf 14967070927)) (lf 3359063))) (node (node (node (lf 13745036271623) (lf 9371864802941729341456) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416524455) (lf 141296371826696) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 801717707270930444) (lf 1695823) (lf 1695823)) (node (lf 136356019486902) (lf 13556596804) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 81604190059559036492267526) (lf 9150422815860589019164) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424633258023) (lf 1125988427595989014) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400518164) (lf 82473304375316) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3482023) (lf 7785480260) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283269) (lf 9372026945722454507560) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107741) (lf 17247830084) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 82467935698966) (lf 50033349713947) (lf 50033349713947)) (lf 3473717)) (node (node (lf 10404369013426366930954) (lf 9372080996614564446262) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5302198343) (lf 115457848393736) (lf 5302198343) (lf 5302198343)) (node (lf 106390194915959185433296928) (lf 97863783039002) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457393))) (node (node (node (lf 756688309946753156) (lf 7600770210677578252312) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 105015105872015) (lf 141296773840910) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893165199) (lf 666610817961197582) (lf 13893165199) (lf 13893165199)) (node (lf 69827243499579) (lf 13556875338) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 927837191354318991) (lf 6641602572536254922782) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322663) (lf 17247928346) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 91269397528596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3490065) (lf 135247850012776) (lf 3490065) (lf 3490065))) (node (node (lf 47832446984199) (lf 9150539918246993887276) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228309039) (lf 111061479817290) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967331868874) (lf 10067214358) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178821)) (node (node (lf 990895282853224588) (lf 9150566947541339553850) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 40136939708425) (lf 9076689871766028861448) (lf 40136939708425) (lf 40136939708425)) (node (lf 974953) (lf 115455969345562) (lf 974953) (lf 974953)) (lf 3219847))) (node (node (node (lf 24740152582155) (lf 9372080980121890029592) (lf 24740152582155) (lf 24740152582155)) (node (lf 11879686289) (lf 1107974028549603342) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 97866064740366) (lf 14027448465) (lf 14027448465)) (node (lf 114852675792886373586534460) (lf 137455463252086) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7674638256168252833928) (lf 7896026205547059920926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 557089) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 9932996628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473689)) (node (node (lf 963857191877664914) (lf 7822338320538517733428) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516153) (lf 137449758998636) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 1125982378402545686) (lf 16980353229) (lf 16980353229)) (lf 3244363)) (node (node (lf 855771900802154638) (lf 9372081008709192351820) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1486230763086635018) (lf 666609717644263436) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68726792233005) (lf 801731997700866086) (lf 68726792233005) (lf 68726792233005)) (lf 6641512492847125954576))))))
set_option maxRecDepth 524288 in
private def p23762 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cc52948ab947a28e41ee8a3e8faf1f5c3bac7c10ee920d608c811511551ef600f800e8c2b008c00740a78d561aa435386a50d3617542e789bf137226f449789a308e614642f8890712e621bc10782ff014e254413785fb0c2a1ef435e86fd106a3e2c0ca4835916601f4352897310de24bc4d185d907520e9c01e804901fe20d2459c6a50d5626e449789a308e61aa44de85f10d4e26fc05389510bf61a6c13787bb8c2a1eec35d872703eb0cf412840a78d4a1aac4dc86a9137a24bc4d185f10d4e26fc7c786a50d5226f44b9886f05fe083c49789a30a321aac4dc8473136a3b9c05380a1116620d413a8f890db61b7435e86bf0dfa1d5c3d881f503253b9e2ec85cf087926d6352897310de24bc4d1803d00923e0c41a4973920e1a9435589b90d5226f449789a30be2146435389bf0d3626d4773810f027225cc19c82f90c9a1f4435d8f669dcf241c2ea85cf099d26d648386a50d5226f435389bf0baa173c30e89730272133a4d3c5d507520e8c77381a2920f1a944da85cf0bb21a9435389bf0d5626e449789a31f2a269c21e807d0d5226f42f88b6d0bf6254405080a7106a22cc7cb89069f2b17e41d68b409f27186c5bd4f91802e0ed27c6c077001d24be497803d0bb23df62ea83f8920f1a9c35289bf067e15bc35589b908ee09d410886a9137a1a6c1d4861b0a2a19343e887d30d761af438986db0f5e073c07485bf03da02d47b68906925f17642ea83f90d4a1aac4dc86a9137a3e342f9892f0d4e26fc34d8f9100ba016c4378835041e11dc7c989a70bf23df403e80ed0dbe1b043e186109efb1a9435589b90d4e26fc2fc85cf07520e7452980851ef93e4e35286ab13721aa44de8f8d0be624bc02d883500ba21bc7c98f910bb2173c21e86a50d5626e423b86a9137a147410785cf07520e7403e80ed0db61b7435e86bf0dfa1d5c3d881950326043c0fa81dd116507d60a686a70d4a26fc34d85c707520e542b7833f0b7e0e2c0fa8203120d3e3635286ab13721a9c4df85d90b9e2db42fd85f912a2269c7cc8f95087a01f405080a7106a22cc10882750ade0cfc7c486d90d761c4c7c681d09f331a9435589b90d4e26fc2fd89510d5226f47cbc2fd05f224bc10d89729f2b28fc35286a9137a26d428a86a7137e186c34d864d0fa61af436d86ab13722db42fc89a70bf625442ec85cf1f2210f47c4c07d014220d41088f889f270bf417f892f00ba21ba7c8c27304ea24bc02d88349f1f269c2fc8b6c9f1b17542e78f8b821e133a7c4c47701d93e1e19c867e9f0b1fa43f34f838bb20ea41d380a101fd1d963d487649f031b0c3814aab9556191c5514f7f8b9e0ea41ce81de9efb077c4594f7b873a0e5459883269ef301c41ff4f7789321e4e00387930f721aca7bac4f307a93dce35285ab0bb93dc62bb81de9edf1a943044f6d872a171c1024f618afa3d827b5c22f04c93da609e81dc9eb308542bb8f589ecf1cec1564f6584f208bc1254f63868a3d8610a81dc9ebf08541a2836b07553d7625385569eb709dc12b4f598b3e177279ec6ab1e793d5e2e385c907553d5655485df1541186635586189ea71d4c1c54f518002134c1e54f4f880a10e2100c213040133be15e8cee9e031b0c3db46ef9e021bba7a6c6bd0fa53d2e3f4872686630d5c19847998fd21e623d9c6c10f6616fa7a4c5c308c11e263da87888fe71fd43f94f478e0e3d0e3ef86ee86630cc4177828907163d0c1524f458fd21cea7a1c73b0fd21d4a7a0c4971e7f07043c887098f9e1c2279ec4870c3121a619082d3053d219e434861d10cd3cee10b8f290baa0eaa79cc1d1055a1c5439ec7d50e793cde04b800e8343085c0d04f3589020fe2545ca8915160eaa574cae715d20eaa799c36b06453cc60a08f311df53c5624c8f150ddd3cc62958f289e5f0acc0a04a91951e2a441d54f2d8af2133a795c2170a5e0692794c217034907fe109836f03fd3c9e2008f258efe1e42791c7cf0da53c86082800e9e3f1a3c3214f1d8d1e181a346c69d0d193bfe351861307161efc3e087569def1e443f0c7cf0fc12dce2f18e34969b1fd43cf478b8fea1e2a379c7b90de52cc611486ab0d4e1a942e785c7074e0e5459886690a662d343038609087e099406a84590aae042c0078011158e2c340398ef708051ac635880068d6f3bd438446b5800e1adc35a4b4d80761a9411486ab074e0e54303860904ca117c5834b3184521aac35486a70d4a173c2e38b730cd219ac77f86070c7618f429983150aae134415d845316623c142f48b4c966317a45984b738bce2dca78dc1e50382031438386d18fbe1b425b9c5e316e53c662ec85c70aaa042423084f303093c5e014800e9e2b1f7c3c7477f8f9e1dfa3afc75f0fba1cb2789ceef0f191b8e3ee86e29e2301ac0e281be9e1f187430d8f0d851a3c2e78184968f2b1ea43ca4f098f721e4a783c101001d3c1624c828f1e071e543d487349e031f7c3974eff8d521a941d183950c7618f427a82e29dfb071400c81289df700a40a44ef98baa173c01484ce8d971f7436547338f721cca77bc0070efe3bd63e786b09de33bc41da47838f521e0a779c41b08013bc63bd8eef8fba1d7a776c6a90d4a13c431d4eeb80ea03bc06e4ee982160a7a773c107001d3b9603a800e8ed71f7c3b545f588e609cc2fa86129dc717642ea83cd07dd) (ReplayFast.packedGroup 6 0x173c1d4839d154e044c0ee88d694730a4c0538203029e24a2171c6ab0d4a171c1d483a3072a040c10182e3125228ae0a780a694331a9c35286ab144a173c2e3839d072a01d403b8a6316620ca42ad8a8113d2197450c479d95621a9435585c707520e5405a820712520794563474982160ae238cc7270fd21b62362c6ab1edd1b062b685be8523083c0ca80ed03ef1bf43ea86da825f1b043ce412d825a07dc51586ab0d4a003c148807500ee04bc46b8a050d4e1a943558a250d52288c30d861d141e04e44cc41f7829a1aac35286a7144a1aa4511869b02d607dc0b7816d020e042449488d71426029c320850f0c5e0bcc1b08ae316d62cdc0d581a91e1e27a43248f7b0d871f6c16486c30e910a46515812d029a01f435586a507520e9c1ce8395001e01d403b812f1eda235c49482911472029c0ba8a130b2a1b140d489e906460b5c13286088d8b1a9c35286ab144a0cfc2b7820d0d360e741ca81cf0e221c5c36286c10e321fbc0fd867b06b6195c19489e894731a9c35286ab144a0cfc2b7820d0d36173c2e383611472073c38887170d8a1b0438c87ef03f619ec2c786570ab6286251cc3610d4a1aa43558a2305e61a9c512833f0ade1a6c2e785c7073a0e540d581a9143227a42ad83230cae2cc4143867b058e1f943a1c7f50e85281635386a50d56289419f856f07523db4494814d0d52288c34d85cf0b8e0e741ca8adf14fa06ac0d481eb143227a42ad83230cae2cc4143867b15e61f9416b86c5014e1d0c17982c685231a9435583a91eda24a43538a250d52288c2ea85cf0b8e0e8c1ce861b0c3a283c4cc84c9057228140c284ab05ae0a442ad89e9166206a45604a058d4a1aac1d48f6d125217642e3849b09e6286423081ab140a297c5688441159928ae2ea83a90746009400f81a6825b0e9c1d1839d072a04b479d41f78b9e0ea41ce812b03b904be35386a50d5628943548a230b9e0ea41ce8095012607740f88965026e17fc7c98a0e825b007c03e81f7001e0ea41d185d50346043c35386a50d5628943548a230d36173c2e38395020a04bc096812b0406283c4cc88d7125215a430d8339145622ac56f871703561b0450c87ef0ab2195c33d41f787520e8c2ea81a3021e1a9c35286ab144a1aa451185c7072a01d4103892903ee235c09b80950126283c0f889650c3627f62ff8b7a83ef082c03a803d00fa1a9c35286ab144a1aa4511869b074e0e542b7833f11561c4c35d871f0ea627f44b281f7127e0bf4135838b06ca25bc1328229047107de35286a90d56288c02e805713e6211c13681f693fb1a9c35286ab144a15bc105807d11561c4c35d86d900ea00f41d38395011e025c42381f108e203b4134827112de24fc120826483ef1aac35286a7144a15bc23a869b0a3208343d685bf0b2a284c3a986d9067e17541d180ed01d200f402481f710fa0e2c79482f302ea029a204c5d90b9e102403b843288131aac35285d90b9e0ea41d3839d086a102403c8407143203ec0ef8f6d140a211c46b8929017606ac52f49fb8f6a1c024fbc079001d27c635586a504c618224dec1751e5122ae19f81d08bef18747c343e18bee22ac59c83e1167d26e62df80e913461ec24dac9850f55268e35f86dc8f4f1b0c3d349858fea1c624aec3ef13e924e60ca890703a121de24a8f03051517de45583e30bed20fe35586a70d4a20fc43b8a24925f1a9c35286a9144e1aac51285d90baa0fe44fa85f1009228fa463c4ff0c7521de2fe8968907f1aac352883e8bef0f7c5a8404b8d561aa43528a2310fa24fc4f985f7009628fa41fc5f90bfe25923ddc2e10c81093636186e0843f079453c41f5821e07720f8c6a90d4a27f435589fb03e224e42f98b1683e3087c03e86a50d5227f435389ff0d5627ec34d81f113e211cc2f881f5043a25720fac26f0bf61eea0f8c21f00fa1a9435389ff0d5627ec126803d00b620fc108827508ee03b436c86bb0e4e07c44c2821b12ba17ec0fa41f18d4a093402e887700b620fc35489fd0d4e27fc30e81f0849b087c01386a50d5227f435389ff0b9e0ea41ce824d0c3a186c4c289f704363da446349178216003a463c5d907520e9c05980b100ea03f2126c21f004e01f435486a513fa1a9c4ff85d90baa0ea41d383a3122e20fc07e8075049a231c058856f067e086c4c282f9125e043c08989a2925f083479c424d843e1a9435389ff0d5627ec04e824c922f1a9435389ff0d5627ec48b821b0499245e35586a513f611dc13a8211043e01f435489fd0d4e27fc34d85d507520e8c4c2833905f207c443b81a7021e0ab439d86bb0db21d4c074838b016a1a941d48f6d122e07ac56f41f18d4a173c1d4839d03e2043c089892e83e31aa435289fd0a3a0be435389ff06721aac4fd847704ea084410f807d0d36171c1d48395055a1cec35d86d90df61d4c0748191071602d40a681f1040e245a10fc3a7073a095c10f49738a3a065210fc21f0d4a1aac4fd86a713fe09364ae85fb16f5087e35286a913fa1aac4fd89730be227c42f98939136a20fc35389ff0b9e0ea41ce861d0c3626144fb821b043e257412688c7027a07824dac5d907520e9c02d80fe9347069c43b4973873a0e9c35286ab13f61a9c4ff8b6d0bf6095c4ae49518be62dba497c1dd118d241e38987e90df522ce35f87be849b070c12685fb0106)) (q (ReplayFast.packedGroup 6 0x1a943548a2700961a6c1d485d50b9e171c1ca84cf142214541f8856b14fa2dbc5a285f3096e25042df805d10fe077417f81f3032515ae35386a50d52289c2ea85cf099e28441f884b30e022cf459f86471dda2d1a1f8caa7152e1bf42578eed153d07d61f486a70d4a0ea42ea83a3034e21fc0fa8a31008e250455386a70d4a1aa451385d50b9e0e9c1d1839d0dfa092c36082b9133a187c5088eed099107d635386a507520e8c2ea81a710fe173c0fa88d9022a1e721f4c5d907d21a9c35285d507e20f844fa44b580ee02aa0fac3a90b9e0e740fa43e98d4e1a943548a27009617642ea83e90be22572237c1df11b1102608a856b0811028601e86a70d4a1aa4513804b075217642ea85cf074e16ec2dc847708de212c4ff80fb00b60164050809f00fa250443f896911b20bf419d8409022a1f4a1f4c3e90bb217541f7423b85fa08ea139c04b0d4e1a9413982751282016c42543e9807a1a9c35286a9144e012c34d89f508e614643f384b510fe065c5b78aa30e020fa43bb87b50f86184c2fa82751282015c42547018d4e1a942ea85cf09721e7225ac6a70d4a1aa4513869b05fe27d428c803d0fce05341078193009611cc381875d0f6e0ea42e38395096a16fc380820512551c0653c81ed15b112d602586a70d4a27d4239803d0d52289c28c814d041e0bfc0c987030eba1de41f4869b0e021ed43ec864d030e0ea42ec85d50b9e0e9c25a8a11099e00840808061001e03ec048807713fe10645ae47e78d4e1a942e383950752081c4958a79156e079456c47d3821e1e762678a108c1b1a94355860c8eab1f0c36fc7b50dbd1d4e13a847701d107ce10381f31255077635286a710fe0ea42ea85cf073a077446c81151422131c08484f3001e28e40bf421f8d4e1a9451c80751256087c56c473b96ba155c56c853f143d1c5e279817e85c70b8c0f8413f8f6a1c5a099c133027e003a389c71311aa230c0da889a8e271c4c48a81ab13c51c9e5638b2d06362bf2149c1f1107e0a4a391c04b0d521a944f685f3126d1c4e0d781a9124d1afe18d8f048d771aac352860685271a941d3839d14a6095c149880f01122092149c085010e228a025c6ab0d4a173c1d4839d00960a4c0ef88d685c720fc52942a98042003a149c04b0bb2173c21e81f100960e9c1ce82a90526294a154c04b0d561a941d3839d0112095c4b2429384ae20fa096c61d05f20ab2053c9a70571012e35386a50d5628943548a2300fa04b443e820f0a3a0bfc0258999014e241c2e783a9073a077405386a70d4a1aac51286a91446012c4cc861d004e0b8c00781011575029e35386a50d5628943548a230096266430e879d125204b443e82ff0a3a01f434d83a3072a05340a780a705260b9c31386490fa21aec38986bf0552235a35fc20f0ade044c45542a98d4a1aa43558a23025a21f417f851d0d361a9c512804b133218740a6879d1252053c05383a3072a0a4c17386270c921f4435d87e70e760ce401385cf07520e740ee810f05520b8c007813115be283c2b4867b0cae0c6c41a42e38d4e1a943558a250d52288c02589990c3a1afa149c6ab0d4a04b443e879d12520544509814d0d4e28943548a230096266430e802705c617542e386c10a02042c00780750526235c35fc093012a25944fe81f08527070c0898141150e079452c404b8d7e012c01386a50d561e74494812d10fa1c8c393800f020e0a4c5158aba8e4f1a94355879d1252173c1d4839d00ea01dc53e81dd15be079446b8a0515751c8e35f86a50d561a9c51286a9144617542e7861b099e283a37ecaab154d1b0635486a505b218f235fc2b300951af63d786c0867b1bfc0bcc7c10e45012e0bc804b0bb217541fc803d067910261078938867b1a943558179127e0b8c11486a9144604b443e82ff0a3a083c1d1839d0572043c0ca86ff04461afc4b2872304d608e2025c027025a019402541798d4a1aac3ce892905c61aa4511812d10fa0bfc28e820f0d4e289434d8409021e086c4b2833d02f20534080819102fa1bf411786bd12de1d541b28267071505e610d82e304821a9435589650d4e28943548a230bb217542e783a3072a0fe40bc89f30c360f8450783d307a2131442384f105cd10261d1839d057105e635386a50d5628944b2833d004e1e7449482e30d52288c096887d05fe1474107807d0d3617642ea83a3072a0fe44f983e107a20f4c423822f12de0d94133838b0ea61d5435d86bd0e4e1f4c1288649107e189c0f882e7081205e400748478d4e1a943558a25067a1e7449482e30d52288c096887d05fe1474107869b014e08d40a7836114be211c13680490716064c3aa8a638faa1bf252fc5d907520e9c06780fc8f3b28e43ce8027001d241e46b856f022622ac4838190947b1d541c54a39875201d47b6479d8b8e0ea41ca879d040528662e783a9073a07723cec6a50d561e7241ac32713d10b8e35286ab05c6009c41a800f0f3b04b43ce887c906b1aac35283a9074e0e5403a8a1904ca3db44b789290172211c048808f03e220fc58e479d8d4e1a943558a250d52288c2ea85cf07520e8c1ce8101020e042415c84c903ba266450788350c3a2a9a171c0270d4a1aac096887d0b8e0ea41d1839d072a2ac43ce8a19001e0b8c51e8a39057128f617186ab0d4a266435386a50d5628943548a230c3a) (q (ReplayFast.packedGroup 6 0x5a2412c5330931203e78487588feb008403247e99dde001a3f3c0190d691f7e15d823704651f761f18bac8fab090411347d38c8e188a3e7c189002a00b40b387c98de6184a3e3c6b50e6a0a2a3e0c31f05391efe151828a8f77121407e47b984ba08f411847b7802a1ad23dac41b1f211ec625783b28f5f11f414186188ee7106c25887728f5b0aec11a47ab8eb21ea620187a789a21e9621f83d48f4314fc1e883d3087e13443cfc4031e4a1d623cec26304611e6e25982a310ed1e1e1eb843f07a11d76258875c8ef3041c16b829e8eef12bc24a4773803a0ee23aec01d0eb7125478983b88eb314fc24c4517804a0522204c5730ab107ce10581f287e3145c204433980420fc2096c339025907ee2b381fa84971a7c12545f78d4217da326c6a10c99192e350864a839f08340e741d1841a0742344c69d0d111a2e34e868a8c931a8432446798d3e19e2076c21101d903a610880e8832b083c0ca4191841e06420c9c20f032519ee34f867a8cfb1a7c33e46118d4618423a7c7b50f491ae63a786b88e6f1d3c39b470f8e9e1c3a37bc74f0ded1bae3a786ea8d9f1d3c36746c98e9e1b22386c7a90e191bd63d486f48dd31ea437447578f821e1a3a9c7d50f411d463ea879a8e971f543b947478faa1d1a3a4c7e90e951cee3dc87c88e171ee438546e78f721b9a366c7cf0d991b1e3ef86c68e4b1f743e345bf8f6e16fa390c7b10b7d1c6e3d785be8e071eb42df47018f5616fa1c5c75907151ab63ab838a800f1ab400346b98d72001a357c6af000d07e610581f881d7084407541fd841607f2171c5a905c50ea610a83a887e708641f94273843209ca053c217014d1bf61a18f5a83bb0ce40ee46e184221d4a36ec2151ee103fe10c80fe81f3086407c40fd843203f207dc21901f5076e10a81da83bf08540ef42078426081a101c2130405069e10b81a68347085c0d146838d4e1a0a32ac6a90ca9194e35486528ca31aa4328464f8d52193a102c21304091a6635286988d031a9c3404175842e05d236ac7d50e411b4e1c585bf1e021d6a35bc75107151ace1c5875d0eb51a6e22f83d4815b01d407780ac87eb01bc1fa467f8c7a0b8446346138d66001a306c0e5018517d63a786d48b7323fc05d88308ad7240c05d88328a8f1a9c35285550cd1012e35486a5009628742f9893c896f1aac353804b142e196c4ee4473893201cc3c9446f8cc63bdc24c443989ae0b044d440a18cbe1974050440f8d4e07c44e68659138d02f605d80bd11cd0fd60f28031018a001c77a86d287e709fc07d43f1833a051a1f4c3f30ba60fd21d4c01f0042076a19ec4810ae6177217ec6a30c250b8e10b8173040d09ce24480fa84970cfc33e414b930a1be20a2c14b001605120bac175060a029a10fc5c10b8a10e20fdc3ad08da10b20fac5bf136a07f20f9c1fb0a8e1e9c38d41e187360e64242809f01fd077634f85690c4219fa0d2c0070d6e06e208ac077081d029e29281a2814304540538027014201d435386a5073a0e540078103064627bc3358726814f1a9c3528027014201d450c88d9014e003a08ac5cf0bb210f40d240a78d4e1a942ea85cf07460e742678a1103ba047c08a899d014e21fa0eec6a70d4a17542e784cf14221aa451383a3073a2a9c54b861f095e26743a48a9e834b1a9c35283a90b9e0e9c1ce89ff04ae25a4171808908dd028635386a50d52289c02583a90bb2173c2e383a703ba00a405080fd109607840d28101001e07d44fa85f114f2039452881f300ee1cec5b341f58bb202847be41a583c21a9435385d9074e0ea405080fd109608440ee810f07d20eec2ea85c707460e540d2820710fe24ac024804713ea25040fa83cd1412183405d8a5b029e3dac4df41f58d4e1a943548a270a3a0bfc50a81510b2a2aec0c886f90fea1e7c26f8647156d078605083e90d4e1a941d485d5074607d40d281e110fd07d652086a70d4a1aa4513804b074e0e8c51f85f30c8e2504522824b09f61eea0f0c6a50d4e17641d383a9014203f4497884a8143077408786a70d4a1aa4513804b007a078413980a100b601644a0887f0be60bf411d820f0a3a0cf40ca40a183c20284139803d03ba043c35386a50d52289c025884b03ea17cc4a0805d10fe0bfc28e829100fa1a9c35285d90b9e3dfc21e88d9010a27fa0fac6a50d4e212c10881e1014209cc01e81dd021e1aa4513804b0d36184c3df87c50f821d7437f87250476250402e887f05fe25ca0f0c03d07d20eec35386a50d52289c025869b13ea11cc2f8851907ce2dbc3bb87b50f86078442582750c25078635386a513ea077401483a90bb20e9c07d81e103e70fa40f983d283c3012c35386a50d52289c2f885d50b9e2cfc26281e1142107ce1f4804b0d4e1a943548a2713ea17c40ee8029020a13cc007821f156d078602586a70d4a1aa451385f1075a12bc4ff8b6701223c820eec3e90d4e1a943548a2700960ea42ec83a703ba212c07e81e113ea17c42b58b6e83c31a9c35286a9144e012c02d856b12a225020eec3e90d4e1a943548a2700960ea42ea85cf073a07d401181dd03c22364267856b14222dbc5538a55023e17cc041899d1282086c4b441dd807a012c23b827504220fa41dd86a70d4a1aa4513807d01da1b8436e875d0f821edc3bc86ff03ba27d42f8851907cd077601e83e90d4e) (ReplayFast.packedGroup 6 0x1f4a568c51f0a092b36131823488770adc49d44378876173421b47d580461f52563c057034d2b0629186548d931b243b347478e8e28f255dc30f02f92ade0c4804c956315542554aab8cce254a19ec52106792a9e1ba817b0b52081a551c5ad0b5e183a54fc4b9076d2a5e1e68460950f086410b8023150d1aee10982170d752a1e120805e90f300a410a821702063cba431c3b91e26125a401c2190426085c43c88030176218a540c5a9040129f628f85a5075529e6347863a8f5f182430787af046129be2aa841294d30dbc2d18202860f0c1c32a4a5f8c6e24aa4e0c5fb1381296629186529483042427a84a693e30c4432a49cd9e96093a3a4c7490639271617c861d0c912706137861092a7169c4a9498f81be256e2d4817b06ea080a4a9c3770c721a624a1c5310626069a49ec531034524ee0e98025028124d627d83d491eb14c432a48e58aaa104c00684a8913f15cc2bc84a88f4f172c0ea84c30292050c1858f288f3701dc21884108e4f00c43688f43018a1e9c0b4434985a208ca025c04b06911b16025893c8aa3012c2a8433d80960cf2360c04b1eb117760258f5e8757012c2ee432d80960eaa195c32b071a0cb20b7c16f014d1afe213875c8143028449246ab83562302353c7950f951a9612082328bf31bcc0b045d98b360da436945cf857613443cd45c7910623940d788e0881f126c2ab43a781de01821d1c5f90bf6250a0f8c1f1131d0e7627d82e4814327840d488d28097012c0508b0c872b13cc25541f18bf6251a050c3a30096173c2e3839d072a02845638b2d0ab60ca42a185d90d4e07c44fc865b081d0e8e58e841b1605028635286a70cd60c5433485330d56182412c8607087e012c2e785c7074e0e8c1ce83951662155c563832315d227c41028a6907c2028235dc2d702f902b600f80ac8d5314fc24b45d9809617642e784328cff1dfc2eac0730805151e25783b68097012c35586a514b218245838a5f0a8e179459345478d521a942ea85c70cfd128e2a086be881701e4070422583ca00c403781c103e73d1c0b4404b8d76012c2058533087e07cc2a3839d072a227c19486c504b2128c393810b05da089400744a395622b1c1f0c06f00623c6a025c3e10d7607cc2a386a90d4a17542e3839d072a104c00684ab0652114c362850514be18f4117804a87c31aec20281f30a8e1a9c35285c7073a0e54101832909461b0444f8b2d158e2ac40f283e08d831aac35287270d8224d244fc6bb08b229a2251ca5903e6171c35d84050baa173c28284ab094604142674407921623d40ab885c87c32434489865912290a4e03788aa83e71aec084814d0a8e123c35586a70bb2173c2e383a7073a0e5453c84f309ea24ec19283e1001e01e403b840708161c9c7b7820501f63d6c0ef829303e61c9c1ce8395064a1aac35389c513ce277477189c10cb229020f9c95312b6227c4aa88e10ada163432c81ab06d207ca4e2c727073a0e5419286a7138a2db45a98b411dc60f744e043e194f213cc27a893b021200241f0849b0826009c77343e18a8e12a420283e0938b17f42fd89cc87c33b8c4e0802307c12706393839d072a0c9435586a7138627144e085f914de2db253cc1090956102c0078ef9094d286e02482909277151c35586a5073a0e541948ee905ae24d652f86088f43098c522472380e61e8225bc02304820192025cb1700962cb2050cab105ae3c62025c4b70e46028402544b78d561aa435384b7014219644f389eb0be624d225bc6a7096e286c2f9893b0cb624c250dc6a90d4e286c32d89de94df177c2f08b5894db3bbc1db4a5f8d561a941d3839504ca11643034a5b83ca031252cc6ab0d4a114c3034a55895e124a4aec95d0925294e08584aa94a305dc1014a45848208c2520cb5b16920f745bb4a3f83b6077c1a58146947315f41a281de946315c42ad4a2b8406081408089f6944f0d3c12b4a2586f20812511c05d061e069a50fc5270a3e0f3a50eca6d14de17723d6c2590f5928661b982e68d9f1b3c3c24a1589aa1252509c41b0772100425685330951284615982ec8f6f00b43db4a0f847e0b2c1194a0980621e1a502c4b9077127fe309870b03750d261a48277075524be338866b0aea24ba4fecad515a60eaa4fac4af0c49120e241861893e713f40bf49ef895e33b220fc41f0836305a4f6c41b12d312bc461c9690ec21dfc1ff843f11860f524f1c2af0f81271e29284fc937f0f7c5d742c589aa0b124dac47d07a11ed61f187b493531dfc20049a789a20f524cec01d0fd21dca4ccc533092d25be22f896e92e7009c772496f87a23cf4305496987660f5c1e988c389a2230a4b2c49512bb0f5c26883d292a3106c1dc47878d6222ac3bf878692831d7c146493f851e02ce3998612815f02cc00480ae927b12a425384e10aa124e63388669126f0d1c341492f869a1a0a495c3070ca524a6160828e85db042c14e42e985da0e3c17449278a6612a425689078fd20ee2481c01d0d7123fe08284c3095123661da87878f0e0ffa2a8c54b0aa2177246bc5e711ab177c70548c79dde0ed2461c4950f221e343bf8eef07fe1e1c1d948ab8fd20ed2451c40311373c9424b487f892a00ac3c9487d8056318a3cfc53f0f3d212e7928402858b0b1401b8168908f0f5c1d9483f87aa0f4c21f83d71de20ffa41ac78f1e86)))) (q (q (ReplayFast.packedGroup 6 0x82410a839b0ba20e0c26e837f05e20bfc48089230cbe248423b86350e2619d43138637123e164c34487f70f661a0c43246758bae0e8432946358bae0e8429dc6350ca513760ab81a90426028410a84dd06b20d5c1ae88e712021c4c30189210a6a14ec32ec5c9072619bc34c453b84261a3c31a89230bd62dd229ac39b0ba21a0a26ec15703520864109881f09ba0d6e13a835a89bb055c0d482130bae13744f8892289bb055c0d4821304120e0c199865f12421acc3f8839b0ba21a0c0ab833303520284109821510ca2494125867b0c3a17ec476821b0b8d101e0e280ec8707084c351835b8cbe24820abc215073617440ab868311a50c5e0238271147a06520abc213042a224c1ad86ad066a039c46882ff042a086440582090bb60e9430c88cf04ea11dc77f8215074a176c30c85eb119d039e2eb83a10ca902862e48213042a0e4c10b865701421a6418b86350c66060c07383830d5a055c0d488cd1162057455741578426085c0c18901123e055c55743838426085c2e8839b0cae1a0410c8209042a176c1d2890d1072278445d887313b2267c34f856f067e14442ca82f106c218644ee827508ee1b4a073c6570b920e4c34c86270ba20e6c34082130412085c29a85410a760e0c3e286ab0d3e039c0d5884f080e242c288871b0ea61372073c69f0426085c0c18219041208544448807115a22e40a782f106c2144426e8ab90f462d3433b8f810d6e1c0407381928707084c10a865c862f02842e8839b0cae1a041098215062e0e0c32ec1b5035e197444c43838cae17241c986990c4e086410a885d070619d442781ab100e11dc23588bd0c0222da33ac7c50a3a0bfc2e8839b0cae1a04355869f0a7614d410c8209042a176c1d287b30fb2186432486750da621540d5880704ea22f242ac2190426205c13a890e870717441cd86570d021aac3e285c907261a643138855070521761098215122206ac45f46ab8426085435548558432085442781ab06ca201c45284770c0622f2427c2190426205c23b846b121e180448447c58426085410b884f035621721c1c38106fe0e0c29d85350426082410a85db074a14743d987d90f86186432486730c22243c0d588bc862f195c2e4839301421a6431385d107361a0410c82130412176c1d282170c32215418b890d1072278443989df13ba1a7c19f82ff0a3a09d423b87c5049a3e0435981eb03ce0c6637081c503210c5e10c821304120c5c18c86ad0352248c492881f1e72248242ac2190412085410b88bb11a623444058855119e0c5c18c8f398d3e0bfc28e827508ee1acc3e2c7db0f8a1924339861090cb06a42b789248d5b084c10a821710ca06a442a40a18ba20e6c32b86810432084c10a85db074a1c4c0508f3910721ab413a8f3e8d5b085445d85d10736195c34089e10ade0cfc109890d0b360da434e82090bb60e9435686b30ff21a343138f3b1e7f18644ee4f3b8412085c43982191072175c1d084770da6147432989de8d5b085c43985d705fe0bdc4ef830d12e9197e2ed83a50c31196e07589a30d59028610982150cbe196c0504f398426085432c86ab8d56244a797c2d90d1e18f4119831105b22b06347863d15823c7a792c3d107aa0f5c2688b488cff19fc3c84b179e1e2c5a186c30d0ca93c8603786b89e371e5c24c4f1985c22b323cfc0730f3d3c3e1e9847b07a93c0e00081e502c11da63b483ca9e032dbc2a08f3e9df3104c23c841485c70b8c2928173071e068a77bc6130dce1ccc09481af05193bd63c284029ddb16bc34c4ee7895e1f4a53ec479113e12ac53e84a89dc712c424b4b71803e3b9257acaf50bc62dc2577c5db0ba210cc10c8215004e02aa575c45315950e761d082130726085c0be839d02fd2ad655a8b4f0bc62baa55ac5e10bd22bba52ac4af168e295248cc5e51569217e109821710be055c48c4af18bd22bc2705c5e915d9305e10c821308aa036a567c453082129ce5398a67182e019c562806b149a086410a8213004e02ac20280da94e701bc5624a5d94e601cc0388a5c94e729cc0378ace99db186430547178426085c084871698c717a45654c17961601cc5624a1d8bae17242ed85d1143a12c453a4bad959617945704b7b804e293251eca6314792dde1cd8393065129b622c80da8ed329b43b440cf88fe033a184c309060208ca021c043076d103e2b8859d081d2dbe2a0849887e7017c032848907e52db61cf83970602095c113450784ea11dc17e41f785fe14740c981f701d5140e28385c30a052dae2ed85d707dd2d9e1818f64954f0bfc324436f876212520ffc10b154e0a7c0ff836f040a13bc5b34aa782160dd4553820516cf168c2554b5d8a82125a5adc5270a3e0f4a5acc55d0ab6167c27583d496a7190c31e84e50ca92d46129825506592d2624a8b479e260eda5a2c07504be03641ba8234968301e422a8410936b3cf44da8618967f0f441ea852107f12cf622c84108c9f148c3274b3985ba08d259bc4d309292cc625c83b7024e2cb63758766963b008c58e8b27860a08ca58ec05f04e612da58bc3f907a52c361be85af04092c1e3ea83010d49033e13d80cf01f52c0e082814295fb1684333869895e7181c574c60f15c709f430c4adf87a20f5419ec59d06792b662d48a24914714f44514ad58a7e226c2ea4ad38dd604a2353c4970d4e) (q (ReplayFast.packedGroup 6 0x202c25541d5820a009426181d5029120e610b821502812096644881f8bbe323a405c571099d201e1a180ae8ff31fe465485df19491fe62f285e1196d1c4e08587128f8b14fc391849707ae2d1a3e1c1d509891e9e347863c8f4714fc20044ff8c7e18f429285a709fd1d563b18f09166d1d4e2f08c888e57329c2f08cb48e3b040c389c2d905351bfe20d899d07921d72370c2e10d1e3c7c119863d09d227c2126c2d7049917ce299868f0be51aee00e83c18f2e1d9c24a83c1076d1ade1f583d08d5b00dc34546ab82160a6a330c6730636198234ec68b0f2e1d62345c0730d711a0629f85d48cef19dc2f385df18f119de63e85e3196d19d62998156889b01dc226842f0821197e21f8825082919762aa8a6f14fa105232dc571075513363c98b5c899713342e584ca8abb17a42ae45f380ee17cc209463588620eaa308c559007d180618d85411e1917ee62d84b9196117ce2188938879f14941e745eb895e12c462f45b38a6616ca2ecc4530822171e56f84148b7b114c79245b3882e104a2c9c5e90b1b178c65245658aba31d22afc793092d15762f08c788a6b1a742ec450784822c7226ec0250f4d028613a80a088ef0c0c5b6444982020aa21d3c01f074d101e28e8aa6872b04241ca43f7820e1aea125c56f04950e0e03c8c1686ff0df4776435d8a5a27c21adc31311e90d662918a5e8677042c2534337862624f218cc37115f90bf62978a2285f7005c1f183b684b711fc07d424d820e0a6a050c47701d21d54050423b8abe17042ae422d84ba08d20fbc2e1046907be13b826483db14a432a41eb841e0bdc7a941e784f20dcc7b541cd8b7e093407541cb89f60f4a0e4c5df0c99071e77e86e3000d055e03b841281cf1a3c33840df89e212aa05ec4590829028613a8610807f00fc562404594660f8c56b403f8bae0e8410c8213041208541cd85d1042e028405e803f036a06bc42688050cbe22543518477008a037c389867106ba1a0434588990fe6158c380851d0caa225a06fc045042a02f401f81b50432084c0d788050cbe225423b86a304120e6c2e880e702ae141c3e187b30ac6037a0abc0bd007e06d40d780e7008a085410c8213100a197c44a84770d4602842eb83a104120e6c2e881570c4e1a3c3408b7f1132158c2fd871b0b8e3d3432a88970be62714440821b110d055e10a82130bae0e8432985eb112d039e10a8213042e2134288851d112208ec44b4045842a02f401f81af036a084c1cd85d1008a0cd406fc6831131011601f80bd036a06bc10982150b1a1c4c2c5888d0c0a22141ac8217109a1624448823b112e0bfc10c88050cbe225423b8275041217ac77f403f8432084c2ed83a5007e205c06f865f017a1f14073885d0a3a08241098215007e22242b2804502ae1c4c2c687b30f86086440b890f0a0e084c01f80bd01ce21742f5890e82af176c1d28619042600fc02280bd0f8a039c42e851d042a22242b2820902ae1ecc3e1890f10aa17ac17e4157817a039c42e8213042a00fc050839b0ba2162c4848601121e055c3408b7f16ea1aac2fd85f30b8e087446d415787361744341866e808b084c01f85db074a1a8c02240df88ee011630c890e807f086410a80bd0356201c32f88bd08ee084c02287130d3a00fc2c787c50142175c1d082090736174434587f70ce21a0435585630f66147432a885c808b085405e81ab0bb60e9402286191179011601f8215017a06ac3e280a10bae0e841098217008a037c42e8635047622b40c1814f157e1a3c32940df843208540d58807114a02e423b82750d46163c3e282090a3a037c3d9872b0f86096c2f182fc808b00fc05e8219042a06ac40384770d46163c3e282090c0a22dc05d80df008a217431a823b115a22e40a7851103e9011628e804481bf08541cd85d10ac61a0c460404584320854403847704ea1a8c2eb82090bb61ecc38085bf0f861e2c12682fd089203ac2f883bb007a0fdc45a403f8432085405e81ab100e06cc3e280a104260e041b481eb03ce0d941b08713114a22b43018635117a217423b81f7007e011c02286b5113a1c7429a822f045a2bdc347865c817b02f42ed83a51e7e085c05e887301ce277c28e82ff01be085445d82191072084c486820904ea11dc0e48157066e0cec0e381cb12ea25541488047043624c20e4c21710e6086441c8213121a07ac0f3836506c207dc4b5899f007a011c5b3893082af055c23b82750da60e2c0e481cd0dbe27ec37081e50321055e13a81ef03da07a41c586df13f60c6206fc0bd0bb60e943518f3e817b028410c821304120854356815703520ccc40f80bd0b6616f4288851d123e248c06f823b0e260dfc17d835b0d650bee2eb821305f627c446e437f8bae0e843fc83178d1209c631386528477175c1d081798c66194a06fc213042a0d5c1ae89010c6a1c4a05ec21302ae06a410c881f06661ab40508209042a0dfc46e804704e20bec1c18713017a2484351847701be0d5c4808635124617cc0bc80ed0db61b5411d417985f609c402381c5032a1bfc0bc823a81bf0bec138804707160c5c36f8406817b0864109881f04121804301891b01be239c23580bd06b228a432d43838d5a0bec10c82130352207c13880470666082434e835d062e1acc1c581c50ff21b7c07685b50d150dfe10981570352086440f86ad0142) (ReplayFast.packedGroup 6 0x30aa3b5c45919651da6371872c8e9f0f241e18b488ceb109c03588aa886312c4218465f896212bc69a45b38e9e1fba178c0b10bc230ac178801b03390bc605885e11856003432f8ebd05e2040453e8d8f00d6134c01c8ae30b663dda178c65f0162178461586751b1e39cc53e84af00d61cac01a82f119f91cae00689070d721bde20b87971332104a33ac287029a043232fc0b10bc230ac2f08e430bc2109c53e806b1ce612bc3ad83c9120d17d605884e98bc230aa25bc5e117fd115e2598b36886312bc680442f884e378a1f8c0691155055e0e0870d0e6902c62f08e430162042c0ab83db8bc238d20abc3db016204140ab83f10bc204140848cfd1aba32241518923085e2f020abc5e107b60eec2f48156885f1164202c00d120210521edc3d9016204141ed83f1803a0a421edc105006a29f40378f210bc2184c3b38cfd0dce25ac25c82a3024e2f041db85e9030e0f5c25b8df487b3178473943bf8b421562058c0b112610ec60838d7486df038c3ea82b706590a462f08cfc833b178472140b18bc202c4721416b86363c02095c43f147902c62f0816b025602c400e88dd05220674178c107003a237425885e90bca116463c8cb718da325c37082a30c0232e2148c0b1006a12c400e8aba84930b64352416b8bc202c400e88dd1bca05ac22c8cb482d712c400e803500de3c844838797082e19d4771412b8162007446e843f0962134c01c893d0ed217a42f083d702561d4c058801d11b504ae01c843f14bd030e06181031235030e66581071a2502c609580c3016205ac08085e1001a105455f8c6513b2240400b8ba482d704ac06180b10bc200342088417082a14cc55f8c5d095e276424b80170f1a2e64777884702d504ae2f0812b0202030c058819d88b23192095c5e10186116462e40c3816224842f080c281c7092415a8226818702c4247800d0ede01bc55f84af0186276420a8411002e14cc20b8431085e125c3c7878d0da23bbc1d983d7001a104420a80350bd217941df80e302022bcc6c98d4f0d1e1012061c0b1091e17a42f28ab9021a33a469982e103ee08cc302823f0c7a190c27486548163178424780b10206132c0a6800d1a6212bc0618c5d08b2105448089d9002e2e62061c4d3092a1e3c66b814d091e0eec00680b500de0794061843f082a104442a842f15e62474281868f0f75030e01c84d3147a17a467440b18186134c0a6848f077600342f485e50bc2055c25784950f1e1dac1488017021a02c420a8411085e2bcc2d084090d1e1fe44738bea816317841dd843f1ea20f5c005800d08b2115c2ae8a77171e12dc522819d033e04ac1308b510bf602c2148c3bb0bd217840ab89d908b232220abc72b1c42098c3dc8459089a33b2061c03909a601f400685e90bc2055c1d8878f0ed6030c20b83af082210fc1e540c38bd217841d8878d1dde1e3c3b5836f0e1e1bdc2fa8017000600e4269800d018607940b4816305e20a4421f83bf082a0ecc29983f08523005c00180391ea2031406083db07b20a42061c0170bc217a406183bf076612bc6f240c3800600e40058f5107ae36740618bae81c7002c5cc8ce901870904522806304b2038c06143b18006134c0068499092a14cc25783b1082a388421f876d03ca37921b7c03909a61dc43cb836f0cbd055e571841702ae14cc54f4ae38bc2134c3ad8ad7895e39ca55fcd310202364255dc6bb0d7201bc6d649218206041c4904ab982023572553c10f02192a7e53e84d3006a01bc7bb4a7d8bc236b2148c2690521297e6d6800b00de079430986b10d5e1bcc7918a3d02c603045db818701c6018251ec6d11e8628f2511c16302d20bc40ca43f18376070419983f08cbf003432f83ca8edf288c6a2476d806a0f2c3b6876f1e461bcc51ec0c50f5a05a2519c2bb02d1288e0808cd682d700340b549f193e2363a0b5c0ef1dd60e9c06d83790b4605ac10149f1820234ba4efcd11020235ba4ecc4af10c5248e0c48922923704046b84405880a15642d0891b0f5d26a60ac8f04933f0b8411949758d723bdc3cb849692d700541ef8a9e92cb17846e4495587be12bc3aa493d87be12c43aac755076d24c62f08e66924b12e476b492387be2cc2490c5e1198d157e29f80730abd1a2e039853f0d163bd248fc1a100bd246e571860692030034480490b805e00e45d1490181de239c2d180da8d9309ec196404d805a06241f182fb0d920132473c00d11cd23d63478ae91e39236e25888da91db0bec01687e891cf03bc77580db06f2080a46ec4b110c5236e22c8863801a10542088533082e218a469c0390f271e4c59b48d193521d82467c4b118b906860d081a30a5e018a466c51f098d22fe65c85df197522f60398c6691771d943ca88b992ca0eda225c0770bf60eac2258410916f106c3c347bb882a10442ce840888a311442fd40a981521eec05848b5801a1762458c30b0a4a3ca2456c215043202a2452c1c3037d163628f84ce8a6b082c29a455d8aba163463a47a58f4a1752059c0b3051922763c283bf07fd225616f82610469224e31c86710cd20d1c799463586d60cb22fdc42f0c6917ae2f585fa91030dac440489187da0f4a446c4e116b6129a442c2cf157608ca440c36d046921ce130823506ee183a432c5c10b86133a42ec245046521562d18200909f0c140d1480b894e))) (q (ReplayFast.packedGroup 6 0x3a4a53ec031080a0fd40588e4d133b01c44ce440596821012431c459190510161fa84b1003a101443189d988b230ea202c3f5016210146d3495d884e01a4483435186a219aa202c4b1003a2e921fac3f512ba040c5978b31080a29f44ec8ab91b462bdc64a8b9918b92ae64ae810307ea2cbc5988a7d080a27642ef845115723a6452f801b002e30e45e6810316663174204c00b148a1ee4120840894fb0fd44ae8103095e38e252fcb8f1171276674b83b31b8125762028ccd165e27645ba8a7d08620ecc5cc8a5e8767106c29f87a30ef61e047778f0912ba0eca5bacccd165e2dd457b8cf896eb10146668b2f086201bc52d8d28965f2d042024aa1801a115253ecc5915ee317a52dc41b118527666938af71a611bde2ec8d0a88a312bc20d8a7c880b0fd40a680b118da296c57b84510206347c37b8c5708b202c44ec801b002e2ff42028b968def114408180b107ea296c2578d210bbe34946368af71a3e00c437b8017172e0924550445181620fd46368a5b15ee12bc6848e8907ea02c45978c9301623a2c5ba8450965f0fd405880310dee006c00b8c37179602c4745845101622cbc745800b048229143dc823304c20dbc5a882d10bbe3a3a37bc06f001a2e3c37b8906918f106c4634c7582063332636cdb70206334a62ec5e31c0511462f18e00889711442a9854d08952cb60588cf6852700c41494a5b9d1a040c69143f587ea106c62e8b2d18da01cc44e87a3118e1df43c08001002e178c3688f090eb213441ea843f178a37e45228b9904b2296c6464c6d965a0fd420d8db1095e230c0018071117a117c7924b2d87ea106c0588b2d113a395262ecdad113a39ca4c7c69b08be098c566879d131e016c1e84c5b838205741474c178e160702553c2590e4d29f603888c2918f1e8c391877b07ae231a504c07114110fd6143848f029a2a9c1fa8017003629f460b8ba39746397260bce5d0bbe1ee40058cf91616398c5de8c2704822914204c23304c20b445a8836e87eb29f420484af17f23c9421f845f11720fd460b85e318ee2e3c6cd4c179bae2e3c65543f59b523974642806f07ea23b412c8a4517792fe60588e4c88a31054228841294fb29f45a0c00d08a617645f583d107260e941c18f3d04ca182a53eca7d16fe2d0253ec48f029a02c45fc801b002e29f46128c17168130ee0588c82982f02c45dd87b90162002c5438241148a08cc130836f16a2177c1688e5697f3102425780b110c611645968ba519051026730848f029a2edc00684530bb2105420883d507a20e942e485d708123cf478e850088ab0e0c22a4beb801a114c2ec85db150e2cfa5dbc0b11ca922e63cb8767117122ee258801d11752e96018806f0e552e8e2f18df09733003434d8263159a117c4ad80e0971f00c47904b7f8162178c6f74b758016003413184590f5e21cc07085af14552db618d8e58836706cc24c409d813a017a5a0c0b11ca12cb60588da69543178c67144e589ca0f4a448c0b11a42003455085d88b8f13944484455968211542e343b1965a042c1d84b67998633240618af71979246e5b3810b12352d9e74081051a0d2d265518202966f01cc29f8ef28f4701cc3d14b319d4a3a4c20d889d1b792cb66b381091d012afe6b7810910a9236e46d810b157d2c76259849695fb007425c890695ef106c44e4ae99ad2040468542f185e204240858d3c95c71e4c0848d6c957f236c084810519812aee10587b2957336e40818cd4953f3c7447a86171e7902c6058819c888f1c043c5844694fb0a1c086490194fa04244804a7d9ab6041465f4a7799f204046ac4a5f8bc6339251ecd3b02023332502cd01020235824ccc0731b5d25ae2698758927b1a0c335492394c60652490ced30212364248ecde102123522473cddd02123512407cdd50212350237fc20d041e04822face690212357a1e1cddf0212351a0d6c129035a0a32058c5e1016239c2148cd27020a3b32058ca7d0162106c148801d07861784217ccfd020a399a1e1c5e1101d0a4653e80b100e6106c1e186ff0bc210bc733810905210f0e53e80b100e6106c21780390bea0f0c29f88e71203040467d43c388021dec1e188c6901f01cc29f889d08022afc3c084d3101d2276039853f1e4e1aa625786a8816302c425b476d884e1d3e77e8b2d077112de2f08e5c885f22ac35c889c87b312bc3a7429180723572058c291016229f403584e8852317847218291020a042c05883d9085e006c00e8bf8885f0f64148810b021210bc01c8d52885f0f64148810b020a02c435c85e10ece30ec7518d0f12023a921ecc291020a02c41ec801b003a12da1ecc3d900720a44084876e87b30a4400386e30bc21db448e83d909720a8c4838efd085d24760828cfc9237040c68b4901884e2812473c0391ab5236e46d8101020e343246dcd6b0206331242ace9d020e36323c9cd8b020e3a6a3b7c5e11ab917d60828109197d0bc66a181071b750a462f08e670522123c17885e10edd0a4642a81030bea02c401c85e1052229f46158ebf003212cc035879290ab123c17883da8d7712c43a786b90d7517d624782f10be9211e6d181071a751dbe71a81071ab91dae213806b120d1afe03586b88beb17842fa81031c6917d62fa85e119fa006c2f084b111ba1aec3b786b9006a0f2435f876a8edf01ac53e476d8162) (q (ReplayFast.packedGroup 6 0x72c03980ef001600340c5853f0d522bdc3c889f10efe357c78384030bbe10fc49a8d028317010c0c541af808603bc502410d8bbe399a021c1cb01de04340d780430be906be15184b9003a01cc20d82a512a209243b381af15a5043673c801d039601cc077841b107e043408484fb076624842ef8eda876712c41d9410d83960074039841b107e043c14380ef1b22043427885df1b29092e167885c831703bc480404391761f2c09587370dd612c400e80ef054627d4311818b0c0225d40938129051a0bfc28e81af04963b8c3f5878d14c63bbc02181928773007425885bc83972d040778a771cba072c45d87cb02561cdc2588e6105461efc77386010c460aec3228e650f4e398a0e5c0ef1ab2042472d41ad85c213ec0d681ca874f3c4c1da4291862a0a3a0d6c23305fa060a0c7c0331e41062e00e88bb02561cd437581ac8257007425888b881df02c40c780ef0256393c72a8e53020a042c20d8cf71b4e38bc00e8405097201cc483412b81de02c456a812a81df1024082818b19fe10240c58291025600741dc814d1b5e39c473c89991bee12e415188ed0e9e2f0c616824101de08cc64582bb00620e9a1dcc10b1c6d0a460c58409020a0a443eb43a7803a12e415187bf0e6a1ba43b286b5024e0edc039806d00e2061c0c483d7181e2ec41d38c6e85231024085818b0522007401b8e791c6e266415182bd0f8d0a460c5800d1cbe2c6c2ec418b831e10240c5812b05220ee420d810519be10bc6668073165e2e4c1f38b9918a90f9e12082330576291412c8105199a01cc0f287270e5e1df43dc828f07fe177c4da831b087e340c78e8d048773042c0828cf285230a440c5812b0836007450483b907ea37e21dcc12b08360074504840507ce234445e8b991b2d0a460c5812b08361024085801d1b4638d4039883f09e2177c71d418b831e0ee40c58037003a234414882bd0ebe1aba148c18b0812042c01b801d11a217520c5c18f031612842f1829089431024082818b0bc622421dcc5e3085d062e0c582bd081200341dc8b210bb239821dcc01d001a12e43df87350eca0ee41db841707ae0f4c25084f10bce104c731418b806e10240858e311c72368c5508c7f00de062a204c18f10e610223afc01d09721efc3af895090e7178c73347d78bc634ba373c0f506591abe2f18de48317042c00e86b90ece12e40c58ab88843005c21043e7897200743c383e7077110861f1802d115503be082824101de08ca202c01d097225441f3c7670dd62dd2152c01d09720a8c4a089508317003448383b7082e0f5c20984a107a504ae095818b168237c20c5c405025704ac4398beb1cbd04ae204887302562fac4b78c84825700c41f38421003a12e40c582a500de07945c786af0ece04aa152c10b17d636e20c5c3e7084212e400e803101620a8c373806f171e0a940c546e7801a2b142ec8da8884304145f58cf887cf04141f38db1003a00c403781e50d5e1b1c511823704822f1456e8e7287cf2fac694418b854612e400e89070c261ae421086e70e661cec3b381270516188c1db818b031a0624160864b0fae0f9a439c409021602c4717840910e62cb25bac73702a521ce00e814d0162003472a8da71c9a12e41518873190600c41f681e50c26241c77b870b082e07045378b6c965b10240828b2c968b2bcc47a85a70a012cbe00b802d116d04ae1db83d707a60f44268812a8e2b150c4864409831e37cc5978715031e1024643896f8f72098c4b74409831e39a420d8b111cce282400d801d002e30a467d8bbf08122cce2ef8e6c965f1c540c78df3031e2fac72d474f883a1d3a427c4f10d35117625c8cfa87db01bc6d340ef801603bc5a2845d045e018c02f83ed109d1176077800d1dd6036422e820295bb0f8c55b4ad58bc63942553c4f11e3d288e119823105762a9a439c00d04c611643d7841510e603842d0820291a301cc45b47cd89a21eae22983d489ef13dc22e83d48ee702c472747158162063c72745d58bc636f220cc3d70e4510160588dee87eb2e64646415782ae0a3a152c7670809092646883b8831f0fd43d5801d002e063c0818d2f1736177c69b85e3049233aa0c7cb330ee61eac00b801d0036000c00087cd07ea230c20c818f054a178c73842a599162e646fb418f95aa14fc0f284971e821e3c3c8878d1e861c243bf87250376175419981d1087e1c5409f83d514c61cf43f784d102d2288c0b1818f0a3a2b7475382a50c452b7618d82891cf2092c3124ad5891e05340868add1bc6303c5d885df0bc637a42048d9e8f572ccc3b98f25087e1eac3e683f515aa2cbc79241538546054a599c3f5095e39e23d2c53f0f492cc629f80730d721e963cb87850eb213443d2467f8a7e19fc7714b2f88be31ba0a9c12702a60a2a3d5c7730f9a01c401886b90f2e1e14597853f0f552cbe1fa8dae94fb1ae445c499d89ee116c1ea47cd87ea397c5a08772828b0a840e18491028a061c0b1477387ea1d860588e52880b1f341db85ed0c450fd64ce840508360fd43b987610efe1e8c52fcd970bc636b24cec40508360fd43b987610efe1e8c4ce80b11b4e2e646334405933a10141fa8a7d14be2cbc258801d1e4a178c22f8c76965f101472e4a5f94fa2e6452f4a7d880a2fe252fc405190a267653e83f5080a00c400e84b114be26746d44ab98bc6) (ReplayFast.packedGroup 6 0xa3c0af875882a7056c4d440e181c2054c1c78b8f117212bc0378031036a39f21c7c4551049054e3d380e181c2054c5c7812b117212bc0218031078601dc617838f1cf10f0e00780291a01054e021845502a6019c035800f004e2fba0a9c4a308aa054c03b8c8d17de12bc64584270f9a1d6a0a9c043091e003c01485eb117223b437587370d720f0c0a98c8c8947115464443c380462e1a1c7c67507ae06c622983d081c303840d880e1071e1ae43cb8c8307ea396472a8e53095e257424b85f318490e3e0188c82836712c402641b180de320a070c1b104be053403c826308b22d2407041b1836606c41c784551bf6135416083c30ced0e3e0d881b31c26177c70a41b1836606c439d427d8bc63b820d9c76b071e09f422a81b3095e1afc3c887e10cc10e3e3b5845504fa178c64483f51ced09f622a827c828b00c403786130e661bcc25681e5028909f6229868f1e3a183c13e8265071e0dcc5a941b78a660f9a0acc541094605647bb41b39c520fd463d41a595ee37da0a2c3e7034a051414641b189aa00dc0d981b50e6a24a40d881b71e290b1603b85d8836300dc16281b10369203e62885e718351afe22989a70929072e03581cb0d7d115603c84548cc337f46fb85410cc11f5e2f08de68f5317942f08e748f4f395c2ef8e508247083410781228f47147c31f425f85be097c11a47938416083c0b047738bc237d235fc01b0d7d1dae56a8dee836700dc0d986b48ed32e3c3d2460180e218023b2cd030bbe33f238cc71904a11d8614080fc85930b243df475f8bbe387237aced90bbe3b420d9c4d50dea1e540d941b589aa0b043098f770de61ccc0b481b5125105660ac816a8e9f2f8c4c78cac8e9b17242eb8501162d1d260f287268e8b179c39dc5e31ce91cae2f185e71bcd1bde2ef8e628d5f177c6f4462d80562cc2312c8731be518463b4828a8c031ae409541278ed2049a2fac5d10ab117560f281c08b7b3b442f18e188adf14fc44d87a289431c243998c5a88a301c445e442f883a230a20cc6b91eee1e143d44409883212bc5a386a8864f0e4c2e8839b064e1842202c4270769100e08080d687ff37ac2f38e3a839f1d9c3c281ce836706cc16243c380de00c40f283c30c250fd62a0831b07cf01bc01881e5182e184a1e1c6f302d10ee600b88ec876701c4638404d803a013219ac45f19590cce2f18e5c863b006c3b542ff8a861002178c5e71da9073e20d807311b1072e0e08159051d012e184804a835f00b455b41ad80e2321a0c5c45f04c6182a06bc1ad03ee035c49a85ad144904a62ef8db281df106c039883e808702c402180ef0252040467b40ef8162010c0778da6827f00cc4ae40ef816203bc09f81070086355a09fc0b1027e010c717413f808602c4728813f00861d8209fc129027e042400e8043016206bc46e818b00de218a0c5c109035e12c400e80b10086062c0e5872b039e00ac1518bbb048208cc15d82e10f7e395c164c72d0e4a1f4a0e7c01d11ba010c4ec41cb80862eda0c5c04316fd04fe094801d027e01cc20d818b021206be0218772831712c429f8248827f02c40218e4c8253010c07780b11aad035e49a81ad01ae07da061c4fb0d35010e021800b001a04a4061813f1e0e041c667413f818603bc094804318ea34f2061c04301de04a446d80c30016003409f8f07020e34445498af70ded04fe0778043025204fc664810313bd04fe02180ef0252236c061800d15ee04fc0818b671506176209fc04301de04a40068ab30bb22ba2094c04301de04a409f8d47020e36fa09fc129003a010c077813f020e2afc2588f25087e0ee433f8e94827f04a400e804301de04fc2588f25087e062c33f8d84831703bc0218129077204fe6b7810b10a904a600e804301de00340948107027e0bc456484b11b823c942ec845f1b721144634413f8252041c00e8043027e12c41d9818b1e4a114c749418b827e12c4094801d1e4a114c08384b1003a3c941d9810f0086116c22f8c9500de29f4019802b1c062f345228a25035a177c74c413f8252041c084801d008603bc09f818b1d2201cc20d883f0bbe13ec750418b80862cd445a41298252010c07788468253007402180ef0252364425c813f076616f46c1413f95c6042c3c94129803a04a42588f2508a60ecc0778d588253007402180ef168204a4039841b107e356c2ef810b09e235ca094cd6902163602021c0ef008628f402180ef031612c409588bb0e6e1f2c0d782a30f7e188c15d8645025204fc09480ef0086062c25881af054622ec3e5812b0e6e188c3df864505763b9c6af82a51b6504fe6c782a50c5a379a094c18b02561cdc0d787bf05460a341ab88bb0f9627d4258801d0dd604a42b78335008619cc0e5841b11860c74036874d027e073a0e5c2ff031622ec3e584b1035e0a8c311864502561cdc3df82bb003a3c9402181cb054a0b246f342ff831622ec3e584b1035e0a8c311812b0e6e18b43df42c985463b9c2298dda854b13ec31f41cb835e062c45d87cb02561cdc3df84b1003a0aec792804301de072c2298dd683970a8c4fa86730962188c3228ee708a636243d38d86835f010c6d8418b803a010c07783c311ce247425c82a31682203c3af82a512a20d5c3b387630dd61cec09481270fa6188c31285e306660bfc33982c90e921d12021c1af0086))))) (q (q (q (ReplayFast.packedGroup 6 0x12c457f408b800a2c3c15d802101260aa40338aff0116034400d8a4b00ee2c7c58c8ac315ee2c22045c067041a0844000803114ca27dc5b88b0914962b0c20e853f08021b3c04540d18f921e4a049c04315fd001615d80f715f204e40028093155a04f45468021020a0834108820b15fe2c4c0b087d5001e2914033825904ee05940188a6516e203440648a2710090596082821104161e4c37886cd1e461afc05f8a6482c3178c5724093800a03dc57c8093151a04f61518b1e8127042409c8021032e051c0a084c3163e3c5c0908375027a077c5b8808d0126081402f80e3048e3d5a09ec02107320d3c1b78ae50bc62c4a090c141028e083c108820b0ffa05fc04683590ce20d4c3754005857603dc57c8121151a083c106820b05161cd4386813d165205945568675158600140b04165841a082c22480671586058618d81b8827b0aec07b8af902422a3401081050272083c108820b027a2ab40cb814110b61ffc22480c7011a05ec558807a827b0a2c39a870d0e5e3d0c107820d041619d40b28ac3000a13440b0413981ee2be415d82a102722a34090c20f041a184437781208273041415080f715f2083410582bb158604f409c84a90a6606f437b81ba837b1c24398828a827b03dc57c8ac3020a0a84107820d04160aec09e884d0dee256c14587350e1a05860dd8533095504f65618105021e0aec09e834b095214cc2bb86dd02c20dd44ad85a304063d7403b844882c3083c1068211041600f43fe86f716e202340dd8a650c6a1c1c0188f4302c103de37282b315861b94010810b05760bb418a80f7094e17cc0a4814709a214cc1a286dd032e2dc4556822514c903de37281ff05da0dac15d84c3163e03dc5298359126e1baa07bcaff05da0c540858ac30dee0084107820d041614cc0de87070e0a3d0c36586bf14ca1bfc07b81410de6065c7818aac81ef130410782090422082c1a2813706521ff407b85508de70bb418a802102161bca37fc10b15861bdc57f820b041a0bb418a81bd0e0a1b2c35f8a650042292c51c801b0de705040cb83e715591afe010820d04222dc40078a4b00f2006c04586bf161107fe17680210216256c0ff8a53094e2dc45348a39032e0502375c20d04161bac09b88871132187444b46eb841e082c433885a8dcb2a3437582a10de61b94384810b041e08341058ac30dee06ec2998a530be6256c0ba884d06963d82379c6ef0dfd1bae085820d04160bb418a8ac30dee06e438286e30de63d8c2bb86ea8def01ac0378a4b16e22992379ca8d02161bcc4ad81ff094e2dc42568a4b0032048a379ca8d0216083c106820b109a05d425384ad02461bbe00e8afe8dd715f42f94661860a198235fc41d15fd18d65468aad089228d2180c3010c69049e25982a3024e1efa354c26116710fce010819707e519d614586ef02c119c60a081470afa077a330c5251379175603785d48c1b1834330853f0a823ac2330cebb0a863ab2306cdcf1b8e14f46e245f3821612a204cc099001d17ae16c864282d3135478a81688a0f141c7048e0d09663382283c50713de339a283c4b90962386a281c5030a0214841e8400b844e002c14d44fd8b02077a142c28501f513de2b8851f0b3a0eaa26ec3d109f9128e036841d0801117677c8f7308290fd63b98dee879f12bc22e43c39e4618321c7c01b0ed90dbe543836e835f00540d74335873e141a12fc10509b9038e01480e2834b085c10a81431511062e29783ce81c303842f0815b01c239744b587910efe2cdc738415b81c21784021815b0022006c0078077185505760378c8882b703840ad806715ae234a0adc043001e3c5c01380e119fa30ac258806b11a505162f48df481c3038400b81a5028a2f0c57b8bc4828b0384008815b028a010c007815d03163b940d2825f03ca000c1208a450466096415d87270efa1e3c59b86a91cf1097e6468af7191506960708011002e05140ad815d0086003c0c581a51dca000c5de8c851616090452281e50466096415d83730e4e177c3978e6305160b441508b510fa9069672e8e7115ee39ca0c5c96f00f505760a280e10022010c0ad800f002e006c00189f700ee2e0c5f78241148a07941198259057630bc39384af0f1e1afa0adc15b02ba038400b801d0086337c5d982a900ee37c40d28df882b7178c6fa815d01c20044021800f00ee01d415e80e1003a010c72e8c8919fa14fc56b815a82bb038400d8c2b0bc6304a0adc1e50022000c24b878f0f221e5c7a187090e6e3c0c0dd828b030e070c1508140828b05147268e5315ee39520a9c01b18490516070801b028a01dc612414580860384008800e81c303840a98145118e056c3b48c8a828b05140acc6f71cb905160ad8159190a2e3c45c812b19f20e3c0a2415b92de0f0a0acc15907ea39920accc8507860a1c195848f0476053402184f704be080c0ad815900ce01ac0078027184d056e3a78335007a0f4459f8487031505662a0831b02b224340ad815d127d12866fd85df1be90f0e5d183c30f8a12bc6fc43c3806e157c25785e31ce50e3e18a848f036b1a3c338866b0aea155c2e2845b11e9057e1a1832282a71e9c0a98b8f0f2e057c3548e5482a71dac0af81530636396464182630d1e1eba0afc0e11c99054e29f807302a61a7435884a10c25054e29f807302a6070438487310f22) (q (ReplayFast.packedGroup 6 0x2c045958ac500360c6c1f3811314cd0a0e04388a08447009c04b41a980762aba0bdc01902f5069603e8b7a807700ec08383f704460b54573417b8c261c2c7884097843208544568097015500ee01d8afa816f0e6c1c9855502f500ee0d2803b0e2e04241098217016e05f41708358816f00ec08482870742084c1c98217016e05fa0d2c03b0212084c10b817f09ea0c32089c07914d9036e02380ae816f05f427a82e4807700ec05b81a90506382a01dc0b701620c9c0d480b7050e084c10b811302fe05f426882bb05c218e414280db00220b341d0839b0ba20e941c98a8b0076069206dc0b7064e044c0d48213042e05f417080da834b0a44539893881b717a40d280db15110a467bb86b50a661cd4148803e864f06a405b8af10507084c10b82e1016205f20d4c0b7077602c42eb85c90426085c4f940b7816e040416640db907212b41508213042e05f40bf82bb09a221da05bc287016e2a6406d80431529036e1ce80db1ea9045e0158f768227084c10b817d0b9e05fa05bcac50ba2175c2648283050e084c1cd8393042e0c9c1518b55016e044c08f886103520c8c43840b7854617442eb84c9050e08541cd8393042e0dbc4288117016e14cc0bd40b7842a084c4478219101217242e888cb092e29cc2ab879707061ae405b8a7a86df12c45a14327850e0e6c1d082b90ba2175c2648327096212cc5a143278426085445488eb035606a4786428385062d2a166c5d70ba2131410a82170052050a141c28301b60dba142c5c9064d0a0e1668aec8447084c10b822280eb2d8454d8afd1675011e1cd839300ea0c8c023839b0ba209fc347893c81b7084c10b840309f605fa03ac0db008e3cbc13f4047808e036c1cd83a501b201d412b404781b62a1c02383f7050a1d341d48047043a036c11982bb021621e452e8a870bae0a0c40543a981b6011c1fb8aae850b036c02383f7050a246455e4285808e21e406d83f7050a175c2e485050bb6118454383a908021794521440190f210042f28aa8880310040c4880314cd100626984d716d10ea651d8a7116ae2a645a5818909aa200a142c04710f2175c2e880db07ee172428284cf0675011e023828486df2da42ef8b6486b32d5c2ef8b4e808f0c340238b05155e1c5c0cd430d8bca2c92023c3a1072605341738afb164a00340048a5d01b62a1c16080470466086c41c828389a22a3c3e78a36808f036c5438a5d008e2c14160800d00122a1c2eb83a1042e08d41ea82330c0a086c41c865305062a3c0c48a36850721b4435862910dd011e0a685d70b92086410985db077611842828047050611045b182c109ae16e2141c5d7029a17241dd8505050610e457040478bae05342e483bb0a0a00340048219042e28bc53f82c109ae21ac41887cf008e295c496821b10710b562f38af481b7036c55a422385b605f206dc39b074a095c111807501b5088e1cd83a504ae2bbc10e839303de0e6c1d28257004e0b5410b821900be003458588790bae176c2e88223099e2c5c30c829b053a182455584a916022c445628b2115ee2c6a16ac39b04fe17441c983230d0619ac3478b250bbe2c52166c5e316c9036e10c821308be036a0cdc5c90ba2066a142c39b074a2bbc12b428383ca084c42f88fa8337155c0cd427f8b9217442ad820c814b029479b427787360e9404b8256848f007400d8a46812f025c05281bc841b2ddc01f41ff8bae08542e88217098a050a0dec043001d036610c821304c603620cdc39b072605ee191803e82ef1b0c3254171827a068a0b6c52b0305059652985f30a3e169428241618a0a202a09fc25d04620a0c305413d8a4a14ac25341398c7a17ac291830c8267147c2bd83aa824b01dc2ad412386ea06041004121861604d40d140a7826e029a07bc3730d91038e24280e3073203ea071c09f09f9022e1ba85a30aee080c1d4808a8183122c142409d8e0a1b8c091409382da003a045c177001d00160118b1f000a2c3c04584af15fd022e58f808b155a024c16d8b2301c6027415080c105662a32060c20f041a049437487cb0181038e0458aad000a0834108820b01c6065c0b8819b100a02fc40e40e3800a083c106821100c21fec400852701a315f4262409d81162ab404982db1646001404e40bf8afa132204ec10705aa0b3416d820d0412082c07b832d13c6027405f819702e2132c44740bf841e0834105884d02f60dfc42988590c52194442b409d8bba0a72049cb1f01162ab415d8af901a22a340808197017e0a8404981211e2d024e0458aad05762c7c57c800501a22a340cb8101017e0a840a0809d028e15f40498ae506ea038c03085270989038e10480e314963c5c57f8b19018e006c09f8a6481ef09fc140822681c724ec373409d860611dc04e80e2817f022c55682bb163e2be40028b0f01a22a340cb809315ca0a2c39a8795092a125c26880be81831f4c58940bf820205fc15d8af905161cbc368820f041a084410580f70282050c3fd8133018e019c5328033017e030412c843f161a183a07bc0f70a662b0c2a08b290cde160c1a9868281ef0d1479940d1841e0834068409381162ab4170809281a31efc15187350dd20492049cb230bbe2c4a045c005161e083c15d808b151a024c000803715ca2c7c09384b315f2048c16c86e316461e3450a40938f261bb437186ef0246) (ReplayFast.packedGroup 6 0x279c2b1832f008b011433d437d8232065401e83f8864b158c2e185870b021a7c7c2867b0cb227a404b85af139e243c192843c86df0cb42408581068a0d4c4f3834b12ee0224284852f0a5a149c290887513ca274c4ed82f7023215a41ac812c86db15644ee43598e823d144fd812f0fa2064425e84d5080d0c361a280d913b6038c196835313ce1a7c1a78957069625dc19785870b8616842d1859f13d2243c4e7820b06d20c344e9856906b227941ae893305ea09ac29a8f5308d63d1441d82ad03c2016408c887486b3038c1a2835313ce1a7c1a78957069625dc19782f90c5227143ec87db0f661acc235826b107624cc02d81e0864f1604240852701120e5c1868326867b158c33d85b30a890c9e26784c5064e194a196c4810b020d141a989e7069625dc1cb861d0c4227944e985290ca60c3404484cf098a0c9e098805389da12aa01dc34506960cbc1a7895713920d4c4f3803d007620ec029805b044d00ee2ff826d0075087e01e805d00b224cc41d826b08e200ea071c34501c500ee043803a81c7142c4e9851110ea04dc2be8509099d01161a2865913d20d3c4ab85630d3e14cc1cb85af121e082c2d589cf0b4e276c2e185870d2a194c4f2850f064a087c1fd804501c620ec05d846b088d0c96105807d013e20ec13680bb08d626e2188c137099d0c362c084810112133c26281d30a9e10d2180c4790d810b561a0836d01090b367558eaf136a19cc50b89630bfa27e201bc373006d0b161608cee8573169c30342918eae1fb2142c8d51c1d0a0e29384a684ff113c044427788e215b4074867d1f0a1b62091c123040909a61bf837d09ea080a123ce2d1c960c6c6d24223879e39042598cf4843310c472342178232065210acd1b0cbe34b2109c399073e0ae2106c08f00bd082600c81c5059907fe03c807717e5015617084fb07aa0f4c11a8233001e015458b852d0c0a19020bfc101032e05fa0f6c243048a02120f4c47b090e3c720e6c29f053622041a0808480970e542798082806f00dc02540f7806e03da099c0370265071e01b845c835300dc27b41a5806e0c020cdc0370895063601b865c82cb00dc2fd415b806e0b120a7c0370bb1049601b8ade81b700dc5a840d9806e0cf205ec0370d8902de01b8550812f00dc7b94089806e0eaa042c0370659020e01b83d50b3e3c3c253888d0cb5018617082330c7e0c440f64047802e2552022c079017900fe35c8771079500ee38c80ec806f00ec01b8b0104ee176c2e8843d00ee0694456403b8bb617442198037960200dc00d8017007600fc5168a8701b100fe10c821501b500ee01b801b0022086410a803b096a049201dc03f016e00dc00e803b008a2a1201dc0370022010c0ff403783520e6c1d2808300fa00ec01b81e504ae011a022c1a91526056c54e40378076020c01f8037010a29bc4728009095a01a40d480310d721d9c10c8217076e0f5c0308044810b00dc0d4803b0062020c03483a1042a0e6c1d28393042e27f435c80430f2e02140048089029e050c54284b1092902260d484d109a61eac565408580d206a4018839307360e841d289fd0822104c299808509a62baa042c39307360e841d28f7713f900ee5628083007e00dc0d482190426082410a83a50726085c0428009001a01e4514808914ea056c5358097029e050c01d8a5704ca07144048851111e2314453818d031207a4211842504d207320a7c5d70ba2131201dc1a90076175c2e48213042a085c0a18a57038a2144447814f02a222bc46482d90a01025e10a8217095a28740a18a56811300ec05b8555081a02242aa84531e5e0592044c4530ab9021601f803714de02140558a74810b00dc2088453006e06a404284d3015629c2042c037082614cc041806b03522c1401c8f768107293401b807716f6025a03ac2a10165011e0238084806f00dc56240478432084c10a80471116020c40c40478432084c10a8089010e201201bc047048e01ac01b819b00ea10745908afd151d01d62eb85d1099e01ac10c821515362d8403a81c509720a0c404419b838e085410b887900522c0c0cd41c7806e091c03584ad063a241c20e8b5e81b329242f18a4e806f06a401b8ae7038e03640d4802d146e00240e38219042e01844b78b6a838f06a4018802d006e29845438a2e824b00740e3403f960200fc2e485d1149a08340928222848f086410a80db149900fe01f827e836f150c1f3403f807e02ae03c8b3c807f2b14580801b015606a41cd83930652299c0db803e810b0864109821511c6220c0428810838f21e452340ab81560c5401f81c70b9217440928a730a6606a41d0839b074a0e4c2ad8b0100f22b145268a6700360b340e288791521071e05588791602088c18a80ab050a3ba41488ae705b217242e8803f0ab6091c0e38acf1759071e18a82851dd20b642e485d1007e156c17682a114e614cc0d483a107360e941c98a91149a07140e3838314ce0b3601881e513fd071e0d4803b0bae17242828b05067600e425681c68523088c1238315007e17242e8855b062a00fc53981a9006e1ac43848315007e29cc29981a907420e6c1d283930822114c22c8c631522293453381c503ca06ea142c03f0b9217d2089c3c30d6102ae10c821504fe044c526807716f602aa089c39b07260c9457d827f007e14cc0d482190426))) (q (ReplayFast.packedGroup 6 0x106197834506a6279c108803b138611d41a78957008a021c4e48581069625dc31080a3021e02e4071808100fe01f4136838d055a0aac177858108ea0a3c21e8735012e1ad402080ea817315a434f87410e7a04bc3d987eb017212f2051c345069e255c02280871392160403e81da812711e47a74045868a00ec4e18475069e255c136821106a6279c34f834b12ee0cbc02286d90db61b7c4d18f851e9a03b4051809313a615a431081dd0e4219ec2ff85870cae27242c080bf139e11e404480e910ea14c44f282f90bda1932074c11901d102fe2c385910b32165c2c589db121e27a44ee82690ab1028e1cb832f0a12143428d89db10ea068c0ba81731342243c1778361071502560a88192812715f407680450db6298c36c8f4b13460d1401d89c308ea0d3c4ab826d04220d4c4f3869f069625dc197838d03b602fc390858704a217fc4e480950146024c17280890b0e059423c89cf0b22162c10fc9db081e277205fc57d01da076c02286db14c61b5c5a686df068a00ec4e1834f12ae09b4108835313ce1a7c1a58977065e0e342d885630ada27744e480950146024c1c5821f05ca0c0414e89cf017e123c24d89db077a0b0a186c03d0092069c43a42c3872e0e3426c84db0c4e0b0c0a682e713410b962e1852b0a3e21d44ed8049032605440a68203121d087e1a2834b12ee03b42be81db06a6279c2b689c9012a028c049856313ba011436d8a630076270c1c6849f043e21d40248193029a02fc2e1851f0406276c0a8890e843f127c2be852b098d024e17782f705f2268443a89e501260cda0bcc56d139103a623a80e881db01141a2803b138611d41a7895704da0d4c4f3834b12ee0cbc08781d701c6274c09b88750a3603a617b8a1a81c71b643cc8f85134611d4108869f0a2615a431084bd0e4202e633d848f0b0e195c29c836c808b0d1401d89c308ea0d3c4ab826d06a6279c076804910ea02e40e98137043e274c02289c881730d141a5897706a6279c0bc89e505f200ec4e1851908ea0d3c4ab826d01da012443a803d01d202d41cb832f071a069c2e1852b13a615a407189c308ea02ec05c8535139e25b415fc60513d1087e2c08345069625dc1a989e702f2279430e82f90076270c28c8475069e255c13680ed009221d407482110d3e0e3408781d3026e274c2b48097043e161c3d987030fb21e6432683e3097d087e60880b5011208140cc890f03ca302204bc0b5012d05e61a2803b138611d41a7895704da03b40248875007a03a405a835313ce0e344a181d303ae04dc4e98045139210f404bc5c508f208144e780bb121d01162ff83ad188d00ee1a7834512ae0d4c4f3832f071a01144e485ff012e16ec01d85c508f612244e7883b04da021c4e686d901d2045605a80bb01c7081448740a7872e05e201dc345012e038c4ed80450b7600ec284835313ce0d3c4ab89c90bfe0e6410b85a50b3a169c4e789dd13d219b41fe86591d9e045407f8c4f010e20ea04bc34506a6279c1a78957008a27242ff856d069625dc1978097014e273c23d82bf0112085c2be803d043e274c43a81dd05ee046449187ea857f0cbc297852d0a4e148443a89e513a6276c17b81190c3a0d641564217868a0d4c4f3834f12ae27242ff834b12ee0e5c1cc808903b2075c2be80ff034e274c41d8875010e046460040a7812e0d141a989e7069e255c02289c90bfe15b434f834b12ee0e5c232803b014e085c0ee85f713a627942938654854f04dc43a421788ca1fb43f789a30f6616442cc85970b16276c48789e913ba14842bb8089161a122405a883b04da021c07440a7868a0e5c1cc8211041e20ec43a848901fe14bc0e981a6812f0d141a989e7008a27242b6834f0d3e161c10b87ef012e276c2d285a9014d085e2e1834506a6279c1a78957008a27242ff856d069625dc1cb85f70caa2792096c65913b9025e2c389e70ada1a7c7c2809713ba168c2cf890f139e082c2328702812f279c34f856d0fde025c4f487e50fe63e142e1858712ae17fc299866d0cb22df43818465139e16b448783690d12189c3188629134224ac4f240978b86161c2e285c1012e16bc053c9cf121e119455d4045868a0d4c4f3869f069e255c1a58977065e1604240832d06de161c2e1830d13ba158c022832713a604b419286fb014e276c24882a70cb227a404b85af139e243c105870306ba11ac499883b05ea078401e8059042e21d2153c4810b020cf41fd8432814f01141a2835313ce0dbc18689dd0ac60cb434f834f12ae0d2c4bb832f0b52169c48789e904160da432c835d0cf624cc05387f0825b01141a2835313ce0dbc18689dd0ac6170c2c3832d072e0cbc07189db0b52169c48789e906d2196433d87e50fe60c5a053c2f504d61aca022c36f0b020d141cb89e5008a1454287851d13a6276c43a80a709de04dc4664045868a27941a2812d13a60d4c4f3836f061a27742b185c3065a12042c0832f1e6a0fbc01e831110ea0a9c3f58044854f0d141a5897705f2170c1cb838d1e9a298c3248193032a189c0a6810f098e0bb427582e713b618bc4d0412d868a0d2c4bb82f906a6279c1b7830d13ba170c1968481069e255c1cb832f071a0c943e886fb0e3e1924313837d10ea0dfc3f5873d025a0a9c087828705fa069c499803d04d608e411482bf05ca26821bfc34506a6) (q (ReplayFast.packedGroup 6 0x6041ad863e80c313d40308a40813b28fc0a14083810612aa04bc5550951025603585f90c25024e3478608811b0dec34c408b87221a62040c2750be23bfa02cc397073214bc02c8f2b01fe069c07e810100ff00947724057841611ac05d859903e9013e18c866705b20caa024c57909020222022c345100d010629883130ca500ee3198a58800b0d4c1a5834f068a25dc4f389570076270c020883b008a274c02480050bfe27242c08485087900161a2834b12ee0d4c4f3834f12ae00ec4e18041107601144e980490ad2144c34f832f07320e340ee87eb0fde1fc47c286d5009e160424281e101f6001402b89cf08ce1ecc2c38599121e076c06384490405015e06780cd12da243c1b282670d6607ac17a887500ae24ca002c03d0416083c1c38389000a243c43a89a10196015c4b68933045608e2027c9e713a607743f687570fd61d443f789571386012431085690a261a7c4e4846d075a10a425f84bb021e013c5bc87b2809f14dc4ee857703b5012603e809f139217fc0fd829103b901161a28041107600ec4e1834f12ae0d4c4f3834b12ee15f4022804f0712099c4b68049013e074c4e485ff08da01fc48780810b32166c15f89ce810315b434f87b30fde17dc4f28529099d01fe1a2803b1386010441d8049013e2724236835313ce0d3c4ab85ff0ada013c133896d0712011434f832f071a022c06587b3040a2c343f785a313d204b433e4049868a0d3c4ab804f04ce25b41c28389008a15f4020883b0076270c1a989e70d3e0e641c68049019e21d44e78467014601fc48780cb01f603e424280e31392298c35e407f871a0d142be804110760d3c4ab804f04ce25b406789cf014609ac4998381071201141a989e7069625dc1cc807f13b6147c04080fb01fe0324028800f026212742644081872e121404989c90fee1fbc2b685ff0bee279432980a70c4e1a344f4407f871a0d142be804110760d3c4ab804f04ce25b406789cf014600ec4e18467009221d41c28381071201141a989e70d3e0d2c4bb8397073205441de807f0fde02042e98485139215b42ff87010bee2d344f2827109bd02060a880fb01fe02d401e81fd02960252027c57d068a010441d8399071a013c2c380810146273c23f825b0112033428f80968103013c2da85b1068a010441d834f12ae0d4c4f3832f00fa027c4e485ff01021e2421583fb0116243c2ca858f043d022e1a280411076027c2c3834f071a081405680f1019a085c4e7851f0b22276a027c045095a0d14020883b0076270c1a989e70d3e0d3c4ab81c3065e013c03e809f03a627242b685ff08da022c04087890f6610ac2168aa515b601cc1d7809d037102064e485ff0101022e2ff856d0d3e082c3d980818e52093a027c0450afa0d14020883b0076270c1a989e7069625dc0248875009e243c05c808c809f0e641a2804110760d2c4bb835313ce00ec4e1857d008a012443a808101fe03ec17b820f0d3e0cbc06680c70196273c4b68467009e27ec531838b0e360d7c2b189a101162772027c3450076270c020883b07320d2c4bb835313ce15f4022804910ea020407f803d05ee013c0ca408185ee083c34f832f07320e342318485012602044e4808d0ada243c2df8f8101c603e4065896d06be0d9c4d080bf13d1038e2e2803d01e6064c0a68206811b082c34f832f07320bdc1c5836906c20d944f489a112da033c4e78467017e03fc01e808c817f0e5c2e285d3090a27242b680e30a762792046c467041612b434f832f073203ec04680b513b602540a883bd0df2298c3c58985169a1c6c22281f909b615b42b740b9841601142be8345008220ec01d89c306a6279c1a58977065e0e644fd809301fe00f4024887505ee025404689da809315f402440938d3e118c24281790f65023628f8089035216942d389dd139e27a42b184670a69020634f8463090a05e4369407f93f60644027c10f03b501162be8345008220ec01d89c3072e1424286851b13b621d409b816f034e013c007808d03b501061a2803b13860d3c4ab804500fa021c4e485810082144c28d89d310ea012609b81da80830d141a78957008a021c4e4858100fa01042e2843c80830e5c1a2803b138601044e98049071a0d2c4bb835313ce011403e834f12ae021c4e480b90b0209b4049807f139e279430e81150101012602480e90a5621d2040c2f908ea03ac36d8f4d0392271203fc38d068a0d3c1a9834b12ee00ec4e1804500fa255c03f8081010e27242c0804113a6279c05c8093139e09b405f811508ea0e5c29480e901d61b5c36d878b0e9603b44ed83bd088a09241f240ed871a0d14197834f06a60d2c4bb803b1386011403e8957010e27242c0804113a6279c05c8093139e09b408a8475072e14a407480eb0dbe084434f80a713d2296431b89a105de0d8c1c540e980920a9c18640bf88ea084434f85630e4216fc3ba8f81017e038c4f283970ca9038e34f87b30fde1f64197838d05f218744e286d30cf6189c34386570d3227a205fc9d308ea14ac28f887513b60bdc0248193077a055448383e4812711d410889e70d3e11e4044852b0a52147c43a89e513b6187404989dd0ac61ecc3ec862b080d02e62c085870146273c23c80890a3e276c2c4809313b9028e2c385910b32162c4ed890f13ba076c207813b1455025e4ed8595121d) (ReplayFast.packedGroup 6 0x3160218da5049e178c128826d03ca01bc058810b04ce093c018810504b60a8c02180c5051a1cbc39a872d1e861c3435a87250372047408887d30c46058c781864509a20aec31f8e48818b0454058810b04ce010c18d80c5022a0944136806f006202c40858267020a096c15180430f7e1f1c397801503c209646f68a451771031616082bb1c962a9c72440b1849e178c0b382670206096c08380f3018a09441368043016200347028d4d1b32053c0378e070a7e06ec7068b1d0f1e1e441358f430e1210fc4d3816a83770314021816704ce366407980b11c0a00340a78e0704a209b408387691a99059e2f180c5008638346cc8043018a02c4702800d029e381c079825104da14fc3d285df0e1e1cdc70781670baa0a346a682a304ed059e18a831b036a3842079c0c5008609c2062c0430376059c08a80f31c82099c08380431aaa099c128826d008600c46d281e508a60a440628259046a0aec16c8e4909aa20d43ac40c583ca01bc01880c50da21df434040f3853204540b381bb08a60944136829100e2010c72080311b4a079429f80f31c9209fc12687ad02ad09fe18a831b036a392a124c5df1af906ee21f81678506059c14c416b806207940b181110375059e021811507aa0924268829102d6099c0818da504b61d640b3878e82d70944136811504920a4403883d509a200c4021829f0f221c246d281e50a7e03cc0b581c11c9209fc7254167822a0f441ea852109a20f5c128826d00620534021816717720fac1208b4515e6254c119429f89a2010c3ac8da485330454021800d1aaa015414ac5df1c910a460218e3e8507010c72042778202096a128c043016238f4128804304ed09fe18a81b484ef25bc6f642718bc63822136c043190109ae4258b1c84d303341194267808638b212dc04319e909462f1824f8086390a126c53f07c109261e8800d07aa105406c84108473178c72141b18a9202220d6c42707e1027e6f9896f1cd239046438e670086177c736809f1ab606c472d841b035a08e421f877d1ef106c60d8815b07ae30a46d5801b084e0a4a11ccdf312de321c7208e690086399c2ef8e6d013e356c20d81ad087e3de43bd8eef047106b61e881ad07a908e66f987b5177e0904522823304b20aec0f08daa835b3904734841b12de06b464380431cce177c736809f1ab600c43dc89b5079a181c31c8233048204b43c3412389f624d40bf81970b5a048a0cdc19b053d08ae1ba8a50844709b4043827684433034610831b1865087e2d28a96841f0d5c107403f860600fa09cc2d90271086603982fe80ab100c02a4191820606420d1c103034506be084804a8093149c024405b8912016c3b041458bc205120b3c1890d8e3d0c0d787df02cd085e5e78c9901ca30fa107c289058d082605d80a0840f11f430742058a42122404442038b4a0ae20fec1c9096612e474041fb8bc63072050c0870bfa02820fcc691011106a638982d9035107de2ce85050b96156a0fac2df05a202120f5c555081907860378748830708140c141dd8446086473541c99a1a344c2578d06838f042416b81a9053506f635581a983363ba20d2cb9d00622e220cdc341110208b40cd41a385621f020bdc06b02f50556339815483370c24042419588b609fa0c9c009029d0646159829c825f13ec3d5412d825a064c097801700362e0c03b8bbd177e2ea457b8bc2825b005c0968bc082f305bc0c8412d802e177c5e3812f001a005c0bc812c8327005c5e24191941e0acc0b4829d05363cc41b583450bba00fc113823104a63d6a0bcc4f107a60a0c58b417386b613fa0b7c2b30e3905a6159824c82ab0794489415184c21ebc1bb823482970adc042413b97be177c5ee412f802206f2096c5e11775046600b801d1725033e4f180a98f720212027c04f003a006c00b8b80809f013c5ca801317f5013e00c8015170900fe175823d0109002e3428a0f06f6046418a860504c6097404282d5063e0d0c3ea800b05b20a5402782d7045e254c34c84ab044e0f542e085c3002200240148027038e00fa005c11906f6283c12e808506860d1c16a87d5068a0c7c1318605062a1a1414386ab00160a6c00680b1008602a4067860d047610dc09783d509a204b472580430cc611bc16687e312360ec45ea84510f6d04b6762846f1d6d002e507811904ba0b541bd808506860884005403f807e11440ac40ad8bbe397201fc12f007e39fc2ef8e76807f02b433187e30f2a00fc7208e471aaa115c67a403f8f2a00fc096843116b904b64858c290fce33ea056c60d007e15042a18e5a807f36ac0568d3b007e1d5466a84b31bb104661bd8a0f04ba0214157811906f6283c12e8085055e181414c895307aa04b209bc069041104c62f28e6c825f394c7268e4f1b4e395457b8e3c825b0a7408ac0b10229046630282ed0d1e278c3bc86910162140c1ea8115808638f207ec5d31e9103ce160816881e3168c512403f8072134c01f86b911560ff478d40ed89e2020a075c077033503a61a081a480b3122402c40e38a521e8a067c411082a120c2b9860706321a543338558819b0b4416f80da81970a0407c40c78d1e3c745798617090502fe2c0814281730b840fb8a25030902d659c82dd06f205f2056c0ad07ba26fa056c7dd1ba1029e032805f09120fba051c60b011a181a04fc4fb05c2)))) (q (q (ReplayFast.packedGroup 6 0x103202cce41000a114c02e8411081a01dc2a7854907a21eac29084f100b2121c051405d8f56114c1e884eb09c205940a684551502001424080d9009210f42f9857f048e392c7228c810656391c0aa8da480b3022421e859d0819001622983d10f5614845a0800500b2025c79681ea80b3114c1e88a9f0f5613440ad8b41000a01641e883d700ba0434043811d0eba02662ef8bfe810f021c0ee8cf500361d6a043c75d0103177c721405d9cda020402e8e488103300c3ae8c4880bb006c1da87631e121d743bb8d3880b3114c1e887ab0a4213440a7806707ae056c5a0800508aa105c20685330aa6153410281db01120fac0f4804f0c9e016461581e10bbe312452a8c5080b30164213805d01022f5c2ef8bda8103109c72485df022e327a02ecbd51d6e371c75c8c9d1d66345c0e2864701ca203202cc05900ba02041db87631e12124c37a40819d6a21fc650405d842a017475a84b31d850176258892480b32f645f3808f17d90016229805908aa10441e8840d0a9a154c3d585210112121c30386930c1600140f581e90a022b6402e807707d613441eb853300ce021c040816a811f006c52a40818102006c52a8624810f0f441eb880f1cf2391c6fc8c8d003600cc0d6405d84ba22140a5405983263e340438059000a114c0c987ab00ba22c405f809c810f016422983d107aa139c79a405988a6064c0ad83d10f561484240805d012e01640448581018e050c0cb850080b3170421e40058326114c02c838d07320e5c04381470292062c1a2835303ae00141e88125090207e4336400588a6062c22a840d0aa60f443d58089090e0fac0f4860b0c0e3ca43308265000a08ca02cc19300b2021e2298a1f01d601740f5840d0ae21312040ce41184632045dc8013022d01761e884810af210f202cc453028e05240c580eb03be1b742c0840c80af114c10183d4808308f411f808480770f6435c83c0800b0164040826301e2026402c804106f6180c13186670b42199411780b10536195c0a68279010a0cbc302822902fa0614128803b07760f4409282fd00ba043c0148efb043a2cfc12781d308c60fec0028087011e015c4c6408f811e19ec33c856903e1023e3f287ed0f1622cc05b894513822622043c8f311de204c47488df0746021c6164005849a0cbc04782f9055a1ce439f8f450e7a1e2c3a188b30fd6028405280050176083c48288f911fa159c33d40bb9226243c4e088e0800b0cbc05b80bb041e0d8400282751ea502ee4a689af138226aa052c0a5016e20bc1078836816f166422140a5902e083c40a40a1841608442db84431035023e05088210416023a050c217014a0a244d6894f134a15ac05089b6814b244400289d1139608244ac408f904620cc41e884504de0cc202cc263016208bc02c404184c602c4117804100b30164078857102da131202cc49b034e0612020c22f016201041bd86030cce19940a68279010a0cbc114808100b2023c04cc22f01621684302826300b60262047c24d014a02dc31089d51362282c0478840816f09344dd8a2113d62124047c2ef011d029630f861d05f2210c4eb89b3141a023e107821104ea0d5c3a340598102181411780b104c6168402c808f05fa02661e88180811f098c11780b104b5016613180b1045e096c11780b10082181433281fb00ae02041bd860304c6168432b8279010a0cbc0cc80f1030a094426e812500b20874088808f0c3623c44ca882b04122602047c8eb03e2209c4bf80bb044502061bd860304c6199c33280b104f20214302822f094e138c04b81af034e02dc0be81a1032e0fa4040848d0196074c28b4081810201ec78b408183a602941aa405786f6098c301822d0cca093433380b104f20214197822f1322265c4cd897912e20bcc1ab825b00ae04f40d388f30416023c17e8ac712fa0204416408f835e09e4042832f032e0fa44be85f101023bfc416826f0196252c047809880af08bc13c837b010a02c4332826312e2096c333897906ae145430189970b4205343028177033203c40c2825111e613740928059130620b42b3805684b703c40be417792e2053411482fd07a225f412885f105c605dc3178992830303c412840418ca60104291818084a305f44e38184849f05240eb8556849b1a8c34f86a1144108b6234846708d625ec02d882882db147c0b641fb83f6261c4c5861b131907ee11681fb140108b630f8621140d07ee30e8a028377177c6e441a78b5e098c51241a18482069a0b5c1fb037500fe01f8226823b177c62240d1823a0b2c0b580b1039a2914120802301a208b415982af01ee0682116c7d50dfa0a720bcc02902f1080661585df186107ee2ef81fa83db02c404141e18bbe312a0e6c0b10c290346522824100c903260a3814116b60342032c00900ca017c064827b04e506ee60c85e71899030e16d80c2833702c4076417785e605da0c1c01f1f1905ae16b811c82cf1ac435c877f0ece284a07cc19b0535026604c80f882c707b4118412981620c14185829a823b08b405881cd06120a6a08ac7c105360b2c0424111822204544af862112cd045630f861d12c104464a589490c36251a084ca81040216b41ea4107861e2c9a061c4fb133a0a94061864306b61a5c0c141058d5e378a079c1291b5903166ac853d1ac902c60218e470162042406280431aa9) (q (ReplayFast.packedGroup 6 0x7468a85df1a1d0066006816b02ce03540088d071d0a006461a816d11ad00360b580d5001a011400e801b0132300a022c0d502d6003402285df00b7311400c8d18808b312400c8d1c801b05ac06a8177003a00340d78cbe801b03540bb801d0022022c0b3816d02d60534162810905d202c406f81ed001a13ac2e6854b113e02e405e81330cde19a41b8832302be01141a0822700b605e40f2867682f323e41d788f682ef0354008816701d605b60d7817882d7059c041808a82cf059c04040eb81d60a12045c19b0115046608c8bb9002a33d2079c119176a0054670408b835e022c06a801101e619dc0b2c17902d503ce04580d5025a328c2ef8c9e8117022c06a801101e605b40bc816482db03cc045816b02cb03c46a540f38116035409682491aed022e06a8011011603cc0b2817907fd0596079808b01aa05ac0b285e71d0a006c6204165982a006c6ff40f3811603540798bd3002e3a1a079c08b01e603541fd812d179236d4084801503ca150c683825f0656091c5ac890c81e703540968bc9002630d2045c08b01e60af406a800302ae1caa079c5e704f9022e079816501160354008801b02da05dc0bcc241148a037c119837305ce2c1c083820c82ef38ac2ef8e2282db05ac60f416581aa04b404540f381aa05940b68dfb0006090411982bb01e505b606a8003058203ce0ab80f282d7090419a8a45143208ca0b2c0d502ca05ac0968bda82d703541fd8013002a005c68e8c4904be04246e68b590656091c0f2871482cb035400182c102ae05945d58167825a03520b2c0d5002e06ea0abc1e50636150c0ab403f856600a401f829a810702c4041415b82160acc50881af02b5058e08582b31422056e14d836b05d60e5c194415582060acc50887d506860ca20a7c08504ba058a0a5c261008104561e983d109c2065206ac19b01aa207c64480d581aa045401885df035e358a08ac1af0285035606a82951c86035603880d5116e177c73d40d580e222dc738408381aa020a060c2d90181003600680828207040c0bc40a582020292051c8690229007e00f80a2829311ec10f4143991200c46ae41378086059a097c87d174104960928b8b00622e7a092c02b005a3182091c06d185504762f18c2b16e22f02078c5e301e1029605282a8822f07240fe84b11d3d04465b88c2881ff1ae43c2841d124e128a07ac5e319f9039e347835101cd024e34782070125020e446808281e3179c6c94083810613ac04440e78d1e039c33585750d0503962f180e4809312b4248804881d7179c72440e58bce3b7a035c06b00de2fba012c0251f19016602c80ae81bf02c43de40d381a61f5c6e940b999ba177c66b4055805601c420c400985c2015400480b881b3042c01282b103a607540448f3081ab152c47f40d38bca369a065c5a1013900ee257803a818f12cc15182c8817308d4201893509f6026c00780d50b5a02e2060c23500162d4a05fc7e905f5012e085804a817713c404740b790ca28c2052c4fb126a048c069817e811302240ca86b6814703d4121805e81430fbc031409f80e6240a04ec63b060e190a04dc4fb0309025e18d828c811f042c04140518502121404d805101fd02367178b6d1b4d016624083ee80af009c7c64049914a0522002c453000a01241e8812f07aa13e402b848700b102060408e488093056c024407780d230aa024c0770092123c0028b4108a611543d584d10f76019c1e883d7011a023c2068417012e02740188c9118ce0e9c5b7409d88a62d04002804900ee1eac268848f0f760f441eb808d08aa019c047840d082e22ac04bc01b181a30cc5b7878d1dde1ec4617408f87a20f5c268848f0a6616742ac85770ae2023c7bb801b003a30345fb80e11df60acc610408f800200c452a8c8c811b114c002804900ee1eac1e883d709a234ec6028d650a82023c6b040778092123c00284531aaa0234226879b00ee2bcc1df8414811b369422a8c8100de00c402480051c9607942a08b410f56308c268813709323c0467a878f062a091c7a182b314660a5a045cec70bbe3b02043cc730bc6327a02ccaf3011626d2024c059009221cc04f405d80ba178c3af405d85e2385a02bc00508a6182c303805701190126024845307aa0f44270809d010d012602e845308aa1054206806700ee105c1e883d700923034633801b006222aa024c455000a114c02e80490be62d047ba84a51502105403b840d082e138427583d107ae0274044857f014216042b080df0776025c00d83b505261d9c39b88bf063624a46474097882a01dc19582211866025c2068417082a01dc1fd80a303fe19cc5fa40a38526079400e888912262424486833f03a219642c58711122a1e2c04684430c1611ac060881681430cac0508221187a2fc461f81551885028600d829318fd017602484531eea00145a08193029e01dc1ea83d109d613841eb809d010e022420685f30b02105c69d805d076a1d9c39b8d531aca0c6c14682a1029235841518cbe80bb006c602405980b23904024845300ba0f4404ec5c5000a114c243860b0c0e0f54278808c80bb01742298f751a7e00146bf8b4108aa129420685f309d61384540832b048e35ec0448d790ce616042bf8097922623040d589e0810f153c0d8405d88a6153c2a4808909c20f52024c45307a21eac275849b0092) (ReplayFast.packedGroup 6 0x43605884a8821702c40a0410981623bea083c0b10b9612a425584c10b1904163a98ca480af02c402b41018162060a07fc0ff1e51003e058800e81ff3cac29283d2806f086c1198037046103be6f98e671666002e07782d9001503f6119814b046903ee6f8841d1bf200146f8889d1b2d01d600283f480df0c540c84049863601bc03a804881f3041c00c8f2b09c9028626285cd014103c612082690fa903be16c80b10535002e09c800b046903b61208a0f04661f5406882d301b503a600080ed01d206a43fc40ed8002164a075c321063e0102074c0010ac902763dc86a9010a0b3c35480410465024e049825d01d208fc04e40e9912a0d24073c68f004e2b0406d822701d224ba01fc0b1148a098401f824104661e840a782b70faa036c1a183f301ce0b9a072c2a3003a1f1a06fc06d085d0376058818c81b302c44b940cb9a6234bc57b8cd680a7032c02940af8ec202ba041c089000207dc04140898be6219404440d580020582067c1531c7903360028cf6818f0f7406340bd818202f2039c07302ad028607d80a08197170c2ce80ca818f0f7c5e040bd90e608e405f85e31ce639c46d68af7017902760f38ac081271a3c049860f01fa11842d2809c8183000405fc5e915a902f62f180bb800a397205cc0051c6102b600b80ac81570404055406b941e0302022c04500d502260008088808b01bc022401187f60042035c06b18cd02de3f48546809301bc35887090a8202dc0248f76816f01bc26640b5804205440a740ad805602fa055c197049602b2052c0050065026e038807318d5025e00080958f521e9a03cc5df1d95014603c805081231a74045c3c50d1501e61318acd08b2102c551822a804300840838309048a1fd419c8527014d01464fb807908b2098c05580dd00a208c2009c02b00d2004a044c5f315a2294a02ec01d0d75004e009811280872e34018812e80670174008c0b1008600cc0088db50046003c0338dbf13da370202ec0111b5100ce0088da9002236b42f180110162010c02e803301122dc46cf841f1b32302c6d0806d12d100ce4c7803280bb01744c780111b2d0176021801100ba02261d98d991b4227b46cf405d80860044011816504962914120823306e60aec0e6806700f6036c3ea82a105161cdc082814f056e017420d812b118612bc66d405d9b9a37246e580c719a1010e00880011b5500f60c3803103ca0aec04a403381120732008c033002238c2019c03300220cca019c011006637c471f80e11ab200240ac40338022000472d4011802200cc4c7808700862dc434d84d10eb21e443bf898f0a7e00f4251811d182500ce00887a10176000402185bd017a017400081110036073c35680ef09f6356a008c08b0066008c04b8043001e00440448b731bd502262e3899d0112008c0008a45048200243dc823303ea01ec16880cd03b21f5416a82b7069a06d4265891f047602442c2401187fe008c021800f0a7e000452280110f720984125808500f6036c3ea82a1056e045c24b87910efe2cdc7548ea70d4e3a8a04bc0331c59022e01980b8810f08e46f64033819e022c06a808701c2025c01985e31966319420d80a5119e15ba019c0e100e600cc2f187a51206026c57b8d91014a34c204dcd8f014a34ba04bc0cf0116035404380e10086171c29f80730e461e941f5870f0e6e036405b831b03820a3c0f182bb0136352a043c0870b8e14fc03980df133a02242e687230f4a03643878737031e178c760831b016a025c0df8d770236029468c40df8b8e14fc03987230f4a0fac387873701b2384418d80970baa06fc6a68935014a10fc670811f1145036634788f50292027206ac0cf011603ac06a85e70bc63b7457b80e481ab03542ef8e2515ee389a06ace1f15ee3882067c08b017a000443940bd800237ca045c2410466022c05e82cf05a2004205ec53f148a0904119837305760734000814f00f6036c3ea82a1056e0a2c0ee8f0a8117090411982bb000202ec0458e6f06360a3c39a87830432106c734408b848208cc15d808b0b8e0b4432a80bd0a66002400081b514f2356c643831509a2089205ec5c7048208cc1688655112629e205dc0011c8102e60008e32816f354449a80a5087e19fc678405d8002017205ac073057a055a056c0b5003e0212045c0011cda0434000c001109e022a04cc0051c7d012e00d804a811f006c07f408b81161d14250408b92de000202fc4a30f021e1438587330395012e20e8ef1094501160348c0c8033041c7944001800a0064000819b1cc500fe50780ce80330004056401180460592006c00502b1000600680d5002200041fd807b122d000602280d500020462001c01517ad0006022800d02160354008804b04be017c04582b31422058c14d83150642068c175803f025207bc0a381410982070c0ca860f0cce294c268867705360aec00c80f10e56000c000808e8033000c0008d4b0032023e0f281f30371022e05d800c80bf0114006804b04be042c1fd808f01f2045427084eb05a60b2c0a480d9027e0212022c04501aa0044006810b01da017c075801d1a06179c00e85df19d1020e52980b70675017e085808f01f2283c1208a4505a605d406d822700be0abc07b4045801a042c076808302b628440aa836b01f100360cd800c8033366400b8ba6801b03540b5800d0032))) (q (ReplayFast.packedGroup 6 0x454638802b0abe365a00cc0010006141a009c0011be500462f080030026004467e805d1c85004600980110bd217841dd83f5012a006472e807119123c647398e43008e357200cc05102ba36b2009c0011261004600085e1000605140088d2b17ca04c40e686a50f42002c75980671da60aec6578e9b006a0392008c5e11782178400181cd00ce0044080819d00ba032c6934011828a1a9415d81cd00ce291412085e10006019406881870026004468c803b1a61004e2f0800300b6006c02e8bfe8023178402e8ebf024e3a0a001c0030bc2390c00185e10032007c014812d0022004c08980450059004e0008011003e000c2f08be50022007c09680030bc200840458be08023007c096802100061784017801101223974008800307be00bc00f812d0bc200640148113008a02dc7394011800224c4001c001002200a401281130042006400f8013019e393c5dd8e3d1906000c0158e2f0092038472c8d570dc20252012c0010042006400f8013004a30947278bbb1c7a14fc02583e31ca100960098e4c8043004c6d380010bc2377400f8021025a17840148019004a00ec6f2402d80022f9401d8be8804b048c03b8c8902263972010c01312ca370a001c011021e000a00cc001003e00a400c8021023a0adc0e98255033203640848227098a17342bc80ae804302740084019803e00640148397056e074c08b4019803200440108041002600a4016822704a6009404a402d80220ad40544025800200a40fa817301c60442010c1510021006600c802900420acc0008013004a00b47178039006e393a01cc0131b4d00de0708d56805b007c2f08e351aba00040168ddd175e011c6f2402d800203847334025833a004c71e4021800204443e1810a8033007c00c8010803f004c008802904822914352802106e6009406d87d5056e02ac04280f7003e018c0cf812100b100960088a45039a09040098065033e000412080290f721e8405a82b70faa289c05081088027004400980a5056603b200bc0170085008e0928009193600ac5e840138002004c01c812d004630ac7338bc100fe00946d68c890c5a3972011c0390022177c000812d0252019c4b7802300122f1c7368c8f07c600ac05b8e7c8047000401680231c76358c73680e11b65008e3dc80f9006e0e3408e80228073004c00880811846002407c811d006f1ee40fa80fc805b00040148a0f02d20acc09540238052008c07f8085056e0322011c39704ae04e200bc02d025d004e002801112de01f403d8128802302f400080870046043c6f980131be203ec003801118262ecc03f80171b2e18b46384013800a008a003c0070007283c009816f02d200a415980030129004e67e85e10bbe33dc0358d02800f001c5d180010c4a004c011c0bf07e9004e05e8a5f0a7e37b425080fb0186304c6a5807f18e21e94387806f0ba9001e07a8cde800703b409940018182001c04b8061000600041ed4007800e025a000c1c7035200f41768103000203a4028879d01d6020a000c001007a03b40e382ed02060c540d480d5011214cc18c87b90146020c57980570f5e00e421f804f04b200dc1f380230026301a01cc1a9007100f60de82d305960abc05440398002034a01bc001004604ea003c0010352001a011c0230bc217a46fa80610f51008e00183db028a06a43d4400780c200fc7174003818201e41438007004e000401c80690006008c096824101e229141198309006e0adc16f803d0109000e02f80270002000c12080f104660c24109805305be047c07380a70b96156c083405f8202000e0968002807b03dc00f8063023604d402c4039804600fc00380d9027a00e43a985e100ae39740588e70800f001c02f801b0045001e0038023833a00fa003c007007e04f401c80730bc2017c0478e5c800f00fc09e80730bc2017c0608001000e090401181cd148a044c1198065020a00f46d64007807e04f401c85e1000e3bbc06384051ce101e63d4803e80e703040398051008901ce02f806d096e00fa034c5e1007d017e274803f8002017c612805700be0004034803f1c7901a60008c251c9a036404d403f8002393403480c1048208cc15d87a1027a000472a8e531906106c0188da715fa01cc67b803f1cb101a602f80c1027a0a1c000812d184a2eec01680d9190601a40008e591b4e02340db4069800204dc04980791d91017e02f80c1027a000471e80b300d2394c7288cf7084e108401f8bba81670004033806d01ba3932034c0011caa394c15184b9071e369a02fc00100d2393472c813d050e369c046854300be38f2034c001027a01a4018802d190604fc5dd406980020304059806900a2320a059c00100fa033c35887091c7a0a1c6d3808d01660a84729831d095a043429981bf02f6070c0848cf6827f008c08940c1828a030201fc021007d04f63b780011aad000e0018d18818303040008dee81ab17142e980d4827308fc1848226826703fc064c001019104ae07f80c8820703b4081408b8a7e022c3cf83c708e5022e1e4808a816301c409b404981620122064c0b10191035605880d480a702c402940b5816202d2012c0b100490086058802080ff02c403f408f8162023a051c0b1014504a60588f16823f02c40b8411d816210ea08dc0b10279045e0588f30822b02c47724113816227da088c0b1028d) (q (ReplayFast.packedGroup 4 0x1473140018002399c000801f0002009200fc01f1c65009605e80ee803f00245994017817a37b4040800b001238b200ac0110027004c05e8def00161e9a009c01f1c5d00260018013003e035c4b780010012007c04c8e410036009400a8009003e0a1c052801716623692012c009003e0a1c0528bb880130004143801f014a0014009801b003a00240148025177a2efc5c481a50c0100a6000801b003a007c72e8c891cce050c30040258002000c0ee80010026007c0048005004a356c72d8c8700e20ee2012c001003600741f183b70ec63c240098287003e029400480f9000a000c771849509a20f4c58b84cb0a5a29e40628189009a17bc43d401f8036004c008801f00ce073404a8e51177600941f68c82804b0004727879d1e3208dc6ab81b31c79007e04a801b00260044728801f177638f40008e4f096202b41dc8c831e32355a00fc0130036004412086a50f4238f44cf8e550576320c6ab803101c9006e0008013050e000c00d801f014a009467d8cf9172625bc62a807100aa14fc0018cd118a62e4466b83e3005622ac20d8cd8804b0a1c00f80a500060462010c0030ec9007e008800319ed006e00880030199004e05e8012803300046f98c13000a03ea009c3f500ea37c400980191bda037c0018287006603cc5d98c13004e) (ReplayFast.packedGroup 3 0x2a000c0008017017a001c66f801d1bf200146f884091b2d001e003800f00ce000400b896f000a002401084b10016177c72e8a5b1ce1002e000801712de00140048021003a36cc73184091cf900260018001002e189c00580090066368c00f8cf30046027c3d240078006005c0088013000e02f40138018800f003400880130002005c013801b0bbe007c1fd8025083a01b446184b1000e33ca012c2010016308200fc0110026007c00580b8803700440098001002e33f461584b101be02ea006c0110026000400b801b001212c4013820101be003200fc0110026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23762 : (runProg 6 (evenMask 217) (s23762,get4 s23762 0) p23762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h67 h77 h82 h85 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2555 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2557 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2558 82) 113) 114)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s23762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4744,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u77 77),Z5820,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6912 u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u119 Z2821 119),Z7579,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z259,Z5057,Z259,Z259⟩,⟨(R u96 Z1244 96),Z6168,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3208 u118 118),(R Z7690 u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z5253,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1440 96),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,(R (R (R Z7235 u21 21) u85 85) u122 122),Z2238,Z2238⟩,Z3437⟩,⟨⟨(R Z562 u67 67),Z5622,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1629 32),Z6714,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),Z7370,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4781,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 (R u82 Z925 82) 114),Z5869,(R u114 (R u82 Z925 82) 114),(R u114 (R u82 Z925 82) 114)⟩,⟨Z1936,(R (R Z6971 u21 21) u85 85),Z1936,Z1936⟩,⟨Z2965,(R (R Z7620 u116 116) u122 122),Z2965,Z2965⟩⟩,⟨⟨Z289,Z5095,Z289,Z289⟩,⟨Z1307,(R Z6210 u116 116),Z1307,Z1307⟩,⟨Z2122,(R (R Z7132 u98 98) u118 118),Z2122,Z2122⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7716,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z480 u9 9),Z5303,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1505,(R (R (R Z6482 u21 21) u85 85) u122 122),Z1505,Z1505⟩,⟨(R u112 Z2273 112),(R Z7259 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3510⟩,⟨⟨Z612,Z5659,Z612,Z612⟩,⟨(R u96 Z1653 96),(R Z6769 u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),(R (R Z7420 u77 77) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3719⟩⟩,⟨⟨⟨Z148,Z4886,Z148,Z148⟩,⟨(R u82 Z1018 82),(R Z6020 u122 122),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1990,Z6990,Z1990,Z1990⟩,⟨(R Z3050 u115 115),(R (R (R Z7645 u21 21) u85 85) u98 98),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z322,Z5146,Z322,Z322⟩,⟨Z1376,(R Z6300 u77 77),Z1376,Z1376⟩,⟨Z2166,Z7177,Z2166,Z2166⟩,⟨Z3337,(R (R Z7758 u98 98) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z506,Z5417,Z506,Z506⟩,⟨(R u96 Z1546 96),(R (R Z6552 u98 98) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,(R Z7299 u77 77),Z2314,Z2314⟩,Z3569⟩,⟨⟨(R Z644 u9 9),Z5708,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u51 Z1773 51),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2472 112),(R (R Z7441 u77 77) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3830⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4930,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u119 Z1192 119),Z6118,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2025,Z7057,Z2025,Z2025⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7664 u21 21) u85 85) u122 122),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z352 u67 67),Z5211,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1406,(R Z6342 u77 77),Z1406,Z1406⟩,⟨Z2217,(R Z7217 u98 98),Z2217,Z2217⟩,⟨Z3399,(R Z7842 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R Z533 u9 9),Z5492,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1578 32),(R Z6618 u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,(R (R (R Z7340 u21 21) u85 85) u122 122),Z2348,Z2348⟩,Z3635⟩,⟨⟨Z723,Z5745,Z723,Z723⟩,⟨Z1828,(R Z6857 u116 116),Z1828,Z1828⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7471 u77 77) u122 122),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z777,Z5837,Z777,Z777⟩,⟨Z1906,(R Z6929 u122 122),Z1906,Z1906⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7590 u98 98),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z267,Z5062,Z267,Z267⟩,⟨Z1255,Z6182,Z1255,Z1255⟩,⟨(R u112 Z2074 112),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3234,Z7697,Z3234,Z3234⟩⟩,⟨⟨(R u65 Z447 65),Z5260,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1450 96),(R (R Z6461 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,Z7239,Z2242,Z2242⟩,Z3445⟩,⟨⟨Z567,Z5628,Z567,Z567⟩,⟨(R u32 Z1639 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2402 48),Z7376,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3677⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4834,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z936,Z5883,Z936,Z936⟩,⟨Z1945,(R (R Z6975 u21 21) u85 85),Z1945,Z1945⟩,⟨Z3005,(R Z7631 u122 122),Z3005,Z3005⟩⟩,⟨⟨Z294,Z5120,Z294,Z294⟩,⟨Z1330,Z6226,Z1330,Z1330⟩,⟨(R (R Z2134 u97 97) u121 121),Z7143,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7725 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z484 u9 9),Z5309,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z6489 u21 21) u85 85),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2280 112),(R Z7269 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3533⟩,⟨⟨Z621,Z5681,Z621,Z621⟩,⟨(R u96 Z1657 96),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3756⟩⟩,⟨⟨⟨Z159,Z4901,Z159,Z159⟩,⟨(R u82 Z1029 82),Z6050,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2002 u55 55),(R Z6999 u98 98),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3075,(R (R (R Z7650 u21 21) u85 85) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z329,Z5172,Z329,Z329⟩,⟨Z1385,(R Z6306 u77 77),Z1385,Z1385⟩,⟨(R Z2185 u122 122),(R Z7183 u118 118),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3359,(R (R Z7782 u116 116) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z510,Z5440,Z510,Z510⟩,⟨(R u96 Z1556 96),(R Z6568 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,(R (R Z7304 u77 77) u122 122),Z2326,Z2326⟩,Z3579⟩,⟨⟨Z678,Z5721,Z678,Z678⟩,⟨(R u51 Z1785 51),(R Z6829 u98 98),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2476 112),(R (R (R Z7447 u77 77) u98 98) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4935,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1209 32),(R (R Z6124 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),(R Z7071 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7668 u21 21) u85 85) u118 118),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z377,Z5238,Z377,Z377⟩,⟨Z1410,(R (R Z6404 u21 21) u85 85),Z1410,Z1410⟩,⟨Z2225,(R Z7221 u116 116),Z2225,Z2225⟩,Z3418⟩,⟨⟨(R Z538 u9 9),Z5508,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1582 32),Z6646,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z7345,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3642⟩,⟨⟨Z737,Z5749,Z737,Z737⟩,⟨Z1844,(R (R Z6871 u116 116) u122 122),Z1844,Z1844⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7481 u77 77) u118 118),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z4769,Z35,Z35⟩,⟨(R u48 (R u32 Z797 32) 48),Z5852,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6943 u77 77) u122 122),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z2864 u55 55),(R Z7596 u98 98),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z277,Z5067,Z277,Z277⟩,⟨Z1281,(R (R Z6188 u21 21) u85 85),Z1281,Z1281⟩,⟨Z2084,(R (R Z7117 u21 21) u85 85),Z2084,Z2084⟩,⟨(R u119 Z3251 119),Z7705,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z470,Z5265,Z470,Z470⟩,⟨(R u96 Z1457 96),(R (R Z6466 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R Z7243 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3451⟩,⟨⟨Z588,Z5636,Z588,Z588⟩,⟨(R u96 Z1645 96),(R Z6749 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),(R (R Z7385 u116 116) u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4843,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5964,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1959,(R (R Z6980 u21 21) u85 85),Z1959,Z1959⟩,⟨Z3018,(R (R Z7635 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z298,Z5133,Z298,Z298⟩,⟨Z1339,(R (R Z6248 u21 21) u85 85),Z1339,Z1339⟩,⟨Z2145,(R Z7155 u122 122),Z2145,Z2145⟩,⟨Z3321,(R Z7747 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z492,Z5368,Z492,Z492⟩,⟨(R u32 Z1520 32),Z6500,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R (R Z7280 u116 116) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3557⟩,⟨⟨Z632,Z5690,Z632,Z632⟩,⟨Z1727,(R (R Z6788 u77 77) u118 118),Z1727,Z1727⟩,⟨(R u48 Z2456 48),(R (R (R (R Z7431 u21 21) u77 77) u85 85) u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3761⟩⟩,⟨⟨⟨Z179,Z4914,Z179,Z179⟩,⟨(R Z1121 u18 18),(R Z6080 u116 116),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2014,(R Z7034 u122 122),Z2014,Z2014⟩,⟨(R (R Z3100 u116 116) u122 122),(R (R (R Z7654 u21 21) u85 85) u116 116),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨Z340,Z5184,Z340,Z340⟩,⟨Z1395,(R Z6320 u77 77),Z1395,Z1395⟩,⟨Z2189,(R (R Z7192 u77 77) u98 98),Z2189,Z2189⟩,⟨Z3384,(R (R Z7818 u116 116) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z519,Z5453,Z519,Z519⟩,⟨(R u96 Z1560 96),(R Z6580 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z7331,Z2333,Z2333⟩,Z3614⟩,⟨⟨Z697,Z5729,Z697,Z697⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6837,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R (R Z7455 u77 77) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5005,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1218 32),Z6134,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),(R (R Z7095 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R (R Z7673 u21 21) u85 85) u116 116) u118 118),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z383,Z5244,Z383,Z383⟩,⟨(R u32 Z1419 32),(R Z6438 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z7226,Z2229,Z2229⟩,Z3425⟩,⟨⟨Z544,Z5596,Z544,Z544⟩,⟨(R u96 Z1602 96),(R Z6666 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R Z7350 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3651⟩,⟨⟨Z741,Z5760,Z741,Z741⟩,⟨(R Z1866 u98 98),Z6890,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2645,(R (R Z7570 u21 21) u85 85),Z2645,Z2645⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5865,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1929,(R Z6965 u116 116),Z1929,Z1929⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7613 u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z285,Z5071,Z285,Z285⟩,⟨(R (R Z1302 u81 81) u121 121),Z6198,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7125 u122 122),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3260,Z7710,Z3260,Z3260⟩⟩,⟨⟨Z475,Z5286,Z475,Z475⟩,⟨Z1482,(R (R (R Z6473 u21 21) u85 85) u118 118),Z1482,Z1482⟩,⟨(R u48 Z2259 48),(R (R Z7251 u98 98) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3460⟩,⟨⟨Z595,Z5649,Z595,Z595⟩,⟨(R u96 Z1649 96),(R Z6758 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R (R Z7413 u77 77) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1010 u18 18),(R Z5992 u98 98),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1974 u118 118),Z6984,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3044,(R (R (R Z7640 u21 21) u85 85) u122 122),Z3044,Z3044⟩⟩,⟨⟨Z308,Z5142,Z308,Z308⟩,⟨(R Z1356 u122 122),(R Z6274 u118 118),(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨Z2156,(R Z7162 u116 116),Z2156,Z2156⟩,⟨Z3327,(R Z7752 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z501,Z5389,Z501,Z501⟩,⟨(R u32 Z1532 32),(R Z6536 u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2307,(R Z7290 u122 122),Z2307,Z2307⟩,Z3563⟩,⟨⟨(R Z639 u9 9),Z5704,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z6819 u21 21) u85 85) u98 98),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z7436 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3823⟩⟩,⟨⟨⟨Z185,Z4920,Z185,Z185⟩,⟨Z1148,Z6104,Z1148,Z1148⟩,⟨(R u119 Z2019 119),Z7045,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3108,(R (R Z7659 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R Z347 u67 67),Z5192,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1401,(R (R Z6328 u77 77) u116 116),Z1401,Z1401⟩,⟨Z2210,(R (R Z7197 u77 77) u118 118),Z2210,Z2210⟩,⟨Z3393,(R Z7825 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z529,Z5461,Z529,Z529⟩,⟨(R u32 Z1574 32),Z6596,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2344 u77 77),(R (R Z7335 u21 21) u85 85),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3618⟩,⟨⟨Z717,Z5738,Z717,Z717⟩,⟨Z1819,(R (R Z6843 u98 98) u118 118),Z1819,Z1819⟩,⟨(R u112 Z2484 112),(R (R Z7465 u77 77) u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1232 96),(R Z6148 u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R Z7101 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3180,(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),Z3180,Z3180⟩⟩,⟨⟨Z400,Z5249,Z400,Z400⟩,⟨(R u32 Z1426 32),(R (R Z6449 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2233,(R (R Z7230 u21 21) u85 85),Z2233,Z2233⟩,Z3432⟩,⟨⟨Z554,Z5606,Z554,Z554⟩,⟨(R u96 Z1606 96),(R (R Z6677 u118 118) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R (R Z7357 u98 98) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3660⟩,⟨⟨Z746,Z5809,Z746,Z746⟩,⟨(R (R Z1870 u98 98) u116 116),Z6906,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2748,(R (R (R Z7575 u21 21) u85 85) u122 122),Z2748,Z2748⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z773 u77 77),Z5821,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6915,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u119 Z2822 119),Z7580,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z261,Z5058,Z261,Z261⟩,⟨(R u96 Z1245 96),Z6170,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R Z7691 u98 98) u116 116),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z440 65),Z5255,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1444 96),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2239,(R (R Z7236 u21 21) u85 85),Z2239,Z2239⟩,Z3439⟩,⟨⟨(R Z563 u67 67),Z5623,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1631 32),(R (R Z6719 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2390 112),(R Z7371 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3668⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4810,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u114 (R u82 Z927 82) 114),Z5870,(R u114 (R u82 Z927 82) 114),(R u114 (R u82 Z927 82) 114)⟩,⟨Z1937,(R (R (R Z6972 u21 21) u85 85) u98 98),Z1937,Z1937⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7622 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z291,Z5101,Z291,Z291⟩,⟨Z1317,(R Z6212 u116 116),Z1317,Z1317⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7135 u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7718 u116 116) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z481 u9 9),Z5304,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R (R Z1513 u77 77) u85 85),(R (R Z6485 u21 21) u85 85),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u112 Z2274 112),(R Z7262 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3512⟩,⟨⟨Z614,Z5671,Z614,Z614⟩,⟨(R u96 Z1654 96),Z6772,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7423 u21 21) u77 77) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3724⟩⟩,⟨⟨⟨Z150,Z4887,Z150,Z150⟩,⟨Z1021,Z6022,Z1021,Z1021⟩,⟨(R Z1998 u55 55),Z6991,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z323,Z5147,Z323,Z323⟩,⟨Z1379,(R (R (R Z6301 u21 21) u77 77) u85 85),Z1379,Z1379⟩,⟨Z2169,Z7180,Z2169,Z2169⟩,⟨Z3339,(R (R (R Z7760 u98 98) u118 118) u122 122),Z3339,Z3339⟩⟩,⟨⟨Z507,Z5434,Z507,Z507⟩,⟨(R u96 Z1547 96),(R (R Z6558 u98 98) u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,(R Z7300 u77 77),Z2315,Z2315⟩,Z3572⟩,⟨⟨Z671,Z5713,Z671,Z671⟩,⟨(R u51 Z1775 51),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2473 112),(R (R Z7444 u77 77) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3831⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4931,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u119 Z1193 119),Z6120,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2030,(R Z7058 u98 98),Z2030,Z2030⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7665 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z353,Z5213,Z353,Z353⟩,⟨Z1407,(R Z6344 u77 77),Z1407,Z1407⟩,⟨Z2219,Z7218,Z2219,Z2219⟩,Z3412⟩,⟨⟨(R Z534 u9 9),Z5501,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1579 32),Z6622,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R (R Z7341 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3637⟩,⟨⟨Z724,Z5746,Z724,Z724⟩,⟨Z1834,Z6862,Z1834,Z1834⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R (R Z7474 u77 77) u116 116) u118 118),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5847,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1912,(R Z6933 u77 77),Z1912,Z1912⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z7591 u98 98) u116 116),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z269,Z5064,Z269,Z269⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6184,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3235 u55 55),(R Z7699 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u65 Z452 65),Z5262,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1451 96),(R (R Z6462 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z7240,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3446⟩,⟨⟨Z568,Z5629,Z568,Z568⟩,⟨(R u32 Z1642 32),Z6737,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R Z7377 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4835,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,(R Z5942 u122 122),Z941,Z941⟩,⟨Z1948,(R (R (R Z6976 u21 21) u85 85) u116 116),Z1948,Z1948⟩,⟨(R u51 Z3007 51),Z7632,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z295,Z5126,Z295,Z295⟩,⟨(R Z1332 u18 18),Z6228,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7146 u116 116),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7733 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z486,Z5312,Z486,Z486⟩,⟨(R (R Z1517 u77 77) u85 85),(R (R Z6490 u21 21) u85 85),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u112 Z2281 112),(R Z7272 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3542⟩,⟨⟨Z622,Z5683,Z622,Z622⟩,⟨(R u96 Z1658 96),(R (R Z6783 u77 77) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7427 u21 21) u77 77) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3758⟩⟩,⟨⟨⟨Z161,Z4903,Z161,Z161⟩,⟨(R Z1040 u116 116),(R (R Z6053 u21 21) u85 85),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2004,Z7020,Z2004,Z2004⟩,⟨Z3077,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z334,Z5173,Z334,Z334⟩,⟨Z1388,(R Z6314 u77 77),Z1388,Z1388⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7185 u122 122),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3372,(R Z7789 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z511,Z5441,Z511,Z511⟩,⟨(R u96 Z1557 96),Z6574,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,(R (R Z7320 u21 21) u85 85),Z2327,Z2327⟩,Z3591⟩,⟨⟨Z679,Z5722,Z679,Z679⟩,⟨(R Z1787 u33 33),Z6830,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2477 112),(R (R (R Z7450 u77 77) u98 98) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4996,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z6126,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R Z7073 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7670 u21 21) u85 85) u122 122),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z378,Z5240,Z378,Z378⟩,⟨Z1411,Z6414,Z1411,Z1411⟩,⟨Z2226,(R Z7222 u118 118),Z2226,Z2226⟩,Z3420⟩,⟨⟨Z539,Z5537,Z539,Z539⟩,⟨(R u96 Z1599 96),Z6648,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z7346,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3644⟩,⟨⟨Z738,Z5750,Z738,Z738⟩,⟨Z1851,(R Z6872 u116 116),Z1851,Z1851⟩,⟨(R u51 Z2633 51),(R (R Z7567 u21 21) u85 85),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4771,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5859,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6959 u21 21) u85 85),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z2865 u55 55),(R Z7599 u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z281,Z5068,Z281,Z281⟩,⟨Z1283,Z6190,Z1283,Z1283⟩,⟨(R (R Z2105 u9 9) u33 33),Z7119,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z3252 119),(R Z7706 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z471,Z5266,Z471,Z471⟩,⟨(R u96 Z1458 96),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R Z7245 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3452⟩,⟨⟨Z590,Z5641,Z590,Z590⟩,⟨(R u96 Z1646 96),(R (R Z6752 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R Z7386 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4846,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z5970 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z6981 u21 21) u85 85),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z3031,(R (R Z7636 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z299,Z5137,Z299,Z299⟩,⟨(R u82 Z1341 82),Z6250,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2146,(R (R Z7158 u116 116) u118 118),Z2146,Z2146⟩,⟨Z3323,(R (R Z7748 u98 98) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z495,Z5369,Z495,Z495⟩,⟨(R u32 Z1522 32),Z6502,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z7281 u116 116),Z2295,Z2295⟩,Z3559⟩,⟨⟨Z633,Z5691,Z633,Z633⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6806 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3762⟩⟩,⟨⟨⟨Z180,Z4915,Z180,Z180⟩,⟨(R u82 Z1133 82),(R Z6084 u118 118),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u119 Z2015 119),(R Z7038 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z3101 u122 122),(R (R (R Z7655 u21 21) u85 85) u118 118),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z341,Z5185,Z341,Z341⟩,⟨Z1397,(R Z6322 u77 77),Z1397,Z1397⟩,⟨Z2204,(R Z7193 u77 77),Z2204,Z2204⟩,⟨Z3385,(R (R Z7820 u116 116) u122 122),Z3385,Z3385⟩⟩,⟨⟨Z520,Z5455,Z520,Z520⟩,⟨(R u96 Z1561 96),(R Z6584 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,(R (R Z7332 u21 21) u85 85),Z2335,Z2335⟩,Z3615⟩,⟨⟨Z714,Z5734,Z714,Z714⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6838,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2481 112),(R Z7459 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5007,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1219 32),Z6138,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z7097 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3163,(R (R (R (R Z7675 u21 21) u85 85) u116 116) u122 122),Z3163,Z3163⟩⟩,⟨⟨Z386,Z5245,Z386,Z386⟩,⟨(R u32 Z1420 32),(R Z6440 u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,(R (R Z7227 u21 21) u85 85),Z2230,Z2230⟩,Z3427⟩,⟨⟨Z545,Z5597,Z545,Z545⟩,⟨(R u96 Z1603 96),(R Z6668 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),Z7351,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3654⟩,⟨⟨Z742,Z5785,Z742,Z742⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6896 u118 118),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2646,(R (R Z7571 u21 21) u85 85),Z2646,Z2646⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z920 82),Z5866,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1930,(R Z6968 u122 122),Z1930,Z1930⟩,⟨Z2958,(R Z7615 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z286,Z5072,Z286,Z286⟩,⟨(R (R Z1304 u81 81) u121 121),Z6202,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2110,Z7126,Z2110,Z2110⟩,⟨Z3264,(R Z7712 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z476,Z5287,Z476,Z476⟩,⟨Z1485,(R (R (R Z6474 u21 21) u85 85) u118 118),Z1485,Z1485⟩,⟨(R u48 Z2260 48),(R (R Z7252 u98 98) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3467⟩,⟨⟨Z600,Z5650,Z600,Z600⟩,⟨(R u96 Z1650 96),(R Z6759 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z7415 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4855,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1015 u18 18),Z5994,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6986 u116 116),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7641 u21 21) u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z309,Z5143,Z309,Z309⟩,⟨Z1360,(R Z6284 u122 122),Z1360,Z1360⟩,⟨Z2157,Z7172,Z2157,Z2157⟩,⟨Z3331,(R Z7753 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z503,Z5410,Z503,Z503⟩,⟨(R u32 Z1533 32),(R Z6538 u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2311,(R (R (R Z7295 u21 21) u77 77) u85 85),Z2311,Z2311⟩,Z3564⟩,⟨⟨(R Z640 u9 9),Z5705,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1765,(R (R Z6820 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u48 Z2465 48),(R Z7437 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3827⟩⟩,⟨⟨⟨Z186,Z4924,Z186,Z186⟩,⟨(R Z1173 u55 55),Z6108,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2020 119),Z7046,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3109,(R (R Z7660 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R Z348 u67 67),Z5197,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1402,(R (R Z6329 u77 77) u118 118),Z1402,Z1402⟩,⟨Z2211,(R (R Z7199 u77 77) u122 122),Z2211,Z2211⟩,⟨Z3394,(R Z7830 u122 122),Z3394,Z3394⟩⟩,⟨⟨Z530,Z5462,Z530,Z530⟩,⟨(R u32 Z1575 32),Z6600,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2345 u77 77),(R (R Z7336 u21 21) u85 85),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3619⟩,⟨⟨(R Z719 u77 77),Z5739,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1820,(R Z6846 u98 98),Z1820,Z1820⟩,⟨(R u112 Z2485 112),(R Z7466 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5039,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1235 96),(R Z6158 u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),(R Z7104 u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3181,(R (R (R Z7680 u21 21) u85 85) u118 118),Z3181,Z3181⟩⟩,⟨⟨Z403,Z5250,Z403,Z403⟩,⟨(R u32 Z1430 32),(R (R Z6450 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2235,(R (R Z7231 u21 21) u85 85),Z2235,Z2235⟩,Z3433⟩,⟨⟨Z557,Z5613,Z557,Z557⟩,⟨(R u96 Z1607 96),(R (R Z6680 u118 118) u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R (R Z7359 u98 98) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3661⟩,⟨⟨Z747,Z5813,Z747,Z747⟩,⟨Z1871,(R Z6907 u98 98),Z1871,Z1871⟩,⟨Z2749,(R (R Z7576 u21 21) u85 85),Z2749,Z2749⟩,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4751,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z774 u77 77),Z5834,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1899,(R (R Z6920 u21 21) u85 85),Z1899,Z1899⟩,⟨(R u119 Z2833 119),(R Z7588 u98 98),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z262,Z5059,Z262,Z262⟩,⟨(R u96 Z1247 96),(R Z6174 u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3211,(R Z7695 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),Z5256,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1445 96),(R (R Z6458 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,(R (R Z7237 u21 21) u85 85),Z2240,Z2240⟩,Z3441⟩,⟨⟨(R Z564 u67 67),Z5624,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1636 32),(R Z6721 u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2399,(R Z7372 u118 118),Z2399,Z2399⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4812,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 (R u82 Z929 82) 114),Z5871,(R u114 (R u82 Z929 82) 114),(R u114 (R u82 Z929 82) 114)⟩,⟨Z1942,(R (R Z6973 u21 21) u85 85),Z1942,Z1942⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7625 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z292,Z5104,Z292,Z292⟩,⟨(R Z1328 u18 18),(R Z6213 u118 118),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R Z2131 u97 97),(R Z7139 u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7720 u116 116) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z482 u9 9),Z5305,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R Z1514 u85 85),(R (R Z6486 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2275 112),Z7263,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3515⟩,⟨⟨Z616,Z5677,Z616,Z616⟩,⟨(R u96 Z1655 96),(R Z6773 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R (R (R (R Z7424 u21 21) u77 77) u85 85) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3739⟩⟩,⟨⟨⟨Z152,Z4898,Z152,Z152⟩,⟨Z1023,Z6024,Z1023,Z1023⟩,⟨Z1999,(R (R Z6995 u98 98) u116 116),Z1999,Z1999⟩,⟨Z3052,(R (R (R (R Z7647 u21 21) u85 85) u98 98) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z326,Z5158,Z326,Z326⟩,⟨Z1380,(R (R (R Z6302 u21 21) u77 77) u85 85),Z1380,Z1380⟩,⟨(R (R Z2183 u98 98) u122 122),Z7181,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3341,(R (R Z7767 u98 98) u122 122),Z3341,Z3341⟩⟩,⟨⟨Z508,Z5435,Z508,Z508⟩,⟨(R u96 Z1548 96),(R (R Z6560 u98 98) u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2316,(R (R Z7301 u77 77) u116 116),Z2316,Z2316⟩,Z3574⟩,⟨⟨Z676,Z5715,Z676,Z676⟩,⟨(R u51 Z1782 51),(R (R (R Z6826 u21 21) u85 85) u122 122),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2474 112),(R (R Z7445 u77 77) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3832⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4932,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1195 u85 85),(R (R Z6121 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2032 48),(R Z7062 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3134,(R (R Z7666 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z354,Z5217,Z354,Z354⟩,⟨Z1408,(R (R Z6401 u21 21) u85 85),Z1408,Z1408⟩,⟨Z2223,Z7219,Z2223,Z2223⟩,Z3415⟩,⟨⟨(R Z535 u9 9),Z5505,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1580 32),(R Z6630 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R (R Z7342 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3639⟩,⟨⟨Z735,Z5747,Z735,Z735⟩,⟨Z1840,(R Z6863 u116 116),Z1840,Z1840⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R Z7476 u77 77) u116 116) u122 122),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5848,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z6934 u21 21) u77 77) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7594 u98 98) u122 122),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z275,Z5065,Z275,Z275⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6185 u21 21) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2079,(R (R (R Z7115 u21 21) u85 85) u122 122),Z2079,Z2079⟩,⟨(R Z3236 u55 55),(R Z7702 u122 122),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z455 u77 77),Z5263,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u96 Z1452 96),(R (R Z6464 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),Z7241,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3447⟩,⟨⟨Z569,Z5630,Z569,Z569⟩,⟨(R u96 Z1643 96),(R Z6738 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R Z7378 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4836,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z957 u17 17),Z5954,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1950,(R (R (R Z6977 u21 21) u85 85) u118 118),Z1950,Z1950⟩,⟨(R u51 Z3008 51),(R (R (R Z7633 u21 21) u85 85) u98 98),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z296,Z5127,Z296,Z296⟩,⟨(R Z1333 u18 18),(R (R Z6245 u21 21) u85 85),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2136,Z7151,Z2136,Z2136⟩,⟨Z3317,(R Z7741 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z488,Z5357,Z488,Z488⟩,⟨(R (R Z1518 u77 77) u85 85),(R (R Z6492 u21 21) u85 85),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u112 Z2285 112),(R Z7273 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3553⟩,⟨⟨Z626,Z5684,Z626,Z626⟩,⟨Z1723,(R Z6784 u77 77),Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3759⟩⟩,⟨⟨⟨Z165,Z4904,Z165,Z165⟩,⟨Z1095,(R (R Z6054 u21 21) u85 85),Z1095,Z1095⟩,⟨(R u119 Z2006 119),(R Z7025 u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3078,(R (R Z7652 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z335,Z5178,Z335,Z335⟩,⟨Z1389,(R Z6316 u77 77),Z1389,Z1389⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R (R Z7190 u21 21) u77 77) u85 85),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3375,(R Z7797 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z512,Z5446,Z512,Z512⟩,⟨(R u96 Z1558 96),Z6576,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,(R Z7322 u98 98),Z2329,Z2329⟩,Z3595⟩,⟨⟨Z680,Z5723,Z680,Z680⟩,⟨Z1796,Z6831,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R (R Z7451 u77 77) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4999,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1215 32),(R Z6130 u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R (R Z7076 u77 77) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3155 u117 117),(R (R Z7671 u21 21) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z379,Z5242,Z379,Z379⟩,⟨Z1412,Z6422,Z1412,Z1412⟩,⟨Z2227,(R Z7224 u122 122),Z2227,Z2227⟩,Z3422⟩,⟨⟨Z541,Z5538,Z541,Z541⟩,⟨(R u96 Z1600 96),(R (R Z6656 u116 116) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R Z7347 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3645⟩,⟨⟨Z739,Z5751,Z739,Z739⟩,⟨Z1853,(R (R Z6875 u118 118) u122 122),Z1853,Z1853⟩,⟨(R u51 Z2636 51),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4772,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5862,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6960,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2866,Z7603,Z2866,Z2866⟩⟩,⟨⟨Z282,Z5069,Z282,Z282⟩,⟨Z1292,(R Z6194 u98 98),Z1292,Z1292⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7120,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z3254 119),(R Z7707 u118 118),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z472,Z5267,Z472,Z472⟩,⟨Z1466,(R (R (R Z6470 u21 21) u85 85) u116 116),Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z7246,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3454⟩,⟨⟨Z591,Z5647,Z591,Z591⟩,⟨(R u96 Z1647 96),(R Z6754 u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R Z7395 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z5981 u21 21) u85 85),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1972 u98 98),(R Z6982 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3032,(R (R (R Z7637 u21 21) u85 85) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z300,Z5138,Z300,Z300⟩,⟨(R u82 Z1347 82),Z6258,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2153,(R (R Z7160 u116 116) u122 122),Z2153,Z2153⟩,⟨Z3325,(R (R Z7749 u98 98) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z497,Z5371,Z497,Z497⟩,⟨(R u32 Z1523 32),Z6506,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,(R (R Z7284 u118 118) u122 122),Z2305,Z2305⟩,Z3560⟩,⟨⟨Z634,Z5692,Z634,Z634⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6808 u98 98),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z7434 u77 77) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3763⟩⟩,⟨⟨⟨Z183,Z4916,Z183,Z183⟩,⟨(R u82 Z1138 82),(R Z6092 u122 122),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2016,(R (R Z7041 u21 21) u85 85),Z2016,Z2016⟩,⟨(R (R Z3104 u116 116) u122 122),(R (R (R Z7657 u21 21) u85 85) u122 122),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨Z342,Z5186,Z342,Z342⟩,⟨Z1398,(R Z6324 u77 77),Z1398,Z1398⟩,⟨Z2205,(R Z7194 u77 77),Z2205,Z2205⟩,⟨Z3390,(R Z7821 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z521,Z5459,Z521,Z521⟩,⟨Z1570,(R Z6590 u122 122),Z1570,Z1570⟩,⟨Z2338,(R (R (R Z7333 u21 21) u85 85) u98 98),Z2338,Z2338⟩,Z3616⟩,⟨⟨Z715,Z5735,Z715,Z715⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6841 u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2482 112),(R Z7461 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5008,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1221 32),Z6142,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z7098,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3165,(R (R (R Z7676 u21 21) u85 85) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z391,Z5247,Z391,Z391⟩,⟨(R u32 Z1424 32),Z6442,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,(R (R (R Z7228 u21 21) u85 85) u98 98),Z2231,Z2231⟩,Z3428⟩,⟨⟨Z548,Z5603,Z548,Z548⟩,⟨(R u96 Z1604 96),(R Z6670 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R Z7355 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3656⟩,⟨⟨Z743,Z5788,Z743,Z743⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6898 u122 122),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2647,(R (R (R Z7572 u21 21) u85 85) u116 116),Z2647,Z2647⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4777,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u114 (R u82 Z922 82) 114),Z5867,(R u114 (R u82 Z922 82) 114),(R u114 (R u82 Z922 82) 114)⟩,⟨Z1931,Z6969,Z1931,Z1931⟩,⟨Z2959,Z7616,Z2959,Z2959⟩⟩,⟨⟨Z287,Z5077,Z287,Z287⟩,⟨(R (R Z1305 u81 81) u121 121),Z6206,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2113,(R Z7130 u98 98),Z2113,Z2113⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7713 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z477,Z5292,Z477,Z477⟩,⟨(R Z1490 u21 21),(R (R (R Z6476 u21 21) u85 85) u118 118),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2261 48),(R Z7255 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3505⟩,⟨⟨Z605,Z5652,Z605,Z605⟩,⟨(R u96 Z1651 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),(R (R Z7417 u77 77) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3713⟩⟩,⟨⟨⟨Z141,Z4856,Z141,Z141⟩,⟨(R u82 Z1016 82),Z5996,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6987 u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7643 u21 21) u85 85) u98 98),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z310,Z5144,Z310,Z310⟩,⟨Z1374,Z6286,Z1374,Z1374⟩,⟨Z2159,(R Z7173 u77 77),Z2159,Z2159⟩,⟨Z3333,(R (R (R Z7754 u98 98) u116 116) u118 118),Z3333,Z3333⟩⟩,⟨⟨Z504,Z5411,Z504,Z504⟩,⟨(R u32 Z1534 32),(R Z6544 u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,(R Z7296 u77 77),Z2312,Z2312⟩,Z3566⟩,⟨⟨Z642,Z5706,Z642,Z642⟩,⟨Z1770,(R (R Z6821 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u48 Z2466 48),(R (R Z7438 u77 77) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3828⟩⟩,⟨⟨⟨Z187,Z4926,Z187,Z187⟩,⟨(R u119 Z1181 119),(R Z6110 u77 77),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2021,(R Z7047 u116 116),Z2021,Z2021⟩,⟨Z3115,(R (R (R Z7661 u21 21) u85 85) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R Z349 u67 67),Z5203,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1403,(R (R Z6330 u77 77) u118 118),Z1403,Z1403⟩,⟨Z2212,(R Z7200 u77 77),Z2212,Z2212⟩,⟨Z3395,(R (R Z7835 u116 116) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z531,Z5480,Z531,Z531⟩,⟨(R u32 Z1576 32),(R Z6608 u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2346 u77 77),(R (R (R Z7337 u21 21) u85 85) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3620⟩,⟨⟨(R Z720 u77 77),Z5743,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1821,(R Z6850 u116 116),Z1821,Z1821⟩,⟨(R u112 Z2487 112),(R (R Z7468 u77 77) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3866⟩⟩,⟨⟨⟨Z247,Z5053,Z247,Z247⟩,⟨(R u96 Z1236 96),(R Z6160 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z7105,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3182,(R (R (R Z7685 u21 21) u85 85) u122 122),Z3182,Z3182⟩⟩,⟨⟨Z404,Z5251,Z404,Z404⟩,⟨(R u32 Z1431 32),(R (R Z6452 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,(R (R (R Z7232 u21 21) u85 85) u116 116),Z2236,Z2236⟩,Z3434⟩,⟨⟨(R Z559 u67 67),Z5615,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1608 96),(R Z6685 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z7360 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3663⟩,⟨⟨Z749,Z5815,Z749,Z749⟩,⟨Z1873,Z6908,Z1873,Z1873⟩,⟨Z2750,(R (R Z7577 u21 21) u85 85),Z2750,Z2750⟩,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4757,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z775,Z5835,Z775,Z775⟩,⟨Z1901,Z6923,Z1901,Z1901⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7589 u98 98),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z263,Z5060,Z263,Z263⟩,⟨Z1254,(R Z6176 u77 77),Z1254,Z1254⟩,⟨(R u112 Z2073 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3224,(R Z7696 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z446 65),Z5257,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1446 96),(R (R Z6460 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2241,(R Z7238 u98 98),Z2241,Z2241⟩,Z3443⟩,⟨⟨Z565,Z5625,Z565,Z565⟩,⟨(R u32 Z1637 32),Z6731,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2401,Z7375,Z2401,Z2401⟩,Z3675⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4831,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R Z930 u81 81) 82),Z5872,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1943,(R (R Z6974 u21 21) u85 85),Z1943,Z1943⟩,⟨Z2999,(R Z7630 u122 122),Z2999,Z2999⟩⟩,⟨⟨Z293,Z5108,Z293,Z293⟩,⟨(R Z1329 u18 18),(R Z6224 u122 122),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7142 u122 122),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7724 u118 118) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z483 u9 9),Z5306,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1515 u77 77),(R (R Z6488 u21 21) u85 85),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2279 112),(R Z7266 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3528⟩,⟨⟨Z617,Z5679,Z617,Z617⟩,⟨(R u96 Z1656 96),(R Z6780 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3741⟩⟩,⟨⟨⟨Z158,Z4900,Z158,Z158⟩,⟨(R u82 Z1027 82),Z6034,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z2001 u55 55),(R (R Z6996 u98 98) u118 118),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3054,(R (R (R (R Z7649 u21 21) u85 85) u98 98) u122 122),Z3054,Z3054⟩⟩,⟨⟨Z328,Z5164,Z328,Z328⟩,⟨Z1381,(R (R (R Z6304 u21 21) u77 77) u85 85),Z1381,Z1381⟩,⟨(R Z2184 u98 98),(R Z7182 u116 116),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3352,(R Z7768 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z509,Z5436,Z509,Z509⟩,⟨(R u96 Z1549 96),(R Z6564 u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2318,(R (R Z7302 u77 77) u118 118),Z2318,Z2318⟩,Z3575⟩,⟨⟨Z677,Z5720,Z677,Z677⟩,⟨(R u51 Z1784 51),(R (R Z6827 u21 21) u85 85),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2475 112),(R (R Z7446 u77 77) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3842⟩⟩,⟨⟨⟨Z194,Z4934,Z194,Z194⟩,⟨(R u32 Z1203 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3147,(R (R (R Z7667 u21 21) u85 85) u116 116),Z3147,Z3147⟩⟩,⟨⟨Z372,Z5230,Z372,Z372⟩,⟨Z1409,(R (R Z6402 u21 21) u85 85),Z1409,Z1409⟩,⟨Z2224,Z7220,Z2224,Z2224⟩,Z3417⟩,⟨⟨(R Z536 u9 9),Z5506,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1581 32),(R Z6632 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),(R Z7343 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3641⟩,⟨⟨Z736,Z5748,Z736,Z736⟩,⟨Z1843,(R Z6864 u118 118),Z1843,Z1843⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7477 u77 77) u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4767,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5849,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1919 u97 97),(R (R Z6941 u77 77) u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7595 u98 98),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z276,Z5066,Z276,Z276⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6186 u21 21) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2083,(R (R Z7116 u21 21) u85 85),Z2083,Z2083⟩,⟨(R u119 Z3248 119),Z7703,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z459,Z5264,Z459,Z459⟩,⟨(R u96 Z1456 96),(R (R Z6465 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R Z7242 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3449⟩,⟨⟨Z575,Z5634,Z575,Z575⟩,⟨(R u96 Z1644 96),(R Z6742 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R (R Z7383 u116 116) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4841,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z967,Z5958,Z967,Z967⟩,⟨Z1954,(R (R (R Z6979 u21 21) u85 85) u122 122),Z1954,Z1954⟩,⟨Z3009,(R (R Z7634 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z297,Z5131,Z297,Z297⟩,⟨(R u82 Z1338 82),(R (R Z6246 u21 21) u85 85),(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2144,(R Z7152 u116 116),Z2144,Z2144⟩,⟨Z3319,(R (R Z7743 u98 98) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z489,Z5362,Z489,Z489⟩,⟨Z1519,Z6498,Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R (R Z7278 u116 116) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3555⟩,⟨⟨Z628,Z5685,Z628,Z628⟩,⟨Z1725,(R (R Z6787 u77 77) u116 116),Z1725,Z1725⟩,⟨(R u112 Z2437 112),(R (R (R (R Z7429 u21 21) u77 77) u85 85) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3760⟩⟩,⟨⟨⟨Z178,Z4910,Z178,Z178⟩,⟨(R Z1119 u21 21),(R Z6078 u116 116),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u119 Z2009 119),(R Z7030 u118 118),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7653 u21 21) u85 85),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z336,Z5183,Z336,Z336⟩,⟨Z1394,(R Z6318 u77 77),Z1394,Z1394⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z7191 u77 77),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3380,(R Z7811 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z518,Z5451,Z518,Z518⟩,⟨(R u96 Z1559 96),(R Z6578 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,(R Z7326 u116 116),Z2332,Z2332⟩,Z3613⟩,⟨⟨Z695,Z5728,Z695,Z695⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6836 u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2479 112),(R (R Z7452 u77 77) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5001,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1216 32),(R Z6132 u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R (R Z7077 u77 77) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7672 u21 21) u85 85),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z380,Z5243,Z380,Z380⟩,⟨(R u32 Z1414 32),(R Z6426 u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2228,Z7225,Z2228,Z2228⟩,Z3424⟩,⟨⟨Z542,Z5583,Z542,Z542⟩,⟨(R u96 Z1601 96),(R (R Z6664 u116 116) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R Z7348 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3647⟩,⟨⟨Z740,Z5752,Z740,Z740⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6889 u21 21) u85 85),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u51 Z2637 51),(R (R Z7569 u21 21) u85 85),(R u51 Z2637 51),(R u51 Z2637 51)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5864,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1924,(R Z6961 u98 98),Z1924,Z1924⟩,⟨(R u119 Z2876 119),(R Z7612 u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z283,Z5070,Z283,Z283⟩,⟨(R Z1301 u81 81),(R Z6196 u98 98),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7122 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z3255 119),(R Z7709 u122 122),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z473,Z5284,Z473,Z473⟩,⟨Z1476,(R (R (R Z6472 u21 21) u85 85) u116 116),Z1476,Z1476⟩,⟨(R u48 Z2255 48),(R Z7250 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3456⟩,⟨⟨Z593,Z5648,Z593,Z593⟩,⟨(R u96 Z1648 96),Z6755,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4851,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,(R (R Z5982 u21 21) u85 85),Z989,Z989⟩,⟨(R (R Z1973 u98 98) u118 118),Z6983,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z3035,(R (R (R Z7638 u21 21) u85 85) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z305,Z5140,Z305,Z305⟩,⟨(R u82 Z1350 82),(R Z6272 u116 116),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2154,(R Z7161 u116 116),Z2154,Z2154⟩,⟨Z3326,(R (R Z7751 u98 98) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z498,Z5372,Z498,Z498⟩,⟨(R u32 Z1531 32),Z6528,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R Z7285 u118 118),Z2306,Z2306⟩,Z3561⟩,⟨⟨Z638,Z5702,Z638,Z638⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6812 u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2460 48),(R Z7435 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3764⟩⟩,⟨⟨⟨Z184,Z4918,Z184,Z184⟩,⟨(R (R Z1145 u85 85) u118 118),Z6102,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u119 Z2017 119),Z7044,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3105,(R (R Z7658 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z346,Z5189,Z346,Z346⟩,⟨Z1400,(R (R Z6326 u77 77) u116 116),Z1400,Z1400⟩,⟨Z2209,(R (R Z7196 u77 77) u116 116),Z2209,Z2209⟩,⟨Z3392,(R (R Z7824 u118 118) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z522,Z5460,Z522,Z522⟩,⟨(R u32 Z1573 32),Z6594,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2343 u77 77),(R (R Z7334 u21 21) u85 85),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3617⟩,⟨⟨Z716,Z5736,Z716,Z716⟩,⟨Z1818,(R (R Z6842 u98 98) u116 116),Z1818,Z1818⟩,⟨(R u112 Z2483 112),(R (R Z7462 u77 77) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5028,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1229 96),(R Z6146 u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z7099,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3167,(R (R (R Z7677 u21 21) u85 85) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z392,Z5248,Z392,Z392⟩,⟨(R u32 Z1425 32),Z6446,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,(R (R Z7229 u21 21) u85 85),Z2232,Z2232⟩,Z3430⟩,⟨⟨Z550,Z5604,Z550,Z550⟩,⟨(R u96 Z1605 96),(R Z6672 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R (R Z7356 u98 98) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3658⟩,⟨⟨Z744,Z5801,Z744,Z744⟩,⟨(R Z1869 u116 116),(R (R Z6905 u21 21) u85 85),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2648,(R (R (R Z7573 u21 21) u85 85) u118 118),Z2648,Z2648⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4779,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z923 82),Z5868,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1934,Z6970,Z1934,Z1934⟩,⟨Z2962,(R (R Z7618 u116 116) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z288,Z5091,Z288,Z288⟩,⟨(R (R Z1306 u81 81) u121 121),Z6208,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2116,(R (R Z7131 u98 98) u116 116),Z2116,Z2116⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7715 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z478,Z5298,Z478,Z478⟩,⟨Z1499,(R (R (R Z6481 u21 21) u85 85) u122 122),Z1499,Z1499⟩,⟨(R u112 Z2269 112),Z7257,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3509⟩,⟨⟨Z606,Z5658,Z606,Z606⟩,⟨(R u96 Z1652 96),Z6768,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),(R (R Z7418 u77 77) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3716⟩⟩,⟨⟨⟨Z146,Z4875,Z146,Z146⟩,⟨(R u82 Z1017 82),(R Z6008 u116 116),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1977,(R Z6989 u122 122),Z1977,Z1977⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z7644 u21 21) u85 85) u98 98),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z321,Z5145,Z321,Z321⟩,⟨Z1375,Z6290,Z1375,Z1375⟩,⟨Z2162,(R (R Z7176 u21 21) u85 85),Z2162,Z2162⟩,⟨Z3335,(R (R (R Z7756 u98 98) u116 116) u122 122),Z3335,Z3335⟩⟩,⟨⟨Z505,Z5414,Z505,Z505⟩,⟨(R u32 Z1535 32),(R (R Z6548 u98 98) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,(R (R Z7297 u77 77) u98 98),Z2313,Z2313⟩,Z3568⟩,⟨⟨(R Z643 u9 9),Z5707,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u51 Z1771 51),(R (R Z6822 u21 21) u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2471 48),(R (R Z7439 u77 77) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3829⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4929,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1191,(R Z6112 u77 77),Z1191,Z1191⟩,⟨(R u119 Z2022 119),(R Z7050 u122 122),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3121,(R (R (R Z7662 u21 21) u85 85) u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z351 u67 67),Z5209,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1404,(R (R Z6340 u77 77) u122 122),Z1404,Z1404⟩,⟨Z2214,(R (R Z7215 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3397,(R (R Z7840 u116 116) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z532,Z5491,Z532,Z532⟩,⟨(R u32 Z1577 32),(R Z6610 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2347 u77 77),(R (R (R Z7338 u21 21) u85 85) u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3632⟩,⟨⟨(R Z721 u77 77),Z5744,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1822,Z6854,Z1822,Z1822⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7469 u77 77) u118 118),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3868⟩⟩,⟨⟨⟨Z250,Z5056,Z250,Z250⟩,⟨(R u96 Z1241 96),Z6162,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),(R (R Z7107 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3184,(R (R Z7687 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z405,Z5252,Z405,Z405⟩,⟨(R u32 Z1432 32),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,(R (R (R Z7233 u21 21) u85 85) u118 118),Z2237,Z2237⟩,Z3436⟩,⟨⟨(R Z560 u67 67),Z5618,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1628 32),(R Z6686 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),(R Z7361 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3665⟩,⟨⟨(R Z771 u77 77),Z5816,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6911 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2754,(R Z7578 u98 98),Z2754,Z2754⟩,Z4738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23762 ok23762)
