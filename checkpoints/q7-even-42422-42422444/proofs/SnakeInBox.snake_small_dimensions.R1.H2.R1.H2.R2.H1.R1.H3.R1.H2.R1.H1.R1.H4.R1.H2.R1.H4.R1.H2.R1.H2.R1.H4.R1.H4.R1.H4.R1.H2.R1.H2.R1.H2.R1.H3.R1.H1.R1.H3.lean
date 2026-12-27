import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s34111 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3342701) (lf 8781415882289246978086) (lf 1138823)) (node (lf 97318390243469) (lf 9297996775047603634216) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769480) (lf 1135019264740130892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 9076680864566774104072) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401546) (lf 9150485859658302554128) (lf 1062977067354521704) (lf 918828891648401546)) (node (lf 12282405043) (lf 963864886713696300) (lf 12282405043) (lf 12282405043)) (node (lf 113813078204559) (lf 1157518572118163468) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549845) (lf 134149948997646) (lf 16980549845) (lf 16980549845))) (node (node (lf 972878685320454292) (lf 7896044216647034552344) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1414197357364871227) (lf 7379535397975390371892) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135254830145734) (lf 141300398768196) (lf 135254830145734) (lf 135254830145734)) (node (lf 115457138711704186097745982) (lf 1126035156705951862) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 100616656707719) (lf 918820094346887196) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564849) (lf 9298059835337991585850) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 1071964474259128388) (lf 8523604055) (lf 8523604055)) (node (lf 3326251) (lf 127556637229126) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188989886728962057) (lf 3219847) (lf 8560181054193896308774) (lf 1188989886728962057)) (node (lf 61026049810471) (lf 8043735271623384268840) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 8855419056655101018196) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 6715317487938654404632) (lf 9076843027138708570180) (lf 113810124972175)) (node (lf 101716973625493) (lf 9297978763947629002798) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965263) (lf 1157518572252381198) (lf 7583965263) (lf 7583965263)) (node (lf 136905775308983) (lf 8781695092272004923406) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020239958028) (lf 7896161310237346398232) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9224227824150619963546) (lf 8043735278220454035508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885013) (lf 1157536165915082788) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 107763145932836) (lf 3514795) (lf 3514795))) (node (node (lf 97318121824421) (lf 7379481342685233922078) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463857270853) (lf 9298122885732774887482) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 663585) (lf 1157552661139882058) (lf 663585) (lf 663585)) (node (lf 3440961) (lf 130857722298476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597722763) (lf 3539327) (lf 7453367404769078444074) (lf 9597722763)) (node (lf 131403384971407) (lf 7600842279266732589100) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629963) (lf 9298239996915272777818) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129856946257) (lf 9076545758776975998988) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 82209907356971112272592904) (lf 6641584554839210524696) (lf 9076870052035007725642) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 7822347324439237607470) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027399313) (lf 141303083073644) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302812360920) (lf 16375775348) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 105014032031887) (lf 7822176177757792567324) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107357) (lf 7896107283534492270646) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051466) (lf 1157554857747251238) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3490065) (lf 130853024677926) (lf 3490065) (lf 3490065))) (node (node (lf 8560118009301034107016) (lf 9298113863140357341214) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 118211393167559) (lf 7896161336625625464904) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 1157562559160598638) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195211) (lf 97867944640554) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1206988891270283277) (lf 7600815242275805528080) (lf 1098986073164251204) (lf 1206988891270283277)) (node (lf 3288702993) (lf 8043681230626878980140) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 1157516372826439688) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 8781695091172493295628) (lf 2056437) (lf 2056437))) (node (node (lf 117110136316053) (lf 7379508360984463310872) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 9298140893534214635566) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269854716100) (lf 13154656324) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732084845) (lf 107764086112324) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1315079681447624741) (lf 6863008536317934354460) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8523341871) (lf 7896161326730020814902) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 107764086218820) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 13557448778) (lf 3195173) (lf 3195173))) (node (node (lf 24741897609229) (lf 7527082322370501181480) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 927853681880711244) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032745) (lf 108860778528776) (lf 8121032745) (lf 8121032745)) (node (lf 3424597) (lf 1126035157108605046) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 13355786375) (lf 3457393) (lf 1044932981225750566) (lf 13355786375)) (node (lf 130304812884133) (lf 7896107275837910876200) (lf 130304812884133) (lf 130304812884133)) (node (lf 181425459003467) (lf 9298122896727891165262) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639378441600868396) (lf 9076707886164538376200) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 25840603766799) (lf 918813497277120528) (lf 1126027462137823336) (lf 25840603766799)) (node (lf 1482805) (lf 9298239971626505338924) (lf 1482805) (lf 1482805)) (node (lf 131406606491847) (lf 1157533965281181708) (lf 131406606491847) (lf 131406606491847)) (node (lf 136905641074869) (lf 801732002666823694) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407194837147) (lf 8043681219631762702360) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393259) (lf 7896107282434980642868) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401625) (lf 141302814687336) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 1458330) (lf 1056893) (lf 1056893))) (node (node (lf 95668787273862) (lf 8043735265026314502172) (lf 95668787273862) (lf 95668787273862)) (node (lf 1548465) (lf 8043699252721969889338) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 1157560357318737988) (lf 8523603999) (lf 8523603999)) (node (lf 3359023) (lf 135253218738246) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 8781559997477323096102) (lf 92919001325703)) (node (lf 91277957943850287122137102) (lf 8855401018067335692328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458688525) (lf 9150666041026793046100) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826572574767) (lf 129751768203276) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911367) (lf 7600761203478323494936) (lf 8560199086184591867974) (lf 96217938911367)) (node (lf 134702859460773) (lf 837765196658720814) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448785) (lf 1157552657113350158) (lf 5436448785) (lf 5436448785)) (node (lf 66528306077785) (lf 9224480000436622770190) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572230797) (lf 8043744270026546003992) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124085) (lf 9298122882434240004148) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 1157559255659610148) (lf 16711884953) (lf 16711884953)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217))) (node (node (lf 128104984289447) (lf 7896017198347805163550) (lf 128104984289447) (lf 128104984289447)) (node (lf 178126521466949) (lf 981886981804605498) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 1157562556744679498) (lf 1827025) (lf 1827025)) (node (lf 3547567) (lf 137454926381166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403045515) (lf 7600743184681767469072) (lf 8707755008982864412714) (lf 10403045515)) (node (lf 131404458745999) (lf 7822230229749414133804) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 1135026961321525338) (lf 114912724033677) (lf 114912724033677)) (node (lf 111225898279995991730552880) (lf 1044932979480920076) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 79724190736521) (lf 7895963151853741735960) (lf 9076870068527682142312) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 927837189206294574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745559) (lf 141303754162294) (lf 745559) (lf 745559)) (node (lf 9445854496202495295672) (lf 11946639508) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191210140627843104910) (lf 7822194192156302082076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091061) (lf 9298059833138968330294) (lf 16980091061) (lf 16980091061)) (node (lf 1126020867820175514) (lf 1157562554328760358) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3473689) (lf 11946770474) (lf 3473689) (lf 3473689))) (node (node (lf 163830319906859) (lf 1134993975972691998) (lf 163830319906859) (lf 163830319906859)) (node (lf 117661570236615) (lf 8855401035659521736776) (lf 117661570236615) (lf 117661570236615)) (node (lf 860199) (lf 666609719791681544) (lf 860199) (lf 860199)) (node (lf 3342667) (lf 111062621044810) (lf 3342667) (lf 3342667)))) (node (node (node (lf 86321394720907) (lf 8043555114444149587984) (lf 1044943977147334726) (lf 86321394720907)) (node (lf 7583703057) (lf 7896125292435443646508) (lf 7583703057) (lf 7583703057)) (node (lf 43435743043599) (lf 1157536164036034568) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056371) (lf 97866468147214) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519273109) (lf 8043591147639215128600) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639145) (lf 1080959576537169966) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 17248632906) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 130853830295662) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413531813) (lf 7896026204447548293148) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 9298122883533751631926) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 111062620840010) (lf 14832853149) (lf 14832853149)) (node (lf 3326245) (lf 16376021108) (lf 3326245) (lf 3326245))) (node (node (lf 90671650296583557193433100) (lf 810740300359565352) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 954875279644983372) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 97866870751240) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473751) (lf 7305676355290286866468) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 891803995215036551) (lf 3309941) (lf 1107983376009052198) (lf 891803995215036551)) (node (lf 8707709976289488486564) (lf 7822338313941447966760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410282221707) (lf 9150666037728258162766) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091565) (lf 9933258764) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1216014782356914191) (lf 8043735258429244735504) (lf 1108016362163191918) (lf 1216014782356914191)) (node (lf 11363716799950966136868) (lf 7822230230848925761582) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8781650092566125297862) (lf 1157559254048997388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 891810592284262414) (lf 8523817079) (lf 8523817079))) (node (node (lf 837756402579759242) (lf 7896125281440327368728) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 105015911211163) (lf 7822338320538517733428) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 141304022646906) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 15570518120) (lf 2105593) (lf 2105593))) (node (node (lf 22542605918217) (lf 963856090620674076) (lf 22542605918217) (lf 22542605918217)) (node (lf 1515681) (lf 8043708259921224646714) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 1157552660871446598) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 130855440597066) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187435657) (lf 3506557) (lf 9076870032243798425638) (lf 110511187435657)) (node (lf 97318524477583) (lf 981877086199955496) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 1135023662786642004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507191861423) (lf 137448349712396) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6420178585566483398790) (lf 702645113209454616) (lf 9076843028238220197958) (lf 6420178585566483398790)) (node (lf 9002857885867424759972) (lf 9150485876150976970798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448525) (lf 1157560353694859278) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445145505848) (lf 11409719338) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730837) (lf 981868290106933272) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074925) (lf 9298239976024551850036) (lf 4094074925) (lf 4094074925)) (node (lf 8255135819) (lf 765703206922960934) (lf 8255135819) (lf 8255135819)) (node (lf 3293453) (lf 137449960325156) (lf 3293453) (lf 3293453))) (node (node (lf 128104984289445) (lf 9150485867354883948574) (lf 128104984289445) (lf 128104984289445)) (node (lf 13691846853) (lf 9298276008120105762874) (lf 13691846853) (lf 13691846853)) (node (lf 1810641) (lf 1157560359734657128) (lf 1810641) (lf 1810641)) (node (lf 3260741) (lf 882795697253416996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624369291) (lf 7822122127965194256400) (lf 9076843012845057409066) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 7822239236948668891180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 1135043453995942008) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107185) (lf 1107983374264221708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114908697043081) (lf 8043555118842196099096) (lf 9224480052113669275756) (lf 114908697043081)) (node (lf 1107989974220161190) (lf 9150539919346505515054) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12544308438262711230532) (lf 11007172644) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727731871803) (lf 97867676155942) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270361) (lf 6862999529118679597084) (lf 270361) (lf 270361)) (node (lf 1564735) (lf 8043699250522946633782) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1157533967294447658) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 127554758180906) (lf 3391773) (lf 3391773))) (node (node (lf 96218878664843) (lf 7527055300772736909352) (lf 96218878664843) (lf 96218878664843)) (node (lf 1646665) (lf 9298140907827865796680) (lf 1646665) (lf 1646665)) (node (lf 974919) (lf 9076437670186895654920) (lf 974919) (lf 974919)) (node (lf 3359055) (lf 135251876855926) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112710479093899) (lf 7379508356586416799760) (lf 1107994371930636358) (lf 112710479093899)) (node (lf 16174686383) (lf 9298086849239174463532) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 1157559253780561928) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867061) (lf 10335928334) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261056276323049480) (lf 7527091320773662916632) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12416622745) (lf 6863008549512073887796) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856315822150) (lf 17248927854) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445872513900345131196) (lf 1062957274131955780) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12080971941) (lf 7822320292945868685340) (lf 12080971941) (lf 12080971941)) (node (lf 860289795624386718) (lf 9150666024534118629430) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16980353229) (lf 141303217537134) (lf 16980353229) (lf 16980353229)) (node (lf 3457321) (lf 111063828348996) (lf 3457321) (lf 3457321))) (node (node (lf 97318390292621) (lf 7896026211044618059816) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 9150566957436944203852) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 9076545756577952743432) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440993) (lf 8560181053094384680996) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 40134926016521) (lf 3449251) (lf 8707745999584586399782) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 8855364989270316662824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113263389532298) (lf 1135020364251758670) (lf 113263389532298) (lf 113263389532298)) (node (lf 138554573168812) (lf 90169349013516) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 87420906365063) (lf 1080943083862753296) (lf 1126035158719217782) (lf 87420906365063)) (node (lf 103915996995733) (lf 9297969756748374245422) (lf 103915996995733) (lf 103915996995733)) (node (lf 8781650092566125265038) (lf 17248141326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440148023) (lf 9076680867865308987406) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983952621706) (lf 7822347312344609701912) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 138001260044443) (lf 918833288486420532) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384969) (lf 97867541782564) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 16510042230) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 1134992876461064220) (lf 57727112224777) (lf 57727112224777)) (node (lf 2105505) (lf 8043735281518988918842) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 1098987168514752545) (lf 778321) (lf 778321)) (node (lf 3391803) (lf 130857453863016) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900803498022609030) (lf 3408255) (lf 909824992672825386) (lf 900803498022609030)) (node (lf 96218744414351) (lf 9298275998224501112872) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 1080981566769725526) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436039342) (lf 801732002532605964) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7600842271574581174406) (lf 7822131139562495524888) (lf 9224480031222948347974) (lf 7600842271574581174406)) (node (lf 11437512784544570728486) (lf 7896125293534955274286) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027432137) (lf 17248436372) (lf 14027432137) (lf 14027432137)) (node (lf 136905775456473) (lf 13557203018) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8117414157133615890572) (lf 7526983236581629083676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 7822257256844736544822) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 141299190906918) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260687) (lf 108862791794726) (lf 3260687) (lf 3260687))) (node (node (lf 128105521160329) (lf 918821193858514974) (lf 128105521160329) (lf 128105521160329)) (node (lf 47834058006599) (lf 7822347338732888768584) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 1157560360003092588) (lf 2105561) (lf 2105561)) (node (lf 3457353) (lf 891803996019802150) (lf 3457353) (lf 3457353)))) (node (node (node (lf 24740957921293) (lf 7379409277394614468624) (lf 909834888814346308) (lf 24740957921293)) (node (lf 3288719401) (lf 7527109346167288709164) (lf 3288719401) (lf 3288719401)) (node (lf 8707800064226900869260) (lf 141297177395208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107209818288) (lf 8707754992490189996044) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7674638256168252850312) (lf 7895990173451506008088) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 9150548926545760272430) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 1458209) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980598971) (lf 882798995385647146) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319065) (lf 7896017197248293535772) (lf 1319065) (lf 1319065)) (node (lf 8523341883) (lf 7896134305132256542774) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 1157555957527330858) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 135251339690026) (lf 3359007) (lf 3359007))) (node (node (lf 95669055742090) (lf 9150368779262130241576) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535120437257) (lf 1117002667207360584) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098345) (lf 91268592222216) (lf 8121098345) (lf 8121098345)) (node (lf 3277139) (lf 1044943975536721990) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112711552868493) (lf 819734305474789392) (lf 1071967773934862410) (lf 112711552868493)) (node (lf 11879653521) (lf 9298113870836938735660) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 17248124940) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407238955171892) (lf 108861181181966) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 101715094446217) (lf 8043600154838469885976) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 7822239241346715402292) (lf 16711622809) (lf 16711622809)) (node (lf 122060287959238) (lf 17248993398) (lf 122060287959238) (lf 122060287959238)) (node (lf 69827243729007) (lf 1126027460124557416) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3691323431) (lf 7822338307344378200092) (lf 3691323431) (lf 3691323431)) (node (lf 466993) (lf 7822320309438543102010) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 141304022843514) (lf 6376087631) (lf 6376087631)) (node (lf 3195179) (lf 134153572876356) (lf 3195179) (lf 3195179))) (node (node (lf 130303739125925) (lf 7379535391378320605224) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 9298239989218691383372) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033337000) (lf 1062947377721999368) (lf 131957033337000) (lf 131957033337000)) (node (lf 3539297) (lf 801734203300724774) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 1130630) (lf 3285391) (lf 9076563787469136674854) (lf 1130630)) (node (lf 130304007577765) (lf 837761898123837480) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 7896161339924160348238) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 9002902895471056437256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453707914) (lf 9298059812248247402512) (lf 1071984266609279080) (lf 918828892453707914)) (node (lf 12550840499) (lf 8855419034664868462636) (lf 12550840499) (lf 12550840499)) (node (lf 131406606491851) (lf 141299190693900) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980549813) (lf 135249460641806) (lf 16980549813) (lf 16980549813))) (node (node (lf 972878685320454280) (lf 8043618169236979400728) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 103916399648939) (lf 7600896326860307644468) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 108862456938566) (lf 1777753) (lf 1777753)) (node (lf 115457138711701987074490430) (lf 11007115300) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100617059360903) (lf 7896134290838605381660) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564833) (lf 900822188511789114) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 1157555959272161348) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 129755660517446) (lf 3391789) (lf 3391789)))) (node (node (node (lf 84122371432583) (lf 3244411) (lf 8707755006783841157158) (lf 84122371432583)) (node (lf 34637770743823) (lf 8855392010868080934952) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162635) (lf 9150566961834990714964) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523751535) (lf 108861046964236) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198713999) (lf 6862891440528599253016) (lf 9076861041537218084932) (lf 113811198713999)) (node (lf 134702591025317) (lf 819750798149206062) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465169) (lf 1157532865903755278) (lf 5436465169) (lf 5436465169)) (node (lf 16577650871) (lf 9076842997451894620174) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 8043735262827291246616) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224218816401005428890) (lf 9298113875234985246772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 1157552658589745188) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 108862657576996) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 6715425577628246376478) (lf 101716168335525) (lf 101716168335525)) (node (lf 1459212463857270853) (lf 963872583295090746) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 1157555959674814538) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473729) (lf 135255768875116) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403029131) (lf 5829855753602429288464) (lf 8781532978078582079530) (lf 10403029131)) (node (lf 105015105872015) (lf 8855220876281263800364) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849485) (lf 1080983765792981082) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225898279995991999184976) (lf 7305676342096147333132) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907429036952849072140) (lf 6715371531134182948888) (lf 9076897073632771997770) (lf 82209907429036952849072140)) (node (lf 105015642841255) (lf 8855364992568851546158) (lf 105015642841255) (lf 105015642841255)) (node (lf 16174948497) (lf 141303217291374) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812360888) (lf 16509993078) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606218076303) (lf 7895963154052764991516) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091067) (lf 8043681236124437119030) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253801626) (lf 1157555957258895398) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375385) (lf 134151559610406) (lf 3375385) (lf 3375385))) (node (node (lf 1400875) (lf 9298122870339612098590) (lf 1400875) (lf 1400875)) (node (lf 113812943986823) (lf 8855392028460266979400) (lf 113812943986823) (lf 113812943986823)) (node (lf 909417) (lf 1157560360539963508) (lf 909417) (lf 909417)) (node (lf 3244363) (lf 882798995788300330) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1207006483456327693) (lf 756683910691487760) (lf 1107993272419008580) (lf 1207006483456327693)) (node (lf 7583703085) (lf 9298059827641410191404) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139655) (lf 1157518571849728008) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007219) (lf 9076842996352382992396) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 7527082313574408159256) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 981880384734838830) (lf 8120639529) (lf 8120639529)) (node (lf 990910679573102740) (lf 13288874054) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 68727732084829) (lf 111062620995658) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 160531650773029) (lf 7379517370382741323804) (lf 160531650773029) (lf 160531650773029)) (node (lf 8523341855) (lf 9298113876334496874550) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 141300398964804) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 15570714728) (lf 3227941) (lf 3227941))) (node (node (lf 59926403964965) (lf 7822230227550390878248) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 7896161338824648720460) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 127552476479496) (lf 7047028777) (lf 7047028777)) (node (lf 3539285) (lf 801732004143218724) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 11208351879) (lf 3482023) (lf 1062947379735265318) (lf 11208351879)) (node (lf 130303739076749) (lf 8043681228427855724584) (lf 130303739076749) (lf 130303739076749)) (node (lf 181425459019851) (lf 963883578411368526) (lf 181425459019851) (lf 181425459019851)) (node (lf 1639371844329504812) (lf 9076842994153359736840) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43432789811215) (lf 9150512881256066826256) (lf 1071986465632534636) (lf 43432789811215)) (node (lf 64325524299813) (lf 1080958477025542188) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609439662223) (lf 1157552656979132428) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664330421) (lf 8560036925811680657422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073885339) (lf 9298059816646293913624) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001394393243) (lf 8043681235024925491252) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 141303083122796) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 13154598980) (lf 1056889) (lf 1056889))) (node (node (lf 100066833784966) (lf 9298113862040845713436) (lf 100066833784966) (lf 100066833784966)) (node (lf 1548449) (lf 8855355991966666555450) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 1126007667169984545) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 137452242026566) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 9076707902657212792870) (lf 110511187370119)) (node (lf 97318524510375) (lf 9150548923247225389096) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710733) (lf 9298239993616737894484) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856700463) (lf 130851279847436) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113810124955783) (lf 7822122132363240767512) (lf 8781560015069509140550) (lf 113810124955783)) (node (lf 134702859460757) (lf 7600959373956556062766) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583965257) (lf 1157554856136638478) (lf 7583965257) (lf 7583965257)) (node (lf 66528306077753) (lf 1261716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730843) (lf 9298122867041077215256) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124077) (lf 963869284760207412) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 1157560355171254308) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178765) (lf 130852890460196) (lf 3178765) (lf 3178765))) (node (node (lf 128105521160359) (lf 7822239229252087496734) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747322053) (lf 9150666026733141884986) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 1157554862176436328) (lf 2105567) (lf 2105567)) (node (lf 3178821) (lf 135256305746036) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11476787339) (lf 7822104113566684741648) (lf 8781541985277836836906) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 7896017206044386557996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 9298276037806919712880) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279994892218925104) (lf 1062947377990434828) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 97316511015053) (lf 756688308737998872) (lf 9076897090125446414440) (lf 97316511015053)) (node (lf 1107989974287311026) (lf 7896161322331974303790) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 185823505596500) (lf 141304022597754) (lf 185823505596500) (lf 185823505596500)) (node (lf 2056315) (lf 135250266194038) (lf 2056315) (lf 2056315))) (node (node (lf 999903581619609742) (lf 7895981168451274506268) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12684992669) (lf 900819989488533558) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331803290) (lf 97867944697898) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490073) (lf 107763548586026) (lf 3490073) (lf 3490073))) (node (node (lf 163831125213227) (lf 6420241649148895789096) (lf 163831125213227) (lf 163831125213227)) (node (lf 113263121064070) (lf 9150548940839411433544) (lf 113263121064070) (lf 113263121064070)) (node (lf 974959) (lf 76974940848136) (lf 974959) (lf 974959)) (node (lf 3391821) (lf 127555295461480) (lf 3391821) (lf 3391821)))) (node (node (node (lf 95117487743115) (lf 8855211853688846254096) (lf 1062958375656849478) (lf 95117487743115)) (node (lf 11879702701) (lf 8043699245025388494892) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556239) (lf 1157552656710696968) (lf 61028197556239) (lf 61028197556239)) (node (lf 137455464251570) (lf 891794099609845774) (lf 137455464251570) (lf 137455464251570))) (node (node (lf 116560313385109) (lf 9297969744653746339864) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416639129) (lf 9298276001523035996206) (lf 12416639129) (lf 12416639129)) (node (lf 6376054855) (lf 15570575464) (lf 6376054855) (lf 6376054855)) (node (lf 114852675792886373586534460) (lf 134152365178996) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 98967590600869) (lf 819740902544556060) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819292335) (lf 963870384271835190) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 141300801617994) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 16510238838) (lf 3211559) (lf 3211559))) (node (node (lf 90673421238059478307651596) (lf 6863008542915004121128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 9298122895628379537484) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 882790198487318536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 882803394505900068) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1122313) (lf 3252619) (lf 1125997774518566950) (lf 1122313)) (node (lf 8707655931444491223180) (lf 7896125290236420390952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410416439435) (lf 9298239990318203011150) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057627309) (lf 97866468130828) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1216014783430656015) (lf 9298113855443775946768) (lf 1126030760672706670) (lf 1216014783430656015)) (node (lf 101716973740197) (lf 7896017207143898185774) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191291231262545068174) (lf 1157560353560641548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511255) (lf 1044932979615137806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981871590655615114) (lf 8043699234030272217112) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 138001528610987) (lf 7896125296833490157620) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 1157516374705487908) (lf 5973286937) (lf 5973286937)) (node (lf 2105585) (lf 15838953580) (lf 2105585) (lf 2105585))) (node (node (lf 57727112241189) (lf 981870489130188828) (lf 57727112241189) (lf 57727112241189)) (node (lf 2105529) (lf 9298086856935755857978) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 1157554859894734918) (lf 14967038111) (lf 14967038111)) (node (lf 3424567) (lf 134153975529546) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110512261177481) (lf 3539325) (lf 9224480013630762303526) (lf 110512261177481)) (node (lf 131403519221927) (lf 9150666016837537234984) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 9298140915524447191126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16108085454) (lf 97866870784012) (lf 16108085454) (lf 16108085454))) (node (node (lf 7600770206283894702214) (lf 6420178589958019465240) (lf 9076861042636729712710) (lf 7600770206283894702214)) (node (lf 9002857885867424759956) (lf 900815591442022446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448521) (lf 1157562552718147598) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955257345633878072) (lf 1458324) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117288054694580748428) (lf 1080947481909264408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 1080962875072053300) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 1157518573862993958) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326221) (lf 93469628776486) (lf 3326221) (lf 3326221))) (node (node (lf 101716168319113) (lf 7822338308443889827870) (lf 101716168319113) (lf 101716168319113)) (node (lf 14228717765) (lf 1116994970625966138) (lf 14228717765) (lf 14228717765)) (node (lf 2105565) (lf 1157562558757945448) (lf 2105565) (lf 2105565)) (node (lf 3293509) (lf 765703206453198886) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13624500363) (lf 702640715162943504) (lf 9076870034442821681194) (lf 13624500363)) (node (lf 8781505959783715618958) (lf 7896026213243641315372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 141303082745889) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192074417) (lf 1125997772773736460) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6493974569610265067656) (lf 7379481339386699038744) (lf 9224480053213180903534) (lf 6493974569610265067656)) (node (lf 1515577) (lf 9298113871936450363438) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 11141390374) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243499579) (lf 891803995617148966) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270353) (lf 7379508363183486566428) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 9298077847537477845046) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 1157536166317735978) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 129753781469226) (lf 3440925) (lf 3440925))) (node (node (lf 102816082649227) (lf 7600842277067709333544) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729259987013) (lf 981894678385999944) (lf 57729259987013) (lf 57729259987013)) (node (lf 974887) (lf 9933225992) (lf 974887) (lf 974887)) (node (lf 3457359) (lf 137450900111482) (lf 3457359) (lf 3457359)))) (node (node (node (lf 112711552835723) (lf 8043591143241168617488) (lf 1126008770440151110) (lf 112711552835723)) (node (lf 11879686313) (lf 927836089694666796) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967755) (lf 1157503178955145228) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528305913909) (lf 91268994875406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1261056277933719577) (lf 7600878297068635340824) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16711622837) (lf 7379517383576880857140) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 16375881844) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345000124) (lf 1126007668915257412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12081004709) (lf 7896107269240841109532) (lf 12081004709) (lf 12081004709)) (node (lf 516129) (lf 1080963974583681078) (lf 516129) (lf 516129)) (node (lf 14832738461) (lf 141303620190324) (lf 14832738461) (lf 14832738461)) (node (lf 3506473) (lf 127556503011396) (lf 3506473) (lf 3506473))) (node (node (lf 130304007577771) (lf 8855256902879259574312) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 9298140910026889052236) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 882803392626851848) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473761) (lf 8707755005684329529380) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 40134926082057) (lf 3473785) (lf 8781532975879558823974) (lf 40134926082057)) (node (lf 1433647) (lf 9150512894450206359592) (lf 1433647) (lf 1433647)) (node (lf 119860459298954) (lf 8043744303011894837332) (lf 119860459298954) (lf 119860459298954)) (node (lf 131957301805228) (lf 91268860657676) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 96216999387271) (lf 1116971880881782800) (lf 8560181070686570725444) (lf 96216999387271)) (node (lf 99517816152213) (lf 810743598894448686) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092016033906830) (lf 141297580097550) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826975031351) (lf 8560181040999756775438) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 7896134288639582126104) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 7896134304032744914996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885015) (lf 141299190890532) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 16778477690) (lf 3416479) (lf 3416479))) (node (node (lf 89462576903014139050622984) (lf 6346436652957855711262) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9445588753034933305504) (lf 9298113878533520130106) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 1157559257941311558) (lf 761937) (lf 761937)) (node (lf 3350935) (lf 134155988795496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294115631238) (lf 3441023) (lf 1044932981494186026) (lf 900812294115631238)) (node (lf 131403384971431) (lf 1116985075021316136) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849541) (lf 1117010363788755030) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040706222) (lf 7305658327697637818380) (lf 16040706222) (lf 16040706222))) (node (node (lf 7600842271574514024582) (lf 7895918115857467949080) (lf 8781695125257353756746) (lf 7600842271574514024582)) (node (lf 1396180759832100919) (lf 8043699246124900122670) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16174948557) (lf 107762072191009) (lf 16174948557) (lf 16174948557)) (node (lf 136905775456441) (lf 15570468968) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302559) (lf 7600770212876601507868) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 7896044233139708969014) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 1157532867514368038) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408145) (lf 111061815083046) (lf 3408145) (lf 3408145))) (node (node (lf 6789194545579406164104) (lf 9150512888952648220702) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302198343) (lf 8855365006862502707272) (lf 5302198343) (lf 5302198343)) (node (lf 1777825) (lf 1157562559026380908) (lf 1777825) (lf 1777825)) (node (lf 3490121) (lf 1044926383350677542) (lf 3490121) (lf 3490121)))) (node (node (node (lf 42333143965709) (lf 7895918111459421437968) (lf 1044942877635706948) (lf 42333143965709)) (node (lf 3288719377) (lf 8043618180232095678508) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 10805641224) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464106941382832) (lf 8781541968785162420236) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674638256168252833928) (lf 8043564126041450856472) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639465) (lf 9298122879135705120814) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 1458337) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067032763) (lf 1044928581971279914) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319057) (lf 8043591149838238384156) (lf 1319057) (lf 1319057)) (node (lf 4228309023) (lf 9150512902146787754038) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1157559256062263338) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 137450362978346) (lf 3490079) (lf 3490079))) (node (node (lf 102266125508746) (lf 9297942731852075089960) (lf 102266125508746) (lf 102266125508746)) (node (lf 57729259970569) (lf 1135017065716875336) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 93467615510536) (lf 7584161865) (lf 7584161865)) (node (lf 3293523) (lf 1071965573300994118) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112711552966797) (lf 7527109330774125920272) (lf 1098989371699134538) (lf 112711552966797)) (node (lf 16174686377) (lf 954857687458938924) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 141297580081164) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980582645) (lf 111060204470286) (lf 16980582645) (lf 16980582645))) (node (node (lf 119307280490633) (lf 9297978751853001097240) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 7896026217641687826484) (lf 1531963) (lf 1531963)) (node (lf 135254830153943) (lf 17249026170) (lf 135254830153943) (lf 135254830153943)) (node (lf 69827243663455) (lf 1099008061383540844) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1324087980348211239) (lf 7896125283639350624284) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 96718788214909369626001440) (lf 7896107285733515526202) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 1157533969039278148) (lf 8523604059) (lf 8523604059)) (node (lf 3244331) (lf 135253084520516) (lf 3244331) (lf 3244331))) (node (node (lf 103915460059277) (lf 8043618178033072422952) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595131529) (lf 1080976069211586636) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355079848104) (lf 1071954576976756744) (lf 136355079848104) (lf 136355079848104)) (node (lf 3178861) (lf 7305676356389798494246) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 9597689991) (lf 3408241) (lf 882803394640117798) (lf 9597689991)) (node (lf 130304007577741) (lf 7600959370658021179432) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 954876379156611150) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 9076689871766028861448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828892453732493) (lf 900799098767605776) (lf 1099005864373551208) (lf 918828892453732493)) (node (lf 12550856883) (lf 9298140892434703007788) (lf 12550856883) (lf 12550856883)) (node (lf 122609439694991) (lf 882794047046451212) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443416757) (lf 137448483930126) (lf 16443416757) (lf 16443416757))) (node (node (lf 7969822190145161560200) (lf 7822320290746845429784) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916399648923) (lf 7896044232040197341236) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401685) (lf 141300532985926) (lf 5973401685) (lf 5973401685)) (node (lf 2105473) (lf 11141333030) (lf 2105473) (lf 2105473))) (node (node (lf 819750800968704134) (lf 927827293601644572) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2105535) (lf 7822338323837052616762) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 1157559257807093828) (lf 8523604047) (lf 8523604047)) (node (lf 3457325) (lf 130855172161606) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92918464454791) (lf 3277179) (lf 8781541983078813581350) (lf 92918464454791)) (node (lf 61026049810447) (lf 954855488435683368) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710789) (lf 9298140914424935563348) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 111060070252556) (lf 7584210991) (lf 7584210991))) (node (node (lf 113810124955787) (lf 7379400274593406222360) (lf 9076897070334237114436) (lf 113810124955787)) (node (lf 134702591025301) (lf 8043618181331607306286) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448841) (lf 1157533965415399438) (lf 5436448841) (lf 5436448841)) (node (lf 136356019486902) (lf 9076870019049658892302) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 103914386186389) (lf 9298113859841822457880) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 954862085505450036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885001) (lf 1157554857613033508) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 111061680865316) (lf 3178761) (lf 3178761))) (node (node (lf 92919941079177) (lf 7527082316872943042590) (lf 92919941079177) (lf 92919941079177)) (node (lf 178125984563269) (lf 8855419042361449857082) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 1157559258209747018) (lf 1827037) (lf 1827037)) (node (lf 3506497) (lf 134156391448686) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476770955) (lf 6420151563962208682000) (lf 9002893906963499352106) (lf 11476770955)) (node (lf 131404458746023) (lf 783720901618548780) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 9298276025712291807322) (lf 130305886871693) (lf 130305886871693)) (node (lf 111225898279995991999184944) (lf 882803392895287308) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 82209907429036952849072136) (lf 7600815246673852039192) (lf 9224480033421971603530) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 9150512897748741242926) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107619413) (lf 134150351650849) (lf 6107619413) (lf 6107619413)) (node (lf 9445854497302812229816) (lf 16778428538) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999887088878043278) (lf 8043537106642709839900) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12685058221) (lf 8855337975369133785142) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051418) (lf 1157559255793827878) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3408153) (lf 135251071254566) (lf 3408153) (lf 3408153))) (node (node (lf 32438747504683) (lf 1080950780444147742) (lf 32438747504683) (lf 32438747504683)) (node (lf 118210990497927) (lf 9298113886230101524552) (lf 118210990497927) (lf 118210990497927)) (node (lf 974953) (lf 1157562559563251828) (lf 974953) (lf 974953)) (node (lf 3260747) (lf 107764086161476) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1207006484530069517) (lf 7527046280379342618640) (lf 1126007670928523332) (lf 1207006484530069517)) (node (lf 3288670225) (lf 7600977387255553949740) (lf 3288670225) (lf 3288670225)) (node (lf 52232104534087) (lf 1157532865501102088) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056439) (lf 9076870017950147264524) (lf 2056439) (lf 2056439))) (node (node (lf 98966516727957) (lf 7822230218754297856024) (lf 98966516727957) (lf 98966516727957)) (node (lf 8120639513) (lf 9150666020136072118318) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269854716052) (lf 17248600134) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 68727329366109) (lf 127555295412328) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 160532187643941) (lf 7527091322972686172188) (lf 160532187643941) (lf 160532187643941)) (node (lf 12819325111) (lf 954863185017077814) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 141300533182534) (lf 14832853197) (lf 14832853197)) (node (lf 3260709) (lf 15839150188) (lf 3260709) (lf 3260709))) (node (node (lf 59926403964941) (lf 7896017203845363302440) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502125765) (lf 8043735291414593568844) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 130851011411976) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359063) (lf 8560036937906308562980) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 13355835527) (lf 3506545) (lf 1071954578990022694) (lf 13355835527)) (node (lf 130304812884109) (lf 900812292907139112) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410416455883) (lf 9298140911126400680014) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441399271468) (lf 9224479997138087886856) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43433863553039) (lf 927820696531877904) (lf 1108015262651564140) (lf 43433863553039)) (node (lf 1387141674337476644) (lf 1116987274044571692) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 131405532684431) (lf 1157554856002420748) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461982617780) (lf 9076545759876487626766) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407194820747) (lf 900803496814116888) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015911276715) (lf 9298059832039456702516) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 141303619993716) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 13288816710) (lf 1056881) (lf 1056881))) (node (node (lf 100067236438150) (lf 954848891365916700) (lf 100067236438150) (lf 100067236438150)) (node (lf 2105533) (lf 9298077849736501100602) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 1157562556342026308) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 127556905664586) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 8781695105466144456742) (lf 110512261111943)) (node (lf 97318524510351) (lf 963862687690440744) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 1080980467258097748) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 134149814779916) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198697607) (lf 8043483061248158040088) (lf 9076707920249398837318) (lf 113811198697607)) (node (lf 134702322458773) (lf 7822320302841473335342) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436416017) (lf 1157555955648282638) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950943288) (lf 11007066148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386137229) (lf 963853891597418520) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124061) (lf 9298140896832749518900) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1125990077601628196) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 134151425392676) (lf 3195149) (lf 3195149))) (node (node (lf 128104447402121) (lf 7600959365160463040542) (lf 128104447402121) (lf 128104447402121)) (node (lf 116561924391109) (lf 9298239979323086733370) (lf 116561924391109) (lf 116561924391109)) (node (lf 1826977) (lf 1157555961688080488) (lf 1826977) (lf 1826977)) (node (lf 3195205) (lf 137455463252086) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624270987) (lf 7895891089861657165840) (lf 9076689890457726533674) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 8043591158634331406380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 1117024657439916144) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192107241) (lf 1071954577245192204) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697059469) (lf 7822194189957278826520) (lf 9224480049914646020200) (lf 114908697059469)) (node (lf 1107986675685277862) (lf 8043735274921919152174) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1744981) (lf 1319066) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 882795696850763812) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270367) (lf 8043555121041219354652) (lf 270367) (lf 270367)) (node (lf 16980091053) (lf 7822338321638029361206) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 141299190939690) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 108863060230186) (lf 3522841) (lf 3522841))) (node (node (lf 163831125229611) (lf 7895981175048344272936) (lf 163831125229611) (lf 163831125229611)) (node (lf 117661167575174) (lf 9298122893429356281928) (lf 117661167575174) (lf 117661167575174)) (node (lf 909383) (lf 9076428662987640897544) (lf 909383) (lf 909383)) (node (lf 3490125) (lf 129754318717036) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112709673787531) (lf 774698309201002512) (lf 1071965574911606854) (lf 112709673787531)) (node (lf 11879702697) (lf 918828890439909420) (lf 11879702697) (lf 11879702697)) (node (lf 61028197523471) (lf 1157554855733985288) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 1044916486940721166) (lf 2007157) (lf 2007157))) (node (node (lf 116560313417877) (lf 810731504266543128) (lf 116560313417877) (lf 116560313417877)) (node (lf 16711622839) (lf 1116988373556199470) (lf 16711622839) (lf 16711622839)) (node (lf 7986733143) (lf 17248878696) (lf 7986733143) (lf 7986733143)) (node (lf 139105067245805) (lf 135251876806774) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98967590600869) (lf 7527109337371195686940) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819292319) (lf 9298140897932261146678) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 141302814883944) (lf 16980353237) (lf 16980353237)) (node (lf 3408169) (lf 16778674298) (lf 3408169) (lf 3408169))) (node (node (lf 90673421238059478307602444) (lf 7379517376979811090472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 963882478899740748) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 6125057697579801018376) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375457) (lf 891810593760657444) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 22541666230281) (lf 3408249) (lf 7305793449980110340134) (lf 22541666230281)) (node (lf 8707709976289488486540) (lf 8043699242826365239336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119860593524939) (lf 1080977168723214414) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104127393965) (lf 1098959682335047692) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96216999387275) (lf 954842294296150032) (lf 1108019660698075252) (lf 96216999387275)) (node (lf 101716973740181) (lf 8043591159733843034158) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781587041621250719886) (lf 1157562552583929868) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69827109511223) (lf 1071954577379409934) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981886983952629915) (lf 9298077831044803428376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528610971) (lf 8043699249423435006004) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 1157518573728776228) (lf 8120901657) (lf 8120901657)) (node (lf 3187075) (lf 15973171310) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 1080949680932519964) (lf 57727112241161) (lf 57727112241161)) (node (lf 1450145) (lf 927843786276061242) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 1071965573770756166) (lf 14966972575) (lf 14966972575)) (node (lf 3522871) (lf 135253487173706) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 882803394908553258) (lf 110512261243017)) (node (lf 131403519221903) (lf 9298239969427482083368) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 981902374967394390) (lf 114912724082885) (lf 114912724082885)) (node (lf 16108085422) (lf 7305649320498383061004) (lf 16108085422) (lf 16108085422))) (node (node (lf 7600842263877932630150) (lf 6641539518842936737816) (lf 9076870049835984470086) (lf 7600842263877932630150)) (node (lf 9002857885867424645268) (lf 7600977388355065577518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948559) (lf 1319060) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554793) (lf 13154549828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414157133615939732) (lf 1116976278928293912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 1116991672091082804) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 97867675254817) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 11946737702) (lf 3162383) (lf 3162383))) (node (node (lf 128105521160357) (lf 7896125284738862252062) (lf 128105521160357) (lf 128105521160357)) (node (lf 14228750533) (lf 7600977402648716738632) (lf 14228750533) (lf 14228750533)) (node (lf 1810593) (lf 1157555961956515948) (lf 1810593) (lf 1810593)) (node (lf 3342661) (lf 97867676205094) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7453250302387237781643) (lf 6198817656675055681552) (lf 9224480015829785559082) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 8043600165833586163756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 141303619682337) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507191877809) (lf 9076680866765797359628) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674566190327676371080) (lf 7527055291976643887128) (lf 9224480056511715786868) (lf 7674566190327676371080)) (node (lf 3825655861) (lf 954858786970566702) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 11409825834) (lf 119311307415701) (lf 119311307415701)) (node (lf 1702428837122097210) (lf 1044926382948024358) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319071) (lf 7527082315773431414812) (lf 1319071) (lf 1319071)) (node (lf 4228341807) (lf 918834387998048310) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 1157552658992398378) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 130853293113386) (lf 3473693) (lf 3473693))) (node (node (lf 837765199746654346) (lf 7895990182247599030312) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 40136939708425) (lf 9298239987019668127816) (lf 40136939708425) (lf 40136939708425)) (node (lf 581671) (lf 97866468098056) (lf 581671) (lf 581671)) (node (lf 3162451) (lf 1062957274534608964) (lf 3162451) (lf 3162451)))) (node (node (node (lf 95118293082253) (lf 810727106220032016) (lf 1044946176170590282) (lf 95118293082253)) (node (lf 11879686289) (lf 7896161321232462676012) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 141297177427980) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329169461) (lf 11946541070) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028833030774792) (lf 7822239225953552613400) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 7527091336166825705524) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 17248977012) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 1107994369917370438) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 9298059818845317169180) (lf 1368103) (lf 1368103)) (node (lf 499769) (lf 1116992771602710582) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 135251876560929) (lf 16980353181) (lf 16980353181)) (node (lf 3522857) (lf 129755526299716) (lf 3522857) (lf 3522857))) (node (node (lf 103915460059301) (lf 9150404808059149271080) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455598217) (lf 981896877409255500) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355549880520) (lf 891810591881609224) (lf 136355549880520) (lf 136355549880520)) (node (lf 3490145) (lf 9076689887159191650340) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1188989885655154697) (lf 3506553) (lf 9224254833649393369126) (lf 1188989885655154697)) (node (lf 26941189349391) (lf 927833890671411240) (lf 26941189349391) (lf 26941189349391)) (node (lf 119860593516682) (lf 9298122900026426048596) (lf 119860593516682) (lf 119860593516682)) (node (lf 138554371571884) (lf 93467883945996) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 113809185431687) (lf 1134986279391297552) (lf 9076689904751377694788) (lf 113809185431687)) (node (lf 134702322573477) (lf 7896026214343152943150) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436465229) (lf 1157515273717448718) (lf 5436465229) (lf 5436465229)) (node (lf 16712130775) (lf 9076689875064563744782) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279072875734892573) (lf 9298086838244058185752) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 9224227824150620029098) (lf 927840487741177908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384921) (lf 1157532867380150308) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 91270471270436) (lf 3449251) (lf 3449251))) (node (node (lf 89464347826477860678582280) (lf 7379454321087469649950) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1613893) (lf 954865384040333370) (lf 1613893) (lf 1613893)) (node (lf 761889) (lf 1157560357452955718) (lf 761889) (lf 761889)) (node (lf 3375425) (lf 135255500439656) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900812294652502150) (lf 3473791) (lf 1071954579258458154) (lf 900812294652502150)) (node (lf 105015105904783) (lf 1134999473530830888) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871749) (lf 1135024762298269782) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 8707610877302113878028) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 9297870665461944008728) (lf 9076843030437243453514) (lf 1187857)) (node (lf 11437512784544570728486) (lf 9298077843139431333934) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027432081) (lf 107762072690756) (lf 14027432081) (lf 14027432081)) (node (lf 136905641238745) (lf 15838904428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288081174635479071) (lf 7895918118056491204636) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 12685107381) (lf 8043618185729653817398) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 1157533967026012198) (lf 138003676356763) (lf 138003676356763)) (node (lf 3440913) (lf 127554489745446) (lf 3440913) (lf 3440913))) (node (node (lf 8560118009301034123428) (lf 7896161313535881281566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839069255) (lf 9150512912042392404040) (lf 5839069255) (lf 5839069255)) (node (lf 2105553) (lf 1157559260625666158) (lf 2105553) (lf 2105553)) (node (lf 3539273) (lf 1071947981114949670) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42334217707533) (lf 6346436645261274316816) (lf 1062957276145221700) (lf 42334217707533)) (node (lf 7583703087) (lf 7822320301741961707564) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 141297580048392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818463007429755056) (lf 9076689873965052117004) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 99516339658901) (lf 6715425574329711493144) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 963865986225324078) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206549) (lf 1458305) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 1098971777499824170) (lf 16846119099) (lf 16846119099))) (node (node (lf 1351717) (lf 9297969746852769595420) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 9298086854736732602422) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1157560355573907498) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 13154795588) (lf 3522847) (lf 3522847))) (node (node (lf 102266259726474) (lf 783718702595293224) (lf 102266259726474) (lf 102266259726474)) (node (lf 99135754491495030974873608) (lf 8855365009061525962828) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7584161833) (lf 11946491912) (lf 7584161833) (lf 7584161833)) (node (lf 3342675) (lf 1071984264998666344) (lf 3342675) (lf 3342675)))) (node (node (node (lf 774704907479523466) (lf 7600959357463881646096) (lf 1107996570953891914) (lf 774704907479523466)) (node (lf 16174686353) (lf 8043744281021662281772) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 1157515273583230988) (lf 122609439695047) (lf 122609439695047)) (node (lf 16712114389) (lf 127552879132686) (lf 16712114389) (lf 16712114389))) (node (node (lf 119309428007061) (lf 819738703521300504) (lf 119309428007061) (lf 119309428007061)) (node (lf 67624059232299) (lf 9297978767246163886132) (lf 67624059232299) (lf 67624059232299)) (node (lf 135254427492550) (lf 141298251284516) (lf 135254427492550) (lf 135254427492550)) (node (lf 69827243663423) (lf 1108015260638298220) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 100617059377319) (lf 8043699236229295472668) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564861) (lf 8043681238323460374586) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 1157552660737228868) (lf 6376087583) (lf 6376087583)) (node (lf 3260715) (lf 137452107808836) (lf 3260715) (lf 3260715))) (node (node (lf 130304812884139) (lf 8855274917277769089064) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769540) (lf 9298276018015710412876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 1098976174741028872) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3244397) (lf 8560054953404329705510) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 11208302727) (lf 3441009) (lf 891810593894875174) (lf 11208302727)) (node (lf 103915460010125) (lf 7822320299542938452008) (lf 103915460010125) (lf 103915460010125)) (node (lf 181424653697099) (lf 9150548944137946316878) (lf 181424653697099) (lf 181424653697099)) (node (lf 68726792233005) (lf 9224263824355973709832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 7822338300747308433424) (lf 1108013063628308584) (lf 1171471)) (node (lf 102266796671155) (lf 981879285223211052) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405532717199) (lf 1157532865769537548) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028021) (lf 97866870800398) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 87421711769739) (lf 7896107267041817853976) (lf 87421711769739) (lf 87421711769739)) (node (lf 103916399583387) (lf 7822320306140008218676) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901719) (lf 141300801421386) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 11409768490) (lf 1056895) (lf 1056895))) (node (node (lf 100067236446375) (lf 7896161312436369653788) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548473) (lf 7896125300132025040954) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 1107993268392067105) (lf 6375989279) (lf 6375989279)) (node (lf 3506477) (lf 134153707094086) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110510650499207) (lf 3309947) (lf 9076689888258703278118) (lf 110510650499207)) (node (lf 61026049777679) (lf 8043744278822639026216) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 981901275455766612) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 127552744914956) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198697611) (lf 7526974227183351070744) (lf 9224480030123436720196) (lf 113811198697611)) (node (lf 103915996881045) (lf 8855274920576303972398) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965261) (lf 1157536164438687758) (lf 7583965261) (lf 7583965261)) (node (lf 66528440393833) (lf 9076897040647423164430) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506572230805) (lf 954846692342661144) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 8043744285419708792884) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1157555957124677668) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 127554355527716) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402149) (lf 7822230222052832739358) (lf 128104447402149) (lf 128104447402149)) (node (lf 178126521434181) (lf 9150566947541339553850) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 1157560357721391178) (lf 1827033) (lf 1827033)) (node (lf 3522881) (lf 135255903092846) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624254603) (lf 7526956208386795044880) (lf 8560181056392919564330) (lf 13624254603)) (node (lf 131403384938639) (lf 6715425585324827770924) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1117012562812010586) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225898279995991998988336) (lf 891810592150044684) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849055752) (lf 7822176175558769311768) (lf 8781713156148537688168) (lf 82209907429036952849055752)) (node (lf 855785096552530086) (lf 9298086850338686091310) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 745557) (lf 141303619944564) (lf 745557) (lf 745557)) (node (lf 9445854497302006923448) (lf 93468824338474) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 999903581619609754) (lf 756690507761254428) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12685058205) (lf 9150485880549023481910) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1157560355305472038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 137450094542886) (lf 3424537) (lf 3424537))) (node (node (lf 1342104577880981547) (lf 1116979577463177246) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 118211393151111) (lf 954873080621727816) (lf 118211393151111) (lf 118211393151111)) (node (lf 860231) (lf 1157562559697469558) (lf 860231) (lf 860231)) (node (lf 3293515) (lf 108863597789254) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1207006484530167821) (lf 7895981161854204739600) (lf 909835988325974086) (lf 1207006484530167821)) (node (lf 7583703081) (lf 7822338316140471222316) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556295) (lf 1157533965012746248) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023603) (lf 9933275150) (lf 2023603) (lf 2023603))) (node (node (lf 116558702772373) (lf 7896017195049270280216) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416639157) (lf 9298239972726016966702) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834291348) (lf 13557309514) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852675792889672658419772) (lf 129754318667884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 160532187676709) (lf 7822239228152575868956) (lf 160532187676709) (lf 160532187676709)) (node (lf 12819325103) (lf 8043744286519220420662) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 111062620389409) (lf 16980353243) (lf 16980353243)) (node (lf 3309861) (lf 15973367918) (lf 3309861) (lf 3309861))) (node (node (lf 59926403915789) (lf 8043591156435308150824) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 9298113888429124780108) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 135249057988616) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424599) (lf 9076545771971115532324) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 13356032135) (lf 3277173) (lf 1098976176754294822) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 7600977385056530694184) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813212455051) (lf 981897976920883278) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091597) (lf 78074720927756) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863667727) (lf 7896161305839299887120) (lf 1126029661161078892) (lf 43433863667727)) (node (lf 1387172460931514421) (lf 1135001672554086444) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 131406606491791) (lf 1157555955514064908) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023543) (lf 882803393029505038) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 7822338305145354944536) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 900818889976905780) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385241) (lf 141303754211446) (lf 5973385241) (lf 5973385241)) (node (lf 2105597) (lf 13557252170) (lf 2105597) (lf 2105597))) (node (node (lf 1384489) (lf 9298122869240100470812) (lf 1384489) (lf 1384489)) (node (lf 1515697) (lf 918836587021303866) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 1157536168196784198) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 129755928952906) (lf 3506485) (lf 3506485)))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 9076843010646034153510) (lf 92919001391241)) (node (lf 131403519221931) (lf 9298140890235679752232) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 1117009264277127252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438094895) (lf 135249326424076) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198828687) (lf 9297861658262689251352) (lf 8781695123058330501190) (lf 113811198828687)) (node (lf 6936804533563976614036) (lf 8855337970971087274030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965201) (lf 1157559254183215118) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 11141283878) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572181645) (lf 9298140881439586730008) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107771) (lf 981883683269722164) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978123) (lf 1157562554194542628) (lf 67626206978123) (lf 67626206978123)) (node (lf 3244301) (lf 135250937036836) (lf 3244301) (lf 3244301))) (node (node (lf 97318121808009) (lf 7896107270340352737310) (lf 97318121808009) (lf 97318121808009)) (node (lf 116561924391109) (lf 1080966173606936634) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810649) (lf 1157559260223012968) (lf 1810649) (lf 1810649)) (node (lf 3227973) (lf 97867541987364) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476885643) (lf 7379400270195359711248) (lf 9076707904856236048426) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 810742499382820908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 1135039055949430896) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107217) (lf 1098976175009464332) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 97316510998665) (lf 7895981166252251250712) (lf 9076897092324469669996) (lf 97316510998665)) (node (lf 1107989974287311014) (lf 8855392014166615818286) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 7852433477) (lf 2105498) (lf 7852433477) (lf 7852433477)) (node (lf 69827377979451) (lf 1098968478964940836) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270365) (lf 774704906270769180) (lf 270365) (lf 270365)) (node (lf 16980091037) (lf 7896125297933001785398) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1157532867782803498) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 111062083518506) (lf 3375389) (lf 3375389))) (node (node (lf 102816082665643) (lf 7379481348182792060968) (lf 102816082665643) (lf 102816082665643)) (node (lf 117661570228358) (lf 963880279876485192) (lf 117661570228358) (lf 117661570228358)) (node (lf 909351) (lf 78074452492296) (lf 909351) (lf 909351)) (node (lf 3539277) (lf 130853830344814) (lf 3539277) (lf 3539277)))) (node (node (node (lf 95118293049483) (lf 7379481334988652527632) (lf 1098987172675878982) (lf 95118293049483)) (node (lf 11879702673) (lf 8855364991469339918380) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929465414) (lf 1157555955245629448) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727597867093) (lf 1107966881724022798) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 7379517368183718068248) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1135002772065714222) (lf 12416622761) (lf 12416622761)) (node (lf 7986667591) (lf 17248911468) (lf 7986667591) (lf 7986667591)) (node (lf 9445872513900345131228) (lf 137450900062330) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11544101029) (lf 7822257242551085383708) (lf 11544101029) (lf 11544101029)) (node (lf 12819226783) (lf 981884782781349942) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 141303083319404) (lf 14832803997) (lf 14832803997)) (node (lf 3424553) (lf 108864805060676) (lf 3424553) (lf 3424553))) (node (node (lf 97318390292645) (lf 7822239234749645635624) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 8855419052257054507084) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 7305658325498614562824) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408225) (lf 1044932981091532836) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 40133852274697) (lf 3424633) (lf 8560172046994641551398) (lf 40133852274697)) (node (lf 8707709974640019669132) (lf 918826691416653864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 981897982156300426) (lf 1117005965742243918) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 138554573168844) (lf 10335911948) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 113809185431691) (lf 9298122862643030704144) (lf 1126034059207590004) (lf 113809185431691)) (node (lf 103915996995749) (lf 9150395804158429397038) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125297806) (lf 10805690382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 1107983374398439438) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983818403978) (lf 918817895323631640) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 102816351084699) (lf 9298077846437966217268) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 97867541020705) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 16375824500) (lf 3252619) (lf 3252619))) (node (node (lf 31338833158153) (lf 1116978477951549468) (lf 31338833158153) (lf 31338833158153)) (node (lf 2105521) (lf 7896161328929044070458) (lf 2105521) (lf 2105521)) (node (lf 1004422578034032798) (lf 1157555959406379078) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359035) (lf 137452510462026) (lf 3359035) (lf 3359035)))) (node (node (node (lf 756688309946753158) (lf 3383707) (lf 891810594163310634) (lf 756688309946753158)) (node (lf 105015105904807) (lf 1080956278002286632) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323595) (lf 9150666042126304673878) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957436039342) (lf 6272640659568023879692) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7600842271574581174410) (lf 7600770210677578252312) (lf 9076897071433748742214) (lf 7600842271574581174410)) (node (lf 1499191) (lf 7822338317239982850094) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 2105492) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554777) (lf 13288767558) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8117414157133615939724) (lf 1134990677437808664) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 1135006070600597556) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 97867676000294) (lf 138003542139035) (lf 138003542139035)) (node (lf 3211535) (lf 107763280150566) (lf 3211535) (lf 3211535))) (node (node (lf 128104447385737) (lf 9298077834343338311710) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 918844283602698312) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 1157559260491448428) (lf 1777873) (lf 1777873)) (node (lf 3162439) (lf 882796796765044774) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155085) (lf 6346391609265000529936) (lf 891820490304831556) (lf 1155085)) (node (lf 3288719405) (lf 819749698637578284) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 1157503178686709768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107210014896) (lf 8560181039900245147660) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7674638256168252850316) (lf 7600842268271616311320) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 8855401021365870575662) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771093) (lf 17248370730) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980599003) (lf 1107976777731325990) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319069) (lf 7822230220953321111580) (lf 1319069) (lf 1319069)) (node (lf 4228341791) (lf 7822347328837284118582) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1157554858015686698) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 134151828045866) (lf 3490077) (lf 3490077))) (node (node (lf 102266259734699) (lf 8855220874082240544808) (lf 102266259734699) (lf 102266259734699)) (node (lf 57729259986953) (lf 1080973870188331080) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1107966881321369608) (lf 1908841) (lf 1908841)) (node (lf 3227987) (lf 1107993270808395844) (lf 3227987) (lf 3227987)))) (node (node (node (lf 112710479126669) (lf 7379517363785671557136) (lf 1062960574680105034) (lf 112710479126669)) (node (lf 16174686381) (lf 8043735273822407524396) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 10805673996) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675405039931916340) (lf 107761669537806) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10330573028833030774792) (lf 7896026202248525037592) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622825) (lf 7600878312461798129716) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101254) (lf 16509747233) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445872510601273245884) (lf 1108013061615042664) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3154452519) (lf 900805695837372444) (lf 3154452519) (lf 3154452519)) (node (lf 499745) (lf 1135007170112225334) (lf 499745) (lf 499745)) (node (lf 6376087639) (lf 141303754408054) (lf 6376087639) (lf 6376087639)) (node (lf 3162411) (lf 130855037943876) (lf 3162411) (lf 3162411))) (node (node (lf 95119232770189) (lf 819747499614322728) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 9150666036628746534988) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355549880488) (lf 1044932979212484616) (lf 136355549880488) (lf 136355549880488)) (node (lf 3514795) (lf 9076843009546522525732) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1188989886728896521) (lf 3187075) (lf 7453376409769309945894) (lf 1188989886728896521)) (node (lf 25841409253391) (lf 7896161319033439420456) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 963886876946251860) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 11946524684) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 96217938927759) (lf 6641530511643681980440) (lf 9076707919149887209540) (lf 96217938927759)) (node (lf 134702322573461) (lf 9150404811357684154414) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465225) (lf 1157516373229092878) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 9076707889463073259534) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020239958028) (lf 927825094578389016) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9224227824150620029082) (lf 7896161325630509187124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 1157533966891794468) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 11946721316) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678565896) (lf 7527046288075924013086) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 46734412161093) (lf 8043744288718243676218) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 1157562556476244038) (lf 729169) (lf 729169)) (node (lf 3408193) (lf 137454523727976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900812294652559497) (lf 3506559) (lf 1107983376277487658) (lf 900812294652559497)) (node (lf 131404458746027) (lf 7527055302971760164908) (lf 131404458746027) (lf 131404458746027)) (node (lf 112713566560397) (lf 9150666044325327929434) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 8781397853597086302220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 6420223625954293252120) (lf 9076861044835752968266) (lf 9346855575561)) (node (lf 101717107957927) (lf 918829989951537198) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948553) (lf 141302814638184) (lf 16174948553) (lf 16174948553)) (node (lf 136905641238713) (lf 15973122158) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613844549646) (lf 6641584557038233780252) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12685107373) (lf 7822320307239519846454) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 1157552658723962918) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457297) (lf 129753513033766) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034123400) (lf 8043735266125826129950) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1468220762757857351) (lf 927851482857455688) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 1157560360137310318) (lf 1712289) (lf 1712289)) (node (lf 3162443) (lf 1107976778133979174) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217805837) (lf 6420223621556246741008) (lf 1071964475399979076) (lf 42334217805837)) (node (lf 3288703017) (lf 7896107278036934131756) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 1157515273314795528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 9224263826554996965388) (lf 2023669) (lf 2023669))) (node (node (lf 117108525703317) (lf 6862999526919656341528) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 8855419035764380090414) (lf 8120639541) (lf 8120639541)) (node (lf 134704470204565) (lf 2105522) (lf 134704470204565) (lf 134704470204565)) (node (lf 138555311210682) (lf 1107978976754581546) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 29140078370853) (lf 810733703289798684) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 927841587252805686) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 1157562554597195818) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 13289013318) (lf 3178789) (lf 3178789))) (node (node (lf 1417261) (lf 7379508369780556333096) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 9298086866831360507980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032777) (lf 107761266884616) (lf 8121032777) (lf 8121032777)) (node (lf 3391829) (lf 1108016360552579182) (lf 3391829) (lf 3391829)))) (node (node (node (lf 918820095555379338) (lf 7822320286348798918672) (lf 1126010969463406666) (lf 918820095555379338)) (node (lf 102816619602099) (lf 9298122878036193493036) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 1157516373094875148) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114357) (lf 130851414065166) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635262088) (lf 7822257240352062128152) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 67624193450027) (lf 819754096684089396) (lf 67624193450027) (lf 67624193450027)) (node (lf 1108007568621101254) (lf 17248436378) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 115457138711704186634747966) (lf 1108019658684809332) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 96218610196615) (lf 9298077833243826683932) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564857) (lf 8855337977568157040698) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 1157554859760517188) (lf 6376054863) (lf 6376054863)) (node (lf 3309867) (lf 111063962566726) (lf 3309867) (lf 3309867))) (node (node (lf 130303739125901) (lf 9150422822457658785832) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 1117004866230616140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 1107983373995786248) (lf 1941613) (lf 1941613)) (node (lf 3309933) (lf 8707628905994274553894) (lf 3309933) (lf 3309933)))))))
set_option maxRecDepth 524288 in
private def p34111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c445ba837918da47b46d583f107f61c4c5b991eb0c8a201c38e876f1b262d7c28a88fd006a27dc2ea819c8f6f0e9c3d587b6a3db0b8c17289f7006a23f25afc37918da36ac1f883fb0e262dcc8f58645100e1c7440b874718a61c445ba870f16ee1c142dc85b30d6619b433884e715fe03d407088fc8c8b0de43898b730e0a16f42d985ab0c96191425384a1095e18845aa8b5f10f2117c0648498a3d7099c13489f7006621e28f3c5b9072644e28f2c3790e262dcc3878b7707562d543008c6d07f636aa8f1c4af018d0de63888b750e261c3c2dc85b30b56185c1bc85070a1a14445b58b6516960eac270865f09f50de6387871116ea2ddc8f183790cde19c45b28aff01c2038c47e896b02a2158419d91e50e361d4408e51e58e222dd4172815123b31d140794379a3b217fc3888b750e262dcc3878b770e0a16f41cc839723ca25ac0a7856106764784375837905c60b94415883113ee23f438d8721100a1d5c3258121095612bc02b8b4b10f200d406d51e5a3c61c4c38786170c3247642ff871116ea2dcc38291e50d66205440b881d0e361c74390882b100e1d2c8f388fd02a203dc00991dd10f247a613484af0c95479e3878b770e0a037c06e8b6515fe156419a86eaa3cb0b9416f88fd01ba2bfa8f1c7130e1e185c30c85b307320e348f191e512d601ec09c51e5a3b217fc3888b750e262dcc3878b770e0a16e41cc83930ac20cec37591e110560de417182e50e3627dc47e8805020a192c01a84ab1695478e3888b750e1e2ddc2dc85b30cda19bc2728b64a3c30cec2b086b30dd620548efc82d105547762de8399072e01e406d5125a24a0ea28edc7110e2617da3afc7150ebe059a892c7b5223e059a3d9c7670ed31fac3d941619a4635f40b08769224a0ea28e2c70f16ee1c445ba8b650cde1c4c5b985e51696179c4fb802d006a47148b080eb198d1d36391874ca3b31c445ba87130bb22dca8ebc02d000547566d991d38a6236828e8ccc90d4e32fa8e7c6d11a2147362b08120a397355c64681e11a494726389870f0c31471e2dc8399072604028e2d1bd1a19470e0258002a3830c5c14351bf842a46f60278002a3771c4c31950fd8086000a40fc42721f91c9640f8724a3730e5c1c2800f001a092a8dbc049000546d6389870f0c2d46ce2f786c8a36309cc0b481baa35f1c2c28385770b45467e25c919ea2f745ec09051858b5646128d6c3850b5605228d5c667058d46a60218080a2ef168c8bb84d0a34f168c89a91690fd946760ab8569233946963c58290906b20d441b8828a347055c1a08365073522ce046808b116546861358214a33f0eac1ff519d8b1a17028cdc51f09c94626259858d11ae46242e0840d190f147c1da465d8e2612fc32e4c85990a321c1cd51998b5616b41cd5197875615ac22b51958e26197246bc5630aca0ed245bc8b70112235a8c9c79f06f5464633184e4a31312cc8c485c0935b000402883cd092526864d6808d011626824d6c9ad01122aaa8c7c18d037545be8b7837aa31b05a40e0518b8d4a000c1e284f8a3130f9424951878786000a8c2c6350931460e33382cea303010c03e517fa2d21d3a8bec7230ff145ee2d18751105a1fba146c353051945e60ab857300f604da8bbc7ef105a1f7a3fac7210fea168a219c339086545d62d38492a2e70f0c00844338aba181c0f684330f0e1f363fb87cca2e30b5434d837b226a45be3ce9169906e20d2146c32905aa0dec8b4828ca2db20b43c5516b837e003c20051698f1620b43cf51678a4a1b1a8b2c00f07fd458e2f986c8a2c309cc1a28169041d34b66968d2f0735457e0ac91390b720e6a8aec4510421456e090915985221d4c8abc8190f1945560b49153868a0ac28a8c34504e60e6a07fc15901fd453e28f84b90756100a6a6c2450c75352e6a68d4b073534c66988d33073545361b2831aa297003c00151498542451e0d18170a28703948a180eca28b0bd48a1c5232271450614d80e4a27f101c89ed0f9039544ee0ac8527020544e60ac8102904f1fac41347038e0e16043814797906e1e5a89bc7070b0a1c0a89ac7070e0544ce41687508f471c34324837b1012202c3d15131905a2012411c813104544be1f383c8a25b01140fb807ca25720dc3f247d1906e1f42894c7770ff7207c3fd4c13855a05ca4ffc7130e1e30643148c1293fb08841138ca093f316f41cc839700f2035a3bdc7130e2227fc4fc85e513f91c5e38b877a986f087c0e647818e261c4461b47198e321e02893c781074a449638c87b4a247102c87c81cc8e6f208439b4b718e261c442f485eb16e130de2f485eb186d1f0e40987c2a24317246d6511f8e321da288ec66919fd446e389870f2219446621f83b4a22f059c88ad10b0eed1f563d587d4a2231c4c38791108fb71fac3ed511380ba32323ecc8030fb144460fc8618a21f0f9c2fa510d887a185a885c81f0ebd442640f872aa20f009c06c51058192001402080b4a2071a6c57651018d32305a87fd0f7081543f620490fba1d60e9287cc77f21ef1fac3e350f5808243ce0068002a1e31094877c40921db0ea4875c7bf0f57207c3d550e98082439e0028002a1cb010400150e3884a0ea23bdc77b03954386409877aa1bf174c2e78dbea1bb18143038c408ed720843b550db8e2608ec31a50d9872e0e4c86bc17d0379) (ReplayFast.packedGroup 6 0x245c0a785610676048428a82e501ee295e3a8882d0e8927de55f808d17c125ae38f880891fb002c06c48798d961c3c60085b30b560e341c283210a8e2e3c3688bf48f730e5c1c68219008a0842322c11b03be180c02c808519190f8638987110bee00d42fa437998ce31941e98c6a84bb206c40587b882c30e5c1c990e7037d047e3898b730c8a2d2c255871116ea17943878b7702c2295c301870504c6192c403871d0e8e047c47e82e502a214440794161823e23f40b091c50e262dcc3888b750c8a2d2c2f283790e1e2ddc2de8399072e0e4c1c691f50ce22bfc1f08b550c0236ac3de82b504220864071804504ba000c03f8013003603644fb800b23611ef6389871102d217f212ec3790e262dcc3878b770c0231b43888b750c8a2d2c2f28dab023e23f4172851109561c141cb83850f7a192c321825d04ce09a43108aa313ee21e40d680c904a51ef60a88775a3ca201a1f0c71116ea047c47e82e502a219145a585110e262dcc4b583e100f221e413491f716bd0f864b5871116ea1c3c5bb91f50ce22bfc08f88fd05ca1c4c5b986451696179428884ab06f216f42d98397071a117c10c839d02ba05a41f089f70f7a099c0cf87230ee947d63888b75023e23f417281610e262dcc3228b4b0bca144425583790e1e2ddc38285bd0b6636dc359860110362d5438f87b912d60f848fa839d08bd25ae08f88fd0c8a2d2c009801723ba21e208fd1c50e262dcc3888b750c8a2d2c2f2851106f21c3c5bb8705072e0e348ff91fb238e038406f8aff12d60cd416f86b3023e205410c871b02ba46928fdd1c50e222dd43878b770ce247ec57f51ff82c247143898b730e222dd43228b4b0bca0de43878b770b720e641c9838d14ae180c6d58db70ce22bfc07082b5020a47f60db816e82c31c4c38886450bea05828fdc0e1238d47d602b871316e61c445ba86451696179428884ab0e0a0b9435988170e3a047c0a8873d12d601d443c8269018d047e02b871316e61c445ba864516961794288870f16ee1c148f0811f0c0221e403c8b5482c319b48e284cd0e262dcc3888b750c8a2d2c2f2851106f21c3c5bb85bd0b6636ac301860114ae2d548fa845f00ae01e403d887912d6047c17182df13ee2bfc0b48160a3eb471426f871316e61c445ba86451696179465f51c58c8a0ecc5b2864523e647128f5c029227147162d985bd06f21c3c5bb871316e619145a591eb16aa117c02b8455008e1c445ba85e5072e0e4c6d5860314ae01e403d887912d6471417182e505be27dc47e8aff02d207040148002a3e71c4c38885f4a3d718041cf8d7ea37f47b46db46458e262dcc3878b770c8a2d54300837919dd191632280130e261c442de85b9237e47ac1d585f7080547ae3898b73237e27dc32280130e1e2ddc2dc839323d6180c52b91dd10f200548f951eb8e1e2ddc3888b7516ca19bc1bc91f4a37f46fc1bc91eb23eb36dc1bc91ed8cc635ba8f5c64500260de43888b750e1e2ddc2de85b90b660e641cb83930cda19bc3388b6515fe0eac8cf84e701c6115422f80470006003400780d9236201f28dfc64500260de43888b750e262dcc3878b770b7a16e42d983930c0647d452b91dd10f246fc22a845f08060ffc023805700f6175c4b591eb023e19c457f914b236147ae3888b750a0e2dac1e28002823f1c3c5bb833b0ac2054c3888b750e0a047a8e2c70f16ee0cec2b081530e222dd4382866f0a1a047e359811f102946fe3878b7723ea1c445ba8705073a0eac5b2866f0a1a15648df85d70d66205438d87df09a146fe3878b7707562d943888b750cde1c4c5b986450026180c52b83790b7a16e41cb8393071a10040e081bf001e05a40c6868d1b5e18fc6de823b23e20852322c3790e222dd43898b730e1e2ddc2de85b9072e0e4c32285d70bce27dc8df8c6d08060704301860114ae2d540b483ab15fe1a343388c70a37f1c4c5b9871116ea19142f389f723d647b401a802d006623f443c81510a2a12bc8e28b5523f61c4c5b9870f16ee18041bc85b307320e5c1c68c8d00b601744b58a57237e04da8e2c71316e61c445ba86450bce27dc0198879006a23f401691ed23d60de42de85b307320e348fe845f08b60eac8ff91c514ae01644b59203826e48060288002a38b1c4c5b9871116ea179c4fb83790e1e0e5c1c68219238a05a434651ff8e1e2ddc3888b7516ca19bc1bc871316e60e5c1c68c8d1922180c3468a5702d208628fec71316e612bc3888b750a2a05448fdc05723f3031c8fbc73d23cb1c743a380f4a3c701c4001464586f21c4c5b9870f16ee16f42d986450c06180452b8b5523ea478c8f2845f00ae01e403d887912d6054c134856106762d7c39d811f8e361d4408f51f58e222dd42dc839305ca47b48f9d13911f947c60398002a3c71c445ba8b650a1a1c3c5bb866f0e262dcc322860116aa180c52b83790e0a0e5c1c686b3102e1c7439e91e318d64774638887904d21a345af821923df05a42fb51e38e222dd45b2850d0e1e2ddc33787050d66206c38f8771102e1c7439e871316e619143008b550c06295c1bc85bd0b660e5c1c691eb16be117c10c83fb02ba36bc0cf868d02d227da5afc05700f221e40a991e28c8b0de43888b750e262dcc3878b770e0a31b46d583f107f647ac32288070e3a205c8f68b5f16ca19bc28686b296bf)) (q (ReplayFast.packedGroup 6 0x1fc43c47b98e261ee243cc713072e0e340b8866310f12ffe1cb8393071a0e14003915e97f717941bc8d7d14db0f546c849b98e261c442dc85bd07fe17f45ec89351476006c1bc48898e261c442fe8c4d126628dc5eb85eb003631aa43ccd6f04321ee6300860715151e3638987110e1e2fec60091b50f1a21e4661860314da1ee44dc888913ee000c2fb85bd0b720e5c1c991f3005a45940dd4a178e261c442de85b907fe17d24fbc4df0769222650b89b90cda32fc02b88790bae1e343888bff0e262fec38285bd0b560e5c1c991eb238e245c0a885150d66205c38e873d100e471447e888904d212bc06380c30c92004c04386210376003c0bf849913ed47ae3c691b50e262fec3878c011986180c53691d98f72000a50bc78d236a1c4c5fd870f1802330c3018a6d0f721c445ff82e3142e476400149b98f1a46d43898bfb0e1e3004661860314da1ee43888bff000626e417191d9142d26e63878c01197e26e48fa81230e222ffc8f58be9157f19bc68649b98f1a46d43898bfb0e1e3004661860314da1ee40018cbf00ae21e43888bff0e0a16f41cc8397130201fc0a78561067604843a888fd0e36285c2fe879f04ce009c06c809b01322afc4dc835f05c60dea8fac78d0e1e30043888bff07260e3415a8b190ce2331a8f5c8790bae1c445ff870f18021c1406f80e3122e2c6428a91ea91fb16f41cc83970726009447e81baa3d719c419a828f0d661e2c4168814a3b31c445ff85b907260b948f58916a39b36942988dc4a38b476c43c516da2da0e928dfc3fb076146961d4916d8f660592898c7130e2206b42fb4cc3a36a33ba65fc78d236a1c3c600871317f60e5c1c6821914da180c6774bb78096439a5bac2af0cc60ad243cc8790e222ffc3898bfb176e285c2f38cbe90f32dd43c691b510f21ee41c683970432000c3888bff0e262fec5db8a170bce08442d58399070a3424091831700fe044404c814a96eb1c445ff871317f62edc5ba4c53802a31aa5dbc78d236a21e43dc839707262dce0e081bd1547001c00148798f1a46d43888bff0e1e30043898bfb0b660e641cb8393071a29b43018dab0bca179c5db8a1722d607040098033111219144c08879239646f409b48798e262fec44484af236a1c3c6008a6d0c06314c19c82630f1a1c1402b80811546031c022804700861cec43c871b10561b9a3c6c78d0e221c4c2fb8b730cc61c445ff871317f61e345baca170bce35b25b9c71117fe1c4c5fd878d142e179c8da870f18022dcc6618b751b55330e38887130f1a17da5b9c71117fe1c4c5fd878d142e179c2fb8dae8f1b2dcc02b815d0e222ffc3878c010e262fec382878d176e144425585e5198229b40b48b190ce20cd416f86b3102a1c6c8d24cc184c6180c19c81ed0c9644c43c1478d96e6015c0ae870f18021c4c5fd878d002600cc444815304d212bc063873b0e361e0c6608b1902d229b4301833903d933063c68035122e00cc444871117fe1c3c600867119851e365b991b50e222ffc3878c010e262fec3c686710cde2c645f4816914da180c8ad80e31981456e2de8399072e0214041804101b11e365b9805702ba1c445ff870f180216f41cc83970f1a222406c804122da26040418561067605a458c82df029e456a8b6cb73236a1c3c600871317f601d453686031b6e05cc1568cc08f1b2dcc8da870f18021c4c5fd85b307320e3405e878d02d229b404280810c06010c6db82ad02691e360a98b7300ae05743888bff0e1e30042dc839907262c6419a82df1986245c08282910f1a1c743a9916d239a26028b6c7110e1e048c06f868d1a19330e3888bff0a2a0b7c3878c01066a054c0ae82910f161c6c8ec4b7382ba46d43888bff0e1e30043898bfb072e0e4c1c68b730bae17942f38bb7142e2e3c44491bf02a6471410a816916320cd48fa916d037e436c661863f198145b616f8013006a245c28a80f7052245b43a251f58e222ffc16f870f18020cd43898bfb0bce285c2f28bb7236a0a443c5871b0e8a47d40098035122e47ee28a80f6a3eb175c2de85b9072e0e4c20181bf076a137c6db863f21b636f28b5c5bd0b720e5c1c9802d22d5479600781bea38b46fc3888bff0e262fec5b985e5176e179c50b8b8f111246d43878c010b660e641c68a6d0c0632346db80591302304c09c51bf8e222ffc3898bfb16e617945db85e7142e2e3c44491b50e1e30042d98399071a19c43378b1917d205a453686451302038c09c4b8f8b7a0e641cb803301b52dce8da871117fe1c3c600871317f616cc1cc838d171e2c648e28b7302d246fc53689810c0604e46db80e30cde2fa25b9d1db16e547165b98b8f16321c4438985b307320e341568139130217dc8dfcb8f16322dcc8da870f18021c4c5fd85bd07320e5c0b481b714da036c322888897c31c4c38881a70bed2e3e8da871117fe1c3c6008671237e1c445ff8b730e260e4c1c28b8f0cc6197c2fb81a70592047c34b8d76971f2dcc3888bff0e1e3004338838d236a0e5c3898bfb0c0629b410a8c910e261c442de8399072e17dc0db81a701b631c46a288890b9e02fc6de8caf048218d25b9d1b50e1e30046d58b731b5e2dd63708db30cd235b25b9c6631ad92d7e005800296ab0e945a5c7b302c52a8e3888bff0e1e30041c9838d0cda19c43378b1917d20ad407180e11302) (ReplayFast.packedGroup 6 0x30606e80a5236a133438987110b7a16e41cc839707260e341c28087000a002c1ff915f01ce03ac06080db239246c444485fd17f6221450685e718d6005490840c1872e0e141c6839322be16e42de83ff00ae01dc8f99211037e22245fd8885095e054c286871305ca098c06080c3002e09a45eb426382a61cf438e874701e5037605291b50ab213343898711189a118c06e89350a1e1d6407380eb0e2a15f402b844500f601dc0918a8d1136098c4dc87110e0a16f42d58399235a124c4e38c170b0e022c2d180c30e7e1fca2bec71500021c4438285bd0b660e641cb838d08ae04dc4dc857d01ae107460b889b0212042c4e38bb30b0e022c1ab85a3027e04343f6457d8e221c4c62687050b7a16ac1cc8385081a311c62a889b04d21264310864710121c7c3f985a30afa052c4e349b98e261c3c1c98005001626e48d8861898ab16f41cc839718a91c563888713189a16f41cc8397094212bc38a8c171136111462ac09d01ad1d668da8759099a16f42d98457187716cc1cc838d2406039a3f8c5a30e8e20643f84759a36a478c26680e681bb118c38880a5236a15642de85b3073203744cb833b0eb230ec0018c5d138e340462a845700e601b48c08041235934062de85b30b560e641c280131a02051c90ec05108ad317638885bd0b660e641cb8c5d0026340422b8051081e013464d8c1701ae022c44d4d018e221c4c626805700e601b40908a8d11361d5413184af018e1cfe38f873e98bb1c443898c4d0e0a16f42dc85b30b560ffc5ec850b0956315422b8057008245ec2498587182d315638885b90b7a0ffc5ec80511a0234141ea8c5c98770e5c1c9838d070a457c388921d138e00042de85ab000a30ec60b8493081a044c62a521d8b7216ac1cc8393070a44e4002814a98ab133c6804c3b8e221c4c6268023000a00ac014889b17b228ec2fe808b0bd232a23acc711236a029406e89970676118c2ac87050e571bac41887210eae047206ec7110b7a16cc1cc838d2426037459a86750e56000c038845700a204da395cd9b1b0a16f42dc872b00560ffa395c7130e222f641ea83d318e236bc01485fc88c71c440a78151132e24d490980dd18aa19d459a40a5a36a133438885bd07320e5c22883b308c602940a88153126a226c01880da814b118c38880a50a0a30ec2bcc5b90b5613e2086c8370eb1029638884630e2631348da843d0ab21c142de85ab243a1cac05292210b4502968da843d08c613341d992230e221c4c2de85ab014a311c08689c70b0e305c24884930092000c0568634821b16e41c9810d0212000c073802b2271029638885bd0b5615e42be8c17138e124c05580a50005488e38885b30b56488c2a18c46a4471c442d58399070a15f40a389c6a44312842578715182e226c249921f812e000a395c5590e221c142dc85b30b561fbc38d882b0dd21b2c2a0872aa43b1c442dc85ab071a0cec1978339132e2ecc546917902161cae62384c509f230ea38ac7110e2631342de85ab094212bc60b889b013a124a231c4cd076646d4228843d073a107c2ac87050b7a16e42d58393070a19bc28684d10fbe1f8438d871d0e8a1fbc40a882f0dd60dd41bb833b06721acc35785d70d1e100400980f708c6198c27b87150d320b2c08f47159322484c49644638e0a366c6d28c9108c6101c3df87150e56019a231c46308ca168a90dc0530005485e07b8a57024121e64fb8878a41b06940b85165808646b2641c06b000529b61bc83db14d921e68da88788f731c4c38787b922ca313a43cc66310f21e346b78d63085a10946418d6b2417011c00147b38f660e9a8f5c5eb146d21e63c685bd0b720e5c1c989f710f247ac8ff920d0806484c8da920b001e06fc44486011b5635fc6368d41032a0f6c506520b93ee47ac9068879242647fc000878d0e2616f42dc85ab072e0e4c8da9217037e05fc0c0800b230a047c27c865f0832482c6dc92199b1210946d352178b7a16e42018889137218045fd8dab242b179c50652138e221c3c06f80dd0d1948462de85b908061c4c3888933126a2fec486520f803231aa906c9f723d647fc3c687130e1e16f42dc8393070a47cc1ff83c50cbe198c0078617059e047c6bb920b8e2648349058c38a41b1c4c3888699189a482e3008ceea3ff1c3c2de85b90b560e641cb8393070a47fc006800f01b2052c89c889d139224dc90291f322e6482660c920781163262902c70f0e2231443898c4f0b7a16e42018bdb0bca005c63551ff8e1e1c446288713189e16f42dc83ff23e62fec5ed51f589fe23f28f5c009000e1e3438987110e1e16e42d58393070a197c331861709ee0b3c6b7811f1aee23f43008c4d238b1a6461c48fd8e221c3c6288699187921e638987110e1e21e46278c5111fa28f42f38ced11fa476a8b2c605151d23f647e8cbf000e1c4c38883970726330e0de802d0be932fe15680e5005205c247ec87913ee0e4c47e82ad228523f6000878d11fa01fc8da8cbe91fb1c3c3888c510e26313c2de85b907320e5c47e80d9147a003404d809d0bce0ffc5778639183217f43158dac997f1c3c3898c4f0b7a0e641cb838d01b6086444e8a8f00ba18146464879872e0e4c1c6838510f2039c07682ad053e457c000878d072e0e34011807f236a35bc10c87b890f300043c68685236a03948f380290046))) (q (q (ReplayFast.packedGroup 6 0x5fc31982529373000438987110b560e641cb8393070a0034007814b037e27142fa9187240e30523cac0010e2616ac1cc8385230e003460a8c570296022c4e24721996e1c443898c4d005e24cc172851500ae1c3c62787050f2a166c2b085590aba2654616878d01c601ec03b8b331516226433882610e421acc2eb888d002e00545eb916b146d22360a891f8905716e400680050016467c8f9882a903b1454390c151103a1c843a580f2910b30b40718b32905716f42dc8397072606fc20088888f2b1c443898c4d005e24cc172851502a2015c3878c4f01e61d1438d875107c226540918cce8f231c443898c4d005e24cc172851502a2015c3878c4f19ea03cc33786710e8a30b4599871b0edb038c3a883e11329128e38985bd072e0e6406c88990b7216ac25184ad095230545eb878d092610fc1ff473f8e1e1c4c6278711189a19bc3388c2d01c22cca39dc7230f290d5e1128d4284cb20dc3c8402f872e0e4c1c6838522be1c4c3888c4d005e000c014802b0bfa1cfa017c399072616e4080870f0e26313c3888c4d0b560e14020814b138a00bc4ca80df242601c40378c2d0f1a187c545866f0337181c6db402f829a010c02080450026015c3878713189e1c446268705072e0e341c2856106760f843a8871b0eda1e7c1328a8b005e28dc171825f06f60d7c1ad835715d2047c5d7824b229a05d413f819b02be2cca017c713006a00bc5eb889904c2205a132c70f0e26313c2b0814d00ae0f843a8871b0e7601040228013072e0e341c2806b00e622643c684a9018e096c1328ae9146e092c0d291b50421205e38984ad029e1cec2dc8393018e004c00b8807a27224ca402c70f0e2616f42d987f300e6011c30c84548fe71c4c2de85b307320e5c22b804d00a2103c06b91ad182a22644e2808b19351ef617286af01ee2074255c7f70e950de669e8d510442365a060c7130e2216f42dc837907fe17d42d98379018216e405285bd07fe03742708bc688cb01345af43798e261c442de85b90b560e641cb839306f210041d883b3087a114406d8465189a2f6444d86e7147606fc25587f318ce1ef4637871f092618ca3dec7110b7a16ac31087bd0922305a3f9c71107ae005c6448935017e2ffc652800300923412255c3970e221c4c62685bd0b7210045ec839901b6226c134815309561c14635864b002e201449a871b01c2037c3a88b35132e0cd42b0811c8dcf17a490744658b7a16e41bc8401076210f42d5846509261b9c248471f8e26091c31a46e78e2618d4356c0a7015a000a232c7130c6603041bc85bd0b7210041d9839707320ec422880db0dce10f4389870f07261ab40e0878b100e2f5c442815304d211943f984670e3e366a3f9c7130e1e369438fc671138e2c3a232c71317ae12843828dbd1b2e368c32386710d5211944048b0f0e3e038c3f989770ac2168a403c7130bca226440383d70f7a31ba403c7131b36319c33880171666038449947bd87ae119c634478b9b2236842338dac8dcf1c4c5df8c15111a17946358daf002e19c448f80e116391ab62de85b908021c546c88c6b1b4236b42338bbf143a006444643798e261c442fa80a50e261c4438785b906f230bc8cf86168afb1c4c387841f0c2d0f8619d812086f3029406085d70e261c4438787050b720e4c2fb86170c32446c8cf91dd185a22540a984af04d2192c402880710121c6c38e871f1056205c3f9857d183e0de41f08c270d9619a436e9155173a2c9419486710dcd15f638285b90b560e4c27b868f0cce1a8c8aa811f164a0b6433886ac87c316cc2d583790a82309a1bcc553235d030605287130e221c142de85b90b6616ac1cc839710f2030426f843d08a20ecc6168c2f01b6100432f8661112a175c27b854102a612bc134864b183e309c40485530e3e1fcc8d740c18e2216f42dc83ff142e03740608bd881bb29b41bc8d7b07ae35f2060ca170b7216f41ff866310f219b43898705072e0e4c1c6838517ae03040e081bf02ba0ab40b98b0f0cc244448ee82df066a0a4418e88850f162e0c0a982690e360a343cf811f06f605f41aa8ab2818316e42de83ff142e198c38a8d6c814b1c4438785bd0b7216ac26691b5014a037433780c107c20ffc2be868d142e472432f846309ee1c546c88d7d18d636c41ea84ef179d15f62dc85bd07fe1c4c1cb839318e236146cd83d517ae15f43de8a0d142e07023dec7130e22063c2f385fd1b5d15f6389870f000626e430c81690f7a1c546d743e181820374286866f014a46d426685bd0b720f841fe857d13f336bc2e38d9a938f05a430c49b98b7a16cc1c680ed02e601ec90e91788afb1c44387839707261a3433182ad2392197c2be81bd07260e141658003031a01cc0e891608afb16f42d9803b13f20324001804d08ad0f8600987050b7216ac1c983850bae44c42be86630cbe0f8416484f7023e0b646bb86b30d322074496872102a21d2c07b457d9b3644c42ea8d448183037433780a5099a1c4c38880c10afa1d662fa802d0bed15f62de85b907fa15f439fc71519d915f60038397072600a40de80eb055a33d2060d1c90b7a0e5c1cc80c101b202942dc80dd099a0e4c89c857c8e2b1c4c38a85e523d51c56389921517ad15f60758a170b7216f41ff921108c622245fd888504c62832231c39707264632131c5e718a5) (ReplayFast.packedGroup 6 0x179c8f040c1805e1c3c1318a31147a280c3688cca814b00bc3888997128e214c13188b081471c4438785bd0b660e5c1c6887908b6115c26f868d23920ab4107402f8e2616f42d98399072e0e3401780a3132a04e409b80c10b0e484c43c80a50012000c02487f301ae0fa401c40a5871a00bc2d983990e26028c4ca81390b0e21e409b870f189e16f40cd800305be01443f9845b09be0294616419b8e221c4c626838d005e16cc1cc80a3132a04e43908587242624cc0a880c100261c1428a87bd0d1e16e42d58393070a001c16784ff0335161e3908cf481831c8401780c10e7e3242060c587005e1c4c0518995071a16cc1cc81390e1e313c38885bd24261acc34684df08be1fcc06086e500051ace38980a3132a0e3401785b3073204e49098587026e16f41cb80e3055a1acc37280031876013c22d820f23911b9638989330b7a0e5c1cc802f01b622644dc8a37111200543ca46b38e260e3401785b30732028c4ca813901c630b43728711189a484c49982e50a2a161c390870f189e1c142de85b90182117c1ce84d107661f7c200871b0bae2054359473f8e2616f41cb8399005e036c44c872118e202fc65787130b7a0e5c1cc802f01b622643908c710b660e340518995026e01248f38933002a28dc2c381390726000c005882b1ae606ec14d80ea8b0f1c4c2de8397073200bc06d88990e4216cc1c680a3132a04e42dc839310f231c42c38a37002a201a390c38d005e16cc1cc87130146265409c870f189e1c44626866f0ce2221238ec04921e5161e38985bd072e0e6401780db11321c743878c4f0e2231342c38b330ce216cc017838d07321c4c0518995027221e467a471d8f1a00bc389870f1516187c3dc91128d5f187c3dc8c8c8b0f0e5c1c68169236a0862251cd07085631ea08ec14f01ee295c08e43e1841e1862060c5ff018109fe13f831e86bf0e341cb820f0e261c3c3c6861f0f72472a16fc5ff0b7a16cc1cb838d009e014410a845b0f721e32157c04d0005028e051871b0ea21c4c3878c4f06761584063c14f0239028e389814f0e2231343a280a31266145417280f281471c4c0518b33102a1c4462685b907320e4c1c281010e7e038467a8c2d053e143406382d91009031e1cc83930b72040439f83850e221c4c62687050d5e1a3c15740a38e8a1c3c3898c4f0e22313433880a31266031c2868511185a2f5c01785b907320e5c1c9838d070a04048af8cf510f2137c01587f30005031e3888713189a0b7c3878c4f0ce21c1440a86af0d1e1d140518933018e471a0cdcc390d32047a063c70f0e26313c3888c4d0ce20a240178393070a33d4346887909be1fcc1af8003023e198c5ff82c681470b7c0a7851501e500be3878713189e1c446268057005e24cc0a8851505ca2d7c2d98399071a028c063813481471c8405140c78e4243f2051c0030e1e1c4c6278711189a028c599867100de01c4545861f0f1a21e40cd40a38146198c39080c70006010c68640c7818e1c4c3878c4f0e2231342dc85b30cde139461641e9a3a2331a063c1e901461c843888713189a00bc49982e50a2a054402b870f189e0a6c37280030082128c07b87450e8e1c6c38e87510e7a0f844ca806f00d201c454588990f1a098425480c689471c4c2de8399072e0e4c00981c101b228dc00a889883d31c8438981e90006010c2c384a31859161e3878713189e1c4455f8c4c89471c443898a1d0bea44c425183e703d216e42d984e089471c4c2de839707321c8450e8be103d2000c02080d91132011c1c9838d056a1b9454689c50e22313401789330a2a054402b870f189e1c142d584a3092630542c3808b0b4632bc3f7866f0e361db461641e98cc6028e0518393071a1e4415982b103d205ba3c8c721143a028c0c58393070a1e7a3a4c7490ee3202c3b8478382a2485a0f4c20b03d11b963878713189e15842ac899501c630b20f4c70f0e26313c67a87910dca33ba051c71307261e0c8aa8a1d071a0ac40d28be102ba07a43878c4f0146205c61685590f21205e3878713189e2a2c19c8721005e24cc0a8805701c6000c4ca915b00da158409083ab11321d445eb8261105a205a402c11f0f3f197c165478387260e1432f82af85960d7c08f41e98e260e4c1c682af056605740b48a8b03d2047c32f835f8e221c4c62685b90b5633e427d91c483d31c3c3898c4f06722a344e28a1d0e421c44626802f12660b940a880570e0a0e341c2817d15d20d7c12b837b0f3e1c6c3c181e9038607145d790fd0635028e3878713189e2a2c19c8a8d138a28743908711189a00bc49982e502a2015c38285bd0b72100c5eb80dd0796028c0be8ae906be095c1bd879f0e361e0c0f687b90f1a201400140a38e1e1c4c6278339151a271450e87210e223134017893305ca14540a88705023e06341ad80a31132098400b837b01ea1e845fdc8190e8d028e2de8399072e028c06c4a8d8e422a340014b5f932a15841f08a5701e52cd63d0837a951b0e640209164943b1c8400187130e1e0e641cb8385008a01040218a8d049646b457489c501122264036806b0f1a187c3dc8d57143a3502546c70f0e26313c2d985ab071a0e1402280410086011c88e83210a8e32cc5d786d1188529b63898634943b1c4c1cb8385010e087c1258ae8941b1c4c2de91850c71271e3898397070a)) (q (ReplayFast.packedGroup 6 0x28f401a81a5126e14346a282e50a2a03dc4468caf0e9607a43fb880d06be191a286c70f05b21c44628802f09ce179c51e8035126e069444e815300d20fa440b8267002600b43828397070a1aac35480f7111a1d2c3a387f71032203439e80c503d2191c310825315de089c1128d41222234ca0f4c0570e1e16f42d985ff03d2117c4cc805b1801067e171819e89cf01a416c83f119d90d7e31082270f790b668f9802f0e1e1c446288bdb0bca33b2083c4cf186101a638785bd072e0e6403480d9113a1c4c38884e70dce0b6408385f485b3139c1cb83850e1e16f41cc806901b222742d584990942094460c802d0e26000c0e8804f029218644e4808b0ee9041e389870f0b7a0e5c1cc806901b2227427386e70e221fcc2fb85d7020e00bc257826918a21c142dc85ab071a188450690db0c9205f4107880916ee2a3c40582d906be206c8cf8c310a1a1ac434791f48fe71c3c2de8397073201a406c889d0dce1c4c38883930f7306ec2fb44e78e1e16f41cb839900d2036444e802d0e2616e42d583850f7210045f084e7141a092c319921b09251ee6083870f0b7a0e5c1cc806901b222743888c51005e2f6c2f291f3195231ac05f8c8a8f3f1c4c38885b90e8b0ffc5ed85f501b9041e016870f073216ac1c28745020e27223a2c02d24161c3c2de8397073201a406c889d0e2616ac2498c190116329c65284670c6632b2391c43f008e01fa083d0fd029101a6387871118a200bc00980690bca179c5ed8a3d04ce00d40198937113a0b9428a84af111a1c3c017871118a201a42f28bdb0bce28f4019889d006a16f42dc85d707fa099c009802d020e0694273862105bf015c01784af0e1e1c4462889370a2a0b940a8872b0e0a03dc3a587f7101a191c0f489990e46016c5478c0102d20eac59b80eb186219cc66341e9873216cc1c6813705be000a083c057005e1c3c3888c5100d217945ed85e7147a00cc44e84af006a24dc28a82e502a216f42dc85d707fa099c009802d073216cc2d5838d01ee1d1c40c873d018a01ac0f4800301ce30ec09b8493020e1d1460c41e980ae1c3c1cc85b3072e0e341d58c0100b601744cc8a8f026e46f4107406b8e561c3c3888c5103d2199c65c40698e1e1c4462888050f3e2014676870f00d222740a9801300d61fdc3a5871118a21ee451e803523f624da3dcc18f23b501ae3878069113a2014676881704ce004c3888c51005e1c143b9880d0c9218842738175035a28f4171819c80d32014009802d0e1e1c4462883990b7a0e5c06b8033006228f449b82e30e1e1ee4600871118a2145402b800300d201ac4cc8a8f0abe1fca40bc0130e1e1c44628802f073216f41cb859f0b3612bc253889d1802035c019803100f201dc02b8a3d126e2a3c4cc82e30fe70cdc3c14267805e1c3c1338269147a00cc44e44e78b7a16ac1cb83850fe50ad6395870f0e2231442dc85b307260e3415a84e7100f2cdc3398c30900b47cc6764775993a00b4387800323b22a3c65581e703c631cc0228ca0805b1c3c3888c51005e00b45ed85e50eea33b23f9c49904a612823dec25315dd1dd601691f289431c3c60c802f15de18ac3de402d8e261c3c2de85ab100a227425083c3092600b44039184805b12843f98621005e1c3c402889d095e09a40a9871118a21c14009802d005628f449b85e705c614543ba8648900f201438987110b7a16e41cb8393070a10041ff85f702fe06ec1258807102e20ac2ea8c61017e31fa415cc67017e322240bc00103ee205621f8080900f32942ea8c9e8f7b1c3c60c871315de18e40468cac89431c3c60c84a10f7a201444e8713073216e42d58393070a040c0a589371392022c62b8cad002a18e44e38a3c89431ef401784a10e1e201444e826902a61c446288705073216ac1c28013005a052c51e89c90bce022c32480c5101a1fdc3a04805873216f41cb91068f7b0004387802f0e2216e42d58397070a18843158aef04a6060c0078b7723161ef23f9c5bd0b560f0c24c47df8e261c441cc85bd072e036401380250bf9030e13484af01851ef627f86b28f7301b4001479f85c60b9451e8035126d1e5662484c518791e4626f83b28edb150420880028e57198c32f872a8ebb2ddc3abc6a50d651d4638987110b7a16ac24983c30be91d1604589c88dcf00bc38785bd0b720e5c1c981c1080228f43738bda8b0f43f42c3473f83c6348a395c70f0e2231442dc85ab07260e1427d82cb187a047c34c8cf88d5f1c4c38786af0f191c8e017870f0c0601644cc472187d20ec238dc56106761caa372c7f70ead1ace47e8cf88147000c05185878cc633fa170c70f0dbd098e391875c81831c4c387878d0c3e1ee4060419b805e1c445d985e7140502963878aef15c6473c55440a38b7a16cc1cc8397071a0b7c0288049009e035c0518139014a1e348da80c1872e0e3464682150182214c02f886c8183016c02e894e814b0e64028804f0b7a0e5c02480d705be16e42d580a5232e197c27d83cc814b16cc2de845b08ae0e341cc80a3027219b4388870f0b7216ac1c983850d1a47241d9916107d20f9c3308663020a150418e80a501823144617889b147624d42b0833b0a1e0054170811c81830e641c985b9020a00bc387870504c6145417280c1113a066c4314263805e1c3c3828927119624dc28682e30337) (q (ReplayFast.packedGroup 6 0x21e638a8bcb0bce2822436c711005e311c2f38a3090c71c4c387802f18821b3c5d24853839e18622c1c7130b051d1e38787470da22e8c3668ba08e8f1c3c3a38b9e8fcb1c4c38887e4905733942778cf8902f2d6434a8c068e2b1c4c38a480988c2086c31c48078d321c4c38887450d9e1dec5d585eb16fd1d1638987110e1e1d1238aca290f022f2234cc711005e1c5434c85e917b120162f28ab28f7b1c4c38887bc8fe7179c2f48ab08fcb2b944eb85eb155d1ef656c89d50bce2b5a3cfc7130e221e7c5b88b450bce2d1a3cfc7130e2227cc4fa85e513d91dd655386cf15cd1d763878ac9158e1b3c36691228eaf286450d85e514091a66388871514751436388850d0d321a543498a9c8d331c44286811f0d322b723a5c1df0c311d262f28a2a8e8f30cc3678c348e8b312c51a85eb17a91b4636986d100591d063958c0f0d9e303239ecdb508ce364a395c70f17222e543668b928dcf1c3c3c68b8d0d9a2e22355c02d15c61b4455446459486189c52045478c4e2b7a251cc7f03ca35021ccca730b7a10142d9845b0e2629945378a410c521aba060c4050b660e341cc8137018216f422d87130e1e0e1419084a30a8e1b9c43d896d171619145c64547894616f420285b308b61c3c0e286e7157a1b3c68844a3880a128c20285b30b56151c2de845b0d563442373c40509451ace64781e51b691abe647842b1b691aae52c86d314d5128e2518d0a8d53296c3678a848d1732542158dba8c5f1a2c315c62f0c5600ba345c713014a189c55386d31a21192e5f98bef0c0629aa324c78d0e261c3c5ee862714ca180c5ef464788a2185a2c1caab177e18a45dd457984ea035a286ca9f22062b62081c0290205139e261827d01b1128625c85650b810d7e386864885c705640a542df8d1615b4379413982ae04e216cc1cf23410ad613a821484cf0e6c149820e83d30cec37440ef8b4a16a422d40c58a32164425985c0818718541da405d8a1203ca018c7090ab219d4375402d805a00c400291c300b900c6016805d0096000c01891fe80bb00c401687130e221c3c2de85b900ba0014006874480bb0174872802c80bb16cc2de80310186115c016804d21ce0172061c02d00ba001438783990b660e5c1c68c01236a085454786af00be26648db813680bb1c3c38983990b7a0e5c1c680db113a030c02e8617042901763878c01151e017435740c38b7a0e5c1cc80db006200b438787130b7216cc1c6838508ae117c02680c3001a120405a91bb049a0f2c2018be107c1030e38785bd0f3e00c63898711006207a4077870f0b6600b40628049071a0e640208137133216f41cb87110e2600c4025804d03d2036c44e802f029e021c38285d7018217fc8f4880d0fee1d040618059151e016c600819f0b72099c2fb919f22c203b2060c5bd0b660e5c1c6821508b60302133d1f3006107a61fd85f481df00b4062804118ea1cac663870f0b6601241c68399026e26640258031033e1c4462885bd0b720e5c1c980db020a316444e8937002a005c02d8059147a2f6c6008a8f233e458440340c580060e4c016800b070a337c8c1870f0062067c3888b770af21d5a018cced018a00c4387871118a200bc2de85b90bca179c5ed8a3d23ae1002062c031005a021c387871118a200bc1cc85bd0b7216cc1c68041009204dc4cc814f01de17942f38bdb147a1004019801304ce00d444e8937095e0b9428a91f7018903be035802c806300b4387871118a200bc006803117b61794001806b80923422034c23903b900c6016800d0062000c0248cfe80630fa4016800d00620e642d9838d21ca000c024813700d60e4c14d9142806300b4387871118a200bc1cb8393071a070451e85e71a46000c872804b1916083c6aa81e1151d00b6387871118a200bc1cb839300d200b401880ef033e32a42f285e717b628f41f481c0833f1c4c388910e81ef2d2c1d340ef8062328c39580ef195d00c603483990b720e4c16c803107e2040c07b4107808a000a07bc70f0b7a0e5c1cc806905b200c41f880d9113a0f9c016872b0b7216cc2d58393071a0e1449b80f709c200540838a3d056206ec333814b09f62724359808916ee05f45774107805a01a416c803107ce03ac39582b5198d00c616c802d00d21c3c3888c51005e0e642d5839707260e1467685e7147a0704019889d02962724044808b15de306486c83c10eb900b6016870f0b7a0e5c1cc803101b222740a98069076e16e42d58393070a040c0a589371392005c5ed810707824822083c70f0e22314428a82e50e560e4c1c28c3d0b0633d40798743106e1f94278868f0d4e23f46768b7717c20b3a016c0310e1e1c4462883990b720e4c08189370a2a0b9401640f798ca1cac63880ef8e1e16e42d984e1020d00b6017870f0b7a0e5c1cc803101b22274257826902a600b43888c51070a03bc07b888d0e961fdc406819f0bae17942f3920517b628f416f86210c7e31b40f4911104a107a6310870f0b7a0e5c1cc80d9113a16ac250911b092d067e017870f0b7a0e5c1cc803101b22274257826900d200b43828c6b0c9647cc1f381e880630574387871118a200bc00982d904ce0d7c0198031147a24dc2f382e3033e054428a874901ed0d7e16c806907d2205c1338013005a1cac387871118a200bc3828397070a22740a984e70bce) (ReplayFast.packedGroup 6 0x86c31a471787ce1d1c1e542d18e2e1d8a166c2d106fe0b324e4c1e50856272260bc77f15171da487b83a51516101a60ac2f70d8930460dc86c4981f17442e290208e8f11843a383b095b3032c03e4a418086048c44e811301ce03b4185831502aa290250cca1915b1303625d865898170b2c0c34a2b8a3613ea50cc5cb1456174450c8f8503c619847b78425153e1ebc1d48c07899e3e1a5ffc2330352062250ccb911456078c0078bff143a101c23083cb07a2301c50c8f76980f078c50e840708c22a7c3b18163031e062410d81c90eee1fec305863d0c652ffe212842b172228ac00780031c42010c7854a358226055c09485c094572e4451a8bff0cd217447af81e3001e0f9c1e5846114552ffe5c88a35083e19a42e88f5f17b30f9c1d84bd7801e2e525eac5cb1e812f2e1d28bc980ca1ccc3da4bbf8e3207225dec3e907652eee1f183ca97670f9c1e54baf8322058a5d5c22503912e962e885cb20492e8604c814a972b0f9c1e64b938cd2401a5c8c5d310412e3687081c89717087c0e449ad935a1c025c4c4030b5213ea5bfc5c5157d2dc6353867696bf0dac1cd4b5b85d20b2a5a5c30b16950a8e151914696b312f406c4b4b862a0e6a5a3c2a702e52d161198b3383420622577c44f07692ba61b6814a95cb10ac56ec0bf00c92b663348f1e95af12d413d9194958b06640b14abf8cd23d8a558c18f02c528d651a85c51f3128661d287af0f6a438488f8a18946b28d42e285d11f0128d62e28a35155317147884a3595523c9c0f1800f146a3dca554cf2703c6003c50e8aa908562a7c203876308c2058c1e5818f07d206243348df70436091c74980bf03920194555c7310efd2aa600790fd1c4d2a9e1238188946b109451a8a9f08c21ebc1e583d107492a7e87087c30fde27260e484070c16086c4e44a9d869a1bda547c51709f52a360c6818b0436063c52d4a8b87a211841e54a5b8392296688a816294871d9c3bf8a1894830bc41cd4a3d943a102a51dc425146f43ec2034a3583c61094515ca1d080d28a63d787ef0c1928763df87c92216286e38c8a1982c6285e0e48a03831e086c0c449ff867e08524d6c7f5107d22de0f2842b0c1922ce3ea83a8913b010c091811691170fa40048038905b10ac20348218cd23cd240cc12301d903060e180c08edb15943b6481386ba45c2317c52d0c5d099e1a28266901f053c8bd480b8c42227238dc14f0e35200e3848cc08ffb01244d647f7916622da3f5c7f31115040e17a810280bb054402e41e98e1207a21bcc7f306f11eee38891b28e1b0bbc8a8470b8e22458a358c70b0d6104860a781208e031c1c38046ff8e0e1bfa321c70d0c8503c60a880f081e7054407940f582a203d2375c7090dd51ba638486e88f371fdc3dd475b8fee1d6a399c79b0e651ca63cd87288e631fac39847d390161f4a3c2c80b0f091f9e40c87e68fc320643f0479390321e4a3e5c82d0f951e6641687988ff3200c40747ef90261ff2397c8130e5d1c9e41087268b471fe42d147ed8fde168a3d2c7ed0b450dee3d2837a827b053409e413f829a04fa171c59305c50b7e38782de93eb1c448b3457982b615e216cc33f05b100c619a803093e7147c8cf49ed85de46c24ecc2ef22a9275e31589fe81b7056c06d40d582b60352069c15b01a503660ad80d8826b055c09a40d782b6035a099c157026504de0ab8136829705540a5414782aa051a32dc7130cb5196638986588caf1c4c32b410582b20412080c15902011bde38786f68d931c4436446c78e221b1a362c7110d891b0e38886c28d831c44360414582aa05120a4c15502911bd638786f48de71c3c37946f18e1e1bc2377c70f0ddd23f602288fc89cf056c27349d5869645e24e9c05308391e863f98d508edf06741bd87a110321dba4e4c63d08c218da3d3c37b0b4645f43d3479d86f60c043cb879c938b1e741bd47a986f61ea43d3449b891a00341e74495808203240404255893616a424a424f849e0e0412a49bb884a0e924dcd131142d26c62d585bd093236fc6568749023d20de08f862b0a191e2641b87888fe733942e687f2932f43945c749958baa350a4b6c5d51a91253e6cb89478b863642034c04b00d124d60278933862e077244dc66719bd209e1c9838505951fce44d8cf0823f047c38887f28f8f209c3e348fd83fe076a44ec74908ce329a415c6f91aed1dee11c800b050a06323a0c5e90ef51cae39586d10e1e1d023a3c41f080d13de27b882b0e8d226e86d889b0cce2272458c4cf074d227638885b90b560e4c1c282c71119226e86d8899913234f42e88d46913317542e98d9c911b13e43524885910a1a62445cd511aaa0f4c6a7469393760224445411f8e221a4c880811e8d271a4c34d8b5a910326c404588808eaf1c4c3ab888d0bd6179c5dd488d8e261c4460885e9177922164428714911319bc56a482590062092442c69b0f3d21ee3888d3f1a8e2224442887a91131c4c38889d3158a179c56148858e261c44349862715c921ee0178aed0bce277240bc00900051fce40b8c0a8fcb1c443f247578e261c443ab47818f02351a3a4c74910f6365a3f2c7e50fe627642f289ce90f31c4c3878ac30c062b1a1abc357043e089c6ac435786ae34ca3c0c4ef1a791c56388871510f11d26235846d1b1d1c5638887150f021d2243dc4691b45))))) (q (q (q (ReplayFast.packedGroup 6 0xfa41d5913901d63322317c62f15a122266c086690d4f172c6bb466f8cde2772052c0a51b021a9c4e488891b11277633a8a969393199c6b148898df236343348d628d4f191c2f5800f031232dc05287130e1e18643888393070a00b457686a70d56361433182ca8d5719b43388a9b05022762353c71115da00b4333865f13b227f46c245eb814a1c3c38986170e2216e42d985eb005a2bb454886a70cbe222432385b30b5610f40cf854115c647540cf871115da00bc1cb83930d551a9e38885eb15da00bc0528647072e0e4c3538d89033e1aac6d846a795221c442f58aed005e029438787130c2e191c1cb8393158210f40cf86a71ada1aae2f385e513ba272455946a78b6616ac331854115c647343888aed005a19c43538a9b1b660a0c3554ac18e222bb401685b90b66358c33188899b0a138444445eb8bd62a463328a911b012ab62e58dc29523173c2e58d469447013c18c81dc8bd736042f585cf1a9117ae6c085eb0cce1be42e78d468c571b3c57045eb814a360438787130c2e16cc2d58d790c462b9c3668adf1ac610f42a043a1881a1502052c647014a003c004800d19960e746c087130e1e186430b8a6d0e2216f42dc85b30b56138420783a10bd62b3c5688ad315222b5424b840d07862b342fa8aad0d9a17946d945eb8b7a16e41cb83930c5607e40dd91db080617ac69f8227195117ae38987110d3218a46148a230bd62f0a1d0c5b3073a16e466584e10c8e02941c980092272003c00680011b021c4c38786190c2e16f41c683a101d6039c4f689d523b6100c56087e50c5607e449982b09583133c6d7440f8cd2337a052c7130e1e185c71f840f01490e862678cc6814b0e840528ccb1b0216cc1ce85b909c22a442678d7295231c4c56a8acf0c4e2b024fec67115351cae2e78d388743029438787130c2e38fc2228ccb073a360430c81df083e191c4fe818f15223b440fc872b1a020f341e883a119653b462de85b9072e0e34107862b034a2f8465b84031a530f34680c6a31a0132ce5aa8d288743133c1d087b5223e058c68d4a91809a120405a8b8f079527f60c4870f0e26185c71f84450c3227f41c683972436083a4fecd8122220abc315472b996e1c4c3888397072606f48c783f10be918be3388a90814b38fc052870f0e26103c30b462b872e0e4c1c6838513fa365469845479abe1be46ae40a58b660e742dc8ccb09c219a438787130c2e38fc6c0838d070a000c028804d00a6104419080a50e56357c6e28cb3099e089456040a58e2618ac3178547014938fe1ce87130e1e186430b85bd0b6647c422b4ccb8cc6337a664cccb0df23322207c40f0005368e00781ba9b0329b46784d018b7216ac27d4cf98b560e1405a80b9191301240a3464794da32246cb89950fe61c4c67c870f072e0e345f0864707c1322667c8d010b7a29b42d584910fe60e5c1c68d811b462f8410786450b9a1e8468f81e11911368e2e685cf1a79363e235846719491d763f9839707260e341c28d8f0eba25b62ea8d308ebb36543ae896c9b2b08941108c9e9b1f1e841bc875d1b3d36062e786470b9a34f2323c71319f21c3c32389b89aa3002c87246458e261912699c1df039134460d28cfe9a1b199c18e4d078e960722522c4570c2d19165398645148929ce315871314de18a45394d03808e111420c4d0199ea33e65368cf899ff001c0c44aaf8fca18ac3ab45838e26160c3158aaf0c4e2aca67cc9471b2e171c6d649478b9a251a67ad11b0fe61c4c388870f0b7a16e41cb838d0bea186430b85f707fe11140db820e99db26546cb4c6b8baa3642630cc6f1b5a06546a1419399da31ac0c98c6099db06440cc8d3e99d71e343668408999f09bc87e80d6826704cc09b834701d533061a58214997309c432c4cb7801e06320a4c36f029132ae28f85170791329e1e885f89947119c2034c9b99da33ac1cd40bb8282090c05d4c7b8e661f2263ac125022931661a2826b07352dfe0d2816e96bf07940e44abf848a18d238bcabf0e2e174c2e88a1916fe316463a8b5f034e406c2128c1703923ef40f290fd1c7d2d7e62c91db02de05c40ef81c916be109460b4b5f868a360480d8c57031609ac5af4c598bfe31642e88c759b2a365c81281a718ae05bc0b8818b04d60d145afc2e716bd1c5e2e885d30e2d319626786789727314c13d83b1153f12ec8ca49c987d206fa38bcb7f157e1c5c54f8a190cc219a44e48bff034e2f84122818b02e205bc173834505660e6c0ac85b502ae16ec27080e6939340148078425099e438c3d790e10f861fbc0e6840913920bec2968e391f6a22747684a9f94322dfc62b8717172628645bf8c570cc219a4802900f084a133c87187af0f862a7c632840697233cdc2678f428e2f2dfc50c8abf0bfe070c5c88bff034e2f8462b818b02e205bc12282e703be0d140e491a1073643f43bf90f70e2e340a639c2770cb131b614d8c69836e05c2633c469080d319623081df0c6e0f2c2f8816e98bb12d41e54c59880a2ecc5ca83e70b220ecc1d8856b0962116c872849698af069c0c44c55a2de1c02629c65d04f609dc0b74c51897a15e255fc5c5043628645c88189034e2afa627c1e500c931360db83f10bf12efe5df87c898870fec1d94c3b88ee2eea61cc5c5215d30d60be8a8c985f0bb43624c2d88ee0fac1e547478c7a) (ReplayFast.packedGroup 6 0xa0e8c06b07a247ca035c0a50e261c3c1cb838d070a187c035819f0fe6186430b8451041e2f840b0c24d04961ab48dd406b814a1c4c387874b00d6074430c406b82c2028c6d08d5500d646ec500d1b508c2107c575840680d705843a580a5072e0e1403582508e97028c0b08da1014a086c389870f0e961fcc5c78d55236a280430c474b814a1d2c8dd8a9900051d2e0b0874b1ada461c3348acf1b652bae052821b0e261c3c3e487191a0d1d2e05291b90005187e0b080a5072e0e14522874b1aaa2f0c8dc8aeb08c246ec12890e5014636846be80a504361c4c38785bd0b66322c22b84270c3e305c6994bc382c21d2c5758b8f814611848dd878a95d70584522874b1aaa028c6d080a504361c4c387886d8c32280430b474b8e261c4438785bd0b7217dc2fa818f0e9626e41ff81b7236a186420f81df10da2d5468985d51a3d21b64dc8d7b0baa34ea3a5d1b5083e1c4438985f7014a2914436817d17c246e43878aeb1a9e34743a58a8c95d71c4438985f710da2f840c7870f0e96029410d8aeb224e07225c1c7ab0eed2bae5aa8d14948b028c389870f0b7a16cc8e4861703fe115a4fdcdb10c5a174c86d8d3e82c3028c389870f0b7a16cc0b089fb11fa29140b089fb01462bac5d882e10bae199c5c78239a2221fcc05180a50b7a16ac1cb8393037a070486d823902fe0fa45c149fb93f605825d8c5b30b5619942a0416195d60e341c281610cca34320b0caeb02c2199c2e18d7082c32bac3328bbf1762028c05287110b6616ac8dd816110da05f433385410d4a35ac29883c115a105868dd8aeb0cca2efc5d885d7014602942de85ab0926091c0538160977f199c6bc4bb18cca028c2d985ab0a82066a5d3c5b30b5615025c7c19b1af12e0e24b83ca970317146e34aed81462bb25bec31911f92bb63348d6a95d72b7c517c5d70146029410d87130e1e18b42e28633236a369c30c84611403107c0ef85e7977e101a0cdc5e7033521b60528713072e0e14126824b091a18ca0cdc19b0da221b24fdc0a510a71c4c38788528bcf1c4c388870f13f61b443668bad1762179c50049fb8e1e218c57385e7145e1b3c4fd4ae78e221c3c62286cf174d2b8e1cb838504a20934005818a95bf175c31685c50b92357486d8d46959f0294389870f159e1b2c05180a50e261c3c2d985ab0c32073c2a08ad0959f214c56745478a8e3562567c6d10e1e2b3a568c70f16fa2f4c3678bd0959f2e0c3668b80958317142e38d9c956736b41e98d96928f1c4c1cb8385049a092c24386328147028c67a89470b8e33924a3cd910ba2251a051d11b154a028c6c185cb09ef27246c440a3954a028c336911b0e261c442dc85b309ee0f442fa862d0cce13846b685df0bb6133c61444f78e261c3c27b86188c5b18b46d885cb1b5913de38787130c2e11140ef80a5154a2a6488d85bd0b7216ac1cb838d070a13dc128824d041e12045f083cb079e100c0d2818b13f31a8c27d44f78e1e1c4c30b80a5154a2a6405185b90b5644444fc848104720f2c1e784fb0d1e13dc548ca910b86173c69f4a91a242350a4fcc41f072e0e144fc82531a4e2a441d285c50f6a36b488f8ab123b52a963898a9b88fe18ca548d0db1b7e199c6b844f7872e0e4c8ed83f109ee06ea4fcc7130e220e5c1c286210b86172c129894709ee17d24a3cdb10cce35b227bc41f0e22476c0c7817d09ee1a9427483c113a614b41d287b10fb227f227bcb551a55028e88d80a50e261c443878397070a2a440518d8509ee251c23f84811b7a094488885c31b5e476c30b86190bea063c20f81df07a232ca4a3ca91014633d44fc44f7814a46ec4a38a9909ed251e54880a309ee0f3c2dc85ab128e13ea54bc8250ef9251e3338d7289ef2a4405191bb1b7a33d44a340a3814a0e5c1c284f72376028c3f9825108ca0932051c4f723761c3c3898617088a029454c80a3152e1be48dd8cf095330e5c1c2800d001e094a54bc65f0cc635da27bc70f0e26185c222865f0cc602941cb838509ee1fcc23f848104a6003c051882b905633c227bc0a5072e0e1427b847f0902094227bc70f0e26185c20686cb071a0e14331831d0cbe16e42d584f695232a4433086631af12a466e28a910cca370a548c7130b9636f4319847f0ba2366a170c0a50e261c3c42982e093fb133c26549dd80120f32444c1ff008a0762413c5c30b9e36cc5f08d48900b29640e547758e261c3c3ba462b8e1e218c314862b15491aae2de839701ae036402188168cdf00cc06c4647a3be1fb2315c6290c5518be87f877e8c5b17142e18dbe8c4b1b440e540a59b0202942f5c62d0c4a00ba052c7130e1e186430b86470e2217ac0078cb7031202940cf84510c5e00bc0168aed01461aac6d7866f100918be317870f0e26185c0528647033e17ac00781891b02186438888270cc2197c44483e90756118c34648898766137c66448278c8e17ac0078cb71a5219be38787130c2e029421e8da508a23244323819f0bd6003c0c4861903be107c1cb839307d22e3c63881c12222356c0e4877f0e6243dc0328407017e118467c8cae8c5f029432385eb001e062465b87130e1e186430b87110cda209c33386a313b20f341d5862f15d62a643398ad28c5f19bc31748278e1e1c4c30b80a50c8e17ac65b800f1b0216e42d583931112209c14084fb079a)) (q (ReplayFast.packedGroup 6 0x92c2498a0d0b4633b46c78ac30c462b221ebc5e70c022b0a1ccc1c3071a0e5c03581930422077c67485bd0b72003c003800b17c2103c6c88401195236ac23481950436179c20f8425076235f20cac40f1b2233a4654846900d636ac2de85b9080216ac2498a0d1b5a160c30f83b101b9064e03585bd0b56064c1eb8195001e103c249839902de2f840bf8ca91b5628343a48dad044a21e21ccc195001e103c1eb81930e261c442dc85ab0e7e17dc0c0817f09f228342de85ab09261c443528715106e26c20cac3d70326070c3898711072e0e4c1c2824b073213a40ca86af0bee1cfc2078ae3059e1c5428688850b460f0c31c471580d61faa357c7130e220e5c1c98cc3037506561cc84e903860f5c1cb83850496064c000806b0e2616f42d9839302de1abc0048ae301b206fc167819f0ea2115431c80810b4614340ca46af83860f5c1cb83850496064c03585bd0b56124c50685a30d5e364c652874910f11abe0e183d7072e0e141258a0d0b7a16ac2498ce90d5e1994678880b0eb91abe1cc85d50f010e6635783d703261c4c3888715081e0e643ac873e8e2b070c1cb838504961c4c004880907321acc2d18639078e45cc38a46b38fca0f143de45a3838636542d146af83860f5c1cb83850496064c0008ce900d61c4c38885bd0b660e4c0b786af001203640df85f5033e1d441e284550c72020455786b30946088455c46af82de070c1eb8397070a092c50686af036e2a42357c01107af16e42d5800b001a13e4571889887331c4c388839707261ee439f419580d636e40f28c928327070c1cb83850326002c0ca80ad849a02b48dd41958326003400585bd0b5629b4248864519d9064e0c9816f03860004674806b0e2616f42d9839707260e6400791b9001203640df819f0ea2115431c8645010232b41ab86af147d064e0e187130e22064c1eb8399193a003c8dc80091012344c62f85f7043e348c0ca89ca87af1c4c38883970726002c0068005081e06ec2fb8d2283271c4c38883970726064c005800d000a103c0dd85f718d634fa0c9c1c30e261c442de85ab072e0e141cc800f23720024404814b01b217dc0c9899b10ba272c0448c988733070c2de85ab092646ec2de85ab0926103c0008ce900d60e5c1c28a4504a232b46da8dad0e921f7c1cc83d701012bae0f18a8c95c71c441c9838523561a9256fc04f02312b3e17d86d10dcf1c3c3c68bf30d9e1b9a325c7130e1e192a558c7fb0f7d2abe1cb8393071a0e14557842b190a1094557c06b1afe109c6464a458b7a16ac1cb8385092e09443224a3982fe0932519c163145f101c500d0f70ecd27ee02581d892db0f2c54c8aae929f34842338d1e90db003c0c548538ed20e9a406c0430246020a404c397072600246d148078ba236c239fc06b0e7e36aa3f5cdb903c634aa3cdc7ef0c1518b6310862c8eaf00bc300802c8e9700148db474180a6076a349c06b1a16078c67e464980a60772321c047087e106230fc5c30b7a0e5c1c282510b56125c30f85eb10f1187e2de85b300d6115420f8397070a09442d5849707260e3432282110c3e179c6aa819f17c225b43d0461f86ae08945f08d5487af107c38987111ab232b42f3840706ae1efc88587fb07ae36b45f085f71562349a1ebc5bd0b6601ac22a841f0b56125c30583d7195a1c442de85ab072e0e142ef83e901b217640a586928bd301ac2de85b3072e0e3410a845b073221e42f48c8f044a32022f4c42b03ca19246ac440f8b8e0f5c389863307ae16f42d584930e3e103a1ebc5c707ad103e2e48d3c82c3103c0b085d70bd2199c30f4625801e0f322f4c161081e35e22f2c1f702dd177e2eb82e10ead168e1ab8cac8afb19a46b744ff80d60e5c1c9838d070a36ec69681e31abd0f768e583dd1a2a079463e43dd83c6079c64043d380b645ea170c39707260f2c00491e484c700341e5416182c2176c38987110e1e177c625423984c6168a0e8c6cb174d05862ed802f0d961b3438987110b6616ac2ef8541187d029631287130392202420540a38cc60c72035c7130e1e16f42d980a5014601ac1e881d102c2368417083d31b52185c30c81ff039e115c11c869909fe201c367874087a7058457642e1814605846a981d11b4228bc3338d6a82c317a40b083d30bca12343108461076e074403580a3014a086c2ff87130e1e15f43a58d551952444486d89fb1762101c6918d3f05c21f043df8db30e6e442c2988093095a1fac321880d0f3629141ce83dd0c32077c5d747eb814a214c431474b8bd201ac3898711072e0e4c1c6838515be177c2ed85e314661d2c88887448e9717a42f281d1072e0e4c1c68385037a436c3a2c6671a95187e5c08db28bd3058450083d28bcb02940b08a9907a616f405185ab0c3e125a27fc3d10e221c3c3a285e90bca28e21f0cdb30b8637021e9c06b07a202948dd8a99079505860e881610e9646ec1e9894e87af170c6cb43d382c21d2c8dd81d100d60f4405183e10f160ee423383d307ae360c63783b108a202941cb87f30e9646ec03583d10e261c3c2dc85ab071a186410781a515c61c5435184fe87c3029410d87130e1e21b40b0874b0fe6074403583d10e261c3c1cb838d0fd635541d8845107ae318c3ab81a507c11d2e05186ad8b7a16ac248871f092505863f980a5072e0e140b0461f814e) (q (ReplayFast.packedGroup 6 0x1b9c5f782d90c4629b46d6419380d616f42d9845b19d21c4c38885c30b92064c6408c8f21b631fa0c9c42b032503762988ce8814733a429880a28183020412840a38d9616cc2d58541014601ac38987110b7a16cc060845501ba064e5f885d917dd037606080a3038633a4388819301ba089a0c9c1c30eae1094365838d070a17140c98d0d1b110306060819484a30e341c282e0832b070c365808100d60e5c1c6838504a206541ab864b0dce0b8410a435780d616f42d9845b04a2028c0e186cb01020e341c2819305c343f4190425181461c4411340c181461c440608227805e176462340c1883e028c0ca80c1099a0ed20cac0a303860376365806b071a0e142e281931a1a36e2060cce9014e020406e84cb09d20f3c230840b0f8a1f24412871903260bec06040dd8fae037417d819390c6176457340dd90464384060c1cb0c0e1b52051cce900d636ac051842b0182322a051c6cb0b6616ac2a08ce923a610243e487190f8a209403585bd0b66028c56780c108b5028e0358dab03861b2c1c683850daa072c37086031b5e028c43140c1810243f468440a7814e037406085d51a09047e38984610c6503760538ce90b7a16ac24991bb01ba14343f98175072e0e14125806b0e261c3c2d185d515862b1c6c9860307ad03766748d8f0e9232b2060c049015b020400140a78fe616f42d5839707260e341c280ad0922124c053871f032634c2053c0a7023e1c4438980dd0bee063c2de85ab015a124c230808119d201ac6a48be11a5e43943458a32814f16f42d580ad09261244365871f0e261c4406e85f50bee16f42d580ad09261fcc0408ce900d60e5c1c9838d070a34c44cb90e50006085405380490181064e674806b1a82188404086650e2e351a08fc0dd0b7a16ac05684930fe60204035839707260e341c2811f1a624394251411f8fe601ac5f090e507b90376056840f0d5a34fa056c40f015a34fc0c98195023e01ac2078dab0fe6355467487130b7a16e42d98397071a11541fe8d7d084a1e3453285e717ba2ed410a821b0c522acc06e91051419047e0ca819300d6103c6d587f31aaa020467487130e1e16f42d98397071a047c1088a7114de180453285e708b6086c53990e5141a36b20cac40f1b2233a4389878b08d218e41238ca8823f064c3f9808100d60e5c1c68385032a2dfc688821521ca047a0cac40f1b221fcc6aa808119d201ac2de85b90b6610041d8841f08b64394654819508d2086c2f3419380d6103c6d587f31aaa02041cb838503be1cfc0f28c8b16fe43940ca811fa3760942056c7f3010233a4035839707260e341c280ad1a62047c25190e51a7a01ac6a087f3072e0e141258c9f141a11a41ab8878823f02b469e806b1a820e141c9838d072e1fcc6988ce9023e092c64f8a0d08d20d5c3ac411f815a33a40358d41023e10ac63f808121c9047e0568d3d0e260e141c9838d072e1fcc698811f043618e42e68d42823f33a42f384670b0502b68dd87f3071a0e5c0358be104221c4c38885f7010233a4056811f0e7a064c4a781e3186a19120c9c11f0e9201ac674873d0e261c442fa83d122622f8405685f7031e02046378d27195a078c0b18a8d0ec205f4393801f017a33e208fc7130e222f840568ce90fe60e341cb806b042217dc0c7870f023e36d469381e314de29c40b18601145d047e67480ad00d6047c2e68d92823f26e41ce8be10e221c4c2fb818f0fe6047c3b185cd1a3e078c0b1411f871a0e5c03582110e1e43843e18407081610ac211852d023e0bec36886df09fe29cc0e4411f839a072c12b89d703c610ca056c7f30f4217346ac408199d201ac3898711072e0e4c1c68385000202b4113811f0fe6103c3d08d571a62355400585f717c21d443ef8ca102fe08442348a0d0bd2356430f8080823f089c3898711001e047c57183c7078a17d469f81612376064a08fc227001e003464f85bd072e002406c85ab070a052c389871107260b3c6a3811f078e0f142fa82e11a7e05842ef86990f3e1a54440411f844e003c6a38393070a0b3c0068c9f19d21c4c38883990bee0de41e1811f08d6160e8dd8d428733089c0078d4707260e14167800d193e00246748713072e06fc3a8811f138e11ac31c8d42844f33a403587130e2216f42d98175073217dc2fa8583001a067c1e183c5138e115457186390bd632c46dc8dbf2432089c2358ab48bd70e4c1c2817515c60b3c3898639106e33c22c1c0ad0a1b17543d043998b920e4c1c28397071a326a0c9c5df072e0e4c00481bf001a16ac1c2814b153225b43f28c61195a023c4ce40ad8e260e5c1c9838503860e6405691b9001200340c985a30c721d441e39173037e2b8c1678379043e32a44428cb086f334fc4428d46832702b400481c323720e640c981df19d21c4c1cb839303921dfc3b483790a1a34fc0df86b30fca13a41e18ae30c7221ec6a1450d80d6350438987110bea067c1e889bb1a750de60e180ad23720e6438987110c6a0de42fa83c515c6437a1bcc1c3015a46e4389863507322a42056c39903860e5c1c2850d015a0e640c981df0e2618d43578ce90b0616f42d584910eb20de42ea85eb1a851d66389870f07ae2b1a357cce90e26118431c86af1a7a173c6cb46af88ce26522c1c06b1b2601ac2ea8d408a1b0e6467481c30e2616f42d58397070a) (ReplayFast.packedGroup 6 0x1ac0ca8db4805f226c67880810df200bc6e18663105500be03580810df236e4064854700421c4c3878397070a1b846878051015a0bec311813f03362a2438a81c5005e000c51c816e833701ac06487130e220e5c1c6821123de18b209fc66d0cd60084028806b1b72020437080c90b7216cc1cb838d033e464427080030336085421f8643024604fc03f419b8e261c3c54481730e2902b6336866b00d6020437c8db90dc21c4c387819b050602b45d6419b81021be40358db90dc218b40cd80ad033f1c4c388870f18962cc43398c2a833719b42dc85b309c2067c2e68d9c832b1b846de40c98042014c1cb8385032a1fcc06481d104a616cc0cd85ab126615144e991870e261c442fa8a9083a3008402990f30fe5066e3f980c91ae21cac0cac02100a6452c3f941938b7a0e5c337416185a2059a09fc5bd0b560274355849881bb1da440840ad8c4600b2017c775005d02063898711015a367c06483e10bee1c4c38880ad1b3e03241f085f507e2370441383970726063c04081ba81932a940104081815a367c007808100d636ec01087130e2216cc2d585f5033e2f841e88d8d1a5e13fc5aa841f085a3254023841b21fa1512056c0811abe1c4c38885c70baa17346d98d491b8217dc5f08d2f09fe18d4053c17d02fe2a32051c43f237d020601087f3154a37042e58bbf1b8d00860108cfb015a020406e8cd70146029c674806b0b7a16cc2d58397071a0e14021804908b631e410a814b0d56326421580c8823f45a43804081814e020438785bd0b7216cc2d5804f009619942a184fb0dbe0f3c0e98a6d092d037638785b30b560e341c286690636150c36f40c983ca267c432808b0112179a060c0c90071029618c81da81470084035857d1b7500860358cef004218842de85b300d6029c051819f08aa1c4c38885f507e20e5c1c985f70d9633a42d5838502c203740dd811f155e150429880a503ee0934060862a823f037401085bd0b6601ac05380a3033e115436585ab027e150408f413f81ba00842de85b300d6029c051819f08aa058437e86fb0c421c4c38885f519d21c3c3828397070a14bc3668bf917fa18a43208627157a2f7c12980af0782021c4db8beb029a04fc2838238823f05843108713072e0e145f7811f0c52093455d40dd804216f42d9806b014e028c0cf845502c21be406e41618eae1e3206ec0a317c216f42d9806b014e067c22a86cb0b560e5c1c680dd02c208442a080a58e261c3c0528a6b150a1804541416181ba028c01085bd0b6601ac053819f08aa33a40e8811f084a272490c411f8e261e3432586e717de073c3148aba814b077c389870f21ba192a010c5bd0b6601ac05380a3033e115438987110bea0f442fb818f07e21b2c67485ab072e0e4c08f802103760294212819321b6349c5aa853103be05820c9c0a5032a33a408f84250b7a16cc03580a70146067c22a86cb0e1e16ac0c940a5814a028c053819f09ed02963888713014617dc1cb85f5014e0fc41c980210376047c0c7819f19d202040cd8d831a3a436c6a781e302c61d8c50e90e10149066e38880a3014e047c2de85b300d6067c22a8ce90e1e10943c6819b0b7a16cc03580a70146067c22a8ce9023e10943c687110e2617dc1cb85f507e20e4c01081bb07a2063c0ca90db1a4e2d54301869117ed06560518021072e029c674811f084a16f42d9806b033e11543c686cd0d9616ac1c6821102c315043254021823e028c5f081610042065411386e10ba63512113c5bd0b6601ac05380a3033e115467484250f1a1c44387819b8d222ff20cac0a3014e067c2e98d3a804305840518be1023e16f42d9806b014e067c22a87130e2217d41f885f70d9633a438785b90b5600846c286e10a8213842988bf31882311461286050ce62a144f68b2c804333a405185d7014e067c38987110bea17dc0c783d10b7a16cc0358455023e058421280210b7a16cc03580a70146067c22a87130e2217d41f886cb19d21c3c2d58c710dc2064e2a0853117e5008621289bb0f5a1ebc39387c30042007c67587130e221c3c5fc8bfd05ca145425782690d620d7c4b5881a82c3028c5f0811f0cbe05846df85d31a8505862d986cb19d216ac2a08531014e028c33185bd0b6601ac0cf845519d2058437384251ac5058633185bd0b6601ac05380a3033e115438987110bea0fc43658ce9072e0e341c2831d063e29b412081cf01b2192c8d48aae823f01ac6da811f23da0574674806b0a6216cc36585ab0a82029c051819f1afe16f422a87130bae1c3c2dc8db709c2133c5f28c27184a30842138421155e1b3c4018b9914ee07dc060411f99d201ac29885b30d9616ac2a080a70146067c6bf87130e2217d41f885f7031e1c3c2dc8397072606ec69290db023e1d9c0b1816507ba05846db84e1099e30943388c2282c302042c3411f99d214c487b811f0815028e0b080a31aaa06540c941618326028c0358161032a355a0b0c161032616cc36585ab0a82028c67480a700d61c4438785bd032a14c4060819b10c62b4411386e10c02180c6ad86e708aa0fa41d5868d08c61aa454342278e261c443878c450bb231020cac081020d064e2d986cb0b561504051806b01ba064c6ab8dab032a170c6da419580d6436c2e48d40832701ac2de85b308b6028c67487130326322c215864b0f1a)))) (q (q (ReplayFast.packedGroup 6 0x296632685f68a9712cc1d845498a9616942a44a45870e0e2486b4a4186920bcc51fc6f30b5e1b2251cc5670de528d6135824a946714843dd46d986861b643794a2f841605ba506c26d06d605f412549fb85ca1ac24eec7f101e9275e2b086ea8fc318c424b47cb8fc21342218c4a900b61fb43e58430939707e40eb49c9808e106a4e3c64d0c6926ee33386c49373121c20e49b185ae0ae24cfc047088a106a4cec15502ae0454666499ba266031a4cbc6b50be9265635a85f692db09ac10c496b9d9e133c766494f83c2058a4a3c5cf0baa1724857471390c61c4a499c58b09f1041617880e10a46041244dc569026d226603d8672910b09d406d48818a46138243dc4d309b202b243cc43d0835219612081dc90c70f3425983ce90bb0d343dbc26b041d0efe3db83be906f106c258841c9057082c3d0845105bf186c16f861c904f0fa44ee44e3862e013c14d82871266076c0b8826b06d607d42714815899a03b211ec3170e8108b611e822d014d104e20684130d5d151e1b281730a8e05c2408c3e50765202e1c6858d083520261f385f8900f069c2fc480383ce058a3a4c4cf0e9227f2059c15b02aa003424080b2900344f420447f3818e04f4086874e8fd70d5c09047e58d6a17ea3efc1df02cd1f56175818a8f7b0bbc173818a8f730d141a4861c8f43082c0b940b9853605c205bc0b7000202e23cfc1110ad204e23c6c3f100120f2a3c5c5f70bf21494179867f0d8a199c1594217806e00f426085788427084c1c482168f03109c5e5477585ce05c2280c03d006e146426080ac89fb14042d384fc8ebb0ba4136817d037d1d6628f851707991d5e2b485448ea3082410180a68403080410380a68e931f541d34681887a0ec41da86170c360f941f1856d0d02082405686f308fa1b5c20a4745809a120420c40c5878203141d8856b07651cfe3148c5d0cb51cf632e8c5d23291cd6007862d079e1464201473380162a9a061c0c30d191cb624384188e57069c38b84e701aa13042fc4729834e1c5c0b784e7040217e4392c4c101b11c7e25d8cb88e2f06940038c5702e22dfc38ac18b06d60b9c010471388060f32388c1db03ba07d40f7870f846e029a386c1a705e605c2382c1f70e091c2e0fc861a8e0b07640ed82d90c811be62b886f88dfb07dc0fc845e8df7149429083b28df30e1437a834303b51b9e02986af0bd51b46319863b04e24652359c58b015a146428b83b2818b03142c883b30a2e02b2357c3b508360ec428f858d0ac612cc05646ad8bd6274c355c3cb079e16ce2c585b28d5318fc30546a7884e0e92345c1f90c3919060fb85e50c821a2c0b94699809e076a348c00103b607640b781730cde0cf4348468b867a1a2a34ac319022d1a4e3a081d90d230d9c345c26d014d19ce2b981388ce315bc09c466f82e60bbc0b7464b8e662002322c1b302e119060fb85e505de05ca316c00f079518ae05f801e8c5312fc32d4627834a181a311c00b048e063230fc56b01590d7e153835e8c0f05bc302c34502e1180e0d3816e8c03003c1e745eb80a6106222ec4b1092d116622e85b108b117a639487b48bbf1c9439a45d983ba0cfc0ec45d7845609ec13b85c1831200040ec45bd847607622dcc1ad19fd16ce28c819e8b57013c18c81188b4708ec511457d801e15f2184c30903b515f60c4857d03b9161e21d83e50159160e029800f0c9206242bec1d906ca151e17484f68a5f164c0a5450d86da141e2ca814a89ff0da40a544f784e60cfc05344e385d2029a257c1a70bf512860ad8159000e1282251c15502ae0c5c08844a1834a00da248c15702b24502233c4e11826138a231c15702b2039a16fc3490c1e0b7c1da44538c32186c1a484338ae21bca210c4b50c6209c432d440f8976196a1f0c59302890f762c880ac87af18d431d8ad703110f1e032801f0e4e1cb21e2c3690b1e043c0a3439b81b6035413789fa8733146c363439785ee1c2a1c9c35305aa464a05ac0b9016a164c1b68c88871b10f420c4385869a185437a437984fa036a1afc12d01c90d5e52b80f2864b07946278aab03910c8e29486c885c311441d842d9808a07641b381da85a3193431942698c9a18da133c5af0b4a003c27c4251810601fc13a80d8849b03b407382f1227108e622982278c9a186a0f9c047088610620e9c4cf1eb900860108c5883a3008452041c7804228d20e2c0211695067e01084a0818b0084062419b8042099a0cac0212311064e010919c827f008438640c98042468a056c0210b81029e010839a80d70c8c1be8324805b07cc0ec402199be19a41cb8393071a0e14064806b015a0084016806b154a17443d0406b814e03241c6839700d60084389802d0c6a251c0ca8be1042246ec24387110bea17dc0c98aa513721a4c1ee80511029029e09f86670e26065401080c9005a18d44a38be1154a029c68f85d11a55029e389802d0c6a008406489470e22065405385f6827f00840648713005a18d44a38711032a17dc0be817f17c204fc5758d1a832b00840168aa5032a35b42e38d64832b00840168aa50cce2b044038d90827f00840168aa500d6364c6b786670ba236e2056c7451ab9020652c81c6805b00b43318d71005a198c32f86a6805f14b4230841c805b0204017802d015a04fc6b98667155904fe017802d01021b840358cee815b) (ReplayFast.packedGroup 6 0x35be46b854489fb13f427d8519079535b60fa81da8b8306842e04d6b865235aa39dc73b108135ae16d89c49acb09f406b45c183de08ac2e0427186d609c40534d638a4a1b026afc4890c65357603f84b7013a09426adc64d1ab3186c30b834d1aaf15b43794d558ac6145c2c580ac9aa7171c7fe4d4f884e10226a5c31d1a930da40894d478b22125a30fc3b30762145c30f4d45887e0ec26a1c2ad02e135060918b588e5716043954bd380862f4a20bc4b3082d33a60288ce88943001c2504d0b8baa342a2d9c5c70b65122e006848a988b171c6224b55808a2d52409c0451025030600280c0992b014464a4c4780a2311a680c04f1a0134fe17781ba97c326c40734bd397c214ec5e949b18a4e26c21f7c3ef033d34f609181109a770bc41584be197a614d45f04d398016470a699c047156534c611780a69917003c1ef8733191634be13d873c9a5b07e46094d2b88fe0f3a694c3f10bf5349e25f8c729a4b12fc28c83fe94571e3455383f1035a164451585fa95a306b45684705808a1c12240d1390b5e04da059c04d090200340594c81801a3202691c64d0be91e6e0ef879a8ddb1bb430c4d21834e062a68fc17102e6068c1004d1d858a090c0c64d1b8a6210944004d158bf609ec32c4d13a3be1baa688d17f2269343e53990271a17173c2e990b49a133e24683c5cb1f09341685585cf203d34060fe8cfd860e076a67dc20b182533e613c80d899eb17148484c8b891a126c1238c8b07961464563840299e319342fc46db83fe23f44cf84450db618720d9c1b30c9a0f7a677c7452292029a676cf990b963e72675c5c51f4d159e2b3861699d311c423e80ad088214d420d4ce5a25613c266fc4271c51335e229817296b72d6c0b14caf995e173c2e990c0995f32bc8144ccb9996173c2e99052999740042e59002998f331c2e785cb1f7d331e7ef85d31f7902ce1e580b3079d2a463a688408e8b07d45a344178b6216a425c8545082d12862508cc68afb08ec2be40b3816612045488744825304a41284cc983ee05ca663c6271a2206945bf818b02e209ac1b587bd014d330e246878c8e2b315c0d381710e2a05ba659c4b90e6932c63de8020995f172c81547058e0a07dc5d843df891a091c31b425d8d6209741ef4cada252182a654c245058a32da650cca1148532960f181c899431094545448b89ea122c1e742ab85561a3264fca8b0ecd327629f899e993713d464cc489079d325629f841a8863157c2184c939fb2170c7ed4c91992217242e18fbc99233f742e78fba991f323c2e485c32019323e84185cf20111e6e3cd83a8991b2f4c29c853317c106ce24d848d048e188c3998c8b036602d2645c49b091a091c3118733016a00cc1e54bd3883a2f4c20d4c89849618da642c36b0495320624080b30d59103620e840d083116ce2e185c920491036206862d0b66180263fc3ef18fb13cc1e64c799e6a1ccc73a4c718b4e052a637c7310ecd31ae1a581da98cb133c77d4c6384ee4652630c4cf1c29317e296841a98bb1d344194a1783c2285c4a74c599ffe079c71b4c4b899e3b72623c53f083931162ea85cd2059310605e803a9487078c5214c3f831a0ba40c441b384f230a20b5c1b3054205aa61ac6e118c930ae2e39008985306240c682e903812d6e5ad860a81ef133c07b4c2389aa0fe41d74bf98baa171c7f2403797f200da3cdc79b0f5d308613780a6981f0afc0c64bfd847606325fcc0ff0202149c01d4bf7814e46642dd84f897e32fc42e985c91d452fc674585c51d192fbe09180e697c3011c54c80ad08e210625efc5b10ad609425eec41d0832162c2b2854497a711f454c4b5980fa2d640414bd1868a08425e5c2b1068e039a5e1c2f30d912efe50e8408976b0bc428e91389763055c0ad807c975b08cc0c34ba7883216342a24ba58356061a5c7c345067a1d0236ac6e10da92e060b3860d16b71fbc3b14b55825a07ec03e4b4b8776101a598c24503192c0e22a825095db0d940534a9988722a62575c18d16b60622573c36506ce32da571c34102690f7620e883707b92b7e58183b916012b5e1b3818c95a3001c0c54acf86de052a564cac90b9617147504ac99d46170c7524ac788ee193c31b4ac382b2055c0724ac184de0362184c04506112af611d85d895772aec74e85c51d352aee2e885c71d452ae61068205014d04be07580e5025e138255ac23b03112ace23f841d0d561062557c5630ad6106a556c3a721d6102a555c51d01d511ce023847308721062553c00907e20f32552c53121e10c260fd83089533110c0564a918b661072547ccab09c1290689c913b136314741e4481383e208bc0ec443182a610c2395c7071025071e02181c68e531cac0ad872887270ca41c9469380a61a4a320c3670c81161e1f185868afb15f465b46af8d5e10622a5c4b10a950d6e1ad89b08eeb0ba43ba480b887a202a519c2dd00b90e6e442839a8b07160c65b471b8e121c6a343c687148127ee17b8a328a2b14544fd469183f21a42544c58b151d2a0e18b8ade94e7174c5d24a6f8ba6303a081c159020507a62b081e88f770bdc3dd489986962262432c04b10c902ce02680b28e2f128438b44a3809e128a1cbc525072d0c8e17c832286f3130c1bc40a5809e02921c2c571070929b61ed83a68e1f062c0c681a303421c3a532c0530835)) (q (ReplayFast.packedGroup 6 0xee427847cb8062156433a87cb105d34ce6aa8d332092079c7214d559fe638d40f28fe89a67078c0f08e589a3f0b7407a4cf38be60e5c677c65f0d8d33a62a986ea95af0cf41b380a6893705cc0b8828715ae13da05ac48d016a126a673c00f031221b40b8816f19c70dac02c4ce1809e15f266dc38d10f206546da4cd58a7e0c6436f47118b82029c188871087870f0c259840099a7000420c81950835334621f85ac999b149425980ac996b13d41e74cb19e7213bc7a24c97943e155c5094c8d930a0eca23bc4770159320e22883b48f671ecc0b34c779706438a637c4cf1db1312e625904498cb31947784c6b85fe3f4a62dc1e11c7930861bd86e5018d2fde28487ec97a70e241c782b281ff0bc407f4a178f6a447c3d790e10002285a5d8c58d079d2e6630088630b1a02b2556c3d508d22ab25c6c3170c92008411e4b7182260d0418e4b35860e31aa09ac575069e04d2576c4b115870fcc1d84ab983c22b72559c00923fa06dc6418a9987e2002401d4a6d870e0bbc6bd49b9896612fc319405980b232c24cec05918411dee02c877a8c3f016430f498580b229b2138c05904e1260e02c8b7087bb01641ee471180b21c4249dc0591aa924e602c8aec917f01646cd48a980b2367a1f7c05907dd222e02c8bd2910b016468f487b80b233ba38ac0590e2915f602c857c90af0164674440d80b210323a8c05919191cb602c8a988e530164699470f80b22aca37ec05915711b9e02c887a8d57016435546b380b21c3a271c05909c5080602c82008d5f01643a8469180b21a42280c0590a0108b602c822c88270164209454780b2151a062c05901891ab602c87288d030164340469380b21a4a27bc05909ed190602c86b28b7f016432045bb80b21b9a2c3c0590b0d16d602c86ac8b0701642c145ad80b21aba010c0590041071602c81c4833f01640cf419b80b2066a0cac059032904fe02c813e815b016405640a780b2029a2a1c4cf21dd13ae02c84a3083210741d58d550791124602c84a3176644bc000849089470f8c21a83b08923355420e4463887a0ed21cac04d13710e46383835d16690e2e03c88848707309461386cf17310c6e0b783b10c2617e20b0c20304f605ba0adc04d1015056606b85791ac9055e6378adc82ab000401c410d8a621022046c04d0e5901ce88b8b8a80b30164679866319b501661c8815b02ae0e2c3368ac300b231dc039912d0562128c666407380b231dc0398043008e0c6a039c15b02ae01cc5d8854319c1016602c8c9715863334669828319b5016602b8ac3051219b41c8815b02aa0e2c1ca8059011a1bf466882b1199a128c66a820f03c2059c42b8763011e2e32046c08d021a19b42da85bb09c90436086849119b5043656182890cda0e441c58cd105623334251810d19aa01440f08ce7133a059a086c15502ae128c0888cd505f607840b0408d88c632d202cc15702b232d40738059017e316c33685bb02b616d40ac888b09c101666718059017e316c6668051154622fa02cccb5158602fc62d8087051216b41c8815b071616fc1ca838302b2339c046888b19c6124c5fb8469021a016402d84070f7e442c66d849102ce3342086c15502ae056449d88a9130613ac28480f10e86043409e83631309023667384cd00ae16fc2da8ce108ae109c1d487af21c21f0c66680bf18b605540ab840708d2022c0468ce31272205c02c804f039233525c0c6e11701334e0aa815700920442561cac31969150e3918542939f07e40b748bf8baa334a42fc9cf10be005c45f407382b6055c5d8807300fd36d621e83b09b670f9c1d94daf834e061a6d5c41f1001358600d80191089150e2a186fd99b6124465a45438dfa0e541c5820f02b6055c03f8043063716b42da8dab0a860c6a317c62f039126763b3876321ee43844ce840a8dfb0e541c5820f1b561bf41ca838b041e08442288d608dfb077c20f815702b21bf465a8ac301ce0a2426691248dfb0e742df85b51b5e1bf46684db18cce0c7a6d7c38b072a01cc6d7820e80e701cc6d7c39d196a16ec0ab85b502b22b0c07382ad09c136b6437808f10b101ce039838b072a08442228ce680e70e742df85b5080a115422b81ff00e636b24cec1cb0a5a0bec4ce4dad880a36ac18d85ad02aa055c2da85430a821b74088431b8b7616b40aa838b0b7e0e0c4ce81c7063536ae2dd85ad02aa0e2c2df85b5070619a42a0899d038e0c826d4d11517152dc65368aef102202b2536c4d509b602b206eca6d01ba2dc26d3c273037d0abe00282ae9b4b15ac2724da383460a4c0b84da18b2213ea6cfcd93031a0dbc0534d9d884e43ba6cdc17109ee05ca6cbc5210d8930be2928c2e9b2b063400381c09b27062c136818c9a63148c6984d91834e05c206dc27901b5363e1bf85ed0d8e197c3644b7586fe0df45ba4d8d86921bca6c4c4b108ae11642b886189b0b0d2c1074c2186d630826c1c0750af1359613781d8998b460c16344c38986359265dccbb099e33126c0c1ef035f06bc0b74cc184e633026bfc56f09c935f6011800295db0b9c5764b33801608c45994cad995a07226bdc0e501d615bc09b4d7987e617e26bbc2330352061a698c0e102011dee11f8d308baf175c31a40698ef601a26b9c053061a08dc0ee471180a61c4265cc4b50c6232e26b8c05303b131ae0278c6b0221) (q (ReplayFast.packedGroup 6 0x2a448154121851a183c3088a390de615342b6857506560b4c347815f024227a449f89e513c62304383833700be160428285a0824304844a28943098a2502090c3310c42017c0f581210e9e1d4c8b48bfb03da230c46488cb07230d7438141ed8a1e03ca0f5c14f144227bc50f8a25118e15ec1ae85090e0e166c8d3415f851a183c3088a390de615342b68575065605b407485ff04be0e440f5833102be07b40af833104be18841da896b12ce22ac4e6898683d707ac4ad8959098a255a0f5c14f066e017c090870705a60dfc3aa86e50f0a0dec0f5890903861fca1c8c3910b3916862cd880e8723097c0af839113262634262899087230cc40f6c05f03da1e1c372812086570cac5f68bf5098a2fa2195c2d30c420cac5338a6b098a29a2195c32b072225544bd88a712ca0cc44e64391829e0cdc2d08b1315ea2c4447183910a0a1b065fd902a8b430cdc0a787070b422d3c1ae8c208b43053c3958b51098a2d32195c25f142628542628a1085db0e241c78a3e851b46541c486f0823f047c33d86c2823f0e3c1c382d305f20bcc17b82ed232a196c30786110c4205b433d8d630d8216bc281851b0a421bcc36c83ad0d9619a436b87f1023e0a34195859d965e2c941c9c4c516550cae1c9832b16de2d942628b6a872728c451284c514590cae12f815f06562e745d484c517450cae1a98d1907250a360a888ed1196057c68b411f91c20a34195811f0b3a1a6c6ba459d82a223d426288f8823f0cc42c0859d04be1cac08f8b3d098a2ce208fc70706b2047c6b5459d8e0e1674380883f10821ea412b85a111ba15442ab8a2091bb28542a78a108b431c1c3fa8dc5094a283c21089d08b3b0d641ae89ea8657160438389090e0220fc2ce832b13ce27842a884a50fe916760a8859d0b42237447188e5073e361a195c25f0b02242438088410e0e1ea419588df003623da484c35906ba2bc247bc5810e0220ec5fd80f4851b1c1c47b825f051a2c9c58988e7160a15ec2a884a502a20d6419587a691ef1c1c4f88a13192e2324513835d094a05444d6428d8662097c0af828d16762d9c47b83590af60544369428d8e0e0d741468b9f170e24042bd8551094a05443d3428d9a2e0a32470c70711c22d04584890716f628240a8825f02be0a32470c7070b0224245798b0113be23841ae832b04be054462a49099212281c2628a0a92130cc412f8909098a2cfc4e6890492132d0c48489cd82a21caa3f8c7f1150e2a042628a7a8fe31fc452e8a5f098a29823f8c70714aa233c53a89cd14d229f452581510036155c252857b0fe2347a52ac7070b02444c2529111094a0e7c2ab8d87098a29526c3c5810e0e0d7434d8d87234d444e53384c514d5444652888cd14ee0d7434d81510aa2469a883c5a90b6e13e2882c4350159440e2fd827b03751b9e20a893b079d056e0ad804d0dce11d41c64d939b2606343de8ad6a203048c0724a29885a079c51483a8a1ff0dfc1c38295063943ee2798624a1e70f341e590eb95da38da6d0c3cd1b420f2a057c595015e2b3a872c4bb0c3d437e392841899a3011c6684477891211da86ec56b015915be2b784e0a1b7062c0b8818919c605ba86cc9d9030d34760058d1ca1af0d941b68110a15f2b5c1b7811087af09141eb50ab83460b040c34135810a18748d48134a0a7139c06c84bd0c352b660208ad8a09306c40b7504585960df41594b8d8b6e45d204ac1ad01291e6614a8b8c87270ca41c98799060140ae16b80f2a01f0d9c27b4bf782a22fda3a8c0470ea124e619e893887a712a41e94a57866628cc52b80c6a003163425880ac9fff14943624e378b22187a67fcaa718861c843c685170ad6164457680ac812b33fc00383fb237e00ec25e8aa3012a01b471b4ff386fa0e241254b95972a2ecc1f385911d993fa613681bb06fe092a1bcc1e1039102d624680b506f218da01ec171007a34c41d94ce38306338a069c27901a53f6e0278fd983f2273c0ed81d902e619bc1368ad69df718cc32ac6d10caa2a7a778c77b14453b7617a81be8e2345243a287109db319bc3bd81d89da302fc21583249d9f109c51b4ecd87620ecc2588984818b18b431284b101893a962b980e697972f2c0754ea38ba23e7266fc42519bd3a8608984ff022d3a6e0218123113a43d427f81129d1b17248584e8b87120e3c1584b4b8ed243dc5a583a483330f6c0cc916c8d2b014429f86949a1b033403f41338266039a3f5c51d01cd1c960918d5c8b3f09bc392459b8b3e166c3f547f386863432196c32d0fe50d5e2ad8357018d09fe19e836504fd3966260802701b11b4e38383290da63152721c2f5037538fe2b0833b0241144e00b82d70a2603d271ec5b70a36189424c4e3784de035a24bc58d092d38d618f806b06ce076242ec61710ba186a714c36509ed38561a180a69b93016c6e44dc780d60c7c1b3888893af0cec4eb4dc58b0a370e24f87f483d3053c2b0864703d1370613d85f10c51142e285839f22ed27d62f689f49b7f0fdc1d94dbd873e3bca4d6c57b135925f65fd80f280bb04843a98bfb00b915562aa8dbd12f2153c4be4dbd8aa2155c4c445558ab6157c2aa8be49b770b5c07a4db98222045402885409b6f0be429491389b3f00ac89d4d9b8ad612e4056438b897a0e2a302c2770c26085430282129acb14a417c86c49aab) (ReplayFast.packedGroup 6 0x4241b880a6823b18842ff82650026055202fc27b232a184c32d86210bfe0bdc02e83230d861b244fd868f0cce16bc2d3851b0cca1a7c09e82650026017c1a580a706a204740aac1550a9e15642ab8bf282ab05540f682bb06a600c4414882f22d22fec37f913506861b342c0892886a70d4c47384c511d10d4e0a882d5094a2c242628b0a85ab1c1c30891a70af62c9a15dc249226a20ec5fd82bb02a20d0c28584a516190aee49584c5125d09262bd8581186507b63ca81ed07262cba0f6c031105e2fec1a1892d098a24c20aac1551632245c0af8c0082ab055458b8beb122a2d4c0f6834282ab055458a891302bf0d0c62e803082ab15ec3669135107220ec8ef8bfb0dd200c41ba80f511c504761a580a706a218842ff811d17ca2fa45f38b110aa615ec3669135066a20d4374411d8696029c1a880130c4217fc08e81550dae12742528d83004a487c5dc415582aa307460d8c1f12421c242bd8151234d05560aa8c271862249c5b28b250aee1c240a882d513b905562c08611226a05441bb8839124624948ef86cd0dd104762a8855d184902060a681511171017e13d91950cb6184c2d785a7027a099400983ad0c4217fc2aa80e90102017c27b836906a2166c08e811f92f2261c4c681eb12e104761ab825b0b02184489a883b17f6047425289651b76229a08ec8a50686254a02fc0e9023a32ec1ab825b00be0aec4aa84a512a5047608f88ab12f2261c4c6897102a207aa040c0e904f6465432d86130b5e169c09e8265075a04741a886fd0d5e13dc0de862301ae020408fc11f06a60d645b2411f973a0d7459c408186a213dc35781bd000e055408b818d0436029c0fe81df031e25ac08f8c6b0101047613d91950c2616bc2d3813d0cb6099408e802502be15e431185050d5e092490f863a82bf1e8437e8b3103790476309855504f60994009862102be184c13d8265002618842ff811c84cb06fc0e086250c461abc122863b031a2e34000841a823b04741e9833304ca031c2c08d1087a70f4c289854d11c50f4e0a7859d0c222cbc59b88750aee1c2419d83d2827b09ec8ca8613075a196c31085ff0a8a1504202808d00a21064210813d0a0a06fc10582090d5e004c2bc835101d604e41ad815f197612a408e855f086210bc132c7030666099449b44318e0e16043088431094a167438188828abf157c289459d894a1caa08ec59d16522bec473833b05ae04722cec7030666099449544a986ae12a412dc95912f6263c12d89728953160430891351072477c254851300622552254c4a50952213a1abc98112ee257c4cc825b873e1f2a0afc35b02be096c4bc8987131a1b5c308425b86b6096c60e8b1f12420cec132425b82be0d5c199825b04cb0b7408e425b924e212c48284ad0c21057e0a9814f10a104f62ff8175031a001c07581c101b2082c10486af02720d4409e8153029e32ec428413d86b604f4087825b04ca057c2d08c1c84cb09942ce86c1085f10bc395cb0f10e212a4308442f873e129421786110f9e23b457f874d20551b065958b0516121b3c6de459d8b422c7a132c6c104ca24844c3888f0b3a2f02132c03110520994381896905730b5415c47038cea1c6a360c5a10cea1c6c02f45a18dae18442d08bc68c231604285425b86b6144c3088b8517d22f8c4438b4d16222adc197825a8c23157c4aa805f12f5157e19d854d122e244447888d5108e238c12dc25b0e55153619d871b018e19d43a986c115e9144e58b891517d6295c4bf435b86b6144c2ac855b12fd144e1ad89790ac22f9a1adc5570aba157c4c5413d8a261c1c2a69135107220ec41f91df0f261d6c3fa86110e0604f425284a910ee0d6c42c413d827a26dc01889a48e071b5c4d9835b16991b5e25284a910fd184609e86108d0f2454252890a8c2322f445a80311171166e0a68151197622e22a6c5810b1222ec4da885b127a16744d745138b3615342d084a50a2516864c68927112a167600b8dc88a9b24345e7897714ae2c3a289c54d0f9e144c3a68b77205624da2cdc91717da2c6452b89808a9b0e7c21745138f9e1f343a68831006223b457f851310e9143e13b86112329142e38391a68a13120c368450584f606f21a1c50f1a3d0cae25285570a150bb63838c54851b14a417c86c682430bdc0b981bc823f31bc625405d823e199408f868f0d0e197c333869d0d3e0c8c146860f0c220bb432d8121064e0e1c1a1834f0d92140c290852501d20eb402e815f9dd6133c770405f80be0cdc4c088a702be259202fc97700be258a15dc7070b02469c1ac835d12c10176074862100ba0d5c58f405d8c4201744b38987131a017e16a839106ba20ec3c982ba80bb1884282805f00ba0caa02fc14f120a249c48788ff094a1c1c2c0855f06b2469a02ec62100ba2fa40af8b4c80bb0b742af805f00b9141653a8be312422f042af805f05ba1e0c77283db1dc10d5e4728b1112ae2be45928b0702a2157c1ae81eb8e0e16040f54337873e3b820f5c4a5234d0486176865b0c420a3430883230d0e1a3c3798a390a9a16bc2b685750f761b24169812103d6233c46684c511a107ae0f58a811296292c53e8a5306ba0ccc2bd9135133620e20f5c50903d6293c0af8a4683d707ac4a484c5129907ae284833303d60cae528815f14f507b6548839083d714241ab415f8722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2402064c27b232a196c02f85250a52148428d85030b4e016c31085ff05ee017433686b70cc2048430e866301d203240aa81ed11ce241c49580310ab220a441891690292108408f88d9045224a20a4c7070c76246c123817f1b8a05340a988bb109a333c0a441ed84f617fc33681550c3a140c2d385af0c4207b453f8b29179a0cc412d863b1812091405382650a9e156c619898f0a8a0494759426585ba05443838dc50f1e0a3a12dc2dd0662054438385030842047c56d8c3304920d8412b854f0f520dec3d387e3095613441ec834283db0544383850304f6156408e8a4b16120ce40f68829106245a46e28b1b0842047c5498b2704530d842bd86cd0e01055661e8b2b023a24b2064c05d05ee016c13d91950cb6017c28d85210a52149435b812101d2169c330862502ea19b428185af0c4217fc064842102fa09140538327098a07a4114825b02aa2f6c6248c190a8215fc2028265205505560a887090ab207b408e815510622c742bf8dc284b72bfc08e8b768453029c193858103d608a412d8afd16ba2db416e854101e61014132c7430fa2030212dc70702a215640f6811d1062371457b42299692047457941eb8d360d7416b81bd0e760af20f4c1e903d623bc48581bd106a07b20f5c58103d620a40f688fb125e06f42a0883d080a1f4c060891c83db156437541eb8b0245a43e881bd11e623e41dc849f0a82101423741e9926224dc0aa891f0a821564375857f0772127c20288290fa211ba0dec69b0721032630e81750c4218ec03a811f098a03220aacb0f023a2432064c0c902aa0ce419a8a4c82ab2a141988b2c8193140c0648ae1125e31245428b2d06c2095c0a882dd0e0e0dec25580f28193140c2ff87090ab21bac41491df22d21e240648b0b11d22a545978a4d02a20d8412b85810fda08a4256808710e62e3422280d68193047446d893106c2160438086cf1206032438188ac81d309ec32d91950cc2187433686210bfe03a40be863b023e04f40af815514ee248c6128b21184e2b340a8870905ba16041b082570f520bb4419838313ae03244c4415f82be29e41988b2282bf0ce419a8a4882ab057c0a8815482bf249c0af892482ab09ec8ca86630cda17fc0de8a7b18622c9456a870919d20b7412b883302aa1ea20dec57704f6198c32d862102be29e45918ad305ba0d8412b86d317360d94165415f8aee09ec8ca86630cda196c31085ff0d9a33a441491690e0205561a882ca827b307453a8b1f183e24845658c1b0672054416e836104ae15ec36682ec823f169c2d783a081d309ec32d91950c3a188c03a817f02e6070401c80d700da2a8a060c3b9093e11ba03ac17302a9017e17b807480b70bdc02f805b0a0601d667787ba80bf0bdc4fa865f072d016e13d91950c2617fc32d82f700ba017c33680750cfa198432f86630d8e0e642d7828d027a0304074835b00b62c8c58888e5160e2c7c4ab870906761bac0a884a510621fd42c08b2480b709ec8ca86130bfe3bb402d8927124a24144558921121e23fc38386cf0b0212940f4405b84f64654309835b075a196c2ff811f0652057c5f38bc51862262c60e84a50e0e0d6434d8581101e2d8c196805700b60b244e088930c76028406b415f86520b74375882f17f628cc60f8bc10d9e3be477983db01e9047e1ad896f173a2e145cb8b9b16f20ccc38385810dd612948ef8bf6818319f417b8e29201e05540ae84f706a20da432f86c70b5e0e643368621018202040af813d06b6047c0de8927120a24840f5890e82bf2c8c58889a7160e2c942ae8589094a142a060c2f71c52403c336868f0d8e0e642d78521027a0d6c0aa815d0182057c0de8b1f164a1a6c57c415f924e248434d88f48183259c4c3869b131901d602f866d04f64654309865b0bfe0bdc02e84cd075a198432f8663051a1b1c1cc85af0b4e01d409e80e9018213dc80783691c5218ec0aa868b00d61ff4089854108fe057a0dec33305ba4564063415f9d6e171c75d41559b2a06f209ec34b04ca01bc0f640c1899a09ec074835b018204f40aa815f0e0624520afc13d099a03a41ad8155023a144a0aac155023a295c19b8bcc82ab053c3818687121624ac1cf8cbd09da45da09ec13d0e362cda09ec14f0e0e1c6c58b8b0d1652160419540c1899a0d6c13d825b06ae1c1c2c080c112aa25744a9889f12a212941978d1317ed030638380c102a204744bf832b12e9047616e8031066a057c417801322ae07040ae829081831c1c266835b114e229445788a3094a0e7c01886cf1b16191a03ac2f700be09ec32f828d0cc601d41a880a7069604f203ac2f700be09ec8ca865f0d8e169c2d78399051a198c33086130cb6047403a854502aa0b341a581370f4207fc4e480c105750b3602f865f0cc60a3409e40c18382030410742c984e2082452242bb971a18ec13881fd1419055631282cc80eb38a413d9195099a196c03a854100a20aec357815505910aee2a080511c5213341be836d1b7207b4132c0eb027107b63d08b7282ab2a8c0e0407580ea0db435780a70696291431d87fd022d01d608a80eb069604e43d08075037a07040c08038823b0bdc02f805d0cbe1b1c1cc828d0cc2047209ec4cd01d23bb208ec5a70b5e09ec8ca8613099a196c08e85450a82014420c842108fe04f40748ef50b8e3bda09ec34b0216) (ReplayFast.packedGroup 6 0x200a1ecc053072a0234243886504820f140ec83d3871602da1e7c04503ee16f21dcc33921f90e860218d3c873f0f6c315439980fa01fc0ef8daa872f0794656439389be03aa1c8c2bf014d0e0e41b841b088202b21bdc48501590dde21f808c86eb0f9463e414587c205142ca83ce820b0bd43ea40ff820a03fc150913b07650dce68a85f4802b217c6b0886f002a234a1b1c38f070e086471a81da86c313cc1e4435d80820774184822c8663158c3ac833086b7069c4364359801e0d5e41383e906aa38dc1e543558a962eea1a9c04302463a6c08985a90b2a09441e4912f229d0d461c090ae8687149471e433b85ce411205ac00d01690ce60218724866f00348e143358002357216fc2df02e50cc60078b98864f14946c741b3801606ca08fc11f064d00c62f78030865f08ac2eb432d860635b2195c2e91c51098e2468262864f159480043238a3e366a189c5c110f50bb61708451041628bc6e0861a85cb08ac01641ab83561afc2fb4033898200cc67c428b814e080482440e981d20ec212cc1e30ece1dfc0b181670396072416d825905160d543ce42dda20e24ea16cc24f04de0b641294165994a44540b242d78b2218ea06bc5170fd500e606b803885ab164431942cd8a2e2aaa164c4f30159035e056851d01ae035413c850084b70b9412d42bd89721e4422c42bb88461e8a15cc53d01590a765028861002e2312148c36700410a3e2d785b708ad0a3613b865a84cb1fdc4248843011e2112130cde71e5e3e740cc8f7a84b7207428a425787f6310c63481b701c200fa124c3f90766148c01c4125824a0c140884229858a0b0405341ed887a321c6da41eb887a0e34405815083d30134006870e82a30ed41d884b3130901b60a88f3700da46fc62183fb23fa31a40db8079038300fc1788d3080db3cf40a88f3700da171c79c415182a23cec0238003001206f679c85d102bf3d140aac6671e6901b65de872107d2002400191f100da05cc3378d31007105460a88f3902a7002487e8f0482a317440a88f450b8e3cf48fe81df04163cfc33284251e8e2d2c3ff860d1e6a1b8414e8f4282a331a42e38f3c829b23f42df88888293386c0a3c4270a8504f63d98167077a1d9c3ed89fc82430c4c053411d905a10ac05f87bf2212313a084c5211b7d03c62d4850881d3273c6e0870a8193003c0c440c7836e0fec18d40c182464602040c3e70bea14846d9407788fa11c44c28ecd0b0e0ed203ac3e721e5017e88487ab00ce0ea408d881480bb079c572405b86de14ba018c05d05ee09ec8ca865b0bfe188402d805f0b5e169c281851b0a4214a429280c90d861a3c03b80310b0203040ba862500ea03a4210817d048a091c332814b018e020407888f5123224140de83b910761f9c27840f183d62d5c4d58b3f06c6127c1dc86111f0e1b8c7c540c7814e0c9c07880c7002605cc0e040f3899e3ad2078c11d0cea13140f440c78ab20c9c2c080f3226a20e441d91df22662fec3f386e90d9e13c456f834101e2031c44f40f386c60d740a589a280eb017c29280c105ee1b0c03b80310d1e14a4281827b00ea05d42c08621084205f4079835d037a07ac41d88eb0f260ae2079c8fb15fa2d745a482dd0772042407940c184f60482018c2f70d8601dc347805f0a4a14a4290850304f600c449b8bdb166e30c403a8421183215fc1dc80c1021333943a140c1868640ac009875d16ed00c617b86c300ee017c29285290a42146c28185ff0e120304493890d11da156433a8031106203a421083c9123e15fc1dc849f1b321fd2060c2f70d8601dc02f852104f604240af807500be14942908bc70d1e140c2d385af0c4217fc2108c050afe04f461386650a82355420287e90fa6030209ec49f0afe0544384855317ee1e948ef87d10dd214c4060410982a21c2417b805f0a4a140c2d385af0c4217fc13d8559023a293c587833901d2108458e857f093e2fdc3d291df0fa21ba406086cb080a13142a08b2e81d30bdc361827b00eb1a7c17b807480ef017c29485210a3617fc13d82f700ee307c61e8b2b023a24b203bc68f00be149429485210a36140c2d386210bfe03a403b8c1d16522f34084835d0d3e2da2084c1510e0e188413d8147138604f40848adb18660924210854f02a630220a3c2dd0b1244d44be883a82130544383862104f604f456d842106de30242c2849f0a16156c4c78109028d04f616e8a7f0662054410d82570c760dec25583430026005c44b80a120a501de2ff862100be140c28d85210a52149407481510e0e1a3c13d814d00ee086c0a4815f14ea2c7c09e825705ba27148b491350dfe162436789bd078a2e5a0a4c27b00be146c290814d02a21a3c28186210bfe0bdc2ac811d14960ce412b81490b32162416a89a902aa1ba441a86fe82ab1b3c1e28b048293017c28d81510e0e1a3c310913510821ea416b814880ef054438386210bfe09ec17b80770ab204745848a9308422c6c2c28153893e469a03bc1510e0e188413d815f14ea2c7c5e08acb05ba10846018585093e44dc28588410aba15843d48be3130e0984447812100ee091c261414d8bfe0bdc1ae8149023a1a7c5b041498d3e2bea08ec675023903a6383892111ce241c49580310ab220a4418916901d20dcc1b08dc511b2108448d40e98d1e44d437f85890af61b3c45d8929078a)) (q (ReplayFast.packedGroup 6 0x215c20c419988c610f4251893b082a0f046da412d8b16164420a407d83f205ca031c47f00c6274c029857d00fa14ec075cf090abe3c1203ec12d01d611fc03189d30a5a17ac2b2841f00a601f41ce83410a8a0fbc27983c91d6613a42758f690cbe2a6c27d8a89097626c45f7845e825b03ac23f806313a6014c2be807d01e213cc2ad8f3481d711fc03189d30bd6159420f921b001201f41ce83410a5e10dc3488533015a151465589b106c237747598f631e3e03ac144819880c7018c23f807d025a07cc39480091d6207a47ab86631e9107a61ce866d151e067c0918f06825b04b4028870f001201f403181e91bb60f6c7a8812d08fe014420e85350a76106403e839d0a5e0fbc22f83c90b6e155c27d41e988fe04b40288419083a14d429d852d081a01f41ce806303d23d4429783ef08be0f242db84bb09d213ec4cb87491ead07a62e48f32825b018c783407d868211fc130807d0946190c26384170b1624ec2a283b30ad20fa40cf8eaa80fb018c03e82611f8501f6130834108fe07a4029921b0afa17ac4e98bdd0012107c2b283c9082e18ec3198d030c86167c11f863d0e0a014c7db8deb0746077c3a0807d0ba62b8c0968db11fad0e8e7db8fd51f6206445ad436188fe014420c823d0c262a6a130c36108fe014420e8535083209842068f370822117c29783a2882311fc028841909762a6a1b0c47f00a21064130888b195626c45f78eb480c71044031847f111632ac4d88bef008e106420e840d0a2a0d842a98eae8a2b1044031847f111632ac4d88bef008e103476185d31d5d104623f8063008e107420681f31a06070c1a0854501e215542a6406388fe018c208841d00a23c2c263c47f083a00041e58415087a1462208c063068211fc263841717ba104428a87211e1514561a084c7082e162c2a285630ad211fc0cf8514882f11fc69584170002098420c45159d56131e23f80510a6a103420c8261098e14bc2a844c784c2018c79b83a38b923dca130c515087a14e2031c47f073a0e8c028870f081a107420c80090a5a14ec29a841f098e15bc0318a8f04c23b0427584e907920fbc2a9c5c91d7509860f4847f03860e8c028840d08321c3c004841d0a7614d42bb84c70ade018c20f839d01d6154c2db845f0a5e0a241ce855b0536199c2e982608aa711fc2a94577936244e4056837f071e12ec644419f81da153c0734063883e14b41ce8f431722386c6ec8eaf075202fc27587af09d21cbc1e48063033e0c8c08d8be08adf11fc1d18051081a15bc3318f348adf0e8c263821f08fe014420c841f0e1e00243318ddd1c3e02fc1928f650a5e156e2e48f62898f11fc028841d0a76106420681e91ce639d426386631d01131e20f852d09d613a41e485c907de39f21d1c34108fe0e7420b8bdd00020f2c1e884e907461d2478486631e2d0e8e23f8341073a105c5ee800107960f440f4852d082a107c73884c71e12385c1d1855b1e06157c78287150cce158678885c51e31157e2e9855d8cce3c622adc7af21c2285c0f08b8b1e09105e1a0847f1a560f240008009082e107420c85650a8a117c29785328ab317c4697451782de181c28b4473885a11ca2abc47f083215941ce855506c215462a8845e8aab11fc206834103d22f741e4863b0c66194c2f68c850d490d8623f853b11160fbc1b044f388fe10642b2839d068207a42a28935159e13ca2a9c0ad0aa312ec319453988fe195454d45338b4e162c20183c88883110421b80ac8a331454078858689e71594208847f047a0c5c08886331132048c25d845e868311fc62383411d5511ce8938b5e868311fc1a0841900020f2c20a85330a7234ac28c89b901590d0623f83411a0611cc1a0875109e6482c23f8c47001e153678c85d31e0913ae26788b313f911ce23f8341008e10743a885a708e60f241f786d087db40d4747821f20090d0623f834107da153c623854d000213ac20e85330265153e1788a408a9b0fb41a0847f188e34ac2a88bb51d4a04ca1f6c34108fe311c004878d0e520f2c69586ab0a3212e41f4855107da02b42208efa87db16946af82d70266117c328860f0dbe0bc456b434188fe15341c3854f01d603b44d88341069e04c41f6913900121aac36f43ed88fe26c420c8415000214e41e580ad07da44e22a7c47f195613ac1e58551082a1b9c2b183e30a9d15461e583ab0aa113ae23f8cab09d5153623f854d1956154c275c00109d62abc2a745538a9a11fc1e5855309460eac37345538a9a11fc1e5855113721b9a2a8ccab0ad6153e33084e08a9b11fc62380eb01da26c43a88137113615cc20a452f88fe0b4228ac3e70a2a0eca28dccd30761145e8d0821504ee18da28ac47f0921144e0d081a3014d142e0d081a3110a0aa4053450983c2447c50d450587ce098a0adc04d087a07b443c83b511ae056c2724501884a183200cc77f0eee1cc43b4910b00ca0e9400c8162878f02fc1e344f1876636941d844ed89da39042e88e3a89db17542e98e5c89a3078c40244c59c42337c7124331801e0cc2259c0e30ce100b601680a6895b03ac07287590add12a61ea88b0893f2ebc88a81c8893b280c1bc448d884e327c4a7447d8236450a237c3671c2911661778ad688af07ec02281da886301e4628442f869a18544b64423897a03521f0c51909f1055e21681e702ae) (ReplayFast.packedGroup 6 0x128479a430181120c04024881686031ff4004808921fa004c40290051a6e34d47448fe31c720784246842715161d9c3bf816706f2072c16d821d04460ca43b789c50f2e0c0429885e3103d201600490fd1eba387c24e8f1e8ffb0f2c7a447f79c9a1fce2e18e4887971fcc044403987d20024413803907951e76156879c82ef109c60b837902ee12323fad0fd01111fce02788168fd7002455383f10f1a00e62c88da10b6e00e23f2c5c51dad1a860f081ca8c7f170c2e28e648be32a9c56886a10be100e628e85af0071075e0b481d6872f18fc1cb47878f0e3f942e28fe68fbf1f7c3f2474f8e9e1fac81747f1a082018c82147ed885a3e3a3f5c5cb0e9e40b23f4c5c51ea11f9e7fe85c520051f9667a90828fc73dac2e28f628fc3217421986188fbf172c2e1908688f3003423c47d58b8637da1a6c61b0c2e0d3410744bf80a635c43a08367097e38d23e9c4590f291f4608291388f9f172c2e290ba8f9b17147c6447180a6205a1f5c47107d618b23e5cb83074d1eee7ff85f68f53172c7c843a387c60e8a3d3c27916b11e962e985c921991e7e0b88da702e503a60fc80e9139e186413d840e8f3b1e54076479b8c9a16123cac171198205ca3c9c2a102e11e3e1028e588f1317242e990868f0f174c2e48ff68f0b174c2e490ca8f07173c2e48f988ebb174c2e48f9c8eb7174c2e78fa68a031b8428047558b963e823a9c317009e138c541832d0f3d1d3e2e185c520611c5e12285128bbb17147bd45db8b8a3a0a2aac5c319d5007e2ed85dd003d025e004809700050ff625c83fc8a231c5c2aa449b9b46126a12ec51104b9161e3c88586882f105c1d841098b6e04223a6c43d1ab11d0e0218d4086a30dfc1a8473b85ea29b22b8c4350769117e314845e869315c41a444b5896a1f821a1c5a706851cae2c58bb08afb17542be43cd879a350a259c43d0c3911661a384b284db09b422c472985ee33ca09ec4cf0279053e0a78c208e4b0f9c8728bd88e433dac2e58f668e372f547a2470f8b963cba385d0fd1c5d1c262e58f7a8ad3172c7a2449d884e123460b849c835315a40d447078b522c0a23cc47917751c0e1528d9e8e03174c7b546ff8b92416a37ac48d1c3d1bae8db80888dd3174c2e490bc8dcf199483146e38b9e41e236cc7e51a4e265236bc3a101320302369c1750baa3412367c0490a7a050c089435d801a2e52090c30902420d72366c2e108a20fcc12846c785124492013c2e108a2009c03f46c38632288c44e83a10a7a2b3a360c8192202114444046bf884e305a35bc5d30ce91aae332903e8d37173c7b34695a1da101a349c6650d17174c2e790908d0f28342af467d87123a2c6bd46758cd219947b5465d87ee3512295c3a507520f44266852a814b325434a807b0149195e7e380631f9d19567b385c31ec5194e2e7906c885f325451180a5085e335230ac6691eb917be2308092892312446d942d985b207622dfc5d30b9e1724864449180ee12422cdc21f194915f62e98e8c8af710fc32189c9032a0ec22b0c64d10ba271a0adc04d03d6056a2acc009241512560078b9488df114424a40898b3602221efc6a1151902260448f190ba23c32075c46f0c9a1862044cf1901d602245548303801e01d2044c59b011105163e48d4e811302242e88f1881133c0c7868f0b0ac203ac044814503520c0c7e8800f0b960f7c2be823b156a01140c786350ab23f346f486530b7d0f7e2e58fce860705142f78f0e835306b42dc83f10f1a32e42fc41459e320514787800f0caa15f411d8bfd156a198c0228c0f058606a478b86350606133c31e81d71e26337c3cd41459e1e3c1c30a8f128117003c13183df0ab21cca044cf0901d602242b786551e31022678c8f0f01d615ec3318549001e195c2e58a2b028a3c546168bff01b239c47838f1b1e2e14c42678543083e356c11389bf1122077c04580890c5d195e0d986558b963c52329c1571c65191e64985c70b9a3f7230ac00f1941184636c82868be306b469445ef801e3f346508fc08bdb072c2efca970da9175e2e68fbc8b7f3f3c1318e868b43356c1da459f8a621b522cec00d00e9166e3338f088b330a243ef845284b31da412c458983c6087c6529115175d161e1d98d2319e2135460a45859012443c0408c1486af00241ab458199e23044691457f884a319a2bdc6691e1105961448164818b03141d84577855a1e4489d839281870ab460984df018515be11d89c68ad306b41f88cf08abf33c46178a58879b0ab43c8803507250d561f48009079a0d5427a861e812f06dc3c68ab3189a2a6404b84c28aaf0e1c8a14555834e17dc69284ae87f30a84322426187f20982018c4b50061154625890dc8a9b15cc03881368353029c0d482ce8a73175477a453398c618d2297cb71023114661c083890639145619e831c89ef078c0f08e4a87fb17b41fe843d0cb913ce105822689d707e416f44e598a60ec2263c5df012512fe1c4825288eb12fc6da437b88ea0dea23fc3b1076a128438a851f0801117e6da8656886f16942d384e4882f17ac0ca8a64870b12f45604349870a1bd41a48172882b0d1410a410982120d02208c38104310fd613989fe87df13dc34943c19ae6029a1d1c44907610d862d885b709ca0f8c1d942c989ea0b221a0c3e706e509861fa80ac83e710ec88241e980a2))) (q (q (ReplayFast.packedGroup 6 0x24e2178019021611a478482bb0ade37742e38f491eda33747b185310d9a102c70f87c10f7e02fc0f087372212442c0498add00c2058c0b3821d044610a41998197029d15be15d883f0ade13be2e38f62857711a42e6883f09de37742e38f491eda3d947b48cd90dc214c40f1840b0bda18bc3df82fd05fe087488587fb02c621143048197057513be234804f0476077417d8f6d1eca3da4298840b0f8e1b52217c0190ba219d2085cf0902163d840288cda82173d946ee8499085e3c242778f611e1200642e38f491ed23d8c0858e1f00a23db4325c0030a371b8428d81e3108a192c56e44ef8032013c2de823b157a077418884ef0b8e41d4335832f102620de1148583974a029a277c019076e034c197c32f0431126641f8018885f3c2400c842f0b8e174424c866520fa014429f8c47192a20dc241843b015a0fdc7668eec89331994843442f9e1200641db884b085e070c2e690792116311c64a81e30af610d421186651c9a084c24c9091017e16442778866885f215c217858290af173483c484b8b9a37ea416c05f0f7d1bde2d28ea084f309e406046db8ba23a0a217c42f0db61bda3ffc44504791bde64a84430a7e0c2418c86f70dbd1c8623483d514751c0e83d84a920b10c7e18f81dc8cbb15640bb454b86ea02b200cc0191e3d017602e842b0dc21cc43ff884489ef2fbc69d8818803300647af44978a622efa1efc4df0f2220643818bee82af109c02e864b02ad0cae4168c7b00b904d6019813484f708ec55a8bfd0b7a0cac0ee423d808e437a0f4c649113a0e8429d8ace83331d0c0a2c21117a2155a094c38f1d16450a085c4070cba13c488c83f30252466a069c047087e190c551920b01a6272419a858d0216152c11d864881a7011c21f86431546482c4e483350b1a1d5a00cce75003209ec00c884b092e051400c884b092e034c00781991eba003c5ca8bb31dc6384c230853103c228f20ccc85720c90066425849701a6088400781992416018c0078ddd047a31fc70f8f091ece006420f842d03d23d9211ec0630e410666007920b1eba018c1f5800f17ae08f40cc834109ee0f7a069c0d310b209ee00787f481a7034c42541458386003c0a240d390b6034a00fc0bf003d034e70f884d02ee02fc7b1801f83c2003c56287610ec61c9c870801f0392086c0648c2901a609ec139886a90b7018c32a484b90963d22426c1771bb9212e426884b1e912136007884c90b3003c9054857972a3bba11ec063001e0c041f38331047a368224bc4971e3d146e20f851a892f125c7af48518cca41c224bc661092d0e5e2168396892f39d43328851080a125c42b8089001e43f40078f5d093a387a42bc851080a125c42b87e30f3613f242bc00f00ea1014007808921fa215c84685c52101215e2028177001e28645218dff1ca21cc402e485190a2018c7b048518cca1c823f2c051102d157e0d6855f15a11b3602182e108a21b341fb83b5024635fa1cbc225072d1cae40c8523220116ae21e8c948033078400c8baa89fb003c5ca8bd717660d846a344979ebe3d243f2884f0cca1f9404483191446013c00784fd0c02218c05784970b5513f602d81190e5613f427d85b7092d1f963f28f08909f3384044484da37a0222425c00f2435212629f8c4702261654750447188e205da421c84320e1211e2e885c720a120ee423883b20e1211e2e885cb20d91f3e3e790c10b96170c85e484583c61832354c6a91562328a421c5c520d121062e385d1210d20fe2e68f668b07173481e43ad875a30e485a44b38b9a160a146c4b3051a443241ec5c70b9a420a41dc5cd212120e622889f6906b1194392808890673e5c7ad849d1c611e062a18780906314c40f08a1d1a9d20be2e38ea2905317447bd481f8ba238ba40ec5d11f4d1c263848f768f77002c87e41459eda387c7b087bb0a6205123ddcf490a12387a37fc1430a811ae618e833d0aad0eb62e683ac8b6b17447ac45838ba2171c86444d38f7617e205dc00b01750eb62e585c321610e4626983ac847b1bfc2db86b907ee0dca115c00f0b0635cc11e85b50456016405791c1166a0e422a5c6430a961262198c19910f20cc4231480b8bb2202a40ac09b018110462248ac2863f104418f480f926a25b411e480b897e25b410c864907020c7a402c5af0b4e15022ecc05306fa0e2412985d88ffb1ae435247e5814a10ba37fc6ff0cd51e5e2f589d30a7607ca3c6c05115451e063318f2c8edf17447974725801646da37fc5b707ee1af635e83728be312140a845e38532450a246c5cd1e55113e1878286880f10fc1dc8642859f24d411e823f12da1e641c382cf238100b63bd802c87e310f443c880b0a8a2abc1da438d97f23c8a1bdc6671e5d0d66026837b088210620f6c001071a07b41e18db48253010c227812886531f9476a4301800201d20f3c477225e13d4392863282af02fc0ab41d5889226120d9c30703a9055e0ab81e7031e182c3c0863d194d022e0d9808a82ef05dc7b042218be228aa0bbc35702ee0c0404b855a82ef0224180800921fa1ff40bb82211c3e3c7c3c68461084e101c3df910907e200240f0848d00ca063c62042218f1a11840e181751fd6391435b81e120ca14c431783ed0442330c82f417780121bfc19481770b923fba194c00921fa1724724430186020d6479a43018602) (ReplayFast.packedGroup 6 0x72c35081df0e86207a10ec1e30daa3294370816302ce0bf417f821d0c12211416d84a70f4500be2678749005e0efa15fc6671bcd0a163338fac8477198c3338faa8457060c06980190ba2088c33380951e31088e3338f588307034c0318e790356034c00f80190456060c03182588307006411d84cf00320a140e180631e1a3adc3c68de10b8a3e0419581831aee0afc71187ff04450afe0e181e1017e0afc5e483a8857f015c20f842d1f0619341a641838f1a018c15f8183138e3e0c0f186e11452388c091823d2286107c363432b80a2018c9058bff1c4607842848a8d0f6a0b0c15f83a9014e107c092850d08310a160318f8a84b3199c7c4423b80c60d0a115c0d300c600647a68063012a3c32069c0190cce034c40e85cd01a502be49a8a83015e274a069c0190cce034c1a78e8281a7034c7c48d0701a7034c7d3822b044a003c78c80510f1a43f46f38e2f03c202fc5d587790e6e17bc206422b80323c641158f5881a7006400f80d30cc6172c7d284cf001e3c5402890fd1c5614243ee87b511620ea41e8841f0c4a13a462f89fc81a7172c00c8f1504563d5204ac23b1269007e00c8667012a20a400f4095803e00640698667012a20ba069c0190cce007c36d801f01a60cc412c80190b6a0a142e8882f1f2a11a43318669012638bc7d681e10a6218bc10d89c6850b16d412c82850ba23e5404484691f46379c1958e2f1d860e461ef90fc850b0064334882f0ba23e5404484691f463eb46f38fab03c60cac2988e2f0bda3b0c17d8223074222742c78ae884b3096436d80190cc620bc2bd8669050a16d42e88fa31e3201446f38fad1f56192c71742858af60a12198c0190cce0cc21a7c5cb1cfd034e00c8667003e0edc00c8331047619a4069893501110cc600f83310b9a3e9a198c5d1003f007c1988e7881a7014c0694331803e39dc1818019065f199c2ed8e7c84f7163c0a54223803235dc3a18211067e0d14143401f84b2007c11181ab04f63dba142c43d0ac109ee1468095003209ec000832f050a3d347c580891efe0d3c1c883311f050e467bf853103c63adc1ef8f870bda0bec44e83a111ae0dce2c78540869f02546f08f8b1c460d3c7c18663029e3adc085820f9b0a083c1c385e2869f01741a1c6631f0d0cc633186cc850b08ec55e81dd061a0a146bb8582865f000404a80190af6336c331832f1e9a3e2c6f08e231f0e146c7c1432f84762af42de864904320a146bb427b851a025400c832f04f6070c7c580890cc643f46f08e231efe3e1c0f0805d092e0d0c7c1427b84f63d32197d2011e190a367c485c51f0106a682685c5208d034e00c823b0b7a2af449a80d307e20cba00fc0190cce007a06ac687138d007e111828d003e0c0c0d580d500320cc47a58063001e06a46ef80890cc643f47bc8e2103c2017424b8f750687107c2b0433180c63dc206ac3031ef9007e146822306620d0c00f85dd1ee5007e1a7806301aa003c7ce808921fa38bc01c801f1bcd03560078c3b0a62018c00c85c5011243f4713803903c203546f18497151a287405f841f057e102c2308ebb076a18cc300863b05022a241389143069621a21a7c7e91eb10d0e11180631f2a018c3e6433183563eb42e28f9e851b088c031884e84f709ec04442238032199c68480190cce0a341118709001e2ecc1f38bd709fa164422e839109f50b960448059801e0c5c0278d01126a076c172823700b2029c15f91c085833e742e18fa6851b088c12c870907d6003c00c830117660f9c33383311b420d0c1b942598cce0062111c0190cce06b62aa8cec835719a400c4197a21a11d4146401980323c7a030c5d10b8e428200cce75093201840cb80190b8e3d8c56885b90c9a088c1b581ab059606b435a8a58844706b4568855f0d3e29620cbc19700c2006411182591eba3d940038f49148643dc2bf8f6084b31e347844223803201840038223011209ec41f422380a62a8a0cbc0610032025427740f788a20b840218839024643f40948e5900fd024e22885a080c339d400c85d10582018400c80931e1212642178ddd07aa11a412c8ecf0b8e28dc20f80f71ec6089c6ad820d09ee3aca07bce531c9e14c42678aac8127024c7ae40618446024c24c8ddd1eba3d8412c8f0900c2340c22283b91d65018600c8f0904b2024c02881970b8e0d3c70f83d5017e3d8c3268f4903c23da475981d3095203dc3d987af031e0a2439785f700c21aec23e434f85ca0d3c7b141978cd60f542d18c95193a107c1d287af0e5e17443328196869f340411d842884b3024c00c834f04b110a60ee8311106d0d3e1a78f650e423d721a7cdf31bf210942e88c671bfe1efc3d590e30cbe133c6fe43338cbe426212cc22304b10b0632f8f6a84b3006478480930932377412c8f611eba0b047b283d51eda3d247b481d311621b845148eb30f5e1da470f87ef148608f420f884485833d7402885bd0476077c7b68f6507aa17447b58f6903a603dc3708a290f66063c7598e1f0512061c09182c12285096600c86cb0b460ccc83d8d671ad241dc381825920710cce2d18019192a107c19983d51e923d941d287af0fde43840f18ca50e8e182a199c5d10dcd0aee32f906284f7013c13d40938126088e32f80190ba23daa0cbd03f157239420a7c233138d042e32682270c32114c219834f0aad)) (q (ReplayFast.packedGroup 6 0xec41da84db04c1118e21d843504c2323222fc6fb0d91115e0ba8063191d110681c8063207910be03286670ab50fc62e4903a80cb021c17285ff02ea0f7c032807b085e17fc043807b07e110ce3ca914280f70f7c0da8db317b201ec26a843500c61b141a0442f8cd610b63a28257036a138c14d8cc90022450c6bd80030a9a44ec1d843f1872609662e985d5209901ee12b83df036a36cc5ec858509b612ec22d83ad053605cc03d914280cb021c172839300ca09641f8442980a614ec18881188833175482543f18cce10642e783f10baa41b21f8c7450cce06d41f883fd1f91106633383eb8baa40da12cc0650cce0e4c6d9825909aa136c1f5440d81c62d621f5c1b520721d141dc86e280cb0fac33383930baa173c03243fd8ef6013c76c81dd07eb07bc1e4c311014d01960438257079240dc6fa906d0e8a14c43828e47085602fc2048fc70f7e013c8848ed903be01921e4c1b51b66135426d8f4907923d9a1f8c1b50e8a1dec2dd8157090618ea1f5c6671ed9095e8df91fd0862095a1e4c74507731dec1d2c4770c750e4e1c983a507720efe37485bf00c615f21dcc3a5072617fc1dc83df075a0efc1e443df89be1e446a189f7055a17cc1a4868c87930e941dc83ad0ba6175485c43b98726087c0e180870bfe0a6c05c8173031e077c0e487790ed605ec15b828707ea0d4c2bd830f1e1d0e961c98667074a0ee42e485d520d10ee60ba85c9191e018c83a43a58cce197c1c983a507720efe2ea821f20ce41bc37085cf19a2391c0f28b5f0eee1fec306841f0b5a014432b43b98cce0e4c12c8f60874b199c1c983a50baa41ca1d2c66720fe09666d984db094601dc12c43938baa0e4a0d8c16f03621d0a1c9c3a50726156a1d6c3e70f2219aa1d2c3a507261c021d2c393043e0eb41d2869a875b0e4c7af43a5812e0f9c6d98ddd09aa136c76884771c3e0f241d182c88727087c333829b0cc605cc0b881df031e07242e787790efa174c3b5882502f60adc14382fb07260e942cf8784874b0bec14d81b506a6403c18783a508c218ec7ef43a58a62448a1c9c5d31f590e0e2db86bc86f714941fe41a9908e06a2013c001004d0dde00c8fe886a706d445f434f86ee15ea05dc04901750d3625983ac868716fc3a74331855a0e4a0dac1b50f25022e045801886571ab400c431f906a0062181c82706a50b662928728808b011416c42ff899e43c217ec5a50e0d0b3e03189f709be204433182ce85cb00641428f1c85b7150474d42cf8032014c2ec807703d610fc3cb84bf12da0c7a160c0430246440440b82eb2285066687e82e108a2048c021807f0f1e203207bc123025203dc0cc42bf8bbe30da142c5d306f63c7a12cc2c9225d08ee22684db076908ae5ec8db30b0a03bc25d8984844f018c231843d0e9a2f6422f81970712355a111c6631e3d08860c182d0843b0c1c22b41ab8b4e120c3cb41838906193452c8cf10a4a333422085670705055e21a843b029f26146df80ac819f00641674095887a168200fc5d50ba23f9a00cc019003e199c067401f8032199c00f8f2f003e1dbc04a801f003206ac0a78f211e463c94798800f0a6243f470c84270f01053e04480958ba2007c04a80631e45033e00f8f2f019e174400f8f22819f007c797801f060617147934095803e1c3c7954059819e0302017c64f0c621cd200fc01900b2053c02c8e79001e007c01780591cf6025424e808921fa383a04ac0190cce0164741801900b206ac04a802f1cf602246708222812b0d3c02cc0190cce01640c1801f012a055c00c85cd08d2171c3348fa71f3a3eb4298840b0f7e1f143e4910b0f561fec4128719043a198c5688fab0952379a10ec6631f5a3e7467b81c301aa3eac10e8fa2812b006433380590b9a055c0178fa7012a006202cc0190cce055c7c4801f005e055c0c18059001e1274385808880b3055c017801900b2199c04ac0951eb1060e0ab802f045600620abc5d1003e00bc00c8183035608840ab8f7f01123e2c298823b0002198c7c38c070a86367455285c5083e388c7c18f81044e193410686170de628e42ba86f6847720c487e8e2282af0064331801f030606ac0178157044208ec0448259099e003c24e839d050a14c4877841f0b8a43f426285611c4d0a1600790fd10650966007849d21fa38b211dc2210032007c0178157030608ec3318f93099e003c34790fd1c4a07842848a8d0b8a1ed47c683a901aa1fb211dc02f011108860ab8f4d003200bc0ab81ab04420224111c663001e007c7ab84cf1eb614c487e8d9d1c39088601781571e9d060e347802f03060224684801f0442003c24e85cb21fa38aa110c02f0f51055e2e881c3005e006402c8095812a022202cc18300b200643338f890032199c11082c080b3060c02c8223003101660c1801904b2007c0178019001e199c11d8de71f2a022402c8fa3020e055c717423b8032199c160422b8cce3e520c1c22b03060884683422b830608ac2e58f5484571a3c684802f00320b9400f800f005e1ea43aa85cb1bca041c0ab8e2a83071a3c0d6402f8032060c017814f8ba2034e3338e82805f060c0d580d3003e006411585d10aba014411d82850aba2a8c15f83d509521ebc3da90e10fde208c88f802f0992199c2e3866d0386188467b8f9d1d8608747d1864d01aa053c2cc828705f6) (q (ReplayFast.packedGroup 6 0x17ac2428d6e844724d440780a9166907a621f85f10c85079e014805d00a607ac0f382af0baa018c3338f0d019f0c5c0f480ce83df17ec6b2803e83cf01740318029243605d41ec801080bb079c02e869a83cf01740b2c6670eb5056e188910101f2029a096c17500cb00448de405d80ca01742ad409586ea326c61d80ac80cb199c032406b8b92174c70540658eba01762ea805d09be36cc331865f0ba641c202ec5d5005201743358f5f1b66135426d81e680bb17542e9866702ea01747c4879b045501763338f891b66135425f8089052a0b048e0402980ba00a403585d506d5017602e80651e910176014823b02ea017421e815b1b6a0ed44fb8d59044e11d44c2812d012a059424186510afa18ec642824b064e1a9204ac05d005210f44fb822700ca02540cb40f78cbe342a049c5c90baa42a202ec0650ab6175403284a900ca07bc01481750126017407b81978baa194a07bccff01ed024e326809309be20e462189c71fe60ddc52c867b0f6e1862049c64d0126271c7f987b70fc105960cb862907121bca051c479091600342a5406580ca093a03dd0f521d21002032c0290cc601941138667012a342a032c06500f6173c7aa407b8052019416c823b029e169c333822304b101962ea802900ca0fec0518cff00f5028e333858680cb00a40f780a302ca01ec331866700ca37840ba81910ba613b474e81e11b52253a0b2c2d90476053c2d3822301ef173c7d48de517b2107c0c88e2b1f22253c500810c8147198c170809307ce01ee2e78f8480bb066404440298052057400f8370805300a403d805d07d501ee1f8802980ba1754014807b0cce41aa014c5d50b92017424c906903de017401484990baa05941fd91bf0146107c07b81e3043e166c65687770c7a442c2fc818f129e391a0b2c49903c617546fa8baf0ec643842cd84a91d2103de1578e90805300a402e85c90baa115c834402980ba05941f5816500ba07bc07b85d520d6419c62184db237e107c044874b00523a4422d859b097635e43bf8777031e43dc8858803021a397a07bc16500ba07bc2e985d520d603dc32f907081ef078c6fa8baf0ec643845c58e9120ce078c07b82bc82cb198c0b283f180ba199c12c416582ca0fc41fd91bf188603bc26a84db029e12ec2fc85f5037226ea1f8c16500ba07bc2e985d51a663dfc7c182bd0cce381215ecbaf0ec61fbc7c38e231f161b8445b416580ba07bc2ea82bd1f0600a687480890052087c73c402983c646fc20f83fb195a18f42fc818f02ca00a215ec5d50ba601740f782bd1f0603dc33390ac81ef078c1f88e031c0e14c407b85ec87e3064407b84d0857b01740ba8089002243f207bc2fb011222741d088d70dfd017602e84c500c61e0a02ec4c900ba13141f8405d81ee132426281ef0b9242042e4817700ba137c3c889f7057a116c2b980ed01ce0a9489d405d82ee083c8449075210a39246fb805d1d2503de26484c50b9203dc1c88fca81ef083c0bb80f71f9500e633380388993093c262c49107ce1e4467f835d02ea131426480f7011113266d984db07ce1e445ec80ef08b63b3425d912f221e1a742c244c59b66136c26a83e70f222f641ae84c506fe0e3c333824b0b0a12ec606814f08ee0b5c89744c58cce12fe67f83e70b0a1b1488144b388ee44ba1b5cf5f06d6115e333857c86d717547af80c7036a20ac11d8667053605cc8a182090d5e04dc187828706d6271c68543ada08e170c82542d9888e2b0a061c7911a860b64061437186e23d921c9c15707620ed41f9898486e301ac333807b8ba61754859406b82ea01ac248807b08ad0c862e485cf218d01ee331807b044e0c82035c06b049e156a164c5d3209d093e333875c80d705d46d984d509b601ec03582230d3501ae03d8db309b62f641d6806b08b62bb425d912f0d3a443a035c097036a36cc26a913909b60d741d1898306be0b24145912f091216342ca8341049e0c0c035869f06e1088e32684770c6501ee1f3879117b20d74333829b00f61614309817283df0b940ba81ef044602cc1c6422383de0e4c172820f801a1baa0f7c2231e3e007c79482e506ba01942468f2280cb08ec04986670b0e0fcc1fd83f70216083c0568235091e09a200fc06503de007a186c4e305360c340b844a986ba3d7a23ec3cd07be0cc21dcc04b09c60a6c873817119920c3639d879e83df11f40f7830d1cea17242ea833720d10c360f7847d061a3c242e785d5036a1d141fe906c807b06dc1fd800500790c360da87450b3a36cc26a84db0772173c74a41ef88fa1d14271829b02e605c466481ef0e76029c186828706d607740258e70885b1d1414d817303de138c0b88cc90e76029c186828706d607740258001172a10b2014d0fd0052440223ec47d094f126424ec5d51ebd126633385d30baa3e2224bc29b061e0d4a23ec5ff02ea11f41908e75001a46dc784447d8bfe167403d86670b3a39d2217cbb707b10e4e2e485d51fe1007e1c9842f02ea174c00f8ff4885f0e4c33385d51fd90e4e172835d02ea1e1c172800d236e199c7d74065885e01942be842f00ca021c172839302ea17242e9835720a211f4198866a88fb138c14d817119921cec1ab879e86430d5c19043319826350c19882731db90c8614d817302e21e7c13982e905ea0dfc1c38215050e4404190446388c6) (ReplayFast.packedGroup 6 0xea0e0c1b723fa31a41fd91bf188610c40e0403b836e47f41fd8607056a00ea02fc44d09b20ed201ac05f04da00d4127826d18da115a127c26d049e017a136cf090b92173c02f87451ec63d9c0da83fc806b093c004829b09c63324333874502e235ec07d80351b41093e14d8cc909c61d140b081e983d235ea0b0c2a10e7605c20acc04f03ea33f205ac1dd07ea076202fc0b500be12640318164816b173c2ea805f049e3d7a04bc441206d017e02f866300be025c2e9816102b2304c105817903be0ab400f865f2132423415d907d1a360bec05a8fd082c3197c81f40b5903206c41d084dd06e5025e7b0805f1826077c156801f0ba6025c29882bb016a197c72840b59a9e109c41640978ba60564199405f80be02d4136809702b20a6c3d0817303be199c19381610ba6175486a90b7219e43d42128ea7021a43e45c5416185361e8433385d302c214c417f8fa282c3174c14d87a102b21e9486882ff0a5a3f8424b889c812f02d404b8f6100be05847b441bba1ee04320b0c53102c2082c2e485d50b9e06ec40682bd883e150a0ddc20b02b23f1c0bb8fcb02163f3a0b0c53105fe3d9204bc05f02b2025c2e485cf041642240dd9092812f017c05a82bd02b2425c2ea85c902b2423c844907305fe025c87a852d1fa6058444e81230086352215ec15920fd09b605a8f490cce09b402f829b0f420b242988f5705fe3d4a136cf4902b2199c2e99054837747f408541b18246010c6a5889c82f30a9c1038172816b017c0ac801f0b92173c05a820b0f420a6c82d826d20bd02d618685d50ba602d415e805f003e05e414d866702e6428c852909d03be14c42f682fb050e0b047eb41798b92007c82d830d016a0af402f85d5003e056429881bb054e1bc482e906120ae05dc87a801f0dc205d474783ed057e0bec7e283a1113a048c02181b102c20d442c78ae902d22a840bc89da8377007c0b881bb1f890c3600f815920ca056400f86670ba6429a155c20b04da1e820ddc1bb103102d600f85d3213e199c82c405f8556199c02f85d31c5d017e1908335061a0aac14d817303be109c1a9829b02e6077c3338427053605642e7805f0eee2e2c0e581c90ba617543d282fb043642e475490d318da02d41434353905a043219ac2ab064f199c2e98f9486430c340ac8f4f1c3a109c7ad85310a863d5a186c01f05560b3e33385d31ef50af600f8f4a85573da41158f611c3e133c0ac8d9d0a623db213fc5311b3909b632684528457007c7ae41e98902450a0d5c3db073e17a43534193843611ca0acc6690ba6064c3a281590cca06d43458ef104d9064e0f4822b0cd2174c0c9800d236e09b20c9c19300c61a4a0c9c5d302b206d40ba827f0cca1984345909520fa19342678633138e1184136819303560dbc34a83a1084e394213fc159012e174c355866104fe077c13681b10cca42340f28e5084ff199484690951d2e41f42678c77171509b63328fd0849f018c7b342498fca05da115c5d30baa19a44284227814e0714111c141074107e66788fff14b107a600f861483cf08040b741bf8e8a36041fc80a6837706dc0da9145228644043ca41ab8d5e41241254193836a0d9c1a9826d052205ba0b0c1b5040206c20acc6650f1104de26a881081ef11441058a2f0cde186c0b081be80bb017417640ed9906114410587a101c6020a074c1230d9e01043a580cf930a012a020c0410892343203ec0e30066021202ec45109e5007e35b801e80972fbc07f881880530e1c099813705e203b200fc1750052017400f8d2d08f9007e02e802902ea01f400f842d0771007e02e802900fa057400f804b1fb23d9203ec05d005205d407b80cf0e8a273c11d8fdb00fa1a440a681f909d6111c39d86f30536114c074816109861dec0df89cb049209fc36480ad0cd6054616b86a4819f03dc02e815d003e0c840ba805d01ee00a43828151061a033a0a8c02901ee01743a2815d003e0fe41fe877b1f9a0a6c0b8812d972618d207bc02900ba05d421680f71fb63c2207bc02900ba05d421680ce81bf18d431d84bb0925033e0ae801f1ec9019633380ce80bb017401480df00ca02cc21780f680cb014c0f589f70df21e4426f85712232198c0ba82cf025a054420085250d1a2e3c152815900ca202a0acc77b0a6635c20a8c2cf03d203dc02981eb13ee1be426f91190cc61e4424181ab06c618ec319822f0ef60dec155412d89be198c621855a81bf00a402e80df025a10fc32189c9055e041c19a823d090a1d5a096c05d0052037c0f38175025a156c0ac819302ae05442f541938b4e12143cb4159885e02cc02981eb06c6089c21a81570736169c242913913a6163c05b8bcb0cfa1c7c4f981bb0bf104b602e82af01bd046636480e78d4a19aa06fc05d025a037c21f86431392482c2c6802b0b6203442a281230e4500ae2c68c23130a064c1d7802b01cd037e014805d00a604b40f381eb02ea088c2ec880b0ab6014c1fd91bf188607a421a84d50a7605643cb85950852046408980df007e06e41f7422380ba079c031849c825b079c34d802900ba079c09680630baa3f1a096c063025907a60ab841683cf079c014805d2436014c0f5822b049e07a411182bc849f0174014805303d608ac0f381750bb2093c40782bd82ea3242127c43f082d08ae0f3805d0922199c685422794ca))))) (q (q (q (ReplayFast.packedGroup 6 0x173473f40319cf20064017800f0e2a2b243338e74805f00bc0cd80311cd5066e00c819b034e171c73e405b80b61a920cdc28f003228bc154818b030e1a44119816f02e2066c73a42a980320a3c303816f0eea080c053428f848a061c1618e748063006401880d3a2921abc154816e8063006417082450062061c6a182c5058619aa018c01901a605a40d3802f15760914162863b0c6a00c40a886a5059a13e2069c01902e6069c14d802f1d26171c748402f8032003c01780c519ce30ec1f281a301a608ec1548477015a091416b860081a700641988e7501a61714736402f803200bc3d082e106620c9465b82811ce900be00c8331001e2d1403182e1094200bc0648cb7187e2b1c39a84890c6a0cec19a828f13f21c4a19dc4a10e6a003c10486af02d2143c11482c3006219ac34687590806368219ac02f05c232dc00c833109422b1c39a84890c3a0cd431286a30c3a05cc27d87b90d0616bc3794335805e2b1c00c833105c2128420185af02e61a0c6c6402f80320cc42508335067600bc30d433b80c60cec3188d88867732cc31642178346085a19ac24500321abc6d18e748663003c38a4325945e082c3d084a1048a144c28587b908a6112c210873485c319a473a410982462064880852309c2169429a8ea081ef128c03183e71b6a042203ec0f70f4228bc1708451041601f464141019b460694003920d16fe0a6c08042e982f206c216dc1e90586113a168c0c507ca0c7c67381a304760aa412283a4857b05c40b982090a250a8e56781dc847f0c1414b828684430bc417a817083fb1704029832d1b460f020dcc24518ae0f5a075cda303460a8c8559149030e0cec0b8402d80a6271c01681b9044100b611f8053005a07f407587408307271c11f80531a020c5c16887990ef60a1c1748182842f1ef40b64101806e085c080857883f319940fc42a98a261abc5a3423989420c7a0fcc1a70cc2296438681f8826b310c1fd8d230a42160202fc05f054603140078c3b07ca2d140568c9905ae09143578135014d08be0d3817106362964386867f1ffd04262c283410cb20e3c08486c4843f120c028853b083906ee1e6833082a7171c2e18f3900c63d020a4cf39037614c479b8153029106ee0dd8f3882a714c436584051e6e150c20f81531e0a3abc021812321ea09442d885a905b506ee0858f3d0b8a057a085ccff06020f9c6ec810b1e66167473981bb1e76018c1558f411c36089405f8eaf076207ac20f83251e7d06ee0dd820f90423d1a0ddc3e7076206ec20f87d70f8604320ddc53103760f9c1d983b1099a15ac2658eaf09d204dc25941c18cce3d12085c3e702163cec0dd8f350cd2199c3318f470f363d0c79f86e11e0a0c9c1d881df083e1834558810c83773d0479a86670ad1042e2488eae81ab2e9c20d40738b663114810404591fa07fc0228b550182371a006ca732062173468740098b9e00247b380090ba63dac25382a90b9200240398191001a018c0bb86b71ec639d410f8589093e077c7598f650cbe042a006c063001a3d8c7b0850521ea1bd47ae4073894e0024035c063109900262e785d30012199c7d34009841e174c15484a7001201ac0dd866703863a0c10f849f03be0704331864d01aa08e430c80730c2107062c48fa2837706ec035800900c617247c680630d6e00d473e821f093e077c7cf80891d7614c4331880d057a3e6a0ddc5d30cce3dec00f8ec280d7002403185d3006a199c19a8de68013018c2e986b7068e00240c886671c5e07841178163043e1d9c74f81bb1d5100261a380630b92174c333834903c200243f586b71c1237447068531043e0702004c5c90ba605d40358bf1217a002435f8b8a8693398c3f58dcc868f174c1a381910cce0d24117821f1d32007c73743499c22007c72a43478ba60d1c33383490fd638021a4c01f19fe375a1a3c5c90aa6007c7b9420f894e02cc2538035041d0cd600487f4855710fc5ec42a9806a0a1211ac487046a18da0ddc427037501ce35b8072845f078452d41c19a9e43e41bc40738512114c0ef8072836f00d404440eb845e03aa09ac2a902e500f60db8c6907f600f417985fa81ef28bc1058451026a0b82040c20b08de03da01ac081006a3aca040c669010105662e78418807b00f40e0408181020aac0ac8667006a174c7654159806a1c143a98159027304e45678934827316942c7813906410aae040833705550cce2988146864f0c5c34c41018b6e0402190c317009e045a186c5b707e613c217fd10707c2187a040c081055600d42e780631d7d0b26662828685770ec48cd83b4856b1bec5e142ab806a199c2e985388103198c15a82bb006a020476080351d8a173c01a853105fe154c75e82ab1d7d0aee01a8eb9006a020476084cf1c2236742988ec48103020415d40b1828202c215dc0351d690a4e149864481030aec33180808583174c2e48ef6857f113416f4081856a0afc16080351d8a20ac01a8531059216741f38db317b23b0475e8e6709e210dc1a486e1043e32ac040824f096a2b82164c0350aa50b0615f80350b923aec1b0859d07ce36cc5ec84f1086e15ac37d8cab08b6348c22e42bf8baa00d475b42bb806a3ac215ac0351d7100ee01d8005038109b63ca8347035d093e46b8540835f19c433983b481ef017407b40c7814e08040d7403b818e) (ReplayFast.packedGroup 6 0x390c6db81230086288c18c86cf024209041d082f101fa206435b813d00e502a65118319074202a4083416b900a029c188889c827b43d409e807f01a227cc05684bb0bf905366db880507fe17ea09fc07f027b0264083410f8056048c060880d0336034422a8889070a026c08340f58056048c0fb814d101a066c170845501a316bc2b5824c814b048c021831f1a7217040fb82e116b100ae091804304b200ac44e811313a60da4283402b84b2010c29d802b021e0a8a015c3a106222cd429a8259014a482c07a8d7103ee07c400c80a70056004411e84071116047c07e8bef09ae2a3a015c3a106222cd407a8d7103e2029c169825903ee006417281df0a7614b4905807b0246010c009847102b603e4144813f054a2fbc266803f0bd601fc068802b02d63d0c802813d1ebd05ae12f912502ce1ecc25287650ff217542e985c904ba19dc7c3403f88620c8c01f40f587420c4459a853b04b2029403d81230086015c0e780c1101a09bc20f843f088a1cb41c280a701ae004c2388aa301f6056c16982a502d60b1c5f7828905e60b9426680f5033a097e2ea9056833b14ac3d885d50ff241ac8398c3520dd03d62818f43200a14ac89291a50f62097c3fc86790cee17840ce87730ee212ac372881b01ea38fc358869711410966052920b0246010c157823d04b2047c14183a10522026c0e7918085230f4c6b8428381520f143244259822602ac4e94145a02e406c80c86a9202904a60948144838f07c41e4419b818212f4406413b80320f3c03d81230086081c048837f21ae091486c9142820743840e58ff8817b0d440c3409d9ff617448014091863a044203dc12300f60c5c19083250742163c324920b01522b3a03dc07b05d6010c0818125038e066c14a804305d6040c0918d03133e111490584610a5a01fc406823d017a027437e85590046199c1878bef0742133409d81eb1ce632c404887390fb2132a0f5c00904b1066e0818123008644040cd8445241601fc011823c83370bac03d83351e75049600f81eb1e75040e175812502060df41c38299060a0b22092c1c7024a0024175866704b2018c665412583360e8414180430246044c29a866906a60e8418780430246044c0928295014e09d456c80cb023e0a4405b427390322204880419ba416048c021819b1032440429186630212138404c844300fd066e905866905d6048c021829505320a7c1718bef03360304406809908861384290851f04e6029c3a1830f06a21564012889d023e0c0a139d20b0336030404c82e317de0a7c406844306d613820cdc2e317de1334175829f1e860a6414486690336077c108834904ea09cc13b85350b1e107c27083230a4217f41b0838d21ea0b92171c2eb03360a6414a920b0cd2048c0218d9f06e208441a4838104ea09ac1398277078a047c08890f5055e36dc2fe82e286e3048c02180c105c202645ac913906d70e04638435390324404291866309c10d2690580430246044c1a480ab08390d2644e830502060a0e021866305060422081c07b05d6066c0918043003e3cec21f835280f7048c0cd8103080a0c940e3836b0cd243f4197830503de440418780a705ea03e433186671aca20641a482eb00f608444068743075643d404d809d060717ec54f82e38c6e01ca03dc36b2202101433490fd065e0c14081830f014e0bd417583490cc6199c6b281c71032148c0cc807b14b243d400641ef808646048ae807e82070e3c1b5812302061d2c8a14103880a0dac33490fd065e0bec40c8275038e11244c2845107560bac1a486632202199c6b28325083e0e3c1c085230246010c73983710a5a044c17185952286040c18182e1004607bc79981df0da205dc89f437184ea20641d5812300860dc48c0839904e617ec3f34371a1fa0e3c88081230046450a1b5c4050cd20a0c19790fc86c7048c1264361a24a40645c0901c86b7115413a4353810609d41084349880a0cd21a3c5af0b4e0d062a08ea08677052c874824c84eb048c0218274866b007c0e3427580fe09d440641c78246010c334866321fa0cbc141830f1032440429184e10b4a16c42b1856b038e2e8403f432f8246010c44e83a10b1e15042d785630aca2fbc03f802304990c9609180430cd20c5c19083a10b1e15042b1856517de206440682f1053207c4053835112690bae0cd87bb00310b860218d7d0181076e02781d903b60c1c3bd42cd808613dc091881906fa0cf4088407b8246066422883b1008201ea163c1230086435c16382eb05ce440215cc8d705710aa6110913883c731640f18c5a84f719841ef4271881a05ca0cdc04302460a6c0b8910102e60bd4100830f21ae0a1a088c11704f604420bbc177203e11ac812417788da11a48144105801e04143e8913b21f503ce031817681bb16dc36284ae80eb368c4ce81888063199c01886db033500c600c86671b4612843318e8104e20a2414d829700ea00c46e78e771d0603cc06e8e7c8063003c0d3835b0062315a03ac019052e003c67380750a260b0c65b8245159109c6138800f00ea0cba138c2a90032198c740866704e2368c16682c3040239dc2678e0f1d0609fc2e58e7b00c639fa166c019001e126a154c17300310a3e3898b891b4109c63348e84833700640cd829b1cd5066e00c866702e2069c55d403184e2134a017c031005e)) (q (ReplayFast.packedGroup 6 0x1fc066803f21fa261404c86cf063a0e8201fc043024601fc40c872b09c2158c0898025813243f2008c123008600440128113028200fc10082a10442440201fc025113a048c00880430226050401590e900f61ae418580e9101a2b6460980d1014e0a841394025807e00448748035005601ec09180430a5a00942d3853d0b1e16341d082fb00962034609841f02f20c7405d8f3b1e86027c07680f8809700942c783a105f6163429e852d002243a401a802b00f6048c0ef820b040e0c741bf80bb22860ab47a18f33039602843be4025802243a409180250b5e158c126402580b22034008804b0196009401f8541015a1cac15081c50446080202cc0110096032c01f90e90aca0e2c2a081790cde089a025c025007e004487481230086460403f820b0aca016422a4025802243a409180430b6216dc02080cd00fe12c4126802509c244048a28d42807f00440918043009614ec01f84391a1900fe01f804b8022482c015807b0246010c08982e9008b02ac623403f8022482c8748535015a08f40088465006a1cac29f807b0246035c163920b21ea047c012809b0c7601cc3fe800c804b048c8c0801100860a84100814106a202da008c02b00f6048c0218045009600948c0807f0416081c0d8856500da1154008920b0a7632fc396827301f605a401f8bee80db15942d484390a8100460218123004a01fc0229181041600ac03d804b040e06c42b2845500da482c008809106fe435c8a18169017901b60218123004a01fc015807b0096460410381b10a761cb408f8cab033d00960258045005601ec091804300da12f42188c1305d2159413982a7014a009432e8082814b01b4025807b00560ba42b28431097a0114402845508ce28bc5f782e119f1027e0688467049900960368431182612f40258045005601ec091804302120a9c012878d010702441c080d8804b01b4218920b004a0042036c27500da03642d485b7010501b6015807b0096203410381b1008a048c021865d21fa2a8c65f8023058e2fbc07a84e10a420b74073404b8096010c551803500d90096012816e8097011409180430096027c2d785b704a23a8429f8455041628bc3d380c0813f012c041c0450246010c1268ea10ac613841568d4322020bd48a1404b808a048c02185a50b4e14f40898595049a311c2708cfb05f901160bc8045009601642d3853d113a0c54154910105420804053827903cd01660218123019e112403f84c10761012e0bc83f9018e0c5444e85370a7a09841d981d5076101160bc802b00f606c402284070a76118a022c02b00f605e40d8804321fa048c1978805049e0c742c5837f21ae011412b8cbf02310116025807b02f200ac87e832f063a0e043a18123008606c412785a901b20d9c86b837f0b160bec296803509be01148a5813b1b5e450c15a86a50699011679d83991ff100ae09180430056011402c809f09b602941d0811306320c442a085a90152011404f84df00f602941d083190086048c089852d05f601640cc801f00560c7c79d8f430106107c07cc4090f8a0286412900b0daa404a041c04302460294089802b008a027c26d83a1063215042c6858b0b52028404140a580b243f401581230d860cbc18884ff0b520294054d12d0bca06fc67c40a580b200ac02290fd0d860cbc27f85950b2616a4183809f09be01ec18f82c70142029415883712201029604f804500b2137c01590fd065e0c1c03d812300860e3c5ac815b05e6039a050c05905ca011404f801f063e00ac79d8e7300f60b1c87e86c3065e0c44183819903be07c40e780a70c7631cc806846b014244040ad914505f2004435288090685028614482f302ce1a943b390f70b96102c2989032813f011487e8bef10320bc46cf83b280b301140158123008643a4054809f0226016440284db0499027e015804521fa02a419783070722048c020807b028602644c2912d09ed016602c804500f602a40158d39003e048c87a8043022615042c6863b201a17348034059805643f4054832f039e2052022c02b0246010c0528bef220201143618a2306122df418c822d113a0e841528537013e138403f85b708a90116052910117de00ac03d8123008601640228d3902420c1c18880f90b5e15ac2b184dd101a09d408989d9014e0bcc05040f9805602945f7804502420c4418391010246010c07c80c1101a066c56c8455014e2224152809f09c2201408940f9805602945f7804502420c4418391010246010c0f881ff014e0a9427085b7100a115409f8112808b01640528bef0056048c0218bdf008a07fc17e8340808b02948808043024601645f78bdf00560d1c27082ad063e0a9403d880d0336076c022845480b302948808bef0056048c02190e921fa0874197831101ea0d1c27082a5014e07c402c40f58b4a158c75040a58056029487490fd05c203e4361821d038e0cba052c02b0246010c08781ff014a1b0c17e8ea10a8220145ef824c814b043c0fd81f10056041c05280fd02d5029608390f501ea029408781f11c8636dc03d82c70056048c021824d0242073c05081131266158c2a085a90b1a1a9431d814d068502860158123049a04840e790f503fe07c40218143027a06740fb86370aa2028403f41f798c62a7c686419d928e01ca090c89d0742158c37f4107a1ea03d4052810f03e2) (q (ReplayFast.packedGroup 6 0xb640008203041205c418d83f7057201641da86130f16452426940598756116407a8117057645240e2404b8cca19a43ef40498c7e39842e58e62808b0df41b688a88083012412180b0807f1c342fb402b8ba24042013c6631e850096004900680470a6c15480e4801b342c006401180f600ac01380c10336009401180112202010417083a10a32036401f837f013d00fe008802722020b84091804100f600ac01286b9074100460118025004e066c40680c1005601ec0228565015a163c1d090ff0a2a0e0400882e1013e0362008c02500f600ac02280270336008c4068565015a163c1d0801121fe0cf4158868517dd008e0128027101a16bc2d3872b008a201421f803f00460e8402c8bef09ae012c0a5405980460e840128027101a169c395804500b21db2011c03f004a009c40685a70e5601143b680c1002200ac03d90ff067a1454158838109ae1d0c0118bee807f0094013880d0b4e1cac022876d002200ac03d803f0dae2fbc87f833d09ae0ac2022c025005601ec44e833d036100fe293872b01c2004403d802721ea169c012880d0182047c402876d088a1b5c04d833d09ee18ec1c1806c804b004418f80270336203401285650a7a02b4395804521d2048c56c8d3f0a7e01e401f852d083e01fc26683230a420c7c33285fb0d6e3cec877807280ff004403d80270336203401285650a7a02b433080450e5613dc19e86d721f901e602280250a7a009c0cd801100f643f44c286d707220c2c27b4045804e066c012853d002201ec022898507220b32022c027101a107c008831f004a14fc35b8f3b0a5a10243df87ab00f6198416684cd0752401201fc0270336203401285650a7a02b4395853f0182004403d90f50cba03642738e8b0dda00fa012c02703362034060801100f6048c02181130082009487a865d1d36036427380d10b4e3a2c3768751007f0e4422a40258086048c0898041113a0c541858027004a00fc87e804517de01661788370808b004418f802b004e20340cc8041033601ec4c284df0756165474582b104960bbc17980450bf62a7a022c6390bfa0672020c02703362034060881922021cac2b582e1015a050c06c838f227100fe44e830b002201ec012803f0cc213da01fc89d062a0c2c02181230226009c0cd880d0182004403d856b007e029c158827d09ae1bb405684550b2a311a01fc027101a15ac1528c7109c1009602181230226009c01280c0804f00ac03d802706fa00fc44e8315036100fe01f80110056009c1be83810422010c09190d706fe077c18f807b0a5a01042d2858f0b1a162c1d082fb06ce01e420f84510c26012c31c80450106024c04c8bef00fe0162049c083024601ec0158011008201e401385a506fa0e0410884510096169c32e86850499020e03d802b00220c7c0ef803f0a5a01042c783a105f601e420f802706ce1634022837d0702084430986390b4e0dfc88080830cba44e2041c6d300ff20040ac4045808a3cea03cc0270082163c1d082fb0b16169c2d480110056010c09190d706fe01ec03f807901260264880809f0106094204fd0e9227102660ef828922a61a2435281eb063e3fe40e587770ebe3c7a049c0430246024a020c123008601042d785630aca024e5f7807f06c6020e01190fc80b30c7c02c865f04d232ba03cd0f50cba094202cc0930cba153a020c03f002200ac013837d070208440208315074205040cc866100970dfc1be801100f60ac4139403f802200ac013837d070208441bf807b0246010c905899f088a340c29a853b00fe0ce425b8023015a2fbc88084d722a5009e015807b0246010c01f8111067e0c74424802700f2107c01f8011063e01ec091804302220cfc015831d0d6e39cc17d8a3503be3cec022852d02263a842ca804b03320e440f7812904ee197431b8177227e3fe2025c123008600fc03d802b00220c7c0ef811105f60cfc18e86b7004e107c79d80450a5a3a842d385a500961154102866109c20742013c04b007e004418f807b0246010c088833f00560c7435b82c705ca077c03f827504a20844053865d21fa008c0138bef2202133407a828905e60a9427085a701ae3a8429686a502ce32c43b387db0995012e01f807b0246010c088833f00560c742d486dd1d4101164008ff8808300ac03d8541036100fe0918041005643a403d83a10d720bec008831f007e0a240ef80990d6e059c0818762808343a409180430082034404f40418286004418f90e9007e27b414490f503be01ec09180430096011402c833b015a133402080cd09c201fc1528689083e112c25889f3097600842fe863701061adc89281451e75020e2468fec80b3012c0228011063e01ec874803f13da0d141448123008616dc02c86fd0cc20bcc27b84cd09aa147c041809f804a01fa04cc01100f63c7a041d0f503be004403d841f0c2617f4332831f1e3e1adc892807380c24052036c31f03390166008802b00f6048c0948bd107220d6a022c0452415012e0a18011063e01ec01f834521d243d40158123008606c42a0920b013202ac03f8d030e5a04a45e884d7054a09dc5f78d9f0a5217d411a819c807f43a4008802b00f6048c40c872b007e13748a1838f070e0844330831d074204840a18358807f43a4008802b00f6048c094820d007e0344360403f903200ac03d81230086) (ReplayFast.packedGroup 6 0x6b2012c98503e60ed2006c05d0052007c0038491001a199c02680251ff50136006801f0052199c1c985cd201a087c7da400d8052007c248800d009a0e4a014c01f00fa042c03e801f0052022c172871d009d022e03e83b7003e3cec0458f430292083a046c07100fe020e33380b480570094332802a8103007c003839d002e3fe203ec01f1e72174403e4053803e014c4e3900a80fb007c0af406f800e0272014c033003e386c00f80071e66007c0aa802880a740342e680248053017400f806f1e760204006802907660ec426a81f3009b087c0294029803e0174040800d00660fdc014807d2402087c0ab8cd2805302341ca804d13e607cc21d853b000604cc0148d9e81030f9c3c880f680df017400f806f1be217440858dee80df078402e801f0102174404f8e7300de29cc0418add22121efc086820e8107007c20f842b076a27dc81180790105027e1ae85d1003e3ce2040c01f1e8901be00f810a80bb0174037407f98560092037c01f1e6901964c281270499017600f8663007b3d0c79e86690b8e033403f809e8067007c008803301aa00f4027c08919223eec03185c71f7100f601980d50022007c01e80890556019201ec03300220d3c04440338022007c0038179006606d402e828b00de169401e8d511b221254301832b055a0a6c54e8081009e00fc1228daf229a19ac042cd4d0b1a1b7a027c1a7058a36bc122836f009e095433285490d3a165a040d11901c61c8a01ec011003e00f43338fb4807b007c045803300de169c0da80110d8a01f401e806f0b4e06d40bc828b070200441ae8db306020f9c5ec82710bf644e44f689d501c901f67dc85d11f7d01be208814f130a2bba019c06f0cce007c01980111f6901c600380d680df00cc04080b506860e8c4c184890da100ce0bc8d51229201f401380cf070200cc1a68abf153e1392019c1792292033c01380111aa201f432382c5048a04b40c340279aa2339c0628033026e452c00791490942009c055806f049a453c042406f81c601c41da402782e601bc8a1401b8536009a00bc405002e3d2c00f801100360a6c33380d91b22400c2e8810b1ff5036614d87e70352368c250800f2286009c05cc0d30f29006e00f801a8127198c00b8eb100223d2c7ab8e1d099e09fc3348f5a80370c7c79940178036005c763831f0cce0a6c6c881ac802f024c00d831f002e069c05c8ec6802f0c7c6d180d90cc6199c14d80170351036676d85c50cce3b7a06bcd531ff5024e00d8ec7011f0c7c2508da3053636440b8817322860d2c4ea851303d20ed41d88245004e354403e84d518a60f0c31b401b836e3eca00bc00f241a028200ac2650126005400d8017053a023c42a40198c4600642898bad014d03566a8801881a31abc289816e816b15f405a40cf8a26079a054c0a902de05c4303841523420e0460540c18462090c05340bd85ca1d2c6f640bb8f960722058c6e10c1102be75f85cf000d01a649c8546809f12bc69385f6804f0b0c24d4007800e3acc00380bb0e0a3aac01380690176013c19680ae800f02ec3828006814302c42564007804e001c18980ba800f02f400080270176001c1be837f046e030405081e8818302f40008027046e076405d8169017a0004013823703ba0d940c340bd8006013c05d802721b605843a2831309421acc0f4823706ca075a05dc31f004d00fe01f81a709a6349c06e8c72807f00fc3868d27095d02be27180bc8117022c0dd40999d5e004470d40279e6a009c016c5d10381009e0168f3b1e6a19a403f802680cb175c7dc402d80ca00b201fc1a3007d019618f806503fa1c44759406581320c7a016c02d019e3cd2016cf35005a3c12029cfbf198e17440318fb8805b00b433380650382014c3244065990210bc0064053815e14ec05d8acf166a2f540318ed3016a00440c1880e805b198c7a1866700a602ec06083b7015e32c4296874907aa17446f880b5001a3b5c873802d00c9030679a8f3701763abc06080cf862e3c12060c40500a6049433487410c9209ac067821900220302067c37d070e0d1416440b594de016481340a1814202d2058c0b12271022e061827a80bf017c04540cd8b92054a065c2c10651028602780a080b3175402c404586fe0112063c08705c9030688c843f155e035205ec1390ea502ee79a8eaf09c63c1205bc3cd0aed02c689d851d0c4902ae0b4818b19c60622054c38f070e085433740a58b2a164c30040a183ea06ca04fcf3b0b923e3204dc31f1e3902660fe8f08812726846d6887c8107356c4f98d2319e20bdc6cb4081810201f203fc1491e8d01e635b86691e6a01e4334831f03f219940d38ce7107501ee3278abe80f319a433287e280e706840b7406d9be204d48184059876e29bc2e3902e80970ec41d984471309010602586610082016400780c505a2339c1f28c3b168a466c0d182b9038a15b436f4059809619a4332822f108619a40258665045e2102020c3b5089a111c1d9804b094219941178059034606840e2804108020ae40568d5f0c1e1b7a020c04b00b212841da84471906036c33285ab0cd2169c408806d00e6091c0208aea80e720445c6863b048a034c759406d801605fc06f4059876a111c64183b3094219941178fdb0b561ccc673816f0c0a10045c686328097199417686610e4a012c38a8603034e)))) (q (q (ReplayFast.packedGroup 6 0xa6c6c8882e802317347b3800d063e13bc6c882ad0512069c01085c70ba200440ba80031c3e3da46ee8c7903a60f5405f83a70f5a1ec439387f9003a096c33b4011801a0c7c008802900563642014c00d063e00a4008802d110900a60068011063e00ac014402d801a00ac18f4029801a0c7c1c080290b6e004400a87a1232a2afc3234029802200a43318f088053003418f80110052000c097802b85363c2200cc245003100a6010800d063e44e46d18f08804308e40064015801a005400b82491e11005e18f829b2419005600b800d063e003c38a8003004200a4724800d0052000c0108017063e003c38a87f70b8a003401480030042005c00a8e50805300a42e185c50022000c00680211f9e00547e84029801a003c008800300420c7c38a8fca802b003c18f8b45020a00941be835f00290096007831f168a08a465b871710d9005e006831f0942015c006800f063e005c5a2802519520052012c003001a0c7c007871500421f8a00bc003001a008418f800f0e2a005c3ef4021801e0c7c6d186630536028200bc00d063e003c38a86670ca9005618f80d3001e05d4003802102ea001c18f8387042a085a006c015001200341db8025002a173c00b8063199610143338096802f0094001801701263d3a00bc0251e91005679a801500523cec00b8663041e0ccc7a14029801a018c333871a802f005c0018f36802f000c00680250b9e005c00487f0802f00940018009002e40d2012c025000e174c0018f7b0cce3d72012c007006a00940088089004a00340318011000e173c78a4025800e003435b85d30036018c01286670cc638bc7d68fab06663e52012c063000e1adc2e98f611c3e3db47b585310cbe051c7b4401b800e173c7b38165000d00360de85d51ebe1264006401581323c12006c02d1e71000e006801f000608e400a8cff1e7100560018239002a0d0c1aa819c802b000c11c801f000e003400a8ffb00fe198c0018239003e00f200ac00300660fa407982630071003600182390066007c00383b70b8e003401d808320110036001801f001a0b94157801a801b0edc0018239003e001c006806f0cce3fe2006c01f000e00cc0018239001a078c00a8c4309b60fec3c88213076e00a40128f3e805319a401540259e86083c37786e114c60eec1de8a7121d629fa00ac0030472016400f80150cbe3d0a00ac01f000608e41db80710cda00f403f400d8b8e000c11c801f001a01643339008801b00342e685d1000608e40098033003e46fc1fd843d0f223cec036801b010200543338e38803708e400980bd0111005600f8003047217442e6801307f61e4403691bf087a3cec20f800d0bfe0edc0f080890e9639cc23485e70436199c029400d876e000c11c8033003e001c01d808c8007003418f80031b22125414d801501a6006c41f8f5e803709144e34015801a000c18f80331b220a9c301801f000e46846d781a7004a105413b869f0bed000e00d8015069a003418f91490066007c0038003046609140144003803600541a6800d063e4524019801f000e000c0128b9308660a9c55f8512804b0c7c00f800702e20a6c05440038096006c00a834d0066003418f8025003e001c069838100820b0c03480030cd618ec31a816f21b601ec28781ed010a124a020c01b002a0d3431d8015003600340c681ed069a0c7c0258b8d07860ec431a861302e60a6c3f14003863e0b0c0c0866b0006010403d8055087a11fa025c01b002a0d34006831f229200cc00587250c46091c04782cb06fa07a407f804b047618ec099847b091e2612025c34d03720c7a00ac033001a0c7c0129149003e001c00a8b331a3a00a606980218042029a012c01f000e137c061879c802b0054006831f2292117c012801b05fe1a9200ac00d063e4524019801f000e0b14069801500430a9c2194015801a0c7c00d8025002a0b140698ae90066199c00f80070452144c03981710156000401087d3076a12e42b989d508b6199429784130a2e20f483485c320d90086006831f058a144c0b88667045201cc0558001003e001c332804e802b003418f9149004a00cc00f80070766012c3e98029058a2ba48a182a7045201cc01080ab00021994006831f2292007c00380330766009402587d322860a9c28984d500360aa41d884231d9a199c0488fc70b8e3a4c00a8de28053003418f8025076613548a4845f00362232012c025001a0c7c8a4801b0b4e16a4200879108be0ec4333801f000e450c15380290cca0134352831f04520b1403980ab0002013e0488f08809b006c2d385a9080236d407885a512660f74028864680530c7c8a4845f0b4e16a4333803301de034c3328381058a1a944998593005209140a84029863e196c66b80ab0002044c7844025801a0c7c8a4801b0b4e16a4200879108be0ec420f83b30cce00cc00f800702361f4c07180d3005e05cc16281df0c261a9416a883d075a009403387310efe2eac83640259cae170c72d401b801a0c7c8a48033003e001c007914b19ce0684012801b0052015402684f5196a02942c680b708be1a940348c750451013606283e3026e008a014c0c507c60c7c09b8ce71a3a122c0518513130a04c4126402380ca02b200dc00d003e001c019800f026e1f8c18f801b053602e40114025801a03141f1813700c601dc300802509ea) (ReplayFast.packedGroup 5 0x199c76185c51d7500e60038ee51dce0e5c77440198662003c00184a10032199c14785b70e6a11846e980071d723af408e8e1080333b940038dd507b600640c780c91c26064c77340199c2606ac77140118076006c00e80030022069c33381a3005632dc75581ad047e0062008c86d0055002e003801b007601040088623001634846a88039000600ac65b821b01823acc3338297050e0bec05981cd0f9e1afc01e401180220a0400e40118072002c02481a718ae05b439982430d5e00443338663007d004602481a702da00e40058c5704861abc6a8821b0942000c165800703be1ccc36c801118c2372c02580ba802301141e880010021012e1e883d5002300440104049800600743338ebb0b8e06b4645828c807b000401e8048808b001c0e484730efe319442940399b46007200bc0d306fa452400b829b0f4200e2020c0031d6900f66458020805b368c15e829701a1006e001801a803f00d479a401b807600d475740138386001e009801b005a001c1158eb30037004c0168007059e00b4003801f015e00ac1ab802d000e00ac00f8041036e001c2e485d3006a0cdc1728663003e19a4333832703be375c77f8f011dee2ebc3cd85850ec63bf431e87ef0161004e0168013007a006c02280010042001c01a83ca808b001c00185d30cce375a020c063015d00f6009802d1bba00f40038471032d00f6000806b0041004e0168013003b000c7594013800e000401086670026000c2e983371cdd004e0038035018e06440438667003619a400981750006174c2e48089062e0c9c49a866303be086c13581630ec21d8c3b2876b0fde1fe40bd82b7050e0a241a289ed16ea029c12982f3007a00741df90c3186a296485f403d9dee3bfc7808a590a023bf200dc0010042018c00d403b80063ab201cc2db057900de67381a30342003c57380691b2622fa019c00f014a01140a5402d80063ac2015c0010041001600281008053368c4428297019d00860018eb6800b0c7c1498005034a005c3138037018201d40c2401da0fa19a486240158d5e199415f4011863e069c064862d1972201a000c0010baa00360018eae80030004006831f0022199c32f81a7076e000c303817105661c3417385110d4900062ea8007001a0c7c00886670cbe069c001871502e20c34000800b0c0e19945e982b304520dfc075870d0d4a016c13386410a5e3c22008c5d100063b0a006c5c70ba2000c77b86671dc9000e0018011002a3d74006831f0006199c14d8d9100c1005600a800d063e000c82b8667053642746c885c52135004600a80111ebe0054006831f0cce0a6c6c8828c8023003418f80110cce)) (q (ReplayFast.packedGroup 4 0x188418f8ce7031e03141e8800f0e2a11ac3fb80bf098e18aa011c31f00560054007871509421f5200ec31f001e1c5487e80271d55005600a801b80560c7c0078715004e43f47644015802a007400a80230056005c18f8ce7031e03141e884a10036422c6fd907908560f1a00dc0130056003c18f871519ce068439e914b002e01540be80c507c60f9401b84a10035005618f802b19ce068c0d0800f0e2a01e4018873f00be19ac04a82c50029008e18f802b19ce05f40d080c507c60f94007871503be008c03c82df089a02b4018840f05ae3262018c02b063e339c0be86351ecd008e0098007063e00ac8a5801700aa339c0be81a1018a0f8c1f2800f0e2a128439e801d03ca422c31b848900463b9a00ec0130056003c18f871519ce068439e914b002e01540be80c507c60f9401b84a11c9a006e31b81950912008c13680198066045200bc007063e339c0c780c507a2003c38a914b09420edc0318051008e37043408019002e3f340f28e4d000e07943f94019863e018c00787151d26170c74a4017800e195c5d587790e4e1f5431587f28023004c18f914905360b0c00b80290865002e015803b003601040058011000600640188e688033006400e82c3005900660078003003243f47554019800600640318331007a00e4709403d8006) (q (ReplayFast.packedGroup 3 0x6006831f02ba0004333800b0076001400f4001800600041424003813600060058001004200d4002810b000a000c0654005800600148a5802a800b00140218eaa800b00143928eaa800b001418f80010042003c0198eb3093619a414b81af002d001600280130e4a3c22002c31f00263544392800500223aaa009c013063e00ac2508015058600a40168011006609b433480179d560c7c8a5803700a20454127858b0b1a180200ac013063e00ac673817d034203140078715229600dc00b8015005e3a4c39e85c30b8a3a5474b863700360254012819500aa04ac00c40158056005c7b08007004600ac00a801d044a) (ReplayFast.packedGroup 0 0x8009000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34111 : (runProg 6 (evenMask 217) (s34111,get4 s34111 0) p34111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h75 h105 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have good : Claims4 f s34111 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3817,Z7574,(R u65 Z24 65)⟩,⟨Z1133,Z5371,Z1133,Z1133⟩,⟨Z1869,(R Z5816 u127 127),Z1869,Z1869⟩,⟨Z2748,Z6846,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u66 66),Z4865,(R Z7718 u25 25),(R Z296 u66 66)⟩,⟨(R u121 Z1284 121),(R Z5498 u127 127),(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z2016,Z6056,Z2016,Z2016⟩,⟨(R u121 Z2978 121),(R (R Z7065 u11 11) u75 75),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z614 u75 75),Z5006,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R Z1489 u13 13) u25 25),Z5598,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6312 u13 13),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3235,(R Z7292 u10 10),Z3235,Z3235⟩⟩,⟨⟨Z970,(R Z5164 u127 127),Z970,Z970⟩,⟨(R u96 Z1645 96),Z5715,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),Z6554,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3525,(R (R Z7364 u11 11) u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3868,Z7599,(R (R Z165 u2 2) u3 3)⟩,⟨Z1161,Z5398,Z1161,Z1161⟩,⟨Z1925,Z5843,Z1925,Z1925⟩,⟨Z2787,(R (R Z6922 u11 11) u75 75),Z2787,Z2787⟩⟩,⟨⟨Z335,Z4909,Z7757,Z335⟩,⟨Z1347,Z5530,Z1347,Z1347⟩,⟨(R u48 Z2038 48),Z6124,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3035,Z7159,Z3035,Z3035⟩⟩,⟨⟨(R Z697 u10 10),Z5036,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1516,Z5633,Z1516,Z1516⟩,⟨(R u112 Z2280 112),Z6372,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,(R (R Z7310 u11 11) u75 75),Z3337,Z3337⟩⟩,⟨⟨Z1016,Z5225,Z1016,Z1016⟩,⟨(R (R Z1733 u33 33) u50 50),Z5741,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),Z6608,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3616,(R (R Z7388 u11 11) u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3886,Z7644,(R u65 Z221 65)⟩,⟨Z1190,Z5423,Z1190,Z1190⟩,⟨Z1958,Z5864,Z1958,Z1958⟩,⟨Z2843,Z6969,Z2843,Z2843⟩⟩,⟨⟨Z375,Z4939,Z7813,Z375⟩,⟨Z1395,Z5559,Z1395,Z1395⟩,⟨(R u112 Z2074 112),(R Z6216 u10 10),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3099,(R (R (R Z7185 u10 10) u11 11) u75 75),Z3099,Z3099⟩⟩,⟨⟨Z764,Z5081,Z764,Z764⟩,⟨(R u96 Z1548 96),Z5666,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2342 u105 105),Z6432,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3397,(R (R Z7328 u11 11) u75 75),Z3397,Z3397⟩⟩,⟨⟨Z1041,Z5296,Z1041,Z1041⟩,⟨Z1796,Z5768,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6700,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3663,(R (R Z7423 u13 13) u25 25),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4791,(R Z7694 u25 25),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5468,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7023,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨Z501,Z4981,Z501,Z501⟩,⟨(R u32 Z1430 32),Z5579,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2183 u105 105),(R (R Z6254 u11 11) u75 75),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3163,(R (R Z7238 u10 10) u25 25),Z3163,Z3163⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5127,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1581 32),Z5687,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R Z6494 u25 25),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3489,(R (R (R Z7345 u11 11) u25 25) u75 75),Z3489,Z3489⟩⟩,⟨⟨Z1101,Z5343,Z1101,Z1101⟩,⟨Z1844,(R Z5795 u127 127),Z1844,Z1844⟩,⟨(R u51 Z2637 51),(R (R Z6770 u11 11) u75 75),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3710,(R Z7488 u13 13),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3829,(R Z7582 u25 25),(R u65 Z118 65)⟩,⟨Z1139,Z5376,Z1139,Z1139⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5826,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6861,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z308,(R Z4875 u127 127),(R Z7722 u25 25),Z308⟩,⟨Z1307,Z5504,Z1307,Z1307⟩,⟨Z2020,Z6068,Z2020,Z2020⟩,⟨Z2988,(R Z7096 u25 25),Z2988,Z2988⟩⟩,⟨⟨Z648,Z5016,Z648,Z648⟩,⟨Z1501,Z5611,Z1501,Z1501⟩,⟨(R u48 Z2249 48),(R Z6328 u13 13),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7296 u11 11) u13 13) u25 25) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5173,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1649 96),Z5720,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z6564,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3536,(R (R Z7368 u11 11) u75 75),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z175,Z3873,Z7608,Z175⟩,⟨Z1173,Z5404,Z1173,Z1173⟩,⟨Z1933,Z5847,Z1933,Z1933⟩,⟨Z2796,(R (R Z6927 u11 11) u75 75),Z2796,Z2796⟩⟩,⟨⟨Z343,Z4913,Z7770,Z343⟩,⟨Z1351,(R Z5541 u127 127),Z1351,Z1351⟩,⟨(R u48 Z2045 48),Z6148,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3066,Z7172,Z3066,Z3066⟩⟩,⟨⟨Z706,Z5042,Z706,Z706⟩,⟨(R u32 Z1520 32),Z5641,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z6392,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3359,(R (R Z7315 u11 11) u75 75),Z3359,Z3359⟩⟩,⟨⟨Z1022,Z5241,Z1022,Z1022⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5746 u127 127),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6628,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3620,(R (R Z7394 u11 11) u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4743,Z7655,(R u65 Z231 65)⟩,⟨Z1194,Z5436,Z1194,Z1194⟩,⟨Z1963,(R Z5868 u127 127),Z1963,Z1963⟩,⟨Z2865,(R Z6986 u25 25),Z2865,Z2865⟩⟩,⟨⟨Z380,Z4946,Z7838,Z380⟩,⟨Z1408,(R Z5565 u127 127),Z1408,Z1408⟩,⟨(R u41 (R u9 Z2096 9) 41),(R Z6228 u10 10),(R u41 (R u9 Z2096 9) 41),(R u41 (R u9 Z2096 9) 41)⟩,⟨Z3104,(R (R (R Z7191 u10 10) u13 13) u25 25),Z3104,Z3104⟩⟩,⟨⟨Z774,Z5095,Z774,Z774⟩,⟨(R u96 Z1558 96),Z5670,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2346 u105 105),Z6448,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3436,(R (R (R Z7332 u11 11) u25 25) u75 75),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z5312 u127 127),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5775,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6714 u10 10),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3670,(R (R Z7436 u13 13) u25 25),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z275,Z4808,(R Z7699 u25 25),Z275⟩,⟨(R u32 Z1221 32),Z5475,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1990,Z6000,Z1990,Z1990⟩,⟨(R u121 (R u113 Z2937 113) 121),(R (R Z7042 u10 10) u25 25),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨(R Z508 u73 73),Z4986,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1444 96),(R Z5583 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,(R (R Z6264 u11 11) u75 75),Z2189,Z2189⟩,⟨Z3182,(R (R Z7244 u10 10) u25 25),Z3182,Z3182⟩⟩,⟨⟨Z920,Z5132,Z920,Z920⟩,⟨(R u96 Z1601 96),Z5696,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),(R Z6503 u25 25),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3496,(R (R (R Z7350 u11 11) u25 25) u75 75),Z3496,Z3496⟩⟩,⟨⟨Z1116,(R Z5351 u127 127),Z1116,Z1116⟩,⟨Z1848,(R Z5801 u127 127),Z1848,Z1848⟩,⟨Z2647,(R (R Z6782 u13 13) u25 25),Z2647,Z2647⟩,⟨Z3721,Z7503,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3848,(R Z7586 u25 25),(R Z139 u75 75)⟩,⟨Z1143,Z5383,Z1143,Z1143⟩,⟨Z1906,Z5832,Z1906,Z1906⟩,⟨Z2775,(R (R (R Z6901 u10 10) u11 11) u75 75),Z2775,Z2775⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4884,(R Z7728 u25 25),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1333 u10 10),Z5514,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2024,Z6092,Z2024,Z2024⟩,⟨(R u51 Z3004 51),(R Z7119 u25 25),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z665 u73 73),Z5023,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1506,Z5618,Z1506,Z1506⟩,⟨(R u48 Z2259 48),(R Z6348 u13 13),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7301 u11 11) u13 13) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z992,(R Z5182 u127 127),Z992,Z992⟩,⟨(R u96 Z1653 96),Z5727,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z6580,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3572,(R (R Z7373 u11 11) u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z185,Z3878,Z7628,Z185⟩,⟨Z1180,(R Z5411 u127 127),Z1180,Z1180⟩,⟨Z1948,(R Z5852 u127 127),Z1948,Z1948⟩,⟨Z2823,(R (R Z6931 u11 11) u75 75),Z2823,Z2823⟩⟩,⟨⟨Z347,(R Z4920 u127 127),Z7785,Z347⟩,⟨Z1355,Z5548,Z1355,Z1355⟩,⟨(R u112 Z2058 112),Z6164,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3077,(R (R (R Z7176 u10 10) u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨Z716,(R Z5050 u127 127),Z716,Z716⟩,⟨(R u32 Z1530 32),Z5648,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u41 Z2312 41),Z6402,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3378,(R (R Z7319 u11 11) u75 75),Z3378,Z3378⟩⟩,⟨⟨Z1028,Z5274,Z1028,Z1028⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5750,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2478 112),Z6668,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3637,(R Z7401 u13 13),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4761,Z7676,(R u65 Z238 65)⟩,⟨Z1198,Z5447,Z1198,Z1198⟩,⟨Z1969,(R Z5872 u127 127),Z1969,Z1969⟩,⟨Z2870,(R Z6990 u25 25),Z2870,Z2870⟩⟩,⟨⟨Z392,Z4961,Z7848,Z392⟩,⟨(R Z1412 u75 75),Z5569,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2162 u10 10),(R (R Z6238 u11 11) u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3115,(R (R Z7216 u10 10) u25 25),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5116,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1572,Z5675,Z1572,Z1572⟩,⟨(R u48 Z2350 48),Z6460,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3452,(R (R Z7337 u11 11) u75 75),Z3452,Z3452⟩⟩,⟨⟨Z1071,Z5331,Z1071,Z1071⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6746,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3680,(R (R Z7442 u13 13) u25 25),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z282,Z4828,(R Z7703 u25 25),Z282⟩,⟨(R u96 Z1236 96),Z5486,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,Z6020,Z2004,Z2004⟩,⟨Z2959,(R (R (R Z7053 u11 11) u13 13) u75 75),Z2959,Z2959⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z4993,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1451 96),Z5587,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2214 u11 11),(R (R Z6280 u11 11) u75 75),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3206,(R Z7252 u10 10),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5150,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1624 u127 127),Z5702,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2388 112),(R Z6520 u25 25),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3512,(R (R Z7354 u11 11) u75 75),Z3512,Z3512⟩⟩,⟨⟨Z1124,Z5357,Z1124,Z1124⟩,⟨Z1854,Z5808,Z1854,Z1854⟩,⟨Z2673,Z6816,Z2673,Z2673⟩,⟨Z3760,Z7533,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3861,Z7592,Z160⟩,⟨Z1147,Z5393,Z1147,Z1147⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z5837 u127 127),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6918 u11 11) u75 75),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z331,(R Z4900 u127 127),(R Z7732 u25 25),Z331⟩,⟨Z1339,Z5519,Z1339,Z1339⟩,⟨Z2028,(R (R Z6108 u11 11) u75 75),Z2028,Z2028⟩,⟨Z3009,Z7135,Z3009,Z3009⟩⟩,⟨⟨(R Z670 u73 73),Z5029,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1512,(R Z5624 u127 127),Z1512,Z1512⟩,⟨(R u112 Z2273 112),(R Z6359 u25 25),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,(R (R (R Z7305 u11 11) u13 13) u75 75),Z3328,Z3328⟩⟩,⟨⟨Z1005,(R Z5192 u127 127),Z1005,Z1005⟩,⟨(R u96 Z1657 96),Z5733,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),Z6589,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3591,(R (R Z7384 u11 11) u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3882,(R Z7635 u25 25),(R Z189 u66 66)⟩,⟨Z1186,Z5415,Z1186,Z1186⟩,⟨Z1954,(R Z5859 u127 127),Z1954,Z1954⟩,⟨(R (R Z2838 u115 115) u127 127),(R Z6960 u25 25),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩⟩,⟨⟨Z351,Z4930,Z7796,Z351⟩,⟨(R Z1382 u25 25),Z5553,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2067 112),(R (R Z6192 u10 10) u25 25),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3086,(R (R (R Z7180 u10 10) u11 11) u75 75),Z3086,Z3086⟩⟩,⟨⟨Z723,Z5064,Z723,Z723⟩,⟨(R u32 Z1534 32),Z5656,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,(R Z6408 u25 25),Z2335,Z2335⟩,⟨Z3386,(R (R Z7323 u11 11) u75 75),Z3386,Z3386⟩⟩,⟨⟨Z1035,(R Z5284 u127 127),Z1035,Z1035⟩,⟨Z1770,Z5761,Z1770,Z1770⟩,⟨(R u112 Z2482 112),Z6684,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3656,(R Z7414 u13 13),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z261,Z4774,(R Z7689 u25 25),Z261⟩,⟨(R u32 Z1206 32),Z5455,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1973,(R Z5964 u10 10),Z1973,Z1973⟩,⟨Z2890,Z7004,Z2890,Z2890⟩⟩,⟨⟨Z404,Z4973,Z404,Z404⟩,⟨(R u32 Z1420 32),Z5574,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,(R (R (R Z6249 u11 11) u25 25) u75 75),Z2179,Z2179⟩,⟨(R u121 Z3138 121),(R Z7228 u10 10),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5121,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1576 32),Z5681,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),Z6480,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3460,(R (R Z7341 u11 11) u75 75),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5337,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1831,(R Z5787 u127 127),Z1831,Z1831⟩,⟨(R u51 Z2633 51),(R (R Z6766 u11 11) u75 75),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3703,(R Z7455 u13 13),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z289,(R Z4848 u127 127),(R Z7708 u25 25),Z289⟩,⟨(R u96 Z1244 96),Z5492,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,(R (R Z6040 u11 11) u75 75),Z2010,Z2010⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7059 u11 11) u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z605,Z4997,Z605,Z605⟩,⟨(R u96 Z1458 96),Z5591,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z6288 u11 11) u75 75),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3222,(R Z7282 u10 10),Z3222,Z3222⟩⟩,⟨⟨(R u51 Z945 51),Z5158,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u32 Z1636 32),Z5710,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),(R Z6532 u25 25),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3519,(R (R Z7359 u11 11) u75 75),Z3519,Z3519⟩⟩,⟨⟨Z1128,Z5363,Z1128,Z1128⟩,⟨Z1859,Z5812,Z1859,Z1859⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6834 u25 25),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3764,(R Z7567 u25 25),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3823,Z7576,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1134,(R Z5372 u127 127),Z1134,Z1134⟩,⟨Z1870,Z5817,Z1870,Z1870⟩,⟨Z2749,Z6853,Z2749,Z2749⟩⟩,⟨⟨(R Z298 u66 66),Z4866,(R Z7719 u25 25),(R Z298 u66 66)⟩,⟨(R u121 Z1287 121),Z5499,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2017,(R Z6060 u25 25),Z2017,Z2017⟩,⟨(R u121 Z2979 121),(R (R Z7066 u11 11) u75 75),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z616 u75 75),Z5007,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1497,Z5600,Z1497,Z1497⟩,⟨Z2242,(R Z6314 u13 13),Z2242,Z2242⟩,⟨Z3236,(R (R (R Z7293 u11 11) u13 13) u75 75),Z3236,Z3236⟩⟩,⟨⟨Z979,Z5166,Z979,Z979⟩,⟨(R u96 Z1646 96),(R Z5716 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z6556,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3528,(R (R Z7365 u11 11) u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z172,Z3869,Z7600,Z172⟩,⟨Z1162,Z5399,Z1162,Z1162⟩,⟨Z1927,Z5844,Z1927,Z1927⟩,⟨(R u51 Z2792 51),(R (R Z6923 u11 11) u75 75),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z336,Z4910,Z7761,Z336⟩,⟨Z1348,(R Z5531 u127 127),Z1348,Z1348⟩,⟨(R u48 Z2039 48),Z6132,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z3041 121),Z7161,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z702,Z5037,Z702,Z702⟩,⟨Z1517,Z5636,Z1517,Z1517⟩,⟨(R u112 Z2281 112),Z6380,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,(R (R Z7311 u11 11) u75 75),Z3339,Z3339⟩⟩,⟨⟨Z1017,Z5235,Z1017,Z1017⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5742 u127 127),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2471 48),Z6616,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3617,(R (R Z7390 u11 11) u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4734,Z7648,(R u65 Z225 65)⟩,⟨Z1191,Z5427,Z1191,Z1191⟩,⟨Z1959,(R Z5865 u127 127),Z1959,Z1959⟩,⟨Z2861,Z6973,Z2861,Z2861⟩⟩,⟨⟨Z377,Z4940,Z7815,Z377⟩,⟨Z1397,Z5562,Z1397,Z1397⟩,⟨(R u112 Z2076 112),(R Z6220 u10 10),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3100,(R (R (R Z7186 u10 10) u11 11) u75 75),Z3100,Z3100⟩⟩,⟨⟨Z765,Z5082,Z765,Z765⟩,⟨(R u96 Z1549 96),Z5667,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2343 u105 105),Z6436,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3432,(R (R Z7329 u11 11) u75 75),Z3432,Z3432⟩⟩,⟨⟨Z1042,Z5301,Z1042,Z1042⟩,⟨Z1798,Z5770,Z1798,Z1798⟩,⟨(R u51 (R u49 Z2576 49) 51),Z6704,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3665,(R Z7424 u13 13),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z4798 u127 127),(R Z7695 u25 25),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z5471,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1978,Z5984,Z1978,Z1978⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7025,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨Z504,Z4982,Z504,Z504⟩,⟨(R u32 Z1431 32),(R Z5580 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2184 u105 105),(R (R Z6258 u11 11) u75 75),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3164,(R (R Z7240 u10 10) u25 25),Z3164,Z3164⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5128,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1582 32),Z5691,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),(R Z6496 u25 25),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3491,(R (R (R Z7347 u11 11) u25 25) u75 75),Z3491,Z3491⟩⟩,⟨⟨Z1102,Z5345,Z1102,Z1102⟩,⟨Z1845,Z5796,Z1845,Z1845⟩,⟨(R u51 Z2638 51),(R (R Z6773 u11 11) u75 75),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3715,(R Z7490 u25 25),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3830,(R Z7583 u25 25),(R u65 Z126 65)⟩,⟨Z1140,Z5377,Z1140,Z1140⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5827 u127 127),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6872,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4880,(R Z7723 u25 25),Z309⟩,⟨Z1325,(R Z5505 u127 127),Z1325,Z1325⟩,⟨Z2021,Z6080,Z2021,Z2021⟩,⟨Z2991,Z7101,Z2991,Z2991⟩⟩,⟨⟨Z654,Z5019,Z654,Z654⟩,⟨Z1502,Z5612,Z1502,Z1502⟩,⟨(R u48 Z2253 48),(R Z6332 u13 13),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7297 u11 11) u13 13) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5176,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5721,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z6565,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3564,(R (R Z7369 u11 11) u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z176,Z3874,Z7610,Z176⟩,⟨Z1175,Z5405,Z1175,Z1175⟩,⟨Z1934,Z5848,Z1934,Z1934⟩,⟨Z2797,(R (R Z6928 u11 11) u75 75),Z2797,Z2797⟩⟩,⟨⟨Z344,Z4914,Z7772,Z344⟩,⟨Z1352,Z5543,Z1352,Z1352⟩,⟨(R u48 Z2047 48),Z6152,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3067,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z3067,Z3067⟩⟩,⟨⟨Z707,Z5045,Z707,Z707⟩,⟨(R u32 Z1521 32),(R Z5642 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,Z6396,Z2292,Z2292⟩,⟨Z3372,(R (R Z7316 u11 11) u75 75),Z3372,Z3372⟩⟩,⟨⟨Z1024,Z5251,Z1024,Z1024⟩,⟨Z1749,Z5747,Z1749,Z1749⟩,⟨(R u112 Z2475 112),Z6656,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3632,(R (R Z7395 u11 11) u75 75),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4744,Z7656,(R u65 Z232 65)⟩,⟨Z1195,Z5437,Z1195,Z1195⟩,⟨Z1966,Z5869,Z1966,Z1966⟩,⟨Z2866,(R Z6987 u25 25),Z2866,Z2866⟩⟩,⟨⟨Z382,(R Z4951 u127 127),Z7840,Z382⟩,⟨(R Z1409 u75 75),Z5566,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R (R u41 (R Z2104 u33 33) 41) u57 57),(R Z6232 u10 10),(R (R u41 (R Z2104 u33 33) 41) u57 57),(R (R u41 (R Z2104 u33 33) 41) u57 57)⟩,⟨Z3105,(R (R Z7200 u10 10) u13 13),Z3105,Z3105⟩⟩,⟨⟨(R Z775 u75 75),Z5096,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1559 96),(R Z5671 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2347 u105 105),(R Z6450 u25 25),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3437,(R (R Z7333 u11 11) u75 75),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5313,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1814 u97 97) u115 115),Z5776,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z6715 u11 11) u75 75),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3672,(R (R Z7438 u13 13) u25 25),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z276,Z4809,(R Z7700 u25 25),Z276⟩,⟨(R u96 Z1229 96),Z5476,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1993,Z6008,Z1993,Z1993⟩,⟨(R u121 (R Z2942 u105 105) 121),(R Z7044 u10 10),(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4989,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1445 96),Z5584,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u41 Z2200 41),(R (R Z6270 u11 11) u75 75),(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3184,(R (R Z7245 u10 10) u25 25),Z3184,Z3184⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z5137 u127 127),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1603 96),(R Z5697 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),(R Z6504 u25 25),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3500,(R (R (R Z7351 u11 11) u25 25) u75 75),Z3500,Z3500⟩⟩,⟨⟨Z1119,Z5352,Z1119,Z1119⟩,⟨Z1850,Z5805,Z1850,Z1850⟩,⟨Z2648,(R Z6783 u13 13),Z2648,Z2648⟩,⟨Z3756,(R Z7512 u25 25),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3854,(R Z7587 u25 25),Z141⟩,⟨Z1144,Z5384,Z1144,Z1144⟩,⟨Z1912,Z5833,Z1912,Z1912⟩,⟨Z2776,(R (R Z6906 u10 10) u25 25),Z2776,Z2776⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4887,(R Z7729 u25 25),(R (R Z323 u3 3) u5 5)⟩,⟨Z1335,Z5515,Z1335,Z1335⟩,⟨Z2025,Z6096,Z2025,Z2025⟩,⟨Z3005,(R Z7122 u25 25),Z3005,Z3005⟩⟩,⟨⟨(R Z666 u73 73),Z5024,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1507,Z5619,Z1507,Z1507⟩,⟨(R u48 Z2260 48),Z6352,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7302 u11 11) u13 13) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z993,(R Z5186 u127 127),Z993,Z993⟩,⟨(R u96 Z1654 96),Z5730,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),Z6584,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3575,(R (R Z7374 u11 11) u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z186,Z3879,Z7632,Z186⟩,⟨Z1181,Z5412,Z1181,Z1181⟩,⟨Z1950,Z5855,Z1950,Z1950⟩,⟨(R (R (R Z2834 u115 115) u117 117) u127 127),(R (R Z6935 u13 13) u25 25),(R (R (R Z2834 u115 115) u117 117) u127 127),(R (R (R Z2834 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z348,Z4923,Z7789,Z348⟩,⟨Z1356,(R Z5550 u127 127),Z1356,Z1356⟩,⟨(R u112 Z2061 112),Z6168,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3078,(R (R (R (R Z7177 u10 10) u11 11) u25 25) u75 75),Z3078,Z3078⟩⟩,⟨⟨Z719,(R Z5053 u127 127),Z719,Z719⟩,⟨(R u32 Z1531 32),(R Z5649 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z6404,Z2329,Z2329⟩,⟨Z3380,(R (R Z7320 u11 11) u75 75),Z3380,Z3380⟩⟩,⟨⟨Z1029,Z5278,Z1029,Z1029⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z5751 u127 127),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2479 112),Z6672,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3639,(R Z7411 u13 13),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4767 u127 127),Z7683,(R u65 Z239 65)⟩,⟨Z1199,Z5448,Z1199,Z1199⟩,⟨Z1970,Z5934,Z1970,Z1970⟩,⟨Z2873,(R Z6991 u25 25),Z2873,Z2873⟩⟩,⟨⟨Z400,Z4969,Z7851,Z400⟩,⟨Z1413,Z5570,Z1413,Z1413⟩,⟨Z2176,(R (R Z6242 u11 11) u75 75),Z2176,Z2176⟩,⟨Z3121,(R Z7218 u10 10),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5117,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z5678,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),Z6464,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3454,(R (R Z7338 u11 11) u75 75),Z3454,Z3454⟩⟩,⟨⟨Z1082,Z5332,Z1082,Z1082⟩,⟨Z1821,(R Z5782 u127 127),Z1821,Z1821⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R (R Z6748 u10 10) u11 11) u75 75),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3684,(R (R Z7443 u13 13) u25 25),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z283,Z4833,(R Z7704 u25 25),Z283⟩,⟨(R u96 Z1238 96),(R Z5487 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2006,Z6032,Z2006,Z2006⟩,⟨Z2962,(R (R Z7055 u11 11) u75 75),Z2962,Z2962⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4994,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1452 96),Z5588,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,(R (R Z6282 u11 11) u75 75),Z2223,Z2223⟩,⟨Z3207,(R Z7256 u10 10),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5151,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1630 32),(R Z5704 u127 127),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2389 112),(R Z6524 u25 25),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3514,(R (R Z7356 u11 11) u75 75),Z3514,Z3514⟩⟩,⟨⟨Z1125,Z5359,Z1125,Z1125⟩,⟨Z1856,Z5809,Z1856,Z1856⟩,⟨Z2674,(R Z6829 u25 25),Z2674,Z2674⟩,⟨Z3761,Z7534,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3862,Z7593,Z161⟩,⟨Z1148,Z5394,Z1148,Z1148⟩,⟨(R (R Z1922 u97 97) u117 117),Z5838,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6919 u11 11) u75 75),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z332,(R Z4902 u127 127),Z7735,Z332⟩,⟨Z1341,(R Z5520 u127 127),Z1341,Z1341⟩,⟨Z2029,(R Z6112 u13 13),Z2029,Z2029⟩,⟨Z3018,Z7139,Z3018,Z3018⟩⟩,⟨⟨Z671,Z5030,Z671,Z671⟩,⟨Z1513,Z5626,Z1513,Z1513⟩,⟨(R u112 Z2274 112),(R Z6360 u25 25),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,(R (R (R Z7306 u11 11) u13 13) u75 75),Z3331,Z3331⟩⟩,⟨⟨Z1010,Z5193,Z1010,Z1010⟩,⟨(R u96 Z1658 96),Z5736,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z6592,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3613,(R (R Z7385 u11 11) u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3883,(R Z7637 u25 25),(R Z190 u66 66)⟩,⟨Z1187,(R Z5416 u127 127),Z1187,Z1187⟩,⟨Z1955,(R Z5861 u127 127),Z1955,Z1955⟩,⟨(R (R (R Z2839 u115 115) u117 117) u127 127),Z6962,(R (R (R Z2839 u115 115) u117 117) u127 127),(R (R (R Z2839 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z352,Z4931,Z7804,Z352⟩,⟨(R (R Z1383 u11 11) u25 25),Z5554,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2070 112),(R Z6193 u10 10),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3087,(R (R (R Z7182 u10 10) u11 11) u75 75),Z3087,Z3087⟩⟩,⟨⟨Z724,Z5065,Z724,Z724⟩,⟨(R u32 Z1535 32),Z5657,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,Z6412,Z2336,Z2336⟩,⟨Z3393,(R (R Z7324 u11 11) u75 75),Z3393,Z3393⟩⟩,⟨⟨Z1036,Z5289,Z1036,Z1036⟩,⟨(R u51 Z1771 51),Z5764,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2483 112),Z6688,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3658,(R Z7417 u13 13),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z262,Z4778,(R Z7691 u25 25),Z262⟩,⟨(R u32 Z1209 32),Z5459,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1974,(R (R Z5966 u11 11) u75 75),Z1974,Z1974⟩,⟨Z2891,Z7005,Z2891,Z2891⟩⟩,⟨⟨Z405,Z4974,Z405,Z405⟩,⟨(R u32 Z1424 32),Z5575,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2180,(R (R (R Z6250 u11 11) u25 25) u75 75),Z2180,Z2180⟩,⟨Z3141,(R Z7232 u10 10),Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5122,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z5684,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6484,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,(R (R Z7342 u11 11) u75 75),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5338,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1834,(R Z5788 u127 127),Z1834,Z1834⟩,⟨(R u51 Z2634 51),(R (R Z6767 u11 11) u75 75),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3704,(R Z7457 u13 13),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z293,Z4850,(R Z7709 u25 25),Z293⟩,⟨(R u96 Z1245 96),(R Z5493 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2013,(R Z6044 u13 13),Z2013,Z2013⟩,⟨(R u121 Z2973 121),(R (R Z7060 u11 11) u75 75),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z606,Z5000,Z606,Z606⟩,⟨Z1466,Z5592,Z1466,Z1466⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z6292 u11 11) u75 75),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3225,(R Z7284 u10 10),Z3225,Z3225⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5159,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1642 32),Z5711,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z6536,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3521,(R (R Z7360 u11 11) u75 75),Z3521,Z3521⟩⟩,⟨⟨Z1129,Z5368,Z1129,Z1129⟩,⟨Z1860,(R Z5813 u127 127),Z1860,Z1860⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6835 u25 25),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3810,Z7569,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3827,(R Z7578 u25 25),(R u65 Z115 65)⟩,⟨Z1137,Z5374,Z1137,Z1137⟩,⟨Z1871,(R Z5822 u127 127),Z1871,Z1871⟩,⟨Z2750,Z6854,Z2750,Z2750⟩⟩,⟨⟨(R Z299 u66 66),(R Z4867 u127 127),(R Z7720 u25 25),(R Z299 u66 66)⟩,⟨(R u121 Z1293 121),Z5501,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z2018,Z6062,Z2018,Z2018⟩,⟨(R u121 Z2982 121),(R (R Z7067 u11 11) u75 75),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z617,Z5014,Z617,Z617⟩,⟨Z1498,Z5602,Z1498,Z1498⟩,⟨(R u48 Z2243 48),(R Z6316 u13 13),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3264,(R (R (R Z7294 u11 11) u13 13) u75 75),Z3264,Z3264⟩⟩,⟨⟨(R Z983 u81 81),(R Z5171 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1647 96),Z5718,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),Z6560,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3531,(R (R Z7366 u11 11) u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z173,Z3870,Z7601,Z173⟩,⟨Z1164,(R Z5402 u127 127),Z1164,Z1164⟩,⟨Z1930,Z5845,Z1930,Z1930⟩,⟨(R u51 Z2794 51),(R (R Z6924 u11 11) u75 75),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z341,Z4911,Z7766,Z341⟩,⟨Z1349,Z5537,Z1349,Z1349⟩,⟨(R u48 Z2041 48),Z6136,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3050 u115 115) u127 127),Z7168,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z703,Z5040,Z703,Z703⟩,⟨Z1518,(R Z5637 u127 127),Z1518,Z1518⟩,⟨(R u112 Z2285 112),Z6384,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3351,(R (R Z7312 u11 11) u75 75),Z3351,Z3351⟩⟩,⟨⟨Z1018,Z5238,Z1018,Z1018⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5743,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6620,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3618,(R (R Z7392 u11 11) u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4737,Z7649,(R u65 Z226 65)⟩,⟨Z1192,(R Z5430 u127 127),Z1192,Z1192⟩,⟨Z1960,Z5866,Z1960,Z1960⟩,⟨Z2862,(R Z6982 u25 25),Z2862,Z2862⟩⟩,⟨⟨Z378,Z4944,Z7817,Z378⟩,⟨Z1404,Z5563,Z1404,Z1404⟩,⟨(R u41 Z2084 41),(R Z6221 u10 10),(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3101,(R (R (R Z7187 u10 10) u11 11) u75 75),Z3101,Z3101⟩⟩,⟨⟨(R Z772 u75 75),Z5083,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1556 96),Z5668,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2344 u105 105),Z6440,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3433,(R (R Z7330 u11 11) u75 75),Z3433,Z3433⟩⟩,⟨⟨Z1044,(R Z5309 u127 127),Z1044,Z1044⟩,⟨Z1800,Z5772,Z1800,Z1800⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6708,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3666,(R (R Z7434 u13 13) u25 25),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4804,(R Z7696 u25 25),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5473,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1988,Z5992,Z1988,Z1988⟩,⟨(R u121 (R u113 Z2930 113) 121),Z7032,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4984,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1432 32),Z5581,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2185 u105 105),(R (R Z6260 u11 11) u75 75),(R Z2185 u105 105),(R Z2185 u105 105)⟩,⟨Z3175,(R (R Z7242 u10 10) u25 25),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5129,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1599 96),(R Z5692 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),(R Z6500 u25 25),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3493,(R (R (R Z7348 u11 11) u25 25) u75 75),Z3493,Z3493⟩⟩,⟨⟨Z1105,Z5346,Z1105,Z1105⟩,⟨Z1846,Z5797,Z1846,Z1846⟩,⟨Z2645,(R (R Z6775 u11 11) u75 75),Z2645,Z2645⟩,⟨Z3716,Z7495,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3831,(R Z7584 u25 25),(R u65 Z127 65)⟩,⟨Z1141,(R Z5381 u127 127),Z1141,Z1141⟩,⟨Z1899,Z5830,Z1899,Z1899⟩,⟨(R (R Z2759 u50 50) u53 53),Z6883,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z310,(R Z4882 u127 127),(R Z7725 u25 25),Z310⟩,⟨(R (R Z1328 u10 10) u25 25),(R Z5507 u127 127),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2022,Z6084,Z2022,Z2022⟩,⟨(R Z2998 u114 114),Z7105,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z659,(R Z5020 u127 127),Z659,Z659⟩,⟨Z1503,Z5615,Z1503,Z1503⟩,⟨(R u48 Z2254 48),(R Z6340 u13 13),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7298 u11 11) u13 13) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z5177 u127 127),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z5723,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z6568,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3566,(R (R Z7371 u11 11) u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z177,Z3875,Z7619,Z177⟩,⟨Z1177,(R Z5407 u127 127),Z1177,Z1177⟩,⟨Z1943,(R Z5849 u127 127),Z1943,Z1943⟩,⟨(R u51 Z2805 51),(R (R Z6929 u11 11) u75 75),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z345,Z4916,Z7774,Z345⟩,⟨Z1353,Z5544,Z1353,Z1353⟩,⟨(R u48 Z2048 48),Z6156,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3074,(R (R (R Z7174 u10 10) u11 11) u75 75),Z3074,Z3074⟩⟩,⟨⟨Z714,(R Z5046 u127 127),Z714,Z714⟩,⟨(R u32 Z1522 32),Z5645,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z6398,Z2295,Z2295⟩,⟨Z3373,(R (R Z7317 u11 11) u75 75),Z3373,Z3373⟩⟩,⟨⟨Z1025,Z5269,Z1025,Z1025⟩,⟨(R (R Z1759 u97 97) u114 114),Z5748,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2476 112),Z6660,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3633,(R (R Z7397 u11 11) u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4745,Z7658,(R u65 Z233 65)⟩,⟨Z1196,Z5438,Z1196,Z1196⟩,⟨Z1967,(R Z5870 u127 127),Z1967,Z1967⟩,⟨Z2867,(R Z6988 u25 25),Z2867,Z2867⟩⟩,⟨⟨Z383,Z4959,Z7842,Z383⟩,⟨(R Z1410 u75 75),Z5567,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2136,(R (R (R Z6234 u11 11) u13 13) u75 75),Z2136,Z2136⟩,⟨Z3108,(R Z7205 u10 10),Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5097,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z5673,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,(R Z6452 u25 25),Z2348,Z2348⟩,⟨Z3439,(R (R Z7334 u11 11) u75 75),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5321,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5777,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6729,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3677,(R (R Z7439 u13 13) u25 25),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z277,(R Z4812 u127 127),(R Z7701 u25 25),Z277⟩,⟨(R u96 Z1232 96),(R Z5480 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1996,Z6012,Z1996,Z1996⟩,⟨Z2946,(R Z7047 u10 10),Z2946,Z2946⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4990 u127 127),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1446 96),(R Z5585 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u41 Z2201 41),(R (R Z6272 u11 11) u75 75),(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3189,(R (R Z7246 u10 10) u25 25),Z3189,Z3189⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5139,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1604 96),Z5700,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R Z6512 u25 25),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3509,(R (R (R Z7352 u11 11) u25 25) u75 75),Z3509,Z3509⟩⟩,⟨⟨Z1121,Z5353,Z1121,Z1121⟩,⟨Z1851,(R Z5806 u127 127),Z1851,Z1851⟩,⟨Z2671,Z6793,Z2671,Z2671⟩,⟨Z3758,(R Z7513 u25 25),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3859,Z7588,Z158⟩,⟨Z1145,Z5385,Z1145,Z1145⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z5834 u127 127),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2780,(R Z6914 u10 10),Z2780,Z2780⟩⟩,⟨⟨Z329,(R Z4888 u127 127),(R Z7730 u25 25),Z329⟩,⟨Z1336,Z5516,Z1336,Z1336⟩,⟨Z2026,Z6100,Z2026,Z2026⟩,⟨Z3006,(R Z7124 u25 25),Z3006,Z3006⟩⟩,⟨⟨(R Z667 u73 73),Z5027,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1508,Z5620,Z1508,Z1508⟩,⟨(R u48 Z2261 48),Z6356,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3318,(R (R (R Z7303 u11 11) u13 13) u75 75),Z3318,Z3318⟩⟩,⟨⟨Z999,(R Z5189 u127 127),Z999,Z999⟩,⟨(R u96 Z1655 96),(R Z5731 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z6586,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3579,(R (R Z7375 u11 11) u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z187,Z3880,(R Z7633 u25 25),Z187⟩,⟨Z1184,Z5413,Z1184,Z1184⟩,⟨Z1951,(R Z5856 u127 127),Z1951,Z1951⟩,⟨(R (R (R Z2835 u115 115) u117 117) u127 127),Z6950,(R (R (R Z2835 u115 115) u117 117) u127 127),(R (R (R Z2835 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z349,Z4924,Z7792,Z349⟩,⟨Z1359,Z5551,Z1359,Z1359⟩,⟨(R u112 Z2064 112),(R (R (R Z6170 u10 10) u11 11) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3080,(R (R (R Z7178 u10 10) u11 11) u75 75),Z3080,Z3080⟩⟩,⟨⟨Z720,(R Z5055 u127 127),Z720,Z720⟩,⟨(R u32 Z1532 32),(R Z5651 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,(R Z6405 u25 25),Z2330,Z2330⟩,⟨Z3382,(R (R (R Z7321 u11 11) u25 25) u75 75),Z3382,Z3382⟩⟩,⟨⟨Z1030,Z5279,Z1030,Z1030⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5753,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2480 112),Z6676,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3641,(R (R Z7412 u13 13) u25 25),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z244,Z4768,Z7687,Z244⟩,⟨Z1200,Z5449,Z1200,Z1200⟩,⟨Z1971,Z5942,Z1971,Z1971⟩,⟨Z2876,Z6999,Z2876,Z2876⟩⟩,⟨⟨Z401,Z4970,Z7852,Z401⟩,⟨(R u32 Z1414 32),(R Z5571 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2177,(R (R Z6246 u11 11) u75 75),Z2177,Z2177⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7221 u10 10),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5118,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1574 32),(R Z5679 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),Z6472,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3455,(R (R Z7339 u11 11) u75 75),Z3455,Z3455⟩⟩,⟨⟨(R Z1089 u81 81),Z5334,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1822,Z5784,Z1822,Z1822⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z6753 u10 10) u25 25),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3697,(R Z7448 u13 13),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z287,(R Z4837 u127 127),(R Z7706 u25 25),Z287⟩,⟨(R u96 Z1241 96),Z5488,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,(R Z6036 u10 10),Z2007,Z2007⟩,⟨Z2965,(R (R (R Z7057 u11 11) u25 25) u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z590 u11 11),Z4995,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1456 96),Z5589,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,(R (R Z6284 u11 11) u75 75),Z2232,Z2232⟩,⟨Z3208,(R Z7263 u10 10),Z3208,Z3208⟩⟩,⟨⟨Z936,Z5155,Z936,Z936⟩,⟨(R u32 Z1632 32),(R Z5706 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),(R Z6525 u25 25),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3515,(R (R Z7357 u11 11) u75 75),Z3515,Z3515⟩⟩,⟨⟨Z1126,Z5360,Z1126,Z1126⟩,⟨Z1857,(R Z5810 u127 127),Z1857,Z1857⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6830 u25 25),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3762,Z7537,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3863,Z7596,(R (R Z163 u2 2) u3 3)⟩,⟨Z1151,(R Z5396 u127 127),Z1151,Z1151⟩,⟨(R (R Z1923 u97 97) u117 117),Z5841,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6920 u11 11) u75 75),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z333,(R Z4903 u127 127),Z7739,Z333⟩,⟨Z1342,Z5526,Z1342,Z1342⟩,⟨(R u48 Z2032 48),Z6116,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z3028 121),Z7143,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5034,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1514,(R Z5631 u127 127),Z1514,Z1514⟩,⟨(R u112 Z2275 112),Z6364,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R (R Z7307 u11 11) u75 75),Z3333,Z3333⟩⟩,⟨⟨Z1014,Z5198,Z1014,Z1014⟩,⟨Z1712,(R Z5737 u127 127),Z1712,Z1712⟩,⟨(R u48 Z2464 48),Z6596,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3614,(R (R Z7386 u11 11) u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3884,(R Z7639 u25 25),(R Z191 u66 66)⟩,⟨Z1188,(R Z5417 u127 127),Z1188,Z1188⟩,⟨Z1956,(R Z5862 u127 127),Z1956,Z1956⟩,⟨Z2840,Z6966,Z2840,Z2840⟩⟩,⟨⟨Z353,Z4935,Z7806,Z353⟩,⟨(R Z1385 u11 11),Z5557,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2071 112),(R Z6195 u10 10),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3092,(R (R (R Z7183 u10 10) u11 11) u75 75),Z3092,Z3092⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5067,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1546 96),Z5658,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,Z6416,Z2337,Z2337⟩,⟨Z3394,(R (R Z7326 u11 11) u75 75),Z3394,Z3394⟩⟩,⟨⟨Z1037,Z5292,Z1037,Z1037⟩,⟨(R u51 Z1773 51),Z5765,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2484 112),Z6692,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3660,(R Z7419 u13 13),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z263,Z4784,(R Z7692 u25 25),Z263⟩,⟨(R u32 Z1210 32),Z5466,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1975,(R Z5972 u13 13),Z1975,Z1975⟩,⟨Z2892,Z7007,Z2892,Z2892⟩⟩,⟨⟨Z497,Z4979,Z497,Z497⟩,⟨(R u32 Z1425 32),(R Z5576 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2181,(R (R (R Z6251 u11 11) u25 25) u75 75),Z2181,Z2181⟩,⟨(R u121 Z3150 121),(R Z7235 u10 10),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z883,Z5125,Z883,Z883⟩,⟨(R u32 Z1579 32),Z5685,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),Z6488,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,(R (R (R Z7343 u11 11) u25 25) u75 75),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z5339 u127 127),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1841,Z5792,Z1841,Z1841⟩,⟨(R u51 Z2635 51),(R (R (R Z6768 u11 11) u25 25) u75 75),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3706,(R Z7475 u13 13),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4860,(R Z7710 u25 25),(R Z294 u66 66)⟩,⟨(R u96 Z1247 96),Z5494,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,Z6048,Z2014,Z2014⟩,⟨(R u121 Z2975 121),(R (R Z7062 u11 11) u75 75),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z607,(R Z5001 u127 127),Z607,Z607⟩,⟨Z1475,Z5596,Z1475,Z1475⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6296 u13 13),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3226,(R Z7285 u10 10),Z3226,Z3226⟩⟩,⟨⟨Z967,Z5160,Z967,Z967⟩,⟨(R u96 Z1643 96),Z5712,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z6548,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3522,(R (R Z7361 u11 11) u75 75),Z3522,Z3522⟩⟩,⟨⟨Z1130,Z5369,Z1130,Z1130⟩,⟨Z1865,Z5814,Z1865,Z1865⟩,⟨(R Z2680 u114 114),(R Z6836 u25 25),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3813,Z7572,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z3828,(R Z7579 u25 25),(R u65 Z117 65)⟩,⟨Z1138,Z5375,Z1138,Z1138⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5825,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2754,Z6855,Z2754,Z2754⟩⟩,⟨⟨Z300,Z4869,(R Z7721 u25 25),Z300⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z5502 u127 127),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2019,Z6064,Z2019,Z2019⟩,⟨Z2985,(R (R Z7071 u13 13) u25 25),Z2985,Z2985⟩⟩,⟨⟨Z646,Z5015,Z646,Z646⟩,⟨Z1500,Z5610,Z1500,Z1500⟩,⟨(R u48 Z2248 48),(R Z6320 u13 13),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7295 u11 11) u13 13) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5172,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z5719,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z6561,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3533,(R (R Z7367 u11 11) u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z174,Z3871,Z7603,Z174⟩,⟨Z1167,Z5403,Z1167,Z1167⟩,⟨Z1931,(R Z5846 u127 127),Z1931,Z1931⟩,⟨Z2795,(R (R Z6926 u11 11) u75 75),Z2795,Z2795⟩⟩,⟨⟨Z342,Z4912,Z7768,Z342⟩,⟨Z1350,Z5538,Z1350,Z1350⟩,⟨(R u48 Z2044 48),Z6140,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3054,Z7170,Z3054,Z3054⟩⟩,⟨⟨Z704,(R Z5041 u127 127),Z704,Z704⟩,⟨Z1519,Z5638,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z6388,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3352,(R (R Z7314 u11 11) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z1019,Z5240,Z1019,Z1019⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5744,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6624,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3619,(R (R Z7393 u11 11) u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4742,Z7654,(R u65 Z227 65)⟩,⟨Z1193,Z5431,Z1193,Z1193⟩,⟨Z1962,(R Z5867 u127 127),Z1962,Z1962⟩,⟨Z2864,(R Z6983 u25 25),Z2864,Z2864⟩⟩,⟨⟨Z379,Z4945,Z7833,Z379⟩,⟨(R Z1407 u75 75),Z5564,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u41 (R u9 Z2090 9) 41),(R Z6224 u10 10),(R u41 (R u9 Z2090 9) 41),(R u41 (R u9 Z2090 9) 41)⟩,⟨Z3103,(R (R Z7190 u10 10) u13 13),Z3103,Z3103⟩⟩,⟨⟨(R Z773 u75 75),(R Z5087 u127 127),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1557 96),Z5669,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,Z6444,Z2345,Z2345⟩,⟨Z3434,(R (R Z7331 u11 11) u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z5311 u127 127),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1809,(R Z5773 u127 127),Z1809,Z1809⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6712,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3668,(R (R Z7435 u13 13) u25 25),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4807,(R Z7697 u25 25),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5474,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1989,Z5996,Z1989,Z1989⟩,⟨(R u121 (R u113 Z2934 113) 121),(R (R (R Z7037 u10 10) u11 11) u75 75),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4985,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1440 96),Z5582,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2188,(R (R Z6262 u11 11) u75 75),Z2188,Z2188⟩,⟨Z3180,(R (R Z7243 u10 10) u25 25),Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5131,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1600 96),Z5693,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),(R Z6501 u25 25),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3495,(R (R (R Z7349 u11 11) u25 25) u75 75),Z3495,Z3495⟩⟩,⟨⟨Z1114,Z5347,Z1114,Z1114⟩,⟨Z1847,Z5800,Z1847,Z1847⟩,⟨Z2646,(R (R Z6777 u11 11) u75 75),Z2646,Z2646⟩,⟨Z3719,Z7499,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3847,(R Z7585 u25 25),(R u65 Z130 65)⟩,⟨Z1142,Z5382,Z1142,Z1142⟩,⟨Z1901,(R Z5831 u127 127),Z1901,Z1901⟩,⟨Z2774,(R (R Z6885 u11 11) u75 75),Z2774,Z2774⟩⟩,⟨⟨Z320,Z4883,(R Z7726 u25 25),Z320⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z5508 u127 127),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2023,Z6088,Z2023,Z2023⟩,⟨Z2999,(R Z7118 u25 25),Z2999,Z2999⟩⟩,⟨⟨Z660,Z5022,Z660,Z660⟩,⟨Z1504,(R Z5616 u127 127),Z1504,Z1504⟩,⟨(R u48 Z2255 48),(R Z6344 u13 13),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7299 u11 11) u13 13) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z989,Z5181,Z989,Z989⟩,⟨(R u96 Z1652 96),(R Z5724 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z6572,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3569,(R (R Z7372 u11 11) u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z184,Z3876,Z7621,Z184⟩,⟨Z1178,Z5410,Z1178,Z1178⟩,⟨Z1945,(R Z5851 u127 127),Z1945,Z1945⟩,⟨Z2807,(R (R Z6930 u11 11) u75 75),Z2807,Z2807⟩⟩,⟨⟨Z346,Z4919,Z7783,Z346⟩,⟨Z1354,Z5547,Z1354,Z1354⟩,⟨(R u48 Z2050 48),Z6160,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,(R (R (R Z7175 u10 10) u11 11) u75 75),Z3075,Z3075⟩⟩,⟨⟨Z715,Z5049,Z715,Z715⟩,⟨(R u32 Z1523 32),(R Z5646 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2303,Z6400,Z2303,Z2303⟩,⟨Z3375,(R (R Z7318 u11 11) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z1027,Z5271,Z1027,Z1027⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z5749 u127 127),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2477 112),Z6664,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3635,(R (R Z7400 u13 13) u25 25),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4758,Z7665,(R u65 Z237 65)⟩,⟨Z1197,(R Z5442 u127 127),Z1197,Z1197⟩,⟨Z1968,(R Z5871 u127 127),Z1968,Z1968⟩,⟨Z2869,(R Z6989 u25 25),Z2869,Z2869⟩⟩,⟨⟨Z391,Z4960,Z7846,Z391⟩,⟨(R Z1411 u75 75),Z5568,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u41 Z2144 41),(R (R (R Z6236 u11 11) u13 13) u75 75),(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3109,(R Z7212 u10 10),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5101 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),Z5674,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6456,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3451,(R (R Z7335 u11 11) u75 75),Z3451,Z3451⟩⟩,⟨⟨Z1070,Z5330,Z1070,Z1070⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z5778 u127 127),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z6732 u11 11) u75 75),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3679,(R (R Z7440 u13 13) u25 25),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z281,Z4816,(R Z7702 u25 25),Z281⟩,⟨(R u96 Z1235 96),Z5484,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1998,Z6016,Z1998,Z1998⟩,⟨Z2958,(R Z7051 u10 10),Z2958,Z2958⟩⟩,⟨⟨Z565,Z4992,Z565,Z565⟩,⟨(R u96 Z1450 96),(R Z5586 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u41 Z2203 41),(R (R Z6276 u11 11) u75 75),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3205,(R (R Z7247 u10 10) u25 25),Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5141,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1606 96),(R Z5701 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),(R Z6516 u25 25),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3510,(R (R Z7353 u11 11) u75 75),Z3510,Z3510⟩⟩,⟨⟨Z1122,Z5356,Z1122,Z1122⟩,⟨Z1852,Z5807,Z1852,Z1852⟩,⟨Z2672,Z6809,Z2672,Z2672⟩,⟨Z3759,(R Z7516 u25 25),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3860,Z7591,Z159⟩,⟨Z1146,(R Z5389 u127 127),Z1146,Z1146⟩,⟨(R Z1919 u97 97),(R Z5836 u127 127),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z6917 u11 11) u13 13) u75 75),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z330,Z4892,(R Z7731 u25 25),Z330⟩,⟨Z1338,Z5518,Z1338,Z1338⟩,⟨Z2027,(R (R Z6106 u11 11) u75 75),Z2027,Z2027⟩,⟨(R u51 Z3008 51),(R Z7126 u25 25),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z669 u73 73),(R Z5028 u127 127),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1509,Z5623,Z1509,Z1509⟩,⟨(R u112 Z2269 112),(R Z6357 u25 25),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3322,(R (R (R Z7304 u11 11) u13 13) u75 75),Z3322,Z3322⟩⟩,⟨⟨Z1003,(R Z5191 u127 127),Z1003,Z1003⟩,⟨(R u96 Z1656 96),Z5732,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2453 u127 127),Z6588,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3589,(R (R Z7376 u11 11) u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3881,(R Z7634 u25 25),(R Z188 u66 66)⟩,⟨Z1185,(R Z5414 u127 127),Z1185,Z1185⟩,⟨Z1953,Z5857,Z1953,Z1953⟩,⟨(R (R Z2836 u115 115) u117 117),Z6959,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z350,Z4929,Z7794,Z350⟩,⟨Z1360,Z5552,Z1360,Z1360⟩,⟨(R u112 Z2065 112),(R (R (R Z6172 u10 10) u11 11) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3081,(R (R (R Z7179 u10 10) u11 11) u75 75),Z3081,Z3081⟩⟩,⟨⟨Z721,(R Z5056 u127 127),Z721,Z721⟩,⟨(R u32 Z1533 32),(R Z5652 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,(R Z6407 u25 25),Z2331,Z2331⟩,⟨Z3384,(R (R Z7322 u11 11) u75 75),Z3384,Z3384⟩⟩,⟨⟨Z1031,Z5283,Z1031,Z1031⟩,⟨Z1765,(R Z5760 u127 127),Z1765,Z1765⟩,⟨(R u112 Z2481 112),Z6680,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3642,(R Z7413 u13 13),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z247,Z4769,(R Z7688 u25 25),Z247⟩,⟨(R u32 Z1203 32),(R Z5453 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1972,Z5960,Z1972,Z1972⟩,⟨Z2888,Z7003,Z2888,Z2888⟩⟩,⟨⟨Z403,Z4971,Z403,Z403⟩,⟨(R u32 Z1419 32),Z5573,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2178,(R (R Z6248 u11 11) u75 75),Z2178,Z2178⟩,⟨(R u121 Z3137 121),(R Z7225 u10 10),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5120,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1575 32),Z5680,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),Z6476,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3456,(R (R Z7340 u11 11) u75 75),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5336,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1828,(R Z5785 u127 127),Z1828,Z1828⟩,⟨Z2628,(R Z6762 u10 10),Z2628,Z2628⟩,⟨Z3701,(R Z7451 u13 13),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z288,Z4839,(R Z7707 u25 25),Z288⟩,⟨(R u96 Z1242 96),Z5489,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,(R (R Z6038 u11 11) u75 75),Z2009,Z2009⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7058 u11 11) u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z4996,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1457 96),Z5590,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2236 u105 105),(R (R Z6285 u11 11) u75 75),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3210,(R Z7281 u10 10),Z3210,Z3210⟩⟩,⟨⟨(R u51 Z943 51),(R Z5156 u127 127),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u32 Z1634 32),(R Z5707 u127 127),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2402 48),(R Z6528 u25 25),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3517,(R (R Z7358 u11 11) u75 75),Z3517,Z3517⟩⟩,⟨⟨Z1127,(R Z5362 u127 127),Z1127,Z1127⟩,⟨Z1858,Z5811,Z1858,Z1858⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6833 u25 25),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3763,Z7555,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3866,Z7597,(R (R Z164 u2 2) u3 3)⟩,⟨Z1160,Z5397,Z1160,Z1160⟩,⟨Z1924,(R Z5842 u127 127),Z1924,Z1924⟩,⟨(R Z2786 u114 114),(R (R (R Z6921 u11 11) u25 25) u75 75),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z334,Z4908,Z7746,Z334⟩,⟨Z1343,Z5529,Z1343,Z1343⟩,⟨(R u48 Z2035 48),Z6120,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z3029 121),Z7150,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z695 u13 13),(R Z5035 u127 127),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1515,Z5632,Z1515,Z1515⟩,⟨(R u112 Z2279 112),Z6368,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,(R (R (R Z7309 u11 11) u25 25) u75 75),Z3335,Z3335⟩⟩,⟨⟨Z1015,Z5213,Z1015,Z1015⟩,⟨Z1723,Z5738,Z1723,Z1723⟩,⟨(R u48 Z2465 48),Z6600,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3615,(R (R Z7387 u11 11) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3885,(R Z7641 u25 25),(R Z193 u66 66)⟩,⟨Z1189,Z5422,Z1189,Z1189⟩,⟨Z1957,Z5863,Z1957,Z1957⟩,⟨Z2841,Z6967,Z2841,Z2841⟩⟩,⟨⟨Z354,Z4938,Z7810,Z354⟩,⟨Z1388,(R Z5558 u127 127),Z1388,Z1388⟩,⟨(R u112 Z2073 112),(R Z6212 u10 10),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3093,(R (R (R Z7184 u10 10) u11 11) u75 75),Z3093,Z3093⟩⟩,⟨⟨(R Z748 u13 13),Z5075,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1547 96),Z5665,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,Z6428,Z2341,Z2341⟩,⟨Z3395,(R (R Z7327 u11 11) u75 75),Z3395,Z3395⟩⟩,⟨⟨Z1040,Z5293,Z1040,Z1040⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5767 u127 127),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2485 112),Z6696,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3661,(R Z7421 u13 13),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z267,Z4785,(R Z7693 u25 25),Z267⟩,⟨(R u32 Z1212 32),Z5467,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1976,Z5976,Z1976,Z1976⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7008,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨Z498,Z4980,Z498,Z498⟩,⟨(R u32 Z1426 32),Z5577,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2182,(R (R (R Z6252 u11 11) u25 25) u75 75),Z2182,Z2182⟩,⟨(R (R Z3155 u117 117) u127 127),(R Z7236 u10 10),(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨Z894,(R Z5126 u127 127),Z894,Z894⟩,⟨(R u32 Z1580 32),(R Z5686 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z6492,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3488,(R (R (R Z7344 u11 11) u25 25) u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1095,Z5342,Z1095,Z1095⟩,⟨Z1843,Z5794,Z1843,Z1843⟩,⟨(R u51 Z2636 51),(R (R Z6769 u11 11) u75 75),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3708,(R Z7484 u13 13),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4861,(R Z7711 u25 25),(R Z295 u66 66)⟩,⟨Z1281,Z5497,Z1281,Z1281⟩,⟨Z2015,Z6052,Z2015,Z2015⟩,⟨(R u121 Z2976 121),(R (R Z7064 u11 11) u75 75),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z612 u75 75),Z5005,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1481,(R Z5597 u127 127),Z1481,Z1481⟩,⟨(R Z2240 u75 75),(R (R Z6308 u13 13) u25 25),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3233,(R Z7290 u10 10),Z3233,Z3233⟩⟩,⟨⟨Z968,Z5163,Z968,Z968⟩,⟨(R u96 Z1644 96),Z5713,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),Z6552,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3524,(R (R Z7362 u11 11) u75 75),Z3524,Z3524⟩⟩,⟨⟨Z1131,Z5370,Z1131,Z1131⟩,⟨Z1866,(R Z5815 u127 127),Z1866,Z1866⟩,⟨Z2734,(R Z6837 u25 25),Z2734,Z2734⟩,⟨Z3816,Z7573,Z3816,Z3816⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34111 ok34111)
