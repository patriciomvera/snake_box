import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s15609 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 111061479538708) (lf 2113540) (lf 2113540)) (lf 8389107771) (lf 663585) (lf 92369177608216)) (node (node (lf 46732801155093) (lf 8781325793804024987656) (lf 46732801155093) (lf 46732801155093)) (lf 179226167328839) (lf 138555110105268) (lf 102266124582956)) (node (node (lf 87421577519247) (lf 134148203560980) (lf 87421577519247) (lf 87421577519247)) (lf 5436448841) (lf 3293455) (lf 119860592590926)) (node (lf 7583703081) (lf 16711885013) (lf 3293523) (lf 6420178592157042720796))) (node (node (node (lf 109961364504713) (lf 2818867233) (lf 109961364504713) (lf 109961364504713)) (lf 16980091037) (lf 16174882985) (lf 92369446043676)) (node (node (lf 100066162573463) (lf 1098956382188765198) (lf 100066162573463) (lf 100066162573463)) (lf 1663051) (lf 16712114393) (lf 117659421818926)) (node (node (lf 1319057) (lf 945838390623125526) (lf 1319057) (lf 1319057)) (lf 1728595) (lf 3473693) (lf 131956025983066)) (node (lf 168229171806259) (lf 14967070875) (lf 3375473) (lf 9372062974519473537064))) (node (node (node (lf 112161730035853) (lf 115459526115370) (lf 112161730035853) (lf 112161730035853)) (lf 12819292319) (lf 69826572574767) (lf 94568603549726)) (node (node (lf 1269787) (lf 78068681310222) (lf 1269787) (lf 1269787)) (lf 13758980237) (lf 14020102025498824769596) (lf 138550545711156)) (node (node (lf 163831125229611) (lf 108856349114404) (lf 163831125229611) (lf 163831125229611)) (lf 1098999269854716114) (lf 3195187) (lf 8043465042451602014224)) (node (lf 34638307680295) (lf 14832853205) (lf 3416479) (lf 725162012774154252))) (node (node (node (lf 82209907429036952849072140) (lf 1098993768604794962) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1548465) (lf 16174948529) (lf 95668786282536)) (node (node (lf 15944730714125) (lf 8781541969884674048014) (lf 15944730714125) (lf 15944730714125)) (lf 131405666967751) (lf 2105585) (lf 113263120072776)) (node (node (lf 61026049777679) (lf 130849266090026) (lf 61026049777679) (lf 61026049777679)) (lf 14967038103) (lf 3522881) (lf 6641530511643681980440)) (node (lf 12416622761) (lf 8523604047) (lf 94567664025616) (lf 88520215838734)))) (node (node (node (node (lf 1409392645) (lf 88520752676886) (lf 1409392645) (lf 1409392645)) (lf 4094009373) (lf 1827025) (lf 100065759117336)) (node (node (lf 1237015) (lf 74769609572360) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 17114800311) (lf 117659287601196)) (node (node (lf 8191075032088930599054) (lf 1098993765584617492) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7583965201) (lf 3490065) (lf 139651802185806)) (node (lf 11879702673) (lf 16711884953) (lf 3359067) (lf 7527055294175667142684))) (node (node (node (lf 24740957921293) (lf 115459526115364) (lf 24740957921293) (lf 24740957921293)) (lf 8523341883) (lf 16107765928) (lf 100066027552796)) (node (node (lf 1253401) (lf 7305586271203111387150) (lf 1253401) (lf 1253401)) (lf 181425459019851) (lf 17114833083) (lf 138550143057966)) (node (node (lf 161631296618535) (lf 945838390623158294) (lf 161631296618535) (lf 161631296618535)) (lf 185823505596499) (lf 3440927) (lf 136355548954736)) (node (lf 29140480991253) (lf 14698504347) (lf 3506545) (lf 88520082333708))) (node (node (node (lf 43433863553039) (lf 115459526115378) (lf 43433863553039) (lf 43433863553039)) (lf 17114325151) (lf 140203907735727) (lf 102265185058846)) (node (node (lf 50031738740763) (lf 78068681326606) (lf 50031738740763) (lf 50031738740763)) (lf 1810637) (lf 16980549853) (lf 113261912113206)) (node (node (lf 24741897609229) (lf 1098987168514752548) (lf 24741897609229) (lf 24741897609229)) (lf 12617996333166656897046) (lf 3326259) (lf 7600761199080276983824)) (node (lf 1515577) (lf 16980353237) (lf 3539325) (lf 88520081686540))) (node (node (node (lf 114908697059469) (lf 630578717172793352) (lf 114908697059469) (lf 114908697059469)) (lf 2105529) (lf 68727597867061) (lf 109962437656616)) (node (node (lf 85837127663781805736230924) (lf 9003083042754686468110) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 131406606491791) (lf 3227907) (lf 131954818023496)) (node (node (lf 130853696299150) (lf 1071967769371164722) (lf 130853696299150) (lf 130853696299150)) (lf 5973401685) (lf 3424585) (lf 6420178589958019465240)) (node (lf 16711622809) (lf 14967070927) (lf 102264245534736) (lf 945844441963970574)))) (node (node (node (node (lf 22541666230281) (lf 88521021095962) (lf 22541666230281) (lf 22541666230281)) (lf 12685107373) (lf 1810593) (lf 116558433779736)) (node (node (lf 47832447049751) (lf 639588116256112652) (lf 47832447049751) (lf 47832447049751)) (lf 14027399367) (lf 17047683254) (lf 139649520484396)) (node (node (lf 1318945) (lf 8781343815899115896854) (lf 1318945) (lf 1318945)) (lf 14027448465) (lf 3277079) (lf 136353669906516)) (node (lf 16174686381) (lf 51133398212635) (lf 3375457) (lf 6420241643651337650206))) (node (node (node (lf 9887797121270329483268) (lf 108862456250406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243487) (lf 16174915757) (lf 116558702215196)) (node (node (lf 84628054252200188107210772) (lf 693632410490978318) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 14631420107) (lf 17047716026) (lf 109963242962996)) (node (node (lf 26940786663461) (lf 9003083047152732979222) (lf 26940786663461) (lf 26940786663461)) (lf 14631485651) (lf 3211559) (lf 139654889193596)) (node (lf 93091568025198314593222676) (lf 6241869901) (lf 3449251) (lf 88519813185544))) (node (node (node (lf 113810124972175) (lf 945864784204152902) (lf 113810124972175) (lf 113810124972175)) (lf 499745) (lf 139654017433774) (lf 116558836432926)) (node (node (lf 120409073885339) (lf 1098956382188912654) (lf 120409073885339) (lf 120409073885339)) (lf 61028197556295) (lf 2089199) (lf 109963645616186)) (node (node (lf 1433647) (lf 108856349114406) (lf 1433647) (lf 1433647)) (lf 119311441748119) (lf 3506491) (lf 7895918111459421437968)) (node (lf 8120639543) (lf 16980353181) (lf 3441023) (lf 1071945231396356108))) (node (node (node (lf 114910844559501) (lf 9002650693891923230728) (lf 114910844559501) (lf 114910844559501)) (lf 14295867593) (lf 8389566517) (lf 119858042454056)) (node (node (lf 990895282853224588) (lf 3355738132) (lf 990895282853224588) (lf 990895282853224588)) (lf 8781650092566125297806) (lf 3326211) (lf 113263388508236)) (node (lf 3288719405) (lf 8120901705) (lf 3244363) (lf 7527046284777389129752)) (node (lf 11584834534455804051482) (lf 17114587351) (lf 117657408552976) (lf 1098966829294845966)))) (node (node (node (node (lf 92919001391241) (lf 891801247240732698) (lf 92919001391241) (lf 92919001391241)) (lf 12685058205) (lf 9445732885817342951584) (lf 136349643374616)) (node (node (lf 100615985504407) (lf 76968364245004) (lf 100615985504407) (lf 100615985504407)) (lf 1777865) (lf 13872528070710125068344) (lf 109962840309806)) (node (node (lf 270353) (lf 1071939182068531222) (lf 270353) (lf 270353)) (lf 16174948553) (lf 3522841) (lf 131955757547606)) (node (lf 8855234388183685070992) (lf 14832853203) (lf 3490145) (lf 7822230222052832739358))) (node (node (node (lf 112711552868493) (lf 134151224066086) (lf 112711552868493) (lf 112711552868493)) (lf 12819325103) (lf 16107798700) (lf 136349911810076)) (node (node (lf 119309428007063) (lf 7453178238191565750286) (lf 119309428007063) (lf 119309428007063)) (lf 114912724082829) (lf 2072701) (lf 117659824472116)) (node (node (lf 101166882300040) (lf 8781559990880253329434) (lf 101166882300040) (lf 101166882300040)) (lf 134705007206611) (lf 3244331) (lf 6420151563962208682000)) (node (lf 16376070325) (lf 8389369941) (lf 3187075) (lf 1098966828892192776))) (node (node (node (lf 927837191354318991) (lf 1071967769371164705) (lf 927837191354318991) (lf 927837191354318991)) (lf 1564857) (lf 1974511) (lf 136350046027806)) (node (node (lf 981886983952629915) (lf 891790796242960398) (lf 981886983952629915) (lf 981886983952629915)) (lf 61028197523471) (lf 1056893) (lf 131953878499386)) (node (node (lf 25841409253391) (lf 130849266090022) (lf 25841409253391) (lf 25841409253391)) (lf 122609976631495) (lf 3408193) (lf 6715398548333900709904)) (node (lf 8120639513) (lf 6376087583) (lf 83572547584016) (lf 725164211931660302))) (node (node (node (lf 7674638256168252850312) (lf 1098953083653881864) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1630279) (lf 139104933028021) (lf 139649252048936)) (node (node (lf 86441664234464075638292494) (lf 2818883604) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 5436465229) (lf 3514795) (lf 138552156323916)) (node (lf 3288703017) (lf 14564384969) (lf 3359055) (lf 8043591147639215128600)) (node (lf 104466222637210) (lf 9371950412022486253726) (lf 138548129792016) (lf 10804838420))))) (node (node (node (node (node (lf 872488965) (lf 115459526115348) (lf 872488965) (lf 872488965)) (lf 4094074925) (lf 106390194915959185433296928) (lf 94568200896536)) (node (node (lf 46732801187861) (lf 74769341120520) (lf 46732801187861) (lf 46732801187861)) (lf 13826064583) (lf 136355885252788) (lf 109962706092076)) (node (node (lf 105014032031895) (lf 115454224252948) (lf 105014032031895) (lf 105014032031895)) (lf 7583965261) (lf 3375377) (lf 131955220676686)) (node (lf 7583703057) (lf 14564368537) (lf 3342675) (lf 7526983236581629083676))) (node (node (node (lf 109962438246537) (lf 10804936740) (lf 109962438246537) (lf 109962438246537)) (lf 1564735) (lf 16711753897) (lf 94568469331996)) (node (node (lf 117658348617879) (lf 675618011847245838) (lf 117658348617879) (lf 117658348617879)) (lf 50033081294923) (lf 2040025) (lf 119858445107246)) (node (node (lf 29140078370853) (lf 1071939182068547606) (lf 29140078370853) (lf 29140078370853)) (lf 50033618231379) (lf 3490077) (lf 136354072559706)) (node (lf 1482805) (lf 14698569931) (lf 3441009) (lf 7527055302971760164908))) (node (node (node (lf 1171471) (lf 134151224066090) (lf 1171471) (lf 1171471)) (lf 17114325175) (lf 62129856700463) (lf 95668115193886)) (node (node (lf 32437673631771) (lf 909805195020763150) (lf 32437673631771) (lf 32437673631771)) (lf 1712333) (lf 2072821) (lf 139650057355316)) (node (node (lf 1417261) (lf 134148203560996) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 3227955) (lf 5829873768000938803216)) (node (lf 30239992635415) (lf 14832853197) (lf 3441021) (lf 725164211797442572))) (node (node (node (lf 82209907429036952849072136) (lf 1099009161767583854) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1548449) (lf 16174948529) (lf 98967321215016)) (node (node (lf 85835946946058649289785356) (lf 7748542316153569624078) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 131405666967695) (lf 3162371) (lf 116561655005256)) (node (node (lf 91277957943850287122169870) (lf 1098987168514752554) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14430036119) (lf 3547567) (lf 7526974227183351070744)) (node (lf 12416622745) (lf 6375989279) (lf 95667175669776) (lf 88520215904270)))) (node (node (node (node (lf 2483134469) (lf 88520752709654) (lf 2483134469) (lf 2483134469)) (lf 8389107757) (lf 2105567) (lf 102264782405656)) (node (node (lf 30238650343447) (lf 74770146476040) (lf 30238650343447) (lf 30238650343447)) (lf 12101460473106039095304) (lf 16711868599) (lf 119858310889516)) (node (node (lf 8191210140627843104918) (lf 1099009158747635732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14027448525) (lf 3178773) (lf 117661971955796)) (node (lf 16174686383) (lf 9150562459341049888920) (lf 3391835) (lf 7600842270470639566876))) (node (node (node (lf 42333143965709) (lf 130852689133604) (lf 42333143965709) (lf 42333143965709)) (lf 4228309039) (lf 16644636840) (lf 109961632350236)) (node (node (lf 13745439023113) (lf 7453160223793056235534) (lf 13745439023113) (lf 13745439023113)) (lf 120410416455883) (lf 16980336827) (lf 139649654702126)) (node (node (lf 161631833489447) (lf 1098960780235456534) (lf 161631833489447) (lf 161631833489447)) (lf 120410953392339) (lf 3473695) (lf 138554572243056)) (node (lf 64324987412517) (lf 8191345281055680184474) (lf 3252619) (lf 630578723279699976))) (node (node (node (lf 43433863667727) (lf 130852689133618) (lf 43433863667727) (lf 43433863667727)) (lf 9371806279240076607646) (lf 139654084813006) (lf 109961766567966)) (node (node (lf 1270064576834289691) (lf 891790796242862094) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1679501) (lf 1720445434923434046) (lf 117659958689846)) (node (node (lf 11879686285) (lf 1098993765584617508) (lf 11879686285) (lf 11879686285)) (lf 12617996333166656798742) (lf 3424565) (lf 6346391609265000529936)) (node (lf 3825655861) (lf 14832803997) (lf 3359103) (lf 891801246301208588))) (node (node (node (lf 114908697059465) (lf 630578717978099720) (lf 114908697059465) (lf 114908697059465)) (lf 1450145) (lf 8121131093) (lf 112161460944936)) (node (node (lf 121506572230797) (lf 1071939182068416532) (lf 121506572230797) (lf 121506572230797)) (lf 8781650092566125297862) (lf 3260675) (lf 136352864600136)) (node (node (lf 1071961176731410574) (lf 1099009158747635762) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 5973401673) (lf 3457353) (lf 6641539518842936737816)) (node (lf 1531963) (lf 17114587355) (lf 109960827043856) (lf 1071934784021995534)))) (node (node (node (node (lf 40133852274697) (lf 88521021112346) (lf 40133852274697) (lf 40133852274697)) (lf 12685107357) (lf 1777873) (lf 117657945423896)) (node (node (lf 1252047977422454807) (lf 7305550241306580729868) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 13490512009) (lf 16644751542) (lf 98967723868206)) (node (node (lf 270367) (lf 82465922514966) (lf 270367) (lf 270367)) (lf 14027432137) (lf 3408153) (lf 138552693194836)) (node (lf 11879653521) (lf 50033349713947) (lf 3408225) (lf 7527046288075924013086))) (node (node (node (lf 9887797121271134789636) (lf 115459526115366) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8523341871) (lf 16980222125) (lf 117658213859356)) (node (node (lf 84628054252200188107210760) (lf 693632410759413774) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1679437) (lf 139654889947322) (lf 112162266251316)) (node (node (lf 22542605918217) (lf 1098962979258662938) (lf 22542605918217) (lf 22542605918217)) (lf 1744981) (lf 3309863) (lf 5756068777307456864272)) (node (lf 12617973941) (lf 8389369947) (lf 3473785) (lf 88519813251080))) (node (node (node (lf 95668115996815) (lf 1071965573770756166) (lf 95668115996815) (lf 95668115996815)) (lf 401441) (lf 1657395039200722992) (lf 117658348077086)) (node (node (lf 120409073901723) (lf 78068681359374) (lf 120409073901723) (lf 120409073901723)) (lf 43435743043599) (lf 2089183) (lf 113262180548666)) (node (node (lf 26941189349415) (lf 111055640805414) (lf 26941189349415) (lf 26941189349415)) (lf 14564384967) (lf 3522875) (lf 8043492064049366286352)) (node (lf 3825639465) (lf 6376087639) (lf 3473791) (lf 1098966829160628236))) (node (node (node (lf 114910844559497) (lf 74769206771720) (lf 114910844559497) (lf 114910844559497)) (lf 1671368) (lf 68727329169461) (lf 131952670539816)) (node (node (lf 1302559) (lf 108856349065236) (lf 1302559) (lf 1302559)) (lf 8781650092566125265038) (lf 3350935) (lf 116561923440716)) (node (lf 3288719401) (lf 5973286937) (lf 3293515) (lf 8043555118842196099096)) (node (lf 11584834534455803985946) (lf 14967038111) (lf 119856431841296) (lf 1098956383061966862)))) (node (node (node (node (lf 110511187435657) (lf 891797397272313882) (lf 110511187435657) (lf 110511187435657)) (lf 16980091061) (lf 958501) (lf 138548666662936)) (node (node (lf 118208171548823) (lf 76969169551372) (lf 118208171548823) (lf 118208171548823)) (lf 1646729) (lf 1693423836756377656) (lf 112161863598126)) (node (node (lf 1319071) (lf 82466727837718) (lf 1319071) (lf 1319071)) (lf 14027399313) (lf 3195163) (lf 136353804124246)) (node (lf 32439284441139) (lf 14832853195) (lf 3514795) (lf 7600878300367170224158))) (node (node (node (lf 94568470151309) (lf 3355787297) (lf 94568470151309) (lf 94568470151309)) (lf 12819325087) (lf 16913105068) (lf 138548935098396)) (node (node (lf 972878685320454294) (lf 8781343811501069385742) (lf 972878685320454294) (lf 972878685320454294)) (lf 14832738507) (lf 1711438235534524508) (lf 119858847760436)) (node (node (lf 32438747504683) (lf 2818883620) (lf 32438747504683) (lf 32438747504683)) (lf 16443416787) (lf 3309867) (lf 7526956208386795044880)) (node (lf 16376103093) (lf 6241820701) (lf 3219847) (lf 725157614727577612))) (node (node (node (lf 113261375897743) (lf 1071967772794011722) (lf 113261375897743) (lf 113261375897743)) (lf 1564849) (lf 16175194321) (lf 138549069316126)) (node (node (lf 119859250954395) (lf 909805195020877838) (lf 119859250954395) (lf 119859250954395)) (lf 100949364644900102929432590) (lf 1056889) (lf 136351925076026)) (node (node (lf 61026049810471) (lf 1071965570347876390) (lf 61026049810471) (lf 61026049810471)) (lf 14430134471) (lf 3440961) (lf 7527055287578597376016)) (node (lf 12416639157) (lf 6376054863) (lf 85771570872336) (lf 693632416597884942))) (node (node (node (lf 15944596496389) (lf 675614713446580232) (lf 15944596496389) (lf 15944596496389)) (lf 47834058006599) (lf 136905641074869) (lf 95669054717996)) (node (node (lf 86441664369572614550798358) (lf 130849265991700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5436465225) (lf 3547567) (lf 139651667968076)) (node (lf 3288702993) (lf 16711885015) (lf 3162451) (lf 7600878297068635340824)) (node (lf 1548349) (lf 778333) (lf 139647641436176) (lf 2818842644))))) (node (node (node (node (node (lf 1409359877) (lf 725164212468531222) (lf 1409359877) (lf 1409359877)) (lf 4094074909) (lf 1827037) (lf 95667712540696)) (node (node (lf 10182836931263069331460) (lf 74770146426888) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 14362935495) (lf 138554908508340) (lf 112161729380396)) (node (node (lf 122606218076311) (lf 130849266090004) (lf 122606218076311) (lf 122606218076311)) (lf 7583965257) (lf 3440913) (lf 136353267253326)) (node (lf 11879702701) (lf 16711885001) (lf 3359063) (lf 7600770212876601507868))) (node (node (node (lf 109962438312073) (lf 108862456250404) (lf 109962438312073) (lf 109962438312073)) (lf 4228341815) (lf 16644964552) (lf 95667980976156)) (node (node (lf 117659959230615) (lf 675618011981463566) (lf 117659959230615) (lf 117659959230615)) (lf 181424653697099) (lf 2039993) (lf 131953073193006)) (node (node (lf 3557105701) (lf 1098960780235423766) (lf 3557105701) (lf 3557105701)) (lf 185823237144659) (lf 3359007) (lf 138553095848026)) (node (lf 31339638579237) (lf 120410684874907) (lf 3457393) (lf 7600878309163263246382))) (node (node (node (lf 25840603766799) (lf 108862456250418) (lf 25840603766799) (lf 25840603766799)) (lf 12819226783) (lf 69826438094895) (lf 98966650126366)) (node (node (lf 50029859676187) (lf 1071934784022020110) (lf 50029859676187) (lf 50029859676187)) (lf 14027432077) (lf 16980549821) (lf 109963377180726)) (node (node (lf 26941055131685) (lf 115454224252964) (lf 26941055131685) (lf 26941055131685)) (lf 47834326425623) (lf 3277107) (lf 6420169578360718196752)) (node (lf 12416639127) (lf 14832853149) (lf 3473789) (lf 88520081571852))) (node (node (node (lf 82209907429036952849055752) (lf 630578715964833800) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1515697) (lf 2007157) (lf 100066832859176)) (node (node (lf 85837127663781805736280084) (lf 8781559984283183562766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 131405532717255) (lf 3195139) (lf 117661166649416)) (node (node (lf 104465417232526) (lf 909835981346619442) (lf 104465417232526) (lf 104465417232526)) (lf 8191327264458147414166) (lf 3211591) (lf 7895909108658213191704)) (node (lf 16711622837) (lf 8523603999) (lf 98965710602256) (lf 78073983025166)))) (node (node (node (node (lf 2483200005) (lf 909815645481811990) (lf 2483200005) (lf 2483200005)) (lf 8389107741) (lf 1826977) (lf 109961363914776)) (node (node (lf 47830836387863) (lf 1098953083654127624) (lf 47830836387863) (lf 47830836387863)) (lf 1646791) (lf 17114521783) (lf 131952938975276)) (node (node (lf 8191210140627843104910) (lf 693636808537489430) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14027448521) (lf 3293461) (lf 119860995244116)) (node (lf 11879686313) (lf 1794139) (lf 3440987) (lf 7379508363183486566428))) (node (node (node (lf 42334217707533) (lf 10804871206) (lf 42334217707533) (lf 42334217707533)) (lf 4228309023) (lf 16980517069) (lf 112160655638556)) (node (node (lf 31337759301653) (lf 8781325797102559870990) (lf 31337759301653) (lf 31337759301653)) (lf 13826097355) (lf 17114554555) (lf 100067638165556)) (node (node (lf 161631833538599) (lf 1071939182068645910) (lf 161631833538599) (lf 161631833538599)) (lf 14363033811) (lf 3490079) (lf 139654083887216)) (node (lf 64324987412501) (lf 1810525) (lf 3408249) (lf 725157614459142152))) (node (node (node (lf 1216014783430770703) (lf 134151224066098) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 516157) (lf 139654084812974) (lf 112160789856286)) (node (node (lf 102815008792731) (lf 909805195020779534) (lf 102815008792731) (lf 102815008792731)) (lf 14832738445) (lf 1720445434923302974) (lf 131953610063926)) (node (node (lf 12684992653) (lf 1099009158747635748) (lf 12684992653) (lf 12684992653)) (lf 119311441748167) (lf 3359035) (lf 7526983229984559317008)) (node (lf 3825655849) (lf 16980353229) (lf 3383707) (lf 909815644810723340))) (node (node (node (lf 114910844559503) (lf 5534662808028219293704) (lf 114910844559503) (lf 114910844559503)) (lf 2105521) (lf 8121131061) (lf 113260972589096)) (node (node (lf 990879889489084556) (lf 1098962979258581012) (lf 990879889489084556) (lf 990879889489084556)) (lf 8191291231262545068174) (lf 3293443) (lf 138551887888456)) (node (node (lf 130854635823246) (lf 9002920943954426413126) (lf 130854635823246) (lf 130854635823246)) (lf 8120901719) (lf 3539273) (lf 7600770210677578252312)) (node (lf 33539064487979) (lf 14967070879) (lf 112159850332176) (lf 1071945231530573838)))) (node (node (node (node (lf 40134926016521) (lf 88521021145114) (lf 40134926016521) (lf 40134926016521)) (lf 16980091067) (lf 1777825) (lf 119856968712216)) (node (node (lf 1252047979033067543) (lf 8781289767206029213708) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1712329) (lf 17047404726) (lf 100067235512366)) (node (node (lf 270365) (lf 82466190950422) (lf 270365) (lf 270365)) (lf 16174948557) (lf 3424537) (lf 139652204838996)) (node (lf 16174686377) (lf 12765570287955625000986) (lf 3440993) (lf 7600833264370896437278))) (node (node (node (lf 95118293082253) (lf 130849265991713) (lf 95118293082253) (lf 95118293082253)) (lf 8523341855) (lf 16913400012) (lf 119857237147676)) (node (node (lf 84628054252200188107194376) (lf 693632411296284686) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12249052440094493458444) (lf 16913219770) (lf 113261777895476)) (node (node (lf 11879653513) (lf 84665214222362) (lf 11879653513) (lf 11879653513)) (lf 64327135158293) (lf 3326247) (lf 5829855753602429288464)) (node (lf 134153036562613) (lf 6241869853) (lf 3506553) (lf 909815644542287880))) (node (node (node (lf 113260302041231) (lf 1098987171535028294) (lf 113260302041231) (lf 113260302041231)) (lf 96718788214909369626001440) (lf 13577380161132323012656) (lf 119857371365406)) (node (node (lf 102265185861787) (lf 1071934784022069262) (lf 102265185861787) (lf 102265185861787)) (lf 52232104534031) (lf 2089151) (lf 116560715481146)) (node (node (lf 26941189349391) (lf 115454224187430) (lf 26941189349391) (lf 26941189349391)) (lf 119311441649815) (lf 3350935) (lf 6420241635954756255760)) (node (lf 3825639449) (lf 6376087631) (lf 3506559) (lf 88520215658510))) (node (node (node (lf 7674566190327676371080) (lf 74769340989448) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1736904) (lf 7852433461) (lf 136350717116456)) (node (node (lf 17044242358287) (lf 115454224138260) (lf 17044242358287) (lf 17044242358287)) (lf 8781650092016033906830) (lf 3449251) (lf 119860458373196)) (node (lf 3288719377) (lf 8120901657) (lf 3342667) (lf 7600842268271616311320)) (node (lf 12685107355) (lf 17114587343) (lf 131951059927056) (lf 88520752545812)))) (node (node (node (node (lf 110512261243017) (lf 1071945232335880218) (lf 110512261243017) (lf 110512261243017)) (lf 12684992669) (lf 16712081609) (lf 139648178307096)) (node (node (lf 118209782161559) (lf 78068681179150) (lf 118209782161559) (lf 118209782161559)) (lf 14027399305) (lf 13872528070710125068344) (lf 113261375242286)) (node (node (lf 1319069) (lf 891795194289373206) (lf 1319069) (lf 1319069)) (lf 16174948497) (lf 3277083) (lf 138552827412566)) (node (lf 168228903354419) (lf 14967070931) (lf 3539297) (lf 7600977379558972555294))) (node (node (node (lf 112160656195725) (lf 10804936746) (lf 112160656195725) (lf 112160656195725)) (lf 17114325179) (lf 1957999) (lf 139648446742556)) (node (node (lf 7969822190145161576584) (lf 78067876003854) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1679563) (lf 1711438235534524476) (lf 131953475846196)) (node (node (lf 163830319906859) (lf 111055640772644) (lf 163830319906859) (lf 163830319906859)) (lf 16443449557) (lf 3326251) (lf 7600743184681767469072)) (node (lf 1499191) (lf 8389369933) (lf 3375485) (lf 88520081440780))) (node (node (node (lf 1187857) (lf 1098989370558283850) (lf 1187857) (lf 1187857)) (lf 1564833) (lf 16175194321) (lf 139648580960286)) (node (node (lf 119859250970779) (lf 1071934784022134798) (lf 119859250970779) (lf 119859250970779)) (lf 131405666967755) (lf 1056881) (lf 138550948364346)) (node (node (lf 34637770743823) (lf 1071967769371164710) (lf 34637770743823) (lf 34637770743823)) (lf 14430134423) (lf 3473729) (lf 7600977371862391160848)) (node (lf 12416639145) (lf 8523604055) (lf 86871082516496) (lf 78073982910478))) (node (node (node (lf 29139004497941) (lf 7305586267904576503816) (lf 29139004497941) (lf 29139004497941)) (lf 1468220762757857351) (lf 139104664330421) (lf 98967589650476)) (node (node (lf 86441664369572614550798350) (lf 3355787284) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7583965263) (lf 3178765) (lf 116562057658446)) (node (lf 7583703085) (lf 14564384921) (lf 3227987) (lf 7896134288639582126104)) (node (lf 4094124085) (lf 778321) (lf 85772107743256) (lf 10804936724))))) (node (node (node (node (node (lf 2483101701) (lf 88520752660502) (lf 2483101701) (lf 2483101701)) (lf 8389107765) (lf 1827033) (lf 98966247473176)) (node (node (lf 10182981059645553156100) (lf 1098953083654012936) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 14362984647) (lf 17114800343) (lf 113261241024556)) (node (node (lf 105014032031887) (lf 1098987168514752532) (lf 105014032031887) (lf 105014032031887)) (lf 5436416017) (lf 3457297) (lf 138552290541646)) (node (lf 11879702697) (lf 14564270233) (lf 3424599) (lf 7895918118056491204636))) (node (node (node (lf 1155085) (lf 111061479538724) (lf 1155085) (lf 1155085)) (lf 4228341791) (lf 16644964520) (lf 98966515908636)) (node (node (lf 117659959279767) (lf 675618012249899022) (lf 117659959279767) (lf 117659959279767)) (lf 181425459003467) (lf 17114833115) (lf 136351119769646)) (node (node (lf 30239724216359) (lf 82466727870486) (lf 30239724216359) (lf 30239724216359)) (lf 185823505580115) (lf 3408159) (lf 139652607492186)) (node (lf 33538661834789) (lf 14698569883) (lf 3482023) (lf 7896134305132256542774))) (node (node (node (lf 43432789811215) (lf 111061479538738) (lf 43432789811215) (lf 43432789811215)) (lf 17114325167) (lf 140203907735759) (lf 100066161770526)) (node (node (lf 50031738724379) (lf 1098956382188896270) (lf 50031738724379) (lf 50031738724379)) (lf 14027432077) (lf 2072765) (lf 112162400469046)) (node (node (lf 33538124898341) (lf 909835981346619428) (lf 33538124898341) (lf 33538124898341)) (lf 52232641372183) (lf 3309875) (lf 6641530507245635469328)) (node (lf 104465954168982) (lf 14832804045) (lf 3506557) (lf 88520081621004))) (node (node (node (lf 79724190736521) (lf 630578717038575624) (lf 79724190736521) (lf 79724190736521)) (lf 1515681) (lf 68727597867093) (lf 102265856147496)) (node (node (lf 85837127663781805736280076) (lf 8781596013080202592270) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 113813078204559) (lf 3219847) (lf 119860189937736)) (node (node (lf 130854635831471) (lf 1071965570347876402) (lf 130854635831471) (lf 130854635831471)) (lf 1777753) (lf 3342663) (lf 8043483061248158040088)) (node (lf 12416524441) (lf 14967070935) (lf 100065222246416) (lf 891801246435426318)))) (node (node (node (node (lf 1122313) (lf 1098966829831716886) (lf 1122313) (lf 1122313)) (lf 12685107381) (lf 1810641) (lf 113259898847256)) (node (node (lf 47832447000599) (lf 639588115316588556) (lf 47832447000599) (lf 47832447000599)) (lf 13490512009) (lf 17047683286) (lf 136350985551916)) (node (node (lf 8191210140627843072142) (lf 693636808805924886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16174948559) (lf 3211543) (lf 131955623329876)) (node (lf 11879686289) (lf 51133398278171) (lf 3318163) (lf 7822230220953321111580))) (node (node (node (lf 42334217805837) (lf 10804936742) (lf 42334217805837) (lf 42334217805837)) (lf 8523341879) (lf 16980517037) (lf 113260167282716)) (node (node (lf 48929945346069) (lf 693632410356760590) (lf 48929945346069) (lf 48929945346069)) (lf 14631403723) (lf 17047716058) (lf 102266661453876)) (node (node (lf 1384489) (lf 1098960780235522070) (lf 1384489) (lf 1384489)) (lf 14631469267) (lf 3522847) (lf 138555109113976)) (node (lf 64324987297813) (lf 6241869909) (lf 3424633) (lf 88519813005320))) (node (node (node (lf 96217938927759) (lf 909835987185123398) (lf 96217938927759) (lf 96217938927759)) (lf 516129) (lf 131957436039342) (lf 113260301500446)) (node (node (lf 120407194837147) (lf 1071934784022036494) (lf 120407194837147) (lf 120407194837147)) (lf 1695823) (lf 14093889002892771967038) (lf 138550679928886)) (node (node (lf 103365905588364) (lf 3355787302) (lf 103365905588364) (lf 103365905588364)) (lf 14564384979) (lf 3391803) (lf 7600770206279531741200)) (node (lf 3825655833) (lf 14832738461) (lf 3408255) (lf 945844441829752844))) (node (node (node (lf 114908697043081) (lf 639585916293333000) (lf 114908697043081) (lf 114908697043081)) (lf 9445588753034933305504) (lf 66528305913909) (lf 117659019165736)) (node (node (lf 990895282853224602) (lf 2550431764) (lf 990895282853224602) (lf 990895282853224602)) (lf 8781587041621250719886) (lf 3318163) (lf 139651399532616)) (node (lf 1450033) (lf 8120901717) (lf 3162443) (lf 7895918115857467949080)) (node (lf 32439015923739) (lf 14967038159) (lf 113259361976336) (lf 1071934785297694734)))) (node (node (node (node (lf 40134926082057) (lf 88521021210650) (lf 40134926082057) (lf 40134926082057)) (lf 12685058221) (lf 1712289) (lf 131951596797976)) (node (node (lf 1252047979033116695) (lf 9002650696090946486284) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 14027399305) (lf 1693423836756607064) (lf 102266258800686)) (node (node (lf 270361) (lf 82466727821334) (lf 270361) (lf 270361)) (lf 14027432081) (lf 3490073) (lf 119861129461846)) (node (lf 16174686353) (lf 12765570287955624935450) (lf 3473761) (lf 6715398556030482104350))) (node (node (node (lf 112710479126669) (lf 130852689133606) (lf 112710479126669) (lf 112710479126669)) (lf 12819325111) (lf 16913399980) (lf 131951865233436)) (node (node (lf 119307280507017) (lf 7305604285601620901902) (lf 119307280507017) (lf 119307280507017)) (lf 14027432139) (lf 17047437498) (lf 116560312827956)) (node (node (lf 12416524425) (lf 84665751126042) (lf 12416524425) (lf 12416524425)) (lf 134704738771155) (lf 3195179) (lf 6346364587667236257808)) (node (lf 134153036562613) (lf 6241820749) (lf 3539321) (lf 945844441561317384))) (node (node (node (lf 113261375783055) (lf 945866983227408458) (lf 113261375783055) (lf 113261375783055)) (lf 1564861) (lf 1657395039200477232) (lf 131951999451166)) (node (node (lf 119857371906203) (lf 1098956382188945422) (lf 119857371906203) (lf 119857371906203)) (lf 61028197556239) (lf 1056895) (lf 117660227125306)) (node (node (lf 26941189316623) (lf 134148203560998) (lf 26941189316623) (lf 26941189316623)) (lf 14564384919) (lf 3375425) (lf 7600833256674315042832)) (node (lf 8120639541) (lf 8523604059) (lf 3539327) (lf 725162012908371982))) (node (node (node (lf 7674638256168252850316) (lf 74770146295816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1736908) (lf 139104933028053) (lf 138549740404776)) (node (node (lf 86440483642843358226989070) (lf 130849265975316) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1712209) (lf 3482023) (lf 136353133035596)) (node (lf 7583703087) (lf 14564384981) (lf 3457357) (lf 7822230218754297856024)) (node (lf 12819325083) (lf 17114587295) (lf 136349106503696) (lf 10804822036)))) (node (node (node (node (lf 92369178460297) (lf 1098966830100152346) (lf 92369178460297) (lf 92369178460297)) (lf 16980091053) (lf 16712081577) (lf 86871887822876)) (node (node (lf 118209782210711) (lf 1071934784021889038) (lf 118209782210711) (lf 118209782210711)) (lf 14564270217) (lf 2040053) (lf 116559910174766)) (node (node (lf 1319065) (lf 909809593067290646) (lf 1319065) (lf 1319065)) (lf 8855378520966094717072) (lf 3391773) (lf 139652339056726)) (node (lf 168229171789875) (lf 14967070923) (lf 3285391) (lf 7896134291938117009438))) (node (node (node (lf 112161729937549) (lf 108862456250410) (lf 112161729937549) (lf 112161729937549)) (lf 12819292335) (lf 69826572574799) (lf 92369580261406)) (node (node (lf 972878685320454280) (lf 78068144439310) (lf 972878685320454280) (lf 972878685320454280)) (lf 13758980237) (lf 1711438235534327868) (lf 136351522422836)) (node (node (lf 163831125213227) (lf 130849265991716) (lf 163831125213227) (lf 163831125213227)) (lf 16443482325) (lf 3457327) (lf 7895891089861657165840)) (node (lf 31339772796967) (lf 8389369885) (lf 3391869) (lf 76974471151628))) (node (node (node (lf 9346855575561) (lf 1071972170840522834) (lf 9346855575561) (lf 9346855575561)) (lf 1548473) (lf 1974481) (lf 94569274638376)) (node (node (lf 1286173) (lf 1098956382189010958) (lf 1286173) (lf 1286173)) (lf 114912858300559) (lf 2105593) (lf 139650460008506)) (node (node (lf 61026049810447) (lf 1098989367538040870) (lf 61026049810447) (lf 61026049810447)) (lf 14967038151) (lf 3506497) (lf 6346382606463792283672)) (node (lf 12416639129) (lf 6376054815) (lf 92368640737296) (lf 88520215805966))) (node (node (node (lf 46731190542357) (lf 7453160220494521352200) (lf 46731190542357) (lf 46731190542357)) (lf 179226167279687) (lf 138555110105300) (lf 100067101294636)) (node (node (lf 86441664369572614550765582) (lf 130849266024468) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5436465169) (lf 3244303) (lf 117661569302606)) (node (lf 3288670225) (lf 14564368585) (lf 3277139) (lf 6346391615862070296604)) (node (lf 4094124077) (lf 778273) (lf 86871619387416) (lf 108862456250388))))))
set_option maxRecDepth 524288 in
private def p15609 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x90404f89e587e6043a3bec18d042206ea3b7c1210236047c3be873f008e1dba4f1c3f3021127861f7826e93bf134424749dd843a03ba4edc35d0659156611281cb0ab127661df802f13af039c29784be93ab075c234849893a70e240f480be93a30de41c380a481770e2405d49cf933202fa4dac29908550b2e1658272889f116422782470895113e22c844e8b9b0f0c1e3832e84d309a42e640eb84d203aa1a6c269069907de13481f6935709a44da441984d226aa137c269083106ee134826e837306ec12f81b8938f18c438680c70da9270e05b89c687330e640d0498d938611523c3c3e5046a26323b2c78701161d922cfc1bd0686167a4e6c5cb099d146e1d380d687270e4c28d49cb86560eaa1cec047008a0e724e4c4af01a612c24e3c0670041146e07a80cb0a36025a280c501009925be07d84fb080515ce165814e873b0e7415245338d5610fc35244e18b7e157a26fc96f0a12265a136c5730a7504ae299812a84d3137c2708427084a0a6c13682690271271600184ec938716942e949c185820ab24dfc245021926f600e81e7017d26ee16882a493730fd417549b7874e0cc24d9c3a7096d26c623e84b4933f0e0c05d454589ea12621cec99f0ae90e662a284ea869b0cbc196834d07320e7420c40eb81ae047407584188ae315c415445018a0214ea4d7c57f0649267e277813c933714b412a499589ea17423bac52d0aa11da614682848b9b09d41398377078e1062002c0ab000a025604a84f309d517062768547033907de0fa81f704dd16c611080f08b4f16b42df84c08b3b017c018457d872615f42ce459f866a06b4298428f851e00822cec3930651038e08a80e28b370c1c4dc4597876a267a2cac7690ee9127626d849c8b1f13644d7456389b626522aac4dd1335126e26d849a892f136c24b40e7822a039a072c11501c9133626b84cc8997135c265449989b6126225ec4d90979019608c806480c30464030445389ba114a22bc4dd08ad02c608b80b08167045c05944c189b2130225dc4d9097512fe26c84be8aa7158c2a9452d8b3614b2278c55509e115262aa85488a1b163c28645778b4e15da29fc5a70a7d161e2d885868ad316c42b4458b8b82162a2a7c5c10a9d16262e685888a3b167c28e44038b3a100a2c9c597080516462ca84028abf164c201455d8b22100a12ac55f04a9138e2ae82548003138c00044f189e20002272c4e5000103e608980f881f7044c07d40fd822603f207bc11301ed018e08c806281ff044c07f49ad87e626ca4b8c3e912e1269e09089b08b53047c2d449a5840e269a4cbc119134925be26e89968f4307844c94075824201d203cc12100f101de090807681db0474076410f8236043a085c11b02151d7626e896e817f047c05f40bb823e02ea084c11b0211043608d810c8eb704844db45bb823e26b22b0c25508061e842b045578aae095217ac2550ac61582177c16102be25420b6c2f508120bba0b4c16904b605b2275c4eb000114062c7850089d313a4000412d825a14ce27685328acb00040a0853909d10a0614080010aca16ec272456d8eb61d74025874c8a3315b428c49b9802605ec01480b4936f0c740cb807892e30c2c4b849b586260f0c20c445589ba11524d9c11f0136043a4d8c31b00ed03c608e80f0935f083425f49ad813a077c2d449ab86f20fbc18684189353107420f80228a0f100c28380fe81d30454104802901d1269e26c83b908e613022d4c37d017514d629a812a8adb158c2b645098b52166c28449a583060c24030449d822e07641ba80b1133a1272297c5c70a47166c29144fb89f614ba2c2c58508ad268e146828293430a3413a4991857a0aba28ac5b10a29156e2ad82548a0b264412a40b5822e02d403285150b6214124cfc115018a0f6428f80e6933b16d428bc59b0a2d266e0bb8456932b11a44ca45078a4a164227bc4f70a0d16862d085258b9a1492298c3250a6206724ccc29b04e5169627b85a48ad716cc2d3856a8b4715a42d885a2932f060c1848456932b081c26045bf8b8216fa2dcc3290aff00042bf859f09d514d629a85b904fd139e0e184e69327063409c499189ea156a4c7c21901df0474077498d880613342e585908b3309542cc855a93170cb41d547698092011c3b4498986fe0d02205c40b081a09ba4b8c2ab05d91dd63b680450ee915662ac82548f4313ec2ce45af89ae136c3d04599893613d627a85ae8a3f100c28f85c10b25038e4b880e289f313e42cc8402880f101c176498784aa133c2ab85cb8b9a172a4c2c2ab0755146e28d850f8b76143a2a5c5b10a95260e10b81b492e3148c12a84f90abd0afe15f803c8b570a944b8813e817b047c05e457d854e15c62b8857c89ff16ac27f454d8b9a15324c0c49f092525fe2688494899f135c267497d8b82147a4bdc4dd08aa161612a85a50b4e15722bcc5cd0b0914f62d085118b9a15e2279c59f0a2113be279853c89db000427784ec92f314d414085b989e6159a273c4e7025915c62d585708a1716e42854977833e14c419345818b1e16022a0c329034214c62c0858f0a8d139e29884e70a8206824bac1ab033d13f62dc84fc8a8b167c2a24973800215c42d584e88ae715cc15449718a7615ce2c785728a7316ac29c453782b625c409685370b7614c24b8c15b028125be182818108a9) (q (ReplayFast.packedGroup 6 0x253c19c83f507d60cec4aa83270b061524513819c87eb0aec4ab882d06790ce61e0837707ce09ba15dc087105a0aec19c83e707e90ce619c82bb010e20b41fac275135609da19cc08707d6290c4ab4337861a0c3c21242bb92ae0aec23f8483043606cc0ed849312ae0aec241847f043606cc1bc8a56857712844ab408791f2255c50480870a1a151c49d89fd129d021e49d800d129e06a423d8333010e255c23d893b129e06a419b833901be0aec41683f508fa083c257823d03f2035c1fb8273052a0cf21fac3f509e6255a19cc9b10d5d0cde06f833703d6031c242433792ae11ec49d894f11f206a435d847d05760ccc41689b1095e07ac1078977036625540f18a5903c20ce419b861507e227dc338826f1112005c3738319086911ee15d827687eb0aec13b82bb12ae253c49d847b07ea15ec35943f592ae11ec23b8a1d11f20aec157895312ae20b44a7893b03521aec15186b5061a12bc1fa833c943b0aec13940b9862a0c4c21240b7816e02e449ac42b079f10940ca81388577255c15d83cf1485173618a8a1c879f29741e744b9929e15ec49d43cf89720f3c15d8957105a24d436e84d30b9a09bc2508481092625461078a328b9b1c74189830b0a021bb42e68706926b07ac25a45cd84f62542285c4810926086451944b9897212d425c84af047a142c25c84af0576255c4c08957038a122452f84808a170aec4ab850b09022944249450b893e255a242c0db12690f3e1e382c885770acc28583cf078e17341e684850576254a242c95708fe12140f289550686287c52fc20f0365287e06d857d1269142e4a7893b0a1615ee0d488f88a17253c52f8a1f12aa0d0c4ab893b04ea23e4199800d064a15ec2c1850b0a92021c0cf80df03d6036c49a80c713621aea50fca1f12ad297e416831306f209bc1f884af14bb130c4abc93b0836255a52dc3f1096d29660ed81e509250b26164827694af07840f2842a92c305640b08960938f08b44e3447589ba11d23c3c4d70f0d161617e858494ab078c0da44e782b2139a529c21103f127be26184ae89d70b9426889ef08a209741358164812f070c1a284eb0b72025c1cc4a5183b6071a527c4c30875293622c842489e7130c240409789e6032404b4a4b825e10a2524c49f08fd28260f58a08948f0eac1c9439983860e62522c5790695032e07a80cb09d5133e26780ff0baf13ec2eb4a43893e123a29bc1ef038614da096c1c3025925260d68948834307ac0d045c183861702520c1ad033915ae24d856b05150b3616382cc85830ea4160451d87520aba065c51d019528fe1d584b6947b08ec0854a3b8f0228e64ce80b28b13162425f4a37835606a448045898b7a16241cb414185b2057c07a8140946b0ea41584a3383b606ca518c1bd0a830e342a04a2f831206ea205c1bb081610541b242cd859a09ba516c11d024200ea515c20f0369278614e802291bf08dc0dd48b9842603ba45bc2b11416278244ec8b911760b4445b414d913a22840d488de829705340a581ba913b06ac0d7889c93df0b9415889ef055928a61e083c7055d0ae616e82b905590d8e1b18284944f06f424a4a25837a124a506c4a3091d273e0a88450935f0d144d7457f8afe0c9a4e3c117141911d608c84748b33045c2cc484d8706273a3c3c1130f0d15660fe85588b370dcc2cd459d8616271a2c2c177109910f621e85848007000c2ce49d9841627623c0c3750f0127e61df89f893e70dd44f9458f877e163a4b4c24912d102ee0f480ba937b0e1c4de49c7861a09ca4c8c25b04ca071a431c18502c921760bb8454909b110c22a4839830e20ae11f8164904f099413081b290230adc139830d05591e060ec849a8b0b046c08e826b04ba010c0b0816b0f010e4e504839288eb060c184858488d7142c0004393872611ac20d8991104d11ae1c9899110b90e4e25b84d11022105420682670242046c08e8263082e1044135825d054220ac0b381b5140a014c17882870686121c1ad8341138e11ac421884d1072203c3f8886103de070c1c9446b88d611d435f482b854212dc2688811023a105c4dc8863083620ac512882490c7105c15084b709a226e4408811d10c62154512c2d10e021b4c063862e9023046c08e80d91412204440f45538aa61722511c1c70929204620d8810944314bc0734a1f86760cba160c2c1055d287624f842494370544029459983b20dd42cc4a198b7e12fa4c6c98d099d285e2d38498942b119424c4a138b2228462c38348941f13dc2714a0d8116073c4cd80fe8b630f144ee433f879216c2012c02500f10cf619e833f04dd1406142830d050d085e10b81b2828314040a04a0b855e0c2c1584a09898612d2503c3e9055d1dd611381f30eea03f2502c11b023e0d8c0514a0389a2112a500c11b023e1db4047879e93ff04bc21542e78242046c173805493fb06a40cf49fb838620c228ac5150ab527e610684c093970b3c02a475187820f9c4e5429385260a0a39fc75101161cfa140c2d3050127de012801f06f20c6c13749f583060c2422a49f383b212624b4c3f7021d259e26184b092cb0c6c21448d991b2259c16b82d912c9259e4b482d312cd236e12483f70219236646e88d905a2236a4f8c37906ee09d24f7c283050e27a61f389e8937f0fcc4df49ed8666120a4f5c3a3066127a61bc89aa93cf) (ReplayFast.packedGroup 6 0x474090800b057e002408f8059019600cc070828f029e0e7402f80f5102604f409640e18006099c12e81c7000221144fd812a8197000c21e407b84d609740b3800304ce071c00087d91026205c09e81c300f500ce131811d0242002c15f825d03f20e4c15589a300650166131825d03f20e4c1c68009019500ce019819d103203843ff400b91960cec13b827505660a24005835b0ed1002e131825d03f20e4c1c6800909e2159c2ba800b068609fc153884e8017000c133825d038e1034090811b082e09ac4bf816705d60164005843d8fc21fb219dc26304ba07e41c9800304ce071c20681210236105c135875112fe059c3b482eb00b2000c00484ed0a8e099c12e81c700020cec3a8800b0fbe1f543f187f103862902005c7a5081a105c1788001023e1e6c3b78091011a1dea004c1b7087a002400587f6887b1f1400687bc874b10f41d2802b005e1cda1d2c121023a047c21e875f005a1cca1cec3a5073910f608e811f0ec6048408f877100521cea1d2c121023604741d2878300521d321d2c12102360474017802d0e850e76090811b023a1e4c3bf802b0e9505060258564827b20540ad881c8197000c06587ba806700043e487c30f8e1f443dd87cb03de0502000c003087a203c00082b30ae6293a000c003073a1f0429880010292202a000c003027a2014001839d0f8213bc00084fd006603843fa413d800604f41d2880c8a63000c40344ef800600243fa439d800604f44068121023a0afa09ec573145a04f429880030fae15cc4058121023609ac12e880902ca05643aa839d0f2104f629880031016048408d853507260e34153857509de286c09e45358242046c0f589cb0b5514c600187c11016052440343a5823604741d480d687470e941d1443d8006106c403441189a2273a1d1c11b023a035a02fc121107a208c3d9882f02b2017a001c00306c70e4c08d811d04c6097414dc0d703f1017e02f81490ea901ee090811b0eb100c6090811b023a1d5c2b680310f4600a43c44031808a01243ce4007871a0a9c15482cf0ead000e03d894f00f60ea400388470ae620f40038823082a048408e841100761f24005814900060acc13b843b09860d02001c38d000e048408d82a70ade15d427e84ef006204f40a88053071a0a9c2ba84ef027a15bc27e81210236047c3f18003073a1ecc0248793051e25c43ca407b8242047403d88cb057e001c3e4883d05360524411429b800e1f24131826b029e001c40b811d0ffa038431141b78ae628b20b5c26304ba0e8c1c9894f03f104ae3f38831081a048408d841704d60974429816b05e605843ac4007800e01ee08d811f06ba028a003c00702561e5c430400780f60a6c0db811b023e028405181bd06861fe429a81a10f5e001c3fb41a18b7213b41c6854703420e4a14dc43d0236047c051812b103e046c131825d023e0d0c0fc884301420e4c0f78a308257046c08f8363014206f421e883305361edc4148007026604aa21ec11b023e02840518343037a14c21b1c11b023e028408d826304ba047c05181f9091a259a0cec83110a61034090811d082e09ac12e87e705e605ac0b0843d0e8a011c3c5407b8236047c0508a050ffe01ec1b182670236098c08f80a3091606cc41281a913da06722a0c38d01ad14c608d811d01aa035c0f58540833b046c08f80a1014606f41a1853080f71054208834100f626843ff407b80f606740d68a0510a90a361c9838d0b7106761b18415081a048408d8417023e06dc42a80a1014606f41a1819d0a8e1604194838d01d60a3c3e989c50f7106de08d811f0142167c051407b84c6099c0db8411082a0d041b1811d023e0a3440f81ad066a1e3c3bb807b04c609740fc8393071a15fa146c363051a06b442a8411082a0d044d0428d84c6099c0db8411082a0d04090811d023e1e6419a8855051e1ee43b587610e8e004c146878c8ed71034090811b023a104408f807f01c21dac3e980c5057e0eac3bc4799823604743c78799018a030c4bb436386c621423cbc41b10510d8e14683628a6b048408f801f004204bc14485348537048408f829b00411d5e090811b0eae1e5c3da802f0e96012c3aa47b58242046c08e874500961d0a3cbc11b023a00b4023802b0efd1d5e3ab802b0f2d1d5e090811d0eae00bc3a447a78f6a02ac400476f881a105c176811b0f4a1dbc3d3808b0f3d1e963d2884f11be214a3d2c2d305b2216a3cbc11b023a1e2c02287848eb31e943ac80470f2d232e206826308220974465494f8236047428d47e18fc21f7c3f187d90a6e1f5a2b9c121023a098c135814f0ae600f249dc0f50f37046c500879a91f30a6c16548df85a20b5c3f3426d84da04f2466c139085115ce13582630ae5232e0fc8a4681971f1c3e487c10f8607bc0654889919a233c16888ca8b9b0ddc1e4826e8b87096412b81b2887f0f8426b8183087e261a200c0a502150ffe15183b10abe162c1cb428b84f60a2a129c27b05b5093e2008253049e0ffc21f898c8b071164214457b843a053a2a5c23f145d15260c7814e8363170c2a581b08a8b084c0fc450d8a8a170a1fac31d07e912e610c81b289430b0c1394485846203f223ec1db11bd11ee0fe81d30aad0fd60cb8076864f08fc0c581ba810f255c04382950b9a09ca15dc1bd1301021e15d83330972021c1c68957105a))) (q (q (ReplayFast.packedGroup 6 0x3fa175c6050022178a173c8bd08362342172c04911110b862ef801f0cda180433280a10c7e0154045804710d90b362ef80130cd10b26370831b0bdd005600a860c857f004400b85ea857b0fc4257408f8cc2048c33d408d811a1b2c0458652811b02340478646857318ac319827b0c5d0ade040807d0c610ad630081270c090aa607d85d709990a9e26e81810aad0a961ef83e50e3d0a3e23781d709310a360e1869485030a54005427f904e170c0b3427d830e0592137c37b149909ae253843484d3025c142828307de0b8400541f7865a0f9c19741bb86b20a1c1f4833082d7020c04085fc827b1c1413d86ea812f0b241e383c9037610ec1648a2907960f241e383c1012e103c20283ad042210d40a084af004e00f411e81f90182035c0b5813d03ee18bc31d862d05460f54103858883ef05ac16483c9078e025c1d6820501ce148429185770b8e163c37c870705460be415a416b85920f2c1e483c1012e0eb43928635040e275a04bc2c9012e0f1c1e483cb0782189c21d81bb042212bc11e816a837707dc0dd82c884cf0634131c211029d09760eb856308d214320fbc3c9079a09da0b5c1f9018205aa0ddc3c1096906de36080830e2506be34980830d3d06160c2816682d7025c35986c1041a0eb40fa89d90b1e19f42e381410a46009c073409782d6025c52481b8834314bc4fc419d8dba1b6c23386d482d713240dc415d803a04e20a5c02900561a120a0c4350322053a09ec051088e0bc2096c3d505f20ffa04bc40f080a025c0dc412b8306018a094c3e90015000e05180a70706000a090c3d1044203ba08fc11f110a221c0d68872823f047c44681af10ed047e0d581a910f1047613982c500bd046e4bc812882230c3418c8a0281eb0ae41cd800a800300042a540eb80021732070c001064d036600088b68197000419c40af800211f2056c001059902ae000814a812f000419e4095800227da049c00113d101ee000877c80bf0004134405980020d32026c00103ed00ce00089aa8063000420c400b800209ba004c0010375001e15b8272800b10c4214400383be02fa000c1b7012a00cc0038031001213c42ba80050566002c08d811d00b207ac02f8001009a211a000c003081a09e420a832106ca00041a2800909da14ec090811b023a047c0d087650e7e00a409f405f8012000441e83991059016604a800100660d14004828c8067001c018800909e215d4159800b006607ac1c9838d074e0a9c42b4033800e0acc04a8031001213c42ba800b0236047428d8857108226ec152856510be0b3c2084031857a001a002c00b0012046c08e87c700b21f3401880050f960e3401980d903d628d42b282e502be1f42018c00b00b21f3400080310f9e00240018415081a046c08e811f04f20d141b284ed0a8e0ea406c87c903d626bc0d0819f0f7a020c3b24059800e0acc0058009023604742788575009b15041534031929e002a003c05f000e1eec03d89990f59001e049805f0012000401887cb009a001c3e7834500b20a043e640078f961f1c3d4800b0012000420681210236047420b811f07460bb43e687bd05a6001c27684f1071a14ec2ba80d9054a07ac2b2813f008a1cf43a48097015e08241808596809b024c01887cb0f8e1ea402f800b01820024000840d0242046c088811d082e047c05583a30ae60bb43e687bd05a61e743ca80070e9e1e14274817b04120ec427f80e7009a1db4291815d015a0952055c09300621f2c02f800100061054206811b082e1f3c1b2834500b20bb43e682d30f3d00c6049805f0016147401840978012000404684f10ace09f2018c40d082e09ac12e857305da05940184095800a0e341b140938236047413c8005071a035c005407b8002048408f85730faa02ac1d2405f8016046c08e80d70016253c2068059082e0e3400282790242046c02a82eb00061054133825d06ca071c4bf40598a3a002a019c121023a0afc17387ba800b00140198845000a00cc00080090ffe01642e0883080b3001401981a91049001e0048973000d00ce1a18768800f0aa43e64005801600141d181210002047c003828f00be01ec02c8093015600ca049c009012a000203dc0090b72212202cc00b000a0e8c00480010b72070c4194007800a002c1d18006800b002c004812102360474002851b09e215d402a82cf0b720aa442b4007801216e44284005800a00cc00589b706b61ffa002c00b0012046c08e80050b72146c42840058016002400285b90fd20d6c4db4005823e04841478001000e1ec441e80050386021a003c11f02420a3c2b9805903d628b40034059801213c42ba800b0242046c04983a700b201ec154856500921d4a02cc0010f4e0162049c00900021394287805f0156024c03d85b910ad01ee278857502820aa2003c00909e215d42b9800b04d609741c983a700f6215c3e78165000d01ee00485b880bf00242dc87b680b3002c20a840d0242046c08e8417023e03ac3b387410ee600a43e64033801216e4401400b806605ac00540338016000c133825d038e00240008415081a105c135805902ce00cc13c836500be032c179807b12760b6442f8837012e212a02fc1210236014a02cc00304ce098c135825d12fe102c17384ea8067002c000803305ce211441f8853106214dc40c403384d609740b382630002) (ReplayFast.packedGroup 6 0x56441a4131883e161432b412588a2129415281250272003c211841f065e04c40d085d10ba617542b485a50a5a057434e86e10e060c1442e415d82ba1a8434c836b05f60a2a0aec17f0b0a1b62098c2a50e3e1c2435586ef0e5a012c16d4125854a044c22881e502621b7c38486c30cf21aac0b9804b024a11ec29283630182030c090863c824b04943ee41318226135c0d085d50b9614b40ae8235009611140bf88c5119e23743578667034e04c4127c1a50aad08d63498661057206040bc86a5085e19ea0bfc04b088a0d8c46a81ef11b9057636986b50cda1a740b9847a81a3020c255848f03ca129424a81c7011203440ae8113054a05fc12784d7046a06842ea85cb0a5a03fc021840502d2133c1ce8221001205bc15c82cd0da611ec33642b98d2e11ec330424f8dbe1c24361863d0cf2089c0fe822103a6084421780e10d221aac02d82e1009604ec45f42118e12044c501872d054e149407f8043009605a4355417f82ba020c24784a5092a084436f87090c7a088400483c1031a061c501832f0d221aac02d804b02fd08461528495094a071c04482350342174c2ea85a50a5a03fc0218839099e088400483c102de064c19784530bea011c381415d891e020c0f284a5092a1924329865d0c3e193c322822907ba088426680090b96057431f83c1031a061c0c98a030c82016c19786430bba01240bfc13b11a905760b784d7045211ec08c824f0bba065c32b40d1892a123c25281c70146022404184ab01a2057410883dd057205fc11a81a101861754369852d059a03fc34b8043080a05a215cc08904220f7406880a3091e1254154817f8c9208a426685d309ee193c4e989bd001e006c31f85dd00aa0bfc0bf840502d2018c024864282bb020c2558495091e12940e3808901a2197438484ab0dbe030c1138495091e12940e380890e3e0f7c07d852b0b4a123c25284c7001205bc20e82fd0e590346068871f0cba1b7c38486ef07be089c061827b06d603ec1a585870a5103461f0821101a21b440ae864a8423194c36b815d81860aa2068c36b01a21924327822904f6110426640d186d60aa40d080c30ba21b4c2c3827b0695020e24784a5092a025c25884af046e071c04480a3071208440d8808301a205741f082b907fa1bb438e865b0e0e0dac13d844103410ae630f863307c20ae431581a106d61102068c0d10a890f861fd83e087fb020c04b84af091e125425284b1046e071c0518389042206c41df815d0a120f861fe83dd07c213c43724509891e12c42578495046e12940e380a30712084404b81b102ba0efc10681150106135c04483a1034228642e743a18ca6193c27f864a82bb00cc1d08a53083a10da041c097095e123c24a84a5096208dc0e380a3071208440d880890e3e1974398870907be044c26c850903f2294c13081fb041e084c34886c30c7a0efc27f86ef02ba19e40e98123010609c438a44ff86d609ec17d84fe8a13136404b81b10e120e840688033001618f437782f7077e0dac13d84ff948a157227ec64d0df60aa6152823505510cbe1978533088a110c39644f18dfe193c384836b0f0d13be02e831106360b2432586ef059a1a62108c48f094a12c424a8237042210ea276c2e30015084610880ab028113ae26e84db0e5113a61798a0702d913961f6823b01a60432270c4430092227a22bc1270886233a1f5c4b507d612c217ec2fd08ad0b6e13d82da81e703cc1a1808d01221822267c63d0c4a0b3431744bb8b7e12ea21ec11906d610f2264c4c3149112ce2ca873d0e6a012c39c43c387860fa44c2439387b60bec26c839289331344488447d8f020dd44ce80b088f3061c11f816688d709144f24455929606b44a244418ba2161c1a5443d860e157a027c04f137d106608c84f883cb086c0f2439d8d861ad432282cd0d250b8604781230c821a4434382cd84620e7203fc07d00fe1ada054c0a9059a0b8220bc4d7130d10560ad8161114d104647a89090356240a207c4d70452273423d41e583ca11e40da41a1846a1332073c1a101cd0e7e156839f057d09be1bc826e881b0fc44f7440b862a002a203c03d0b6200fa042c30d06360152006c821022e04543fd800d080e11ac0424407835220ea202ca0308a2062c41543e58eb601e41ebc31708710f46209840683e307f40cd85590a9e07c21e6c17904060952057c20f015d06c61f4830b0015020e23989a5010606c21e5c3ef00bd059612b826102c9071625281c509250f26130826503690cf6124833c878b048407783c509650f1e04c810e878306540ee8008875b134422643a5860e0d7a129c2fb04a50e8e0288968873b0f940258445099d0bb62c2804b04620bb216dc2fd0886161429e82da845f0f5c11784cd132a126a073c3bf041a039a1cdc1a9035a24ca03dc23700f502d618383730026075403e80b4873327d4284812a872704541df84e10b1d0dbe251800a86c7089c07e435f808a05d4031435b8116073c059428f86de0a3a0f4c11305fe011c0f4435986460f4c50941e987c6141a05ec1e9071202f21a6c23b021d0d1604c833d87ee042a181c30308a9094e1ed825282570c24095433b88b2112a19cc1ab0d710afe1c2830d0015005615f80150bb10cbe34e870308821c22193c6c9024e1a7215ac2b50c110c061af828685f311240b342ed8b42)) (q (ReplayFast.packedGroup 6 0x1b5c113800103fa054c0ee84d10cde059c35081730b31054e2528492827f12940ef849282630004254871d026205740a9808d0c26059425281e3027d0596098800109521c740ae8153011a184c2328a2b0d7211cc4cf870a82bb05743298001047a12b438b80c507b212a438e83b302ca1c6c25281c70d9608b452f86b9040e072c0aa416582ba04c43298001047a12b438b80c507b212a438e83b3033e1b2c046822d03a2184c0d0815503f6081c0d986b882ab136408984c10b7a172429282f501fa05bc021815502c9068626c811303c6079c35c866f040e13042de85c90a4a0bd407e817302f2010c35088630d11067e254871d09b208f40898991038e077426880af02ce07240ef866f0d721a843098207046205cc28289f282bb04c4000823d095a1c5c254871d076605740cf871b144a1b2c4c881c7015e07240ef86b90c26081c1ba8a16833f12940e3808d02ff02ec309415d810e04c43298001047a12b438b80c509521c7404b81530d9602340e18613126e07d424984d3094a0e2405e800900160a7409a84630851054e4c88489015e04fe38d84690d7104c63298001047a12b438b80c509521c7419881eb027e24a44938915121e035c0a984650261054e49581530d9612242854153857624aa09fc653000208f42568717018a12a438e8153027e1b2c232815c818b030406281f9042618ca0aec22d07b20ecc07d84bb0a4d04fe000865302a61b2c09f8917083624ba0a9c4ad0e2e12a438e83b3047a044c4c881c709121344057816703921c6c35c84810d4211a4103823102a6249209fc22d037a12b438b84a90e3a0ecc11e811302ba06fc09f81b90d72081c268847102a7136426089310b92056c17a86a102de059a09fc3d90e3a0ecc0f5846502a61ae410781f9018203ec0cf85270a8616fc29c84c1041604fa0a9c4650e3a136408981a3040e120426084a50b7a172429282f501fe05bc0a9804302cb00240b286a082bb124c252849f122624945158338826306ac4ba86b90a8e28ac2c084a5064a119c38d4129885e109a092c125035206ac4834125929223ca07cc41108aa06a4208407b850a0e1403d40e181460e0c1c3827481a30c742254083812e22e203dc0970a0204a4143400d885e1132000c495091e1294041800d0002194c32e83dd09ae01ec328836901a212ac3248229099a175425183e9012e06c4005864d05ee0c441db84190bb903461b4865d07ba12dc32a8215046e07e41d78323038e03041ca80891422163203dc00d0106123c04b8477070201ec198834080f70e0404b83e901f100060068083091e129424a809700f608fc0e3808901460e24000813101a20fa40d8800b024a038438a898b01820aa2070c0a3094a2132068c495091e1294041800d00f608fc0e380a3071200040988089012e12dc198821503f2030415480d0800308fc0e38089012e0bdc00583e9096e08540fc800101c20304154872d061217ea098c495091e129403d823f038e02240898083026212dc10a81f901c20304154871f0e4e1cb41b483af09ba0d62098c333065a123c24a84a500f608fc0e380a3071202241528113001a020c04b84ab07d206c4005830f024a0eac06082a909fa1c7c36f872d076e0da411384dd12dd049616e82df02d101ee006848f0106129424a809700f6095c10a81c7096e028c1f4838901f30afc07c407b854a0034041848f094a1254098807b02ba12ac11b81f9038e002406080d7011205bc09282a90e4e1aac33c82310782064c07d872d00a617ec293852b02da0114184858b09ee0a840308397004e0ebc19f871482bb123c0068097096e0fa415f84a301f306c4139407b801a123c2528495012e01ec04481c7046e12dc1f480f9061e0dba07cc00d091e025c24a84a500f602240e38237096e0fa415f8a4a80f70034092848f010604c403d8053008604bc0f284a5092a025c0ae80f9096e0fa415f842881f30a94089823703f20024060818f055203e436186ab0e5a1a4429681d3046213741e6415d8622065c2518009001608dc1f484b6826311641d64125854a0034041848f092a025c13c8285070a0afc0dd83e9096e08dc0fc80c105521c7c355823101f614a42c3834b06d2034638a8477068101ee2478083001a01ec097809702da0344157839f085103461528113001a123c04181e5092a0aac25b823703f2030415486c30d561cb40e9823109ba03ec29683cd08661a4203dc30f083a0a1421684e8801b123c04181e5094a125404b8287001a12dc1fc82b1042a08dc0fc81c701820224051838900160494228805b01a20e7408982a505521c2435588d90462012c07d85250a5a01ec33c81d3026210bc34882e10fba0f32098c1d30e121aac025823108a20cbc10881a7118901ee2288237001205bc03d83c10d220cbc10187ef049e2312068c05b08a208dc0e3808900120ac414386550ca61974327864507a6190c06888d90466111431f807b0782064c32086570bba080c08c8049087e069446241258002038402a8a0302d10346327865d05ee05bc228805b0c8608cc22284cd0ba613dc2d280d10bba012403188c50266233a068c19709de1d7432b400d891e020c0f2849509560344111825b047e114402d81250c92194c32e864f0c8a190c1ee84cd088a174c2d281310c7e05cc207800d0fd6) (ReplayFast.packedGroup 6 0x18e26e817502320bdc185816d0c9a282c25384ad0cb619241de8201097e17142e384f70b4a13e40318303068e0bba048c2f702260f7c04886950d9a1b142f384dd06d601141d2850309ee14442c980df0d920c2c0b686c714160ef425386ce81bf110c12940a782e6003c17b80a701be03ec04886950d9a04f401186c506220dac364828b0b46161209ec31b061a179c36480450263110c1cc40fb8c8e190c093842906360c3418985dd0c9e0ab417240df863a0c640114033800601ec019800081bb09ec2b540a78cca024431f403389aa00ca051c0530622016a019c493038e077409f400380f6140420982f700e6000404b8089014e028c12181df09a21224001833101ba12d40198a5f09b2120406f86550e461aec08983df06da27542da84f907720d0438640df88260bdc1d980df02620db41b480fa8263044c1d983d309b2025c2c8835909ea03ec4ea83410d6d03ee04b83410e21037e32c864506da097206ec24309520cdc05c80dd14160bdc079805b01be0c7418c842f007e03ec32a87010dce17cc37a868b04f6011c016889281f7016c0ab80fb0cb21934325864f0bba136c1d8811909fd03ee09880fb09b61b6c09e80c91035037e0ab80dd14160bdc0aa831b01be0db439186590db61a9c38286f70e52032415184431271037e27580dd01be016c07d864d0c9e195c2ee86430546110c02488e482ab13ac02d815701ba04c406f80fb0c9a192c32786570c860ec4151844310b213fa07dc11301f61b4c37880c9044e0ec44b740fb822603ec34b869b01920ffa098c36d06d61baa07dc1130462012c283889d07220e3c47140df8caa1c0439082ed0d4500ce20982f7096a1c943978a5f07a6136c1b6848100660c2c18a80f302a900ce32d8113012e1be41d8835906821c4a001c001014e090c24484d1011201ec2048073012e129c2568003026200cc07d80df01aa0eac07082ac80670564209840905ee00cc1858315062e03cc0ab84eb02aa057432885dd077204641d0415d822605fc0ae870f02ca1c0a0bfc6e30d321b842f583b9046207a20aec11302ba1a7c34e8165877213fa0aec11304620bb437e85ef0772011428341558cb61c1c39582ed0d5103ee0ac80a70146077c17b80fb0cb61c4c31d872f0df2044c1ef83b70972136c2c886c109ea0a3a07dc159014e028c0ef815501f60f7c32c861f0972097432240fb814e028c0ef808908120bdc04b80fb01820eac19b82ac81f711fc07d8983087503ee0aa80fb0226094432c86510c8a275423385a682b30db41b4871082af0f7c1ed864e81f713640aa84030b2213e427d84f50b8e03ec32c89d50c8903ee07d824d044e0674260415587720ef437941318826102404b88110756035428583408007000425684a7014e1224268808900f601cc19089b713d6276c09881550006187c31d811307be18e426d82f7069215e42ae83bd017218b2001c097000603b403782c5080d055604b836d06d618e4375831b0626101c07641318112140417b813102aa0f7c061822701f614a42c3834906da0dac37582970005055608a82f70cb2196c26d836d077e284c1ed864f06160c3c188816d0c9a195c2ee80430056137a098c1150c921b6c36e83df09b60db41df8a1281c30c2c187843480f7000403d80e081e7059c0b4818900a9038604b84d306de124a046c0f3011a17fa03dc001012e01ec25281dd09a626d4005407b8002090c04b81c70146134c244800b070e02da039c001012e01ec269807301c2002a039c00100f6029c12180a303be1224039813f026204e209fc42b0632109a098c2610782063407bc0b9087101ce000807b014e090c26881290d4201cc0b980c5818a03dc0ae88c881ef05640af8958818b05940434073800201ec05382430146077c26881290d42122438d80890ca601cc09886d701ee0304061863302421c7425c850b018903de043823101ee1ae40d98219037207ec10d863308ca07cc38e855313f103de11884db0226075c0fe81f30aa21534296855702ae03da098c71b0952254438e8481018b1ae42348a37128501ce329800100f6029c12180a303be134409486a10462122438d80730dae12a425689510e3a1c5c35c83b3040e11a41ec80c503ae0552039c00f05ee1c6c26d8653022607ac11381ef03da04ec34482170d72075c098800902de01cc27185f109ee0d7a098c6b90e36087c10e871d09020354234839b11d904a6098816680f7194c000812909aa071c3658493027e01ea0b9c06b00a505964b088d282bb056c46e413180e605a40c38085004501ee094800109aa071c36584d10ca604c436b822700f6249c48b891b125a056c3508167030a061c0c4818b0d1219bc2f88719028e073423a407b8252000426a81c70d9604c436b865303361ae403d80c3097218ca03dc129000213540e381310dae1b2c0cd86b900f6243c25c80d480f704c436b8129000213540e384930d96066c35c81e5096a01ec268815d0972035424c815b04fe1a820aec38d121a247449189b70752248448f832905a215c209fc08b02fd04a632981310dae089c089800104b209940e484a50e3604fc309815d0d720784337817302ca07fc100868902521c720b9c17303021a8417c871882cb0dd426d82f50b6e28540dc415d827e184c252871b09b6099412c86530262)))) (q (q (ReplayFast.packedGroup 6 0x2c037810b0112000408c824909260d14059838b136a07541b38097053e04e44c98261032603bc03480b1011a144c4be87110c7217dc34783bb01d102ce0ea8249012e002c08c8493068a236c044836706fe10ac1e7800f0042270c09a80b300a203b40048517098e16d424d813080ff0004063824900de00bc02e8023012e002c085811909260d14044836700fe04a41bf812d0d7e181c35881d9147604ce00780170026198c2f28193027104b6011809700ba002c1bf8001049201bc017810b0232124c1a288db01120d9c0d981b9104e07ec10c821b08ca10ac09c800f004201440988497025a16b430d85bf097904c638d87050dd618e41c9872e825b125c0ec8a388253041c35b407f8002031c124806f005e017401180970016042c08c8493068a022419981070d7e0e2c3038129012e0a7c046813900fe098407786268253000402e8023012e002c03780c7136a0466124838909121002085c06f00ba000419e810b04821252083c1b90366131423f41018bfa180c01485d8814b046408b85d88133088400e406f80de008c04b805d06dd01be000806f020e00bc08081c7092501be011809700ba002c00080c712d2029404c806e81f305840af8086814b008c04b805d00160a64052408182d203e4382860f0d3a11bc04080fb1202057c45040f991b203e4092810501f60cd40d588f6820b0b64168814d1185029600080c712d202942448425005e008c0828195027223e403b8020820b00040638969014a122421540c78046025c02e8a0d001502de034807f0c0d01be05289d1071202da02ec02f00020fb41fb806f095e08ec10a81f9020a288a017c0c7094a008c000809700ba00bc0054115885a109a07dc90b12d6037e0d4894c819b10b421240c783ba054a037c3ed07ee12da034c16b056e184202ec3f7091d00be25289b48047117c01184a500d20c6c18b802f0852064c09c806f0872131c0a7402f80ba01a2016c02d005e1a1205fc993085102f606780cd096d008e011848e81230914048408d83b211f2019c6750bbe1804335867106ea0232011c023091200cc05c813f084a0a740ee89930871021625384a901b501ee311867d00fa180a017c02d005e188a024c31b0849008e00082490826102424984a50092129c254808501b6236c200802300d602fa011c0010492102402484a70952021406d840111b6124c0f284a500661344209807b017a061410f805700120c340c68023017d02f605e8439061618bc2f787030da61b2438086b5022a05ec26e80c7002102f6346867f0c461a042f0867d0d1613740c18225022a031c0f8407b800209242048049094e12a404280db0802236c24984a509a2104c167805702ce061c4f080be805b00b4014807a805b176c016862c810b012424984a500660004124822100120214054c18f00d1029e2f3819b0bd1023608c812c810b00cc0248493094a00041248221001213440428169011a064c03440a382da1c0c36686d90d7a066c46c408d894a0924110800912ca0662042c493094a000412480490442002404b806d01e20b1c055803e80d3167414a82c3063d012626880010492012400e88db010a025c046806901d9023604b808d007e03b2046c0970616015c0b3826101dd0216000801d012e277200ec0cf003901ee2f6802f829600bc2f04073831a10a2024c03300920c4c21a404981c20122031c5e10026180a024c0330092017618b84348093000412484d10066018c02b88db0182000412484d10066018c02b88db136e124c252841305ee025c02e800f00f600240fd849f03720d0403985db0c5e18dc3128049026101ce02b80730e5617e438386a9036e1382039c4d90b1e0efc2e285c70b7e169429180e5035e155438c85f50e0601cc374407b826a008a039c3db0879018e0c2843680bb124c25280010826015c4b480bf014900ce26880010492104c187831d0066015c4b48463038a017424980a500c602fa02ec31d061e0924268803300ae102424483c7063a0c640108139027d00ce0c58166803b033425a4011844a07c2001c1c1141d000601984a5000601ec2808073000213542688489003a0234008805d010a02460c38166810b0c2c051816d04d6282a02ec0f301460214327869d0e0613740bb805d0bde011445388a502b622b202ec6c90d3a08ac089805d03260b2409c800906d6003c00c81fb0c1e0d6c0e78514810b03cc05182f7010a011c18d819302720024007801903f6024402586950d3218141b5828b0a320d6a048c6470c86195c2ff822b02ee110c08b81cf12f5011e023864300921772042c8a9114a22b413d82d1082a22ac34c83130559004603d8501000600cc00084d509a2122400e808d002202144f040478096011c2f14085800600cc03d850100021344244801d09aa02344b24011817a25942148085061a0c4c0b482ad014e02a406f809100220bac2f784430be9024643d887d012221fa06fc2b509662292054c923123204cc44040a782d218fc2ef86730cda19842218047115902361878315063a0c6407982ad00c602f420f808d002a21ec43e887f110202461688326811b02a43004063863a26a200ec0010066122426884d5000601ec2808073011a02f4007812902e6029c00e8019083e0244321864b0bba195c1b580630c9e110c13d804911c1) (q (ReplayFast.packedGroup 6 0x84258402f8002025c1898093057a002a00ec00d08620074000400d8002003421781910282098c2bd8257096a12c4019802f063a032c13b403388920612017c4b1096a0fac0018001012e014c01782ad01c2111c005835305e500be00180d50002025c1d58097069e117c005400d8006000421a821f029e096c00683e707e212dc0fc80d7067e09da011c0470c9e17bc022869c801b000404b800d001600761bd837908490046474841b1189003621a821f0152053a001c001012e0fcc001802f001a0fd40288317002200ec21a40118006025c00083f3005e0034028831707ea10e2006c02f003a1394001800107e6025c008800b062e003402080cf021a236c12b83c4801b0034001800107e6025c008800b062e0ab418d831d005e008c4f1805d0849008e001800d00020fcc04b801100160c6c1418071003a008c1d38365020600cc253821f092212940044033800200441f98003012e002c18d831d00422722008c03d00010036017801d09ca000c00083f3012e0c4400580510022278c027810d11b60d441aa8257096203bc1e182f3001a0102008c09700020fcc001802f06220144005801d0752033c17883d106aa0e8c008846b00661132028c00b06fa018a00ec02f00ae000c1248001135a01441f9809700ca1d6c0cb8095026e0072032c057005e25a4001800107e6025c24383570092002a02bc05100020fcc04b84b700ae002c001831d0636019402684a50849019618e831b032610a2031c07700ea064c04a4057805e000425b83f306ae0d32028c02f00020fcc08688db047612da017c001005e00f61f983790826017a01dc21f0a9100ce217842d008100be001800107e6025c005831b063a01b403580328043121c212401d8012013404c80da8007007400083f3012e000c1be800b01360144212813f061e1174141809106ca015c017401d8002000c04d80ba8027179426f86bc8023272400083f3067a28f425840038006014400083f3012e004405e806f090e0b04009800b04de0fcc124841308560d5c1a98091021e26e402b401388be1092008c0030242000c028801d0042000404b80ef1172098412f801080070144001803d007610c40398062800f001c3a840038026000c0288063804200ce212802b894a2332009c05100020fcc04b801306ee002c18a82728027014413a40038006014400083f3012e096c0868013032a062c02b830f00160dec215401380020fcc009814300a2000421b807f04e9005601089348027014400a8013031a0644214401580a200041f980170372005200bc001012e130c2648a4f086e0ddc20540158056127c279401380a20084000814f04c6097c2638011827212c4243842a8007014401080230022129400980030c1217642fe86070396081400b802900ca0054300841f0272061c30b8605045611d200bc0510022004c00b400380a2004400980010046000c00bc0171392127c2528021005610bc05f402b80421a0c33e8063023d005e2438000802700040f284871391000e1f9809706f6002c17b84a50042029400986b10d5a189c2f28133039e00a43d58002802712940608021002e004c31580290bd5004e1f9809706f6002c0a1802d06160c5410181d505ee029405b83730056004c01480b1016618bc31b81c1090e10fc31e402b840603042ed85f50bde01f426e80c7014e034c2f983b507aa147c0724017840607540108033016e019400b80130bbe176c09c807d02de00aa032c0b110ce06a4432403384060754362862b0bd601f40bd802b8f7e031c44c81c101c5004606080510042008c04480ab00560f3c0ca825f03c2053c03280110dd61834362862b0bd61ac4014807d018e023444c4011804601440608089015600ac01083cf03c2065412f814f00ca004430c85f70c72027c35f817b0169004601180510042030404480ab00560f3c0e481e1032a097c0a78065016e029426d837100f603742ec81010c0e05ec008860b01a61854117861d010a00cc234861a81bb004c2ed85e500fa031c04680871132052447740c7913623c40a488fc811b070c04640b78c12179c31486ad00fa166a03dc0b301620dc426d80a500f617642fe8307000502ce0438883029221a2058c88511160524435407b838628ea032c0210cfe1a3c341807b0cfa180c031887310ea21dc0d581c3093900ae01080a50cea199433486010bbe188426d81d900260c1c001802b0cbd000e104817b00520194434800310d500ae21784310cee19ac1de820d0b1e00ac51040ab80a227fa04fc5f70c7200ac01486f708621a3a044c051084901fe25080ea80df025c076809901e101a6195898880bb129400083f3012e02ac243823b02060d7451f40518002025c1f983790501010e03480b70c4d00ce30d80e70bf900be00083f3021225a41a689b2804700041f98097013e279c1208991004600c41bc800b02220c6c0b380568047000404f8241038e0774245842a801f19b42d780328003025c011805d0016128c4ef8001018e0924037802f00ba008c04b800b0232124c1a288db06ce01fc04486130c32075c02189350c1a003c01080510c1e0bec06e40438c32068c021809706fe1844241828f08de16cc07d84f7136a11e421086050c2e110c30780510bb204ac4cb800f004e264c0768100811300bc011809700ba) (ReplayFast.packedGroup 6 0xb401c8283007a009c00ec01d0041009e04b80390d2a1a5c0cd86930432295c0da401b87c607fc09d87748033000c02d8011002603040fa801903921294013801b14aa028401d802b003b106c00e402b8006016c050803b000a19ec321869d0d2a00ac353860507c6136c04589c7028e229a01dc8bd1182008414688a2804f0064252800300b6004c01388c7004211b435340278032129400980110006016c00280270cf6190c34e869500561a9c047820307c6136c0f389c70c09009e06281ab0039006e001805b000a1a4c35a86450d5a19f435f8021022608b41f1817109b6121429585250a7e155c10581470d82058c25484450d85006600980110182000c02d8005145601340c981970032006c00e802103561af435a86ad08ae198a010c03b1189007601388e8803719ec321869d0d2a1a4c33086a5022608b41f181cb04060a9c29280fc80332304062808f0d25004e0088a350006016c00080970046004c01e8283060200e2009c003008a004c0cd801a8027000c02280230022016c00280130c861a7434b822d004200ac00e80190392072c51580348057001433d816f02f205f402686610d4a04dc3ad402180061a7434b8023146a000404b82d905ae008400680390506011c4a340218006008c02d84a9065e1d6c14981b9024a00d200ec67b0406006e0dc80348033000c32183e30226000404b84170d560fc425484ad090e00e435486a30d4e1a6426c83b305f60dc42b04013800601140118011146a0014000809701f208ac00980190c9e19040b8801b0c7e049c0e68087106a257449f82d305aa051c4ad8417050619741f880388037001400186410046064c02681c9094a079c0f086590bfe00d426d811706ea080c2ab855b0b9613d4265865d0952275432d401981f2000c02280230022016c002804b0d0e006400d804d094a109c09b804900f1006e07c802303260f243368035024e048c49f401980061d6c0cb804d094a04dc215866d0036049c050860f0116248a009c0190c910046001805b0002025c00e802d002600440118045063a1d6c1fa803900162704141837706f600f42158137020e00d40cd86490d2e006602586d28023004c00e802d0006016c0028001012e004446080c5116a234c33d86430d2e03240a486a31122270401e875107560a0c18c805880230074001805b000a025c0088021003219ec321869d0d2a0f8c0cd8693005622cc061898f0c4900ae116811303fe07bc45888af0fb603f40df81451335006600c81ef02b622c2010c69705ce056c00cc8d7083622fa009c01d0006016c0028013003212440218021002200ac02086870d3a1b2409d819b010e1ad409381e10cd9010e001805b000a237406288b50056190c06486a3094e10da010c01d00260064001805b000a008401580410d0e1a7432786c90276066c45986b5018606d410c862e808313ac02086570e521a3436686a502260f8c11681d103fe05c409d8255010e14b40e180fe8083110c34a819b03721a4a015c6d90d2e110c3694021800a22ec46a88c511d207bc0d586af086e131c0da40198006016c0008487065e0042009c01d005a000c0008097004600e40098019094a121c12584290326002200cc097000200740168003004600e42124013812e000400e802d0006008c01c801304360082009c25f04c2025c000801d005a000c01180390506011402d8035084a0dec243802b001612c419784b708520c5c003822100320ab4050803d0336004a01cc3790636002a016c00107ce296a00ec003000a007421c805b010601041fa8023005a225c20d888e803b0074000803907e20034216832e8073007400080970072002c4f8800080730c541978487017100be1bd8490803b00bc00e800300b600040088023062e00e4006805e8073016c0088023042a07e412d82cb00ed00d634986b500961912017c00300b6001421c808300820fd401740138b52004a00ec005000600e413082150426007401a4039800207ac001800503f2096412d8a2b06f2016c1a1809701de00d41598313012609c400580d903ee00e4011807900360284009c043002500e645d88e50afa239a01ac05b0082269c017c023005a2252009c90511f623fc47584e7113d00160018001012e0014009818f007200d4017803106f20c6c00583e707e2003425b80d7043e07e411c805b133201e2022c6470d92012c34a403d91b2031434e402f800a004c01c8272802700044f880050286000c0008343012e00bc217801300660eb40a88863048e113c11c84c3059e00c41f784b704d210a41c680f5025e00f4022811b008e09b420d8962808f106c4b64045810e09b420d895e807b00f408d808704da24f201ec94704da250201dc8bf02b622f2009c001012e004c018800507de0472013c8d702b62342009c00300aa05a4011802f085e00ec19788dd118a001401384c311d206ac0dc8012807700bc2178001012e0fc4005803b08660c7a01dc097000200bc25380d907e2002c254800300aa05a4011842f000a009c14e803d091a00ea01ec0011326121c213403b85220a7414484a5027e1e8405184df0bca0b2405388d88067015417484ec805f025c006800b08be003400280ad086900760008379005d003600083e70579001600e800d086600bc002800d086610c400082670043))) (q (q (ReplayFast.packedGroup 4 0x21c2004c00700220774000848b027d001e0008011091a122c0028097000e26441b083570016118407b4007802a025c0088009046e12c425b802d047e004c000848b000a000c2dd8007078a03c406083a9074e008421c803f063a00e4075842b0272019c1788293007a006c04081250d3e1bf43288105004e012c44f4027835a037a00dc693006a006a003c48b012e035400382770043024c066400780d2001c0654015802200042458003012e095c0e38361013a0d5c1ae800b004e085411084b701aa0eac00a8020804f004412b8001038e0d8404b835700160d7404e848b095e12c40fa83ab004e005618b83130029009e0088001038e0d8404b8357001602742458021855a00c41888014802700041e481db015e06d4246821b0961004604b8001002200c40098272803300c421540138002004404b803106160f2a008c0050006000404b801102d203cc02a8239048e00b4009802f0015004e18e83d680230014001805b002203040098019004e19ec321869d0d2a178c089822d07c60bfc0bd80fd0a56149427b80610052189401580210d26080c0e585570fe61f940d587dc80571a5432180a10c0a00ec0458149114d009e009800300b6007200dc6af0d6a191400d867c8043086452a40198026004451a800300b6000404b801901aa) (ReplayFast.packedGroup 3 0x1a004c0070002025c004803100260fc419d4013812e0004004837900160444003401187de0fc4225400f889a0c3c228400d800e001422d844b061610e2004c583000f000404b80110916001c0ee8009001e003400583790855003e004800704ca09640b3801103be077412f8001091600140018097001e004c215803100b626641f2401382ce00140018001012e004c02d83e500ee009404a803701260a6c0164013812e0062007c00700220774000848b022a000c003826504b2059c029801103ba077c00f800904be0004246848b012e10ac01883790046002c1f3802d03f203040078013003a0baa009c86f0836)) (q (ReplayFast.packedGroup 1 0x4007800d00161164008400f802a0002005c0970016006c00c800e80370b8c0688032803308e413e401584de001a006c02d012e0034005401389a2) (ReplayFast.packedGroup 0 0x3000200141f3840c800b000c00280168007004c00480070006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15609 : (runProg 6 (evenMask 217) (s15609,get4 s15609 0) p15609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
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
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h89 h98 h116 h118 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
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
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u125 (R u123 (R u113 Z2930 113) 123) 125)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u81 := (R (R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117) u121 121)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have good : Claims4 f s15609 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z6202 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u32 Z1523 32),(R u48 Z2469 48),(R u81 Z4058 81)⟩,⟨⟨Z475,Z6775,Z475,Z475⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z2994 u114 114) u121 121),(R u81 Z4326 81)⟩,⟨⟨Z761,(R (R Z7235 u74 74) u85 85),Z761,Z761⟩,(R u48 Z2041 48),Z3388,(R u81 Z4630 81)⟩,⟨(R u32 Z1219 32),(R u112 Z2280 112),Z3704,Z5059⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6353 u82 82) u85 85),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1561 96),(R u116 Z2673 116),(R u81 Z4126 81)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z7050 u74 74),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1871,(R u123 Z3081 123),(R u81 Z4398 81)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7325 u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2083,Z3455,(R u81 Z4694 81)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u125 Z2337 125),Z3826,Z5416⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6466 u85 85),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1604 96),Z2796,(R u81 Z4194 81)⟩,⟨⟨Z618,(R (R Z7084 u82 82) u89 89),Z618,Z618⟩,(R u118 Z1960 118),(R Z3184 u54 54),(R u81 Z4462 81)⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7503 u82 82) u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R Z2185 u74 74),Z3555,Z4746⟩,⟨Z1371,(R u112 Z2375 112),Z3875,Z6038⟩⟩,⟨⟨⟨Z377,Z6642,Z377,Z377⟩,(R u96 Z1649 96),(R u118 Z2882 118),(R u81 Z4258 81)⟩,⟨⟨Z676,Z7141,Z676,Z676⟩,Z2009,(R u112 (R u96 Z3310 96) 112),(R u81 Z4558 81)⟩,⟨⟨Z1167,(R (R Z7639 u85 85) u89 89),Z1167,Z1167⟩,(R u123 Z2234 123),Z3619,Z4908⟩,⟨(R u96 Z1450 96),(R u48 Z2409 48),(R u81 Z3990 81),(R Z6122 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6242 u83 83),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u32 Z1533 32),(R u112 Z2474 112),(R u81 Z4074 81)⟩,⟨⟨Z512,(R (R Z6806 u83 83) u85 85),Z512,Z512⟩,Z1818,(R u123 Z3032 123),(R u81 Z4346 81)⟩,⟨⟨Z772,(R Z7275 u74 74),Z772,Z772⟩,(R u48 Z2050 48),Z3397,(R u81 Z4646 81)⟩,⟨(R u96 Z1235 96),(R u112 Z2287 112),Z3733,Z5106⟩⟩,⟨⟨⟨Z261,(R Z6374 u82 82),Z261,Z261⟩,(R u32 Z1576 32),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u81 Z4142 81)⟩,⟨⟨Z565,Z7059,Z565,Z565⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u125 Z3135 125),(R u81 Z4414 81)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7336 u85 85),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3463,(R u81 Z4710 81)⟩,⟨Z1315,(R u125 Z2341 125),Z3831,Z5879⟩⟩,⟨⟨⟨Z310,(R Z6506 u89 89),Z310,Z310⟩,(R u96 Z1608 96),Z2822,(R u81 Z4210 81)⟩,⟨⟨Z634,(R (R Z7096 u83 83) u89 89),Z634,Z634⟩,(R u118 (R u98 Z1967 98) 118),(R u118 Z3201 118),(R u81 Z4482 81)⟩,⟨⟨Z1101,(R Z7536 u82 82),Z1101,Z1101⟩,(R Z2212 u59 59),Z3561,Z4760⟩,⟨Z1413,(R u112 Z2386 112),Z3879,(R Z6058 u89 89)⟩⟩,⟨⟨⟨Z383,(R Z6718 u83 83),Z383,Z383⟩,(R u96 Z1654 96),Z2959,(R u81 Z4274 81)⟩,⟨⟨Z697,Z7167,Z697,Z697⟩,Z2023,Z3321,(R u81 Z4574 81)⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7708 u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u48 Z2243 48),Z3654,Z4923⟩,⟨(R u96 Z1458 96),(R u112 Z2429 112),(R u81 Z4006 81),Z6142⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6294 u82 82),Z158,Z158⟩,(R u96 Z1547 96),(R u112 Z2480 112),(R u81 Z4094 81)⟩,⟨⟨Z531,(R Z6890 u89 89),Z531,Z531⟩,(R u116 Z1850 116),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u81 Z4366 81)⟩,⟨⟨Z777,Z7303,Z777,Z777⟩,(R u112 Z2065 112),Z3427,(R u81 Z4662 81)⟩,⟨(R u96 Z1242 96),Z2304,Z3758,Z5208⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6414 u83 83),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1580 32),(R u118 Z2776 118),(R u81 Z4162 81)⟩,⟨⟨Z588,(R Z7069 u83 83),Z588,Z588⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),(R u125 (R (R Z3153 u117 117) u121 121) 125),(R u81 Z4430 81)⟩,⟨⟨Z990,Z7392,Z990,Z990⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3500,(R u81 Z4730 81)⟩,⟨Z1333,(R u48 Z2350 48),Z3861,(R Z5982 u85 85)⟩⟩,⟨⟨⟨Z335,Z6574,Z335,Z335⟩,(R u32 Z1634 32),(R (R Z2839 u115 115) u117 117),(R u81 Z4226 81)⟩,⟨⟨Z654,(R Z7104 u83 83),Z654,Z654⟩,Z1989,(R u125 (R u123 Z3248 123) 125),(R u81 Z4514 81)⟩,⟨⟨Z1148,(R (R Z7569 u83 83) u85 85),Z1148,Z1148⟩,Z2219,Z3595,Z4778⟩,⟨(R u32 Z1420 32),(R u112 Z2390 112),Z3883,Z6086⟩⟩,⟨⟨⟨Z395,Z6745,Z395,Z395⟩,(R u98 Z1749 98),(R u50 Z2964 50),(R u81 Z4294 81)⟩,⟨⟨(R Z723 u74 74),(R (R (R Z7204 u74 74) u82 82) u89 89),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2027,Z3327,(R u81 Z4590 81)⟩,⟨(R u32 Z1203 32),(R u48 Z2259 48),Z3665,Z4957⟩,⟨(R Z1489 u61 61),(R u112 Z2433 112),(R u81 Z4026 81),Z6158⟩⟩⟩,⟨⟨⟨⟨Z184,Z6314,Z184,Z184⟩,(R u96 Z1557 96),(R u112 Z2487 112),(R u81 Z4110 81)⟩,⟨⟨Z544,(R (R Z6904 u74 74) u83 83),Z544,Z544⟩,(R u116 (R u98 Z1858 98) 116),(R Z3075 u59 59),(R u81 Z4382 81)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7316 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2073 112),Z3439,(R u81 Z4678 81)⟩,⟨Z1250,(R u125 Z2327 125),Z3762,Z5240⟩⟩,⟨⟨⟨Z289,(R Z6438 u83 83),Z289,Z289⟩,(R u96 Z1600 96),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u81 Z4178 81)⟩,⟨⟨Z601,Z7074,Z601,Z601⟩,Z1954,Z3158,(R u81 Z4446 81)⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z7464,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2168,Z3521,Z4737⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R u48 Z2360 48),Z3866,Z6018⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6613,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1644 96),(R u118 (R u116 Z2867 116) 118),(R u81 Z4242 81)⟩,⟨⟨(R Z668 u69 69),(R Z7119 u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1996,(R u48 (R u32 Z3280 32) 48),(R u81 Z4538 81)⟩,⟨⟨Z1160,(R (R Z7584 u83 83) u89 89),Z1160,Z1160⟩,Z2226,Z3615,Z4814⟩,⟨(R u32 Z1432 32),(R u48 Z2405 48),(R u81 Z3974 81),Z6110⟩⟩,⟨⟨⟨Z404,(R Z6761 u74 74),Z404,Z404⟩,Z1765,Z2985,(R u81 Z4310 81)⟩,⟨⟨Z746,(R (R (R Z7215 u74 74) u83 83) u85 85),Z746,Z746⟩,(R u48 Z2032 48),Z3337,(R u81 Z4614 81)⟩,⟨(R u32 Z1212 32),(R u112 Z2273 112),Z3680,Z4986⟩,⟨(R (R Z1513 u85 85) u89 89),Z2453,(R u81 Z4042 81),(R (R Z6182 u74 74) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6206 u74 74),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1530 32),(R u48 Z2471 48),(R u81 Z4062 81)⟩,⟨⟨Z478,(R (R Z6793 u82 82) u83 83),Z478,Z478⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z2996 u114 114) u121 121),(R u81 Z4330 81)⟩,⟨⟨Z762,(R (R Z7241 u74 74) u89 89),Z762,Z762⟩,(R u48 Z2044 48),Z3392,(R u81 Z4634 81)⟩,⟨(R u32 Z1221 32),(R u112 Z2281 112),Z3706,Z5064⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6358 u82 82) u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1572,(R u116 Z2674 116),(R u81 Z4130 81)⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z7054 u82 82),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1873,(R u123 (R u116 Z3086 116) 123),(R u81 Z4402 81)⟩,⟨⟨Z894,(R Z7328 u83 83),Z894,Z894⟩,Z2084,Z3456,(R u81 Z4698 81)⟩,⟨Z1307,(R u125 Z2338 125),Z3828,Z5422⟩⟩,⟨⟨⟨Z300,(R Z6482 u85 85),Z300,Z300⟩,(R u96 Z1605 96),Z2797,(R u81 Z4198 81)⟩,⟨⟨Z621,(R Z7087 u82 82),Z621,Z621⟩,(R u118 (R u98 Z1962 98) 118),(R u125 (R u118 Z3189 118) 125),(R u81 Z4466 81)⟩,⟨⟨Z1095,(R (R Z7509 u82 82) u85 85),Z1095,Z1095⟩,Z2189,Z3557,Z4751⟩,⟨Z1374,(R u112 Z2376 112),Z3876,Z6042⟩⟩,⟨⟨⟨Z378,Z6690,Z378,Z378⟩,(R u96 Z1650 96),(R u116 Z2885 116),(R u81 Z4262 81)⟩,⟨⟨Z692,Z7145,Z692,Z692⟩,Z2013,Z3317,(R u81 Z4562 81)⟩,⟨⟨Z1172,(R Z7657 u85 85),Z1172,Z1172⟩,(R u123 Z2235 123),Z3620,Z4912⟩,⟨(R u96 Z1451 96),(R u48 Z2410 48),(R u81 Z3994 81),(R Z6126 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6246 u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1534 32),(R u112 Z2475 112),(R u81 Z4078 81)⟩,⟨⟨Z518,(R (R Z6818 u85 85) u89 89),Z518,Z518⟩,(R Z1843 u52 52),(R u123 Z3035 123),(R u81 Z4350 81)⟩,⟨⟨Z773,(R Z7287 u74 74),Z773,Z773⟩,(R u112 Z2058 112),Z3412,(R u81 Z4650 81)⟩,⟨(R u96 Z1236 96),Z2292,Z3735,Z5107⟩⟩,⟨⟨⟨Z262,(R Z6386 u82 82),Z262,Z262⟩,(R u32 Z1577 32),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u81 Z4150 81)⟩,⟨⟨Z567,Z7060,Z567,Z567⟩,Z1899,(R u125 Z3141 125),(R u81 Z4418 81)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7340 u85 85),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2110,Z3464,(R u81 Z4714 81)⟩,⟨Z1316,Z2343,Z3854,Z5955⟩⟩,⟨⟨⟨Z320,(R Z6518 u89 89),Z320,Z320⟩,Z1624,(R (R Z2834 u115 115) u117 117),(R u81 Z4214 81)⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7098 u83 83),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u118 (R u98 Z1969 98) 118),(R (R Z3233 u59 59) u61 61),(R u81 Z4490 81)⟩,⟨⟨(R u118 Z1137 118),(R Z7549 u82 82),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R Z2214 u59 59),Z3566,Z4769⟩,⟨(R u32 Z1414 32),(R u112 Z2387 112),Z3880,Z6066⟩⟩,⟨⟨⟨Z386,(R Z6720 u89 89),Z386,Z386⟩,(R u96 Z1655 96),(R u50 Z2960 50),(R u81 Z4278 81)⟩,⟨⟨Z706,(R Z7184 u74 74),Z706,Z706⟩,Z2024,Z3323,(R u81 Z4578 81)⟩,⟨⟨(R Z1199 u83 83),(R Z7727 u89 89),(R Z1199 u83 83),(R Z1199 u83 83)⟩,(R u48 Z2247 48),Z3656,Z4924⟩,⟨Z1466,(R u112 Z2430 112),(R u81 Z4010 81),Z6153⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6298 u83 83),Z159,Z159⟩,(R u96 Z1548 96),(R u112 Z2481 112),(R u81 Z4098 81)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6892,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u116 Z1854 116),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u81 Z4370 81)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7307 u82 82) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2067 112),Z3433,(R u81 Z4666 81)⟩,⟨(R u96 Z1244 96),Z2313,Z3759,Z5213⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z6422 u83 83),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u32 Z1581 32),(R u118 Z2780 118),(R u81 Z4166 81)⟩,⟨⟨Z590,(R Z7070 u85 85),Z590,Z590⟩,Z1924,(R u125 (R Z3155 u117 117) 125),(R u81 Z4434 81)⟩,⟨⟨Z992,(R Z7408 u82 82),Z992,Z992⟩,Z2136,Z3505,Z4733⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u48 Z2351 48),Z3862,(R Z5986 u89 89)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6586,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u32 Z1639 32),(R (R Z2862 u52 52) u54 54),(R u81 Z4230 81)⟩,⟨⟨Z660,(R (R Z7107 u85 85) u89 89),Z660,Z660⟩,Z1990,(R u125 (R u123 Z3249 123) 125),(R u81 Z4522 81)⟩,⟨⟨Z1149,(R (R Z7570 u83 83) u85 85),Z1149,Z1149⟩,(R u123 Z2223 123),Z3596,Z4779⟩,⟨(R u32 Z1424 32),(R u48 Z2402 48),Z3884,Z6090⟩⟩,⟨⟨⟨Z398,(R (R Z6750 u74 74) u82 82),Z398,Z398⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z2965,(R u81 Z4298 81)⟩,⟨⟨Z724,(R (R Z7206 u74 74) u82 82),Z724,Z724⟩,Z2028,Z3328,(R u81 Z4594 81)⟩,⟨(R u32 Z1206 32),(R u48 Z2260 48),Z3668,Z4961⟩,⟨(R Z1490 u61 61),(R u112 Z2434 112),(R u81 Z4030 81),Z6159⟩⟩⟩,⟨⟨⟨⟨Z185,Z6315,Z185,Z185⟩,(R u96 Z1558 96),(R u50 (R u49 Z2531 49) 50),(R u81 Z4114 81)⟩,⟨⟨Z545,(R (R Z6906 u74 74) u89 89),Z545,Z545⟩,(R u116 (R u98 Z1860 98) 116),(R (R Z3077 u52 52) u59 59),(R u81 Z4386 81)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7321 u83 83) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2074 112),Z3443,(R u81 Z4682 81)⟩,⟨Z1255,(R u125 Z2329 125),Z3763,Z5250⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6449 u85 85) u89 89),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1601 96),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u81 Z4182 81)⟩,⟨⟨(R Z614 u74 74),Z7078,(R Z614 u74 74),(R Z614 u74 74)⟩,(R u98 Z1955 98),(R (R Z3179 u54 54) u61 61),(R u81 Z4450 81)⟩,⟨⟨Z1044,(R (R (R Z7489 u82 82) u83 83) u85 85),Z1044,Z1044⟩,(R u98 Z2170 98),Z3524,Z4742⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R u48 Z2361 48),Z3868,Z6030⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6614,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1645 96),(R u118 Z2869 118),(R u81 Z4246 81)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z7120 u89 89),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2002,(R u48 (R u32 Z3283 32) 48),(R u81 Z4542 81)⟩,⟨⟨Z1161,(R Z7601 u83 83),Z1161,Z1161⟩,(R u123 Z2229 123),Z3616,Z4817⟩,⟨(R u96 Z1440 96),(R u48 Z2406 48),(R u81 Z3978 81),Z6111⟩⟩,⟨⟨⟨Z470,(R Z6766 u83 83),Z470,Z470⟩,Z1770,Z2988,(R u81 Z4314 81)⟩,⟨⟨Z747,(R (R Z7223 u74 74) u83 83),Z747,Z747⟩,(R u48 Z2035 48),Z3339,(R u81 Z4618 81)⟩,⟨(R u32 Z1215 32),(R u112 Z2274 112),Z3697,Z4994⟩,⟨Z1519,(R u48 Z2456 48),(R u81 Z4046 81),(R (R Z6185 u74 74) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z6234,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1531 32),(R u112 Z2472 112),(R u81 Z4066 81)⟩,⟨⟨(R Z480 u9 9),(R (R Z6795 u82 82) u89 89),(R Z480 u9 9),(R Z480 u9 9)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z2997 u114 114) u121 121),(R u81 Z4334 81)⟩,⟨⟨Z763,(R (R Z7244 u74 74) u89 89),Z763,Z763⟩,(R u48 Z2047 48),Z3394,(R u81 Z4638 81)⟩,⟨(R u96 Z1229 96),(R u112 Z2285 112),Z3716,Z5065⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6366 u82 82),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1573 32),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u81 Z4134 81)⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z7055 u83 83),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u123 (R u116 Z3087 116) 123),(R u81 Z4406 81)⟩,⟨⟨(R u50 Z898 50),(R Z7329 u83 83),(R u50 Z898 50),(R u50 Z898 50)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3460,(R u81 Z4702 81)⟩,⟨Z1309,Z2339,Z3829,Z5524⟩⟩,⟨⟨⟨Z308,(R Z6498 u89 89),Z308,Z308⟩,(R u96 Z1606 96),Z2807,(R u81 Z4202 81)⟩,⟨⟨Z622,(R Z7091 u82 82),Z622,Z622⟩,(R u98 Z1963 98),(R u125 Z3191 125),(R u81 Z4474 81)⟩,⟨⟨Z1096,(R (R Z7515 u82 82) u89 89),Z1096,Z1096⟩,Z2204,Z3559,Z4754⟩,⟨(R u123 Z1396 123),(R u112 Z2378 112),Z3877,(R Z6046 u82 82)⟩⟩,⟨⟨⟨Z379,(R Z6714 u74 74),Z379,Z379⟩,(R u96 Z1652 96),Z2946,(R u81 Z4266 81)⟩,⟨⟨Z694,Z7148,Z694,Z694⟩,Z2015,Z3319,(R u81 Z4566 81)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7697 u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2237,Z3644,Z4915⟩,⟨(R u96 Z1452 96),(R u48 Z2411 48),(R u81 Z3998 81),(R Z6127 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6262,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1535 32),(R u112 Z2476 112),(R u81 Z4082 81)⟩,⟨⟨Z519,(R Z6836 u89 89),Z519,Z519⟩,(R u116 (R u98 Z1847 98) 116),(R u123 Z3044 123),(R u81 Z4354 81)⟩,⟨⟨Z774,(R Z7294 u83 83),Z774,Z774⟩,(R u112 Z2061 112),Z3418,(R u81 Z4654 81)⟩,⟨(R u96 Z1238 96),Z2295,Z3737,Z5117⟩⟩,⟨⟨⟨Z263,(R (R Z6402 u83 83) u85 85),Z263,Z263⟩,(R u32 Z1578 32),(R u118 Z2774 118),(R u81 Z4154 81)⟩,⟨⟨Z568,Z7064,Z568,Z568⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),(R u125 Z3147 125),(R u81 Z4422 81)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7349 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3465,(R u81 Z4718 81)⟩,⟨Z1317,Z2348,Z3859,Z5958⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6522 u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1627 32),(R (R Z2835 u115 115) u117 117),(R u81 Z4218 81)⟩,⟨⟨Z647,(R Z7099 u83 83),Z647,Z647⟩,(R u118 Z1970 118),(R (R Z3234 u59 59) u61 61),(R u81 Z4498 81)⟩,⟨⟨(R u118 Z1141 118),(R Z7561 u82 82),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2217,Z3589,Z4775⟩,⟨(R u32 Z1418 32),(R u112 Z2388 112),Z3881,Z6070⟩⟩,⟨⟨⟨Z389,Z6732,Z389,Z389⟩,(R u96 Z1656 96),(R u50 Z2961 50),(R u81 Z4282 81)⟩,⟨⟨(R Z719 u74 74),(R Z7199 u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,Z2025,Z3325,(R u81 Z4582 81)⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z7773,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u48 Z2248 48),Z3660,Z4929⟩,⟨Z1471,(R u112 Z2431 112),(R u81 Z4014 81),Z6154⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6302 u85 85),Z160,Z160⟩,(R u96 Z1549 96),(R u112 Z2483 112),(R u81 Z4102 81)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6897,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u116 (R u98 Z1856 98) 116),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u81 Z4374 81)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7308 u82 82) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2070 112),Z3434,(R u81 Z4670 81)⟩,⟨(R u96 Z1245 96),(R Z2318 u61 61),Z3760,Z5214⟩⟩,⟨⟨⟨Z287,(R Z6433 u83 83),Z287,Z287⟩,(R u32 Z1582 32),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u81 Z4170 81)⟩,⟨⟨Z591,(R Z7071 u89 89),Z591,Z591⟩,(R Z1948 u54 54),(R u125 (R (R Z3156 u117 117) u121 121) 125),(R u81 Z4438 81)⟩,⟨⟨(R u116 Z1034 116),(R (R Z7411 u83 83) u85 85),(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z2146,Z3506,Z4734⟩,⟨(R (R Z1355 u82 82) u89 89),(R u48 Z2352 48),Z3863,Z5998⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6590,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u32 Z1642 32),(R Z2865 u52 52),(R u81 Z4234 81)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7114 u85 85),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1992,(R u125 (R u123 Z3250 123) 125),(R u81 Z4526 81)⟩,⟨⟨Z1151,(R (R Z7571 u83 83) u85 85),Z1151,Z1151⟩,Z2224,Z3613,Z4799⟩,⟨(R u32 Z1425 32),(R u48 Z2403 48),Z3885,(R Z6102 u74 74)⟩⟩,⟨⟨⟨Z401,(R (R Z6751 u74 74) u83 83),Z401,Z401⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R u50 Z2966 50),(R u81 Z4302 81)⟩,⟨⟨Z735,(R (R Z7208 u74 74) u82 82),Z735,Z735⟩,Z2029,Z3333,(R u81 Z4602 81)⟩,⟨(R u32 Z1209 32),(R u48 Z2261 48),Z3670,Z4971⟩,⟨(R u125 Z1502 125),(R u112 Z2435 112),(R u81 Z4034 81),(R Z6170 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z187,Z6334,Z187,Z187⟩,(R u96 Z1559 96),(R u116 Z2671 116),(R u81 Z4118 81)⟩,⟨⟨Z548,(R (R Z7042 u74 74) u89 89),Z548,Z548⟩,(R u116 Z1863 116),(R Z3078 u52 52),(R u81 Z4390 81)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7323 u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2076 112),Z3446,(R u81 Z4686 81)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u125 Z2333 125),Z3764,Z5277⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6450 u85 85) u89 89),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1602 96),Z2787,(R u81 Z4186 81)⟩,⟨⟨Z616,(R (R Z7082 u82 82) u83 83),Z616,Z616⟩,(R u118 (R u98 Z1956 98) 118),(R (R Z3180 u54 54) u61 61),(R u81 Z4454 81)⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z7493 u82 82) u83 83),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R u98 Z2176 98),Z3525,Z4743⟩,⟨Z1360,(R u48 Z2362 48),Z3873,(R Z6034 u74 74)⟩⟩,⟨⟨⟨Z353,Z6618,Z353,Z353⟩,(R u96 Z1646 96),(R u116 Z2872 116),(R u81 Z4250 81)⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7124 u89 89),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z2006,(R u48 (R u32 Z3284 32) 48),(R u81 Z4546 81)⟩,⟨⟨Z1162,(R Z7608 u83 83),Z1162,Z1162⟩,(R u123 Z2231 123),Z3617,Z4868⟩,⟨(R u96 Z1444 96),(R u48 Z2407 48),(R u81 Z3982 81),(R Z6115 u82 82)⟩⟩,⟨⟨⟨Z471,Z6770,Z471,Z471⟩,(R (R Z1787 u3 3) u33 33),Z2991,(R u81 Z4318 81)⟩,⟨⟨Z748,(R (R (R Z7227 u74 74) u85 85) u89 89),Z748,Z748⟩,(R u48 Z2038 48),Z3372,(R u81 Z4622 81)⟩,⟨(R u32 Z1216 32),(R u112 Z2275 112),Z3701,Z5030⟩,⟨(R u32 Z1520 32),(R u48 Z2458 48),(R u81 Z4050 81),(R (R Z6190 u74 74) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z6238 u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1532 32),(R u112 Z2473 112),(R u81 Z4070 81)⟩,⟨⟨(R Z484 u9 9),(R Z6803 u82 82),(R Z484 u9 9),(R Z484 u9 9)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R u123 Z3031 123),(R u81 Z4338 81)⟩,⟨⟨Z764,(R Z7262 u74 74),Z764,Z764⟩,(R u48 Z2048 48),Z3395,(R u81 Z4642 81)⟩,⟨(R u96 Z1232 96),(R u112 Z2286 112),Z3719,Z5067⟩⟩,⟨⟨⟨Z247,(R Z6370 u82 82),Z247,Z247⟩,(R u32 Z1575 32),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u81 Z4138 81)⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7056 u85 85),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u125 Z3134 125),(R u81 Z4410 81)⟩,⟨⟨Z941,(R (R Z7332 u85 85) u89 89),Z941,Z941⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3462,(R u81 Z4706 81)⟩,⟨Z1312,(R u125 Z2340 125),Z3830,Z5681⟩⟩,⟨⟨⟨Z309,(R Z6502 u89 89),Z309,Z309⟩,(R u96 Z1607 96),Z2821,(R u81 Z4206 81)⟩,⟨⟨Z628,(R Z7092 u82 82),Z628,Z628⟩,(R u118 Z1966 118),(R u125 (R u118 Z3193 118) 125),(R u81 Z4478 81)⟩,⟨⟨Z1100,(R Z7531 u82 82),Z1100,Z1100⟩,Z2207,Z3560,Z4755⟩,⟨(R (R Z1407 u83 83) u89 89),(R u112 Z2385 112),Z3878,(R Z6054 u85 85)⟩⟩,⟨⟨⟨Z380,(R Z6717 u82 82),Z380,Z380⟩,(R u96 Z1653 96),Z2958,(R u81 Z4270 81)⟩,⟨⟨Z695,Z7154,Z695,Z695⟩,Z2016,Z3320,(R u81 Z4570 81)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7701 u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2242,Z3651,Z4916⟩,⟨(R u96 Z1456 96),(R u112 Z2428 112),(R u81 Z4002 81),Z6134⟩⟩⟩,⟨⟨⟨⟨Z141,Z6282,Z141,Z141⟩,(R u96 Z1546 96),(R u112 Z2478 112),(R u81 Z4090 81)⟩,⟨⟨Z522,(R Z6887 u82 82),Z522,Z522⟩,(R u98 Z1848 98),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u81 Z4358 81)⟩,⟨⟨Z775,(R Z7295 u85 85),Z775,Z775⟩,(R u112 Z2064 112),Z3424,(R u81 Z4658 81)⟩,⟨(R u96 Z1241 96),Z2302,Z3756,Z5120⟩⟩,⟨⟨⟨Z267,(R (R Z6406 u83 83) u89 89),Z267,Z267⟩,(R u32 Z1579 32),(R u118 Z2775 118),(R u81 Z4158 81)⟩,⟨⟨Z569,(R Z7068 u82 82),Z569,Z569⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),(R u125 (R (R Z3152 u117 117) u121 121) 125),(R u81 Z4426 81)⟩,⟨⟨Z989,(R Z7350 u89 89),Z989,Z989⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3467,(R u81 Z4722 81)⟩,⟨Z1327,(R u48 Z2349 48),Z3860,(R Z5962 u74 74)⟩⟩,⟨⟨⟨Z334,Z6570,Z334,Z334⟩,(R u32 Z1630 32),(R (R Z2836 u115 115) u117 117),(R u81 Z4222 81)⟩,⟨⟨Z648,(R Z7103 u83 83),Z648,Z648⟩,Z1977,(R Z3236 u59 59),(R u81 Z4506 81)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z7567 u83 83) u85 85) u89 89),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u123 Z2218 123),Z3591,Z4776⟩,⟨(R u32 Z1419 32),(R u112 Z2389 112),Z3882,Z6074⟩⟩,⟨⟨⟨Z392,(R Z6734 u82 82),Z392,Z392⟩,(R u96 Z1658 96),Z2962,(R u81 Z4290 81)⟩,⟨⟨(R Z720 u74 74),(R (R (R Z7202 u74 74) u82 82) u83 83),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2026,Z3326,(R u81 Z4586 81)⟩,⟨Z1201,(R u48 Z2254 48),Z3661,Z4931⟩,⟨Z1483,(R u112 Z2432 112),(R u81 Z4018 81),Z6155⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6306 u89 89),Z161,Z161⟩,(R u96 Z1556 96),(R u112 Z2485 112),(R u81 Z4106 81)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6898,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u98 Z1857 98),(R (R Z3073 u52 52) u59 59),(R u81 Z4378 81)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7309 u82 82) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2071 112),Z3437,(R u81 Z4674 81)⟩,⟨(R u96 Z1247 96),(R Z2319 u61 61),Z3761,Z5223⟩⟩,⟨⟨⟨Z288,(R Z6434 u83 83),Z288,Z288⟩,(R u96 Z1599 96),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u81 Z4174 81)⟩,⟨⟨Z600,Z7073,Z600,Z600⟩,(R u98 Z1951 98),(R u125 (R (R Z3157 u117 117) u121 121) 125),(R u81 Z4442 81)⟩,⟨⟨(R u116 Z1035 116),(R (R Z7423 u85 85) u89 89),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2165,Z3519,Z4736⟩,⟨(R (R Z1356 u74 74) u89 89),(R u48 Z2359 48),Z3864,Z6002⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6602,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1643 96),(R (R Z2866 u52 52) u54 54),(R u81 Z4238 81)⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7115 u85 85),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1993,(R u48 (R u32 Z3274 32) 48),(R u81 Z4530 81)⟩,⟨⟨Z1154,(R (R Z7575 u83 83) u85 85),Z1154,Z1154⟩,(R u123 Z2225 123),Z3614,Z4805⟩,⟨(R u32 Z1426 32),(R u48 Z2404 48),Z3886,Z6106⟩⟩,⟨⟨⟨Z403,(R (R Z6753 u74 74) u89 89),Z403,Z403⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z2984,(R u81 Z4306 81)⟩,⟨⟨Z745,(R (R Z7211 u74 74) u82 82),Z745,Z745⟩,Z2030,Z3335,(R u81 Z4610 81)⟩,⟨(R u32 Z1210 32),(R u112 Z2269 112),Z3675,Z4984⟩,⟨(R u125 Z1508 125),(R u112 Z2437 112),(R u81 Z4038 81),(R (R Z6178 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6338,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1560 96),(R u116 Z2672 116),(R u81 Z4122 81)⟩,⟨⟨Z557,(R Z7049 u74 74),Z557,Z557⟩,(R u116 Z1864 116),(R u123 (R u116 Z3080 116) 123),(R u81 Z4394 81)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7324 u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2079,Z3452,(R u81 Z4690 81)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u125 Z2335 125),Z3823,Z5286⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6458 u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1603 96),Z2795,(R u81 Z4190 81)⟩,⟨⟨(R Z617 u74 74),(R (R Z7083 u82 82) u85 85),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u98 Z1957 98),(R (R Z3182 u54 54) u61 61),(R u81 Z4458 81)⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7497 u82 82) u83 83),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R u98 Z2179 98),Z3540,Z4745⟩,⟨Z1362,(R u48 Z2364 48),Z3874,(R Z6035 u74 74)⟩⟩,⟨⟨⟨Z354,Z6638,Z354,Z354⟩,(R u96 Z1648 96),(R u118 (R u116 Z2878 116) 118),(R u81 Z4254 81)⟩,⟨⟨Z671,(R Z7125 u89 89),Z671,Z671⟩,Z2007,(R u112 (R u96 Z3309 96) 112),(R u81 Z4550 81)⟩,⟨⟨Z1164,(R Z7609 u83 83),Z1164,Z1164⟩,(R u123 Z2232 123),Z3618,Z4906⟩,⟨(R u96 Z1445 96),(R u48 Z2408 48),(R u81 Z3986 81),(R Z6118 u83 83)⟩⟩,⟨⟨⟨Z472,Z6771,Z472,Z472⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z2993 u114 114) u121 121),(R u81 Z4322 81)⟩,⟨⟨Z749,(R (R Z7234 u74 74) u85 85),Z749,Z749⟩,(R u48 Z2039 48),Z3385,(R u81 Z4626 81)⟩,⟨(R u32 Z1218 32),(R u112 Z2279 112),Z3703,Z5058⟩,⟨(R u32 Z1521 32),(R u48 Z2460 48),(R u81 Z4054 81),(R Z6198 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15609 ok15609)
