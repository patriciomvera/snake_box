import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25751 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9371720692151699734552) (lf 1138821) (lf 1138821)) (node (lf 7583703081) (lf 9372081006510169096264) (lf 7583703081) (lf 7583703081)) (node (lf 8929206034056162730178) (lf 141303753916526) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 114852675792886373586534460) (lf 882790196742488090) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 96216999387275) (lf 8043735265026314502172) (lf 96216999387275) (lf 96216999387275)) (node (lf 104466222637210) (lf 88520081440780) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909905995) (lf 76973196328972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309863) (lf 7453376426261984362564) (lf 3309863) (lf 3309863))) (node (node (lf 972878685320454280) (lf 8855220876281263800364) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105505) (lf 141303619682324) (lf 2105505) (lf 2105505)) (node (lf 16711753897) (lf 882790193923571732) (lf 16711753897) (lf 16711753897)) (lf 3244399)) (node (node (lf 12148121733) (lf 9298140893534214635566) (lf 12148121733) (lf 12148121733)) (node (lf 44535388921869) (lf 141303753916458) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905641074869) (lf 1126015363751493652) (lf 136905641074869) (lf 136905641074869)) (lf 927848738104918074))) (node (node (node (lf 84122371432581) (lf 9372080980121890029592) (lf 84122371432581) (lf 84122371432581)) (node (lf 16443220149) (lf 9150548944137946316878) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319301) (lf 74769609424904) (lf 134704470319301) (lf 134704470319301)) (node (lf 140754603131070) (lf 1107976775717503014) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 26939175854089) (lf 7600833264370896437278) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107373) (lf 1157554856002420748) (lf 12685107373) (lf 12685107373)) (node (lf 120410617757850) (lf 1062927584632930318) (lf 120410617757850) (lf 120410617757850)) (lf 3424565)) (node (node (lf 837756402579759242) (lf 9298077842039919706156) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 954873085387358340) (lf 88520753266710) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129722466349) (lf 91266847391764) (lf 62129722466349) (lf 62129722466349)) (lf 3473785)) (node (node (lf 1384489) (lf 9371864822732938641460) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 17247879218) (lf 130306155323589) (lf 130306155323589)) (node (lf 140204444672215) (lf 9076491721079005593622) (lf 140204444672215) (lf 140204444672215)) (lf 1144052856904466556))) (node (node (node (lf 10403045515) (lf 9371657643955939688476) (lf 10403045515) (lf 10403045515)) (node (lf 1107989974287311014) (lf 9298239996915272777818) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748119) (lf 945830694041829384) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 891820483057057842) (lf 3547567) (lf 3547567))) (node (node (lf 679959) (lf 7822257243650597011486) (lf 679959) (lf 679959)) (node (lf 8523341871) (lf 141296773971982) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 7748380186566983991310) (lf 6376087583) (lf 6376087583)) (lf 3227975)) (node (node (lf 846764701413228684) (lf 6863008546213539004462) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490512069) (lf 1157560354500165658) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574799) (lf 111055640870932) (lf 69826572574799) (lf 69826572574799)) (lf 3383707)) (node (node (lf 163831125229611) (lf 9371900852629469298742) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912858300559) (lf 909835987185123398) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130777) (lf 7453367393773962166294) (lf 16712130777) (lf 16712130777)) (lf 7379472327789397770256))) (node (node (node (lf 112710479093893) (lf 9371765730346996776988) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622839) (lf 725162012505718792) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 909804095509004300) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 1062960569982206002) (lf 3424537) (lf 3424537))) (node (node (lf 100615985504407) (lf 8043744273325080887326) (lf 100615985504407) (lf 100615985504407)) (node (lf 1056817) (lf 88521021014036) (lf 1056817) (lf 1056817)) (node (lf 1777873) (lf 693636807732150292) (lf 1777873) (lf 1777873)) (lf 3424597)) (node (node (lf 720663361889681550) (lf 7600977388355065577518) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 181425459019851) (lf 1157559255793827878) (lf 181425459019851) (lf 181425459019851)) (node (lf 16443662547) (lf 945864778902454292) (lf 16443662547) (lf 16443662547)) (lf 1135014318682636312)) (node (node (lf 61026049810471) (lf 8043735281518988918842) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416017) (lf 1157560357721391178) (lf 5436416017) (lf 5436416017)) (node (lf 139105067032763) (lf 7748380193164053757978) (lf 139105067032763) (lf 139105067032763)) (lf 9371846788543219826704)))) (node (node (node (node (lf 9463472261) (lf 9371765728147973521432) (lf 9463472261) (lf 9463472261)) (node (lf 11879702673) (lf 8855392030659290234956) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970954113218) (lf 1157560360539963508) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153060609606910140) (lf 9076861018447473901594) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 96217938911371) (lf 8855419025868775440412) (lf 96217938911371) (lf 96217938911371)) (node (lf 137451571470490) (lf 747686058225090572) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626341195803) (lf 882782500161093644) (lf 67626341195803) (lf 67626341195803)) (node (lf 3506473) (lf 8707809069770579001418) (lf 3506473) (lf 3506473))) (node (node (lf 50029859676187) (lf 9371765739143089799212) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663171) (lf 747686058896179222) (lf 1663171) (lf 1663171)) (node (lf 16644636840) (lf 1062934181702746132) (lf 16644636840) (lf 16644636840)) (lf 3375473)) (node (node (lf 12081004676) (lf 9372026949020989390894) (lf 12081004676) (lf 12081004676)) (node (lf 51132458688525) (lf 107760797122610) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117027414004367540) (lf 1126029657402867732) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 963880284506996808))) (node (node (node (lf 92919001391241) (lf 6641539521041959993372) (lf 92919001391241) (lf 92919001391241)) (node (lf 65424633258023) (lf 9150666037728258162766) (lf 65424633258023) (lf 65424633258023)) (node (lf 134154915848388) (lf 909801896485748744) (lf 134154915848388) (lf 134154915848388)) (node (lf 1056889) (lf 9002920926362240368678) (lf 1056889) (lf 1056889))) (node (node (lf 82209907429036952849055752) (lf 6862972508620426952734) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 1157559254048997388) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 5682272792713718054926) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 981886983952621706) (lf 9371900847131911159852) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 179226167279687) (lf 1157560354231730198) (lf 179226167279687) (lf 179226167279687)) (node (lf 68726792233005) (lf 3355787284) (lf 68726792233005) (lf 68726792233005)) (lf 3219847)) (node (node (lf 12416524455) (lf 9297996782744185028662) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697804) (lf 141304022384690) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 135805995245751) (lf 82466727870486) (lf 135805995245751) (lf 135805995245751)) (lf 6862891436130552741904))) (node (node (node (lf 1155085) (lf 7379472334386467536924) (lf 1155085) (lf 1155085)) (node (lf 1107989974220062870) (lf 9372063014101892137072) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116164759) (lf 1107960283043086344) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178765) (lf 107759522054194) (lf 3178765) (lf 3178765))) (node (node (lf 1946361877) (lf 9150422816960100646942) (lf 1946361877) (lf 1946361877)) (node (lf 12819325087) (lf 891801246435426318) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 909805195020877838) (lf 8523604047) (lf 8523604047)) (lf 3539273)) (node (node (lf 34636696870935) (lf 8855256906177794457646) (lf 34636696870935) (lf 34636696870935)) (node (lf 14564270279) (lf 91270270042150) (lf 14564270279) (lf 14564270279)) (node (lf 1648386740367253550) (lf 134148203626516) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3539327)) (node (node (lf 90673421238059478307651596) (lf 9372026953419035902006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936862535504150670) (lf 141300532625478) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056315) (lf 9076680872263355498518) (lf 2056315) (lf 2056315)) (lf 6715398548333900709904))) (node (node (node (lf 7526974222789667537028) (lf 8855274910680699322396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416524441) (lf 88519813251080) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1107962482066096140) (lf 14564384981) (lf 14564384981)) (node (lf 3391773) (lf 1126010965704917042) (lf 3391773) (lf 3391773))) (node (node (lf 100066162573463) (lf 9371927861033094037534) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564849) (lf 10804871188) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 882787994900283412) (lf 1712289) (lf 1712289)) (lf 3359067)) (node (node (lf 1318945) (lf 7896134300734210031662) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 17247387690) (lf 129207314784459) (lf 129207314784459)) (node (lf 1126035163149394130) (lf 1107994367903711252) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 963877533110681628)) (node (node (lf 105015105872015) (lf 9298140900131284402234) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 141301337931858) (lf 16174948559) (lf 16174948559)) (node (lf 9372081034555501134042) (lf 84665751126042) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 9372026932528314974224)))) (node (node (node (node (lf 13221601413) (lf 8855355973274968883224) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 9298140910026889052236) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158293) (lf 1157562559697469558) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243663455) (lf 91262820892710) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 783713206245908618) (lf 9150666010240467468316) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094124061) (lf 88520081686540) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 693632409685622798) (lf 67626072629275) (lf 67626072629275)) (lf 3309867)) (node (node (lf 50031738740763) (lf 9297996777246626889772) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704851525) (lf 88520752775190) (lf 5704851525) (lf 5704851525)) (node (lf 16846250187) (lf 1125984577425457172) (lf 16846250187) (lf 16846250187)) (lf 3482023)) (node (node (lf 161631833489447) (lf 7527091336166825705524) (lf 161631833489447) (lf 161631833489447)) (node (lf 100344237589254090412032012) (lf 111061479538738) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69827109511255) (lf 1108019656671526932) (lf 69827109511255) (lf 69827109511255)) (lf 1144026468625399884))) (node (node (node (lf 756688309946753156) (lf 7526983236581629083676) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 93696104730989123407855638) (lf 9372081009808703979598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 1125974681820758024) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105593) (lf 115454224252970) (lf 2105593) (lf 2105593))) (node (node (lf 7674638256168252850312) (lf 8855220868584682405918) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564735) (lf 141296773791758) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 7453160223793056235534) (lf 8389369941) (lf 8389369941)) (lf 3473729)) (node (node (lf 51129237069845) (lf 9371927868729675431980) (lf 51129237069845) (lf 51129237069845)) (node (lf 113263121064130) (lf 88521021210650) (lf 113263121064130) (lf 113263121064130)) (node (lf 139104396091565) (lf 115454224187412) (lf 139104396091565) (lf 139104396091565)) (lf 3375485)) (node (node (lf 12416524455) (lf 7896125297933001785398) (lf 12416524455) (lf 12416524455)) (node (lf 52232104534087) (lf 1157540566109143108) (lf 52232104534087) (lf 52232104534087)) (node (lf 1144050661371592886) (lf 909809593067388950) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371648630159615164432))) (node (node (node (lf 42334217805837) (lf 9371720694350722990108) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 141303082745889) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068054) (lf 639588116256112652) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244303) (lf 909835981346619442) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 7600959365160463040542) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 945844441963970574) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 1098956382189010958) (lf 778329) (lf 778329)) (lf 3260747)) (node (node (lf 52231030431771) (lf 7600896323561772761134) (lf 52231030431771) (lf 52231030431771)) (node (lf 14564270277) (lf 1157533967026012198) (lf 14564270277) (lf 14564270277)) (node (lf 13577380161132323012656) (lf 909834881834975252) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 878294295977984016)) (node (node (lf 130304007577741) (lf 8043699252721969889338) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1157562556476244038) (lf 1712209) (lf 1712209)) (node (lf 69827243499579) (lf 9076707893861119770646) (lf 69827243499579) (lf 69827243499579)) (lf 7822203192758487072784))) (node (node (node (lf 7527046286980976582788) (lf 8043681221830785957916) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 67624059232299) (lf 88519813742600) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368585) (lf 9224065668171392303116) (lf 14564368585) (lf 14564368585)) (node (lf 3359007) (lf 1108000964973576242) (lf 3359007) (lf 3359007))) (node (node (lf 117659959279767) (lf 9371765736944066543656) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548465) (lf 141300398063636) (lf 1548465) (lf 1548465)) (node (lf 16242262210) (lf 1062931982679457812) (lf 16242262210) (lf 16242262210)) (lf 3408225)) (node (node (lf 270353) (lf 9371873826633658515502) (lf 270353) (lf 270353)) (node (lf 129206509461643) (lf 111061479538730) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727597867061) (lf 111058056986644) (lf 68727597867061) (lf 68727597867061)) (lf 963877533244899358)) (node (node (lf 104465417232526) (lf 9298276008120105762874) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027432081) (lf 141303082762348) (lf 14027432081) (lf 14027432081)) (node (lf 9298289549712696230074) (lf 891797393312727066) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 5829873772398985314328)))) (node (node (node (node (lf 40133852274697) (lf 9150666008041444212760) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950966136882) (lf 9298276018015710412876) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 102762974726248130400632852) (lf 639585917232857096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 115457138711704186097745982) (lf 945847186716246054) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 927837191354310794) (lf 6862945487022662680606) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094009373) (lf 1157533965281181708) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 882783596853755918) (lf 120410684874907) (lf 120410684874907)) (lf 3457325)) (node (node (lf 102814874558603) (lf 7822338316140471222316) (lf 102814874558603) (lf 102814874558603)) (node (lf 112713432342661) (lf 909815645481811990) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584194637) (lf 891803990382395412) (lf 7584194637) (lf 7584194637)) (lf 3277175)) (node (node (lf 100067236446375) (lf 7822257255745224917044) (lf 100067236446375) (lf 100067236446375)) (node (lf 130306155323595) (lf 129753177489458) (lf 130306155323595) (lf 130306155323595)) (node (lf 1684415537923154006) (lf 693636809342795798) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 1135023667417153620))) (node (node (node (lf 900812294652559497) (lf 8043492070646436053020) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 105015642742935) (lf 9150666042126304673878) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 74770146476040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3416479) (lf 135247849472042) (lf 3416479) (lf 3416479))) (node (node (lf 417813) (lf 9371765731446508404766) (lf 417813) (lf 417813)) (node (lf 8523341883) (lf 1157509776159227918) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 9076473702282449567758) (lf 8389369885) (lf 8389369885)) (lf 3178821)) (node (node (lf 85837127663781805736280084) (lf 9372062976718496792620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 1157554856941944858) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399415980) (lf 135247849406484) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3473789)) (node (node (lf 1384585) (lf 7896134305132256542774) (lf 1384585) (lf 1384585)) (node (lf 61028197523471) (lf 1157559257807093828) (lf 61028197523471) (lf 61028197523471)) (node (lf 13872528070710259286072) (lf 1098960780235522070) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 7526983229984559317008))) (node (node (node (lf 112711552835723) (lf 6862999529118679597084) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639513) (lf 725156514947497992) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 76968632680460) (lf 8120901719) (lf 8120901719)) (node (lf 3457297) (lf 1098987168514752562) (lf 3457297) (lf 3457297))) (node (node (lf 47830836387863) (lf 8855355976573503766558) (lf 47830836387863) (lf 47830836387863)) (node (lf 516153) (lf 141296774529038) (lf 516153) (lf 516153)) (node (lf 729169) (lf 8707754993589701623822) (lf 729169) (lf 729169)) (lf 3457357)) (node (node (lf 86441664369572614550798350) (lf 9150422825756193669166) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663051) (lf 1157540564095877158) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 1098986069003108372) (lf 16174948529) (lf 16174948529)) (lf 963877532305375248)) (node (node (lf 130304812884109) (lf 8043708259921224646714) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465169) (lf 111061479833674) (lf 5436465169) (lf 5436465169)) (node (lf 139105067229403) (lf 9076897045045469675542) (lf 139105067229403) (lf 139105067229403)) (lf 8043618164838932889616))) (node (node (node (lf 43433863553039) (lf 8855355975473992138780) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924949035) (lf 1125988426656464904) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564270233) (lf 891789696731332620) (lf 14564270233) (lf 14564270233)) (node (lf 3162407) (lf 1108015258624950322) (lf 3162407) (lf 3162407))) (node (node (lf 84628054252200188107210760) (lf 9372026945722454507560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515681) (lf 141301337702420) (lf 1515681) (lf 1515681)) (node (lf 195720855257156) (lf 1125982378402168852) (lf 195720855257156) (lf 195720855257156)) (lf 3514795)) (node (node (lf 1319057) (lf 9150548926545760272430) (lf 1319057) (lf 1319057)) (node (lf 8634058123378647646346) (lf 10805428266) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727329169461) (lf 1062964968028782612) (lf 68727329169461) (lf 68727329169461)) (lf 1135014320695902262)) (node (node (lf 7583703087) (lf 8855355999663247949896) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1157562559026380908) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658419804) (lf 84669777723418) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 9371648634557661675544))))) (node (node (node (node (node (lf 1597573) (lf 6715398552731947221016) (lf 1597573) (lf 1597573)) (node (lf 7583703057) (lf 8855365009061525962828) (lf 7583703057) (lf 7583703057)) (node (lf 981902380739748034) (lf 137449758998638) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139105067245805) (lf 9076680874462378754074) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 113809185431691) (lf 9298113862040845713436) (lf 113809185431691) (lf 113809185431691)) (node (lf 137451705696443) (lf 141296639574028) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909905947) (lf 1098955282677383180) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326247) (lf 9002920943954426413126) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 9297942734051098345516) (lf 1269787) (lf 1269787)) (node (lf 9445588753034933305504) (lf 137449758998548) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16644964552) (lf 891797393312530452) (lf 16644964552) (lf 16644964552)) (lf 3285391)) (node (node (lf 12081004712) (lf 9371927869829187059758) (lf 12081004712) (lf 12081004712)) (node (lf 59928551710789) (lf 141304022384682) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664330421) (lf 129749754937364) (lf 139104664330421) (lf 139104664330421)) (lf 963877535123947578))) (node (node (node (lf 110510650499205) (lf 6198817663272125448220) (lf 110510650499205) (lf 110510650499205)) (node (lf 134153036562613) (lf 9371909873022863589454) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098997070630109380) (lf 74770146295816) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105473) (lf 1125991174495420454) (lf 2105473) (lf 2105473))) (node (node (lf 44531361882121) (lf 8043555122140730982430) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107357) (lf 88520082178060) (lf 12685107357) (lf 12685107357)) (node (lf 137453652033690) (lf 78072707710990) (lf 137453652033690) (lf 137453652033690)) (lf 3359031)) (node (node (lf 981871590655615114) (lf 9371864818334892130348) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 954875284410613892) (lf 141297311399958) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8389501005) (lf 1098969576328445972) (lf 8389501005) (lf 8389501005)) (lf 3506553)) (node (node (lf 10920724719606218145800) (lf 9372026952319524274228) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 130305886822541) (lf 134151224066098) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204444672183) (lf 9224065673668950442006) (lf 140204444672183) (lf 140204444672183)) (lf 9371630615761105649680))) (node (node (node (lf 13624270987) (lf 6862945485923151052828) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287310998) (lf 9372026973210245202010) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441649815) (lf 1062924286098292744) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 909834881834975282) (lf 3383707) (lf 3383707))) (node (node (lf 417819) (lf 7896044219945569435678) (lf 417819) (lf 417819)) (node (lf 8523341855) (lf 88520215904270) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 78068681359374) (lf 6376054863) (lf 6376054863)) (lf 3260743)) (node (node (lf 103364831715468) (lf 7600878309163263246382) (lf 103364831715468) (lf 103364831715468)) (node (lf 110514274869385) (lf 1157562553523453978) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574767) (lf 115454224252948) (lf 69826572574767) (lf 69826572574767)) (lf 3408255)) (node (node (lf 1417261) (lf 9371909859828724056118) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1157536168196784198) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712114393) (lf 7748515298953851863062) (lf 16712114393) (lf 16712114393)) (lf 7527046280379342618640))) (node (node (node (lf 112711552835717) (lf 7527109337371195686940) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622761) (lf 1157516372826439688) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 945832893064839180) (lf 8120901705) (lf 8120901705)) (node (lf 3473689) (lf 111058056986674) (lf 3473689) (lf 3473689))) (node (node (lf 118208171548823) (lf 8855419026968287068190) (lf 118208171548823) (lf 118208171548823)) (node (lf 96718788214909369626001440) (lf 141297579147284) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 747680004065902612) (lf 2105561) (lf 2105561)) (lf 3539285)) (node (node (lf 855771900802187414) (lf 8855355985369596788782) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 120410416455883) (lf 1157560355305472038) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846348531) (lf 1062958370958917652) (lf 16846348531) (lf 16846348531)) (lf 878288799225069596)) (node (node (lf 61026049810447) (lf 9371909862027747311674) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965201) (lf 1157562556744679498) (lf 7583965201) (lf 7583965201)) (node (lf 140204578791643) (lf 747682207921127450) (lf 140204578791643) (lf 140204578791643)) (lf 7600977371862391160848)))) (node (node (node (node (lf 1122437) (lf 8043618169236979400728) (lf 1122437) (lf 1122437)) (node (lf 16174686383) (lf 9298113888429124780108) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 1126034058066739316) (lf 1744981) (lf 1744981)) (node (lf 1153060609204256956) (lf 9224434971037418749978) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 113810124955787) (lf 9150566931048665137180) (lf 113810124955787) (lf 113810124955787)) (node (lf 137451705688218) (lf 1157516373094875148) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626072694859) (lf 8707754992490189996044) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195179) (lf 9002956974950468698186) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 7527109346167288709164) (lf 50031738724379) (lf 50031738724379)) (node (lf 1728707) (lf 1157516373765963798) (lf 1728707) (lf 1728707)) (node (lf 136355549610152) (lf 84669777526804) (lf 136355549610152) (lf 136355549610152)) (lf 3408241)) (node (node (lf 1368103) (lf 9298276001523035996206) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 141300398063666) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135041812513849524) (lf 134148204118036) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1135017070347386952))) (node (node (node (lf 110511187435657) (lf 6715326497336932417564) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258007) (lf 9298239990318203011150) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 945830694041583624) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 107756703334442) (lf 1056881) (lf 1056881))) (node (node (lf 79724190736521) (lf 7379481342685233922078) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 1125988426924900364) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 675618012249899022) (lf 8389369947) (lf 8389369947)) (lf 3375425)) (node (node (lf 1286173) (lf 9371909854331165917228) (lf 1286173) (lf 1286173)) (node (lf 179226167328839) (lf 1157562553255018518) (lf 179226167328839) (lf 179226167328839)) (node (lf 132507057873101) (lf 107756703268884) (lf 132507057873101) (lf 132507057873101)) (lf 3277179)) (node (node (lf 11342766217) (lf 9371783759039157452854) (lf 11342766217) (lf 11342766217)) (node (lf 1062963875027648652) (lf 891820489163980868) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1144050661371822294) (lf 909809593067323414) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7379400270195359711248))) (node (node (node (lf 24740957921293) (lf 7527046286976412385308) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655849) (lf 9372081028500401651824) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 1125974681821003784) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293453) (lf 1098986069003108402) (lf 3293453) (lf 3293453))) (node (node (lf 29139004497941) (lf 9297996769550045495326) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325179) (lf 1157533965415399438) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 945833992576712718) (lf 6375989279) (lf 6375989279)) (lf 3162443)) (node (node (lf 52228882915351) (lf 9150404811357684154414) (lf 52228882915351) (lf 52228882915351)) (node (lf 13490512009) (lf 141298384650278) (lf 13490512009) (lf 13490512009)) (node (lf 1648379043718479918) (lf 135247849472020) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 878285499884830736)) (node (node (lf 11068532865974057410572) (lf 9372062982216054931510) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114363102478478) (lf 1098987171535028294) (lf 114363102478478) (lf 114363102478478)) (node (lf 69827377979483) (lf 9002902903167637831702) (lf 69827377979483) (lf 69827377979483)) (lf 7379481334988652527632))) (node (node (node (lf 7527046280383705464964) (lf 9150422815860589019164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622825) (lf 1157532865501102088) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 1125976880844013580) (lf 14564384969) (lf 14564384969)) (node (lf 3440925) (lf 1062964968028782642) (lf 3440925) (lf 3440925))) (node (node (lf 117658348617879) (lf 9150666011339979096094) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564833) (lf 17247322132) (lf 1564833) (lf 1564833)) (node (lf 140751985574048) (lf 891795194289242132) (lf 140751985574048) (lf 140751985574048)) (lf 3490139)) (node (node (lf 270367) (lf 8855364992568851546158) (lf 270367) (lf 270367)) (node (lf 120410282221707) (lf 141300398063658) (lf 120410282221707) (lf 120410282221707)) (node (lf 2007157) (lf 1126008766681628692) (lf 2007157) (lf 2007157)) (lf 1135014318951071772)) (node (node (lf 855780697969049742) (lf 9371927876426256826426) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 1157559258746617938) (lf 14027448465) (lf 14027448465)) (node (lf 9372081034555501134010) (lf 882790193923702810) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 9298275985030361579536)))) (node (node (node (node (lf 1613957) (lf 9298077831044803428376) (lf 1613957) (lf 1613957)) (node (lf 16174686353) (lf 9371927886321861476428) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 630578715964833800) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827243663423) (lf 882796790993535014) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 927828394321764490) (lf 9372026939125384740892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107771) (lf 882794047046451212) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961242) (lf 747675606019375118) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326251)) (node (node (lf 6107389979) (lf 9371783753541599313964) (lf 6107389979) (lf 6107389979)) (node (lf 5704884293) (lf 141297310908438) (lf 5704884293) (lf 5704884293)) (node (lf 137454793089226) (lf 91262283989012) (lf 137454793089226) (lf 137454793089226)) (lf 3506545)) (node (node (lf 161631833538599) (lf 8855256909476329340980) (lf 161631833538599) (lf 161631833538599)) (node (lf 100344827939109294114947084) (lf 141300800766002) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69827109511223) (lf 1126034055449444372) (lf 69827109511223) (lf 69827109511223)) (lf 963883583041880142))) (node (node (node (lf 900803498022609028) (lf 7600770212876601507868) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 93696104730989123407757334) (lf 9372026969911710318676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 675614714251886600) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105585) (lf 129749620244522) (lf 2105585) (lf 2105585))) (node (node (lf 7674638256168252833928) (lf 6862999530218191224862) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341815) (lf 725162012908371982) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 8707538820807587446798) (lf 6241820701) (lf 6241820701)) (lf 3506497)) (node (node (lf 33537051025421) (lf 9150666019036560490540) (lf 33537051025421) (lf 33537051025421)) (node (lf 117661167575234) (lf 141297579343898) (lf 117661167575234) (lf 117661167575234)) (node (lf 132507057627309) (lf 129749620178964) (lf 132507057627309) (lf 132507057627309)) (lf 3391869)) (node (node (lf 11342766217) (lf 8855355989767643299894) (lf 11342766217) (lf 11342766217)) (node (lf 61028197556295) (lf 1157554859760517188) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144050111280234678) (lf 945838390623223830) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 6346391609265000529936))) (node (node (node (lf 1207006484530069517) (lf 7600842270470639566876) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639541) (lf 141303753916449) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270018969750) (lf 675616911396077580) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293455) (lf 945864778902454322) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 8043681222930297585694) (lf 1237015) (lf 1237015)) (node (lf 12819226783) (lf 1062938032275816462) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 7453367389375915655182) (lf 778321) (lf 778321)) (lf 3293515)) (node (node (lf 34636696838159) (lf 7896044228741662457902) (lf 34636696838159) (lf 34636696838159)) (node (lf 13490495625) (lf 909818394999078950) (lf 13490495625) (lf 13490495625)) (node (lf 13577380161132188794928) (lf 945863679390810132) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 878301992559493136)) (node (node (lf 12684992653) (lf 8855355991966666555450) (lf 12684992653) (lf 12684992653)) (node (lf 5436465229) (lf 945866983227408458) (lf 5436465229) (lf 5436465229)) (node (lf 1702429936701104218) (lf 9224281846451064619030) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 8855220860888101011472))) (node (node (node (lf 1171471) (lf 7822338307344378200092) (lf 1171471) (lf 1171471)) (node (lf 67624059232283) (lf 141296371875848) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 747674507313201164) (lf 16711885013) (lf 16711885013)) (node (lf 3408159) (lf 1126015363751493682) (lf 3408159) (lf 3408159))) (node (node (lf 13745439023113) (lf 8043618178033072422952) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548449) (lf 108862456250388) (lf 1548449) (lf 1548449)) (node (lf 958573) (lf 82470754238484) (lf 958573) (lf 958573)) (lf 3440993)) (node (node (lf 1319071) (lf 8043735274921919152174) (lf 1319071) (lf 1319071)) (node (lf 8634058124478226456770) (lf 141300800765994) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121131061) (lf 1098989367538040852) (lf 8121131061) (lf 8121131061)) (lf 900827139132686376)) (node (node (lf 855780697969049742) (lf 9372062984415078187066) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948553) (lf 1157559260491448428) (lf 16174948553) (lf 16174948553)) (node (lf 9372076526007534436538) (lf 909811792090644506) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 6862891440528599253016)))) (node (node (node (node (lf 40134926082057) (lf 9372026936926361485336) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568025198314593337364) (lf 9372062994310682837068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 675614712372822024) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754603163894) (lf 1062940778772709414) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 1187857) (lf 8043537107742221467678) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 1157536164304470028) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855771) (lf 891790796242714638) (lf 138003407855771) (lf 138003407855771)) (lf 3506477)) (node (node (lf 120407060603019) (lf 8043699245025388494892) (lf 120407060603019) (lf 120407060603019)) (node (lf 117111478853765) (lf 1157536164975558678) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584194605) (lf 909818389160312852) (lf 7584194605) (lf 7584194605)) (lf 3408249)) (node (node (lf 11678318759) (lf 8043618184630142189620) (lf 11678318759) (lf 11678318759)) (node (lf 130305886871749) (lf 141303082745906) (lf 130305886871749) (lf 130305886871749)) (node (lf 1684412239320891446) (lf 7231817313704694988822) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1135024766928781398))) (node (node (node (lf 9597722763) (lf 8855148809891132719132) (lf 9597722763) (lf 9597722763)) (node (lf 135802505322663) (lf 9372026971011221946454) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038389123694614) (lf 882780298319118344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3449251) (lf 137447141163050) (lf 3449251) (lf 3449251))) (node (node (lf 679957) (lf 7379535385880762466334) (lf 679957) (lf 679957)) (node (lf 4228309039) (lf 747686058359308302) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 9224047654872394416142) (lf 6376087639) (lf 6376087639)) (lf 3293509)) (node (node (lf 85837127663781805736280076) (lf 9372080991117006307372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12101460473106039078920) (lf 88521021702170) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1080994218401956012) (lf 137447141097492) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3506557)) (node (node (lf 32438747504683) (lf 9150512902146787754038) (lf 32438747504683) (lf 32438747504683)) (node (lf 100948774286038799349235726) (lf 1157560357318737988) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13872528070710125068344) (lf 1107967979624480790) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 8043492064049366286352))) (node (node (node (lf 95118293082253) (lf 8043591149838238384156) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 1157502079175065608) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 76969169551372) (lf 5973401625) (lf 5973401625)) (node (lf 3490065) (lf 1107994367903711282) (lf 3490065) (lf 3490065))) (node (node (lf 47832447000599) (lf 9298077834343338311710) (lf 47832447000599) (lf 47832447000599)) (node (lf 516145) (lf 1157559254183215118) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 9002902898769591320590) (lf 1056857) (lf 1056857)) (lf 3490125)) (node (node (lf 86441664369572614550765582) (lf 9297996778346138517550) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 50033081294923) (lf 1157554857747251238) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153054011597390000) (lf 1107993268392067092) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1135014318145765392)) (node (node (lf 1062952877965025420) (lf 8855364999165921312826) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965261) (lf 141300801060938) (lf 7583965261) (lf 7583965261)) (node (lf 139105067229371) (lf 747682203357724698) (lf 139105067229371) (lf 139105067229371)) (lf 9371783738148436525072))) (node (node (node (lf 43433863667727) (lf 9298077833243826683932) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949019) (lf 1157562552315494408) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 909804095509250060) (lf 16711884953) (lf 16711884953)) (node (lf 3211559) (lf 1126029657402867762) (lf 3211559) (lf 3211559))) (node (node (lf 84628054252200188107194376) (lf 9372080988917983051816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105529) (lf 129753177489428) (lf 2105529) (lf 2105529)) (node (lf 16712081609) (lf 747682203089190932) (lf 16712081609) (lf 16712081609)) (lf 3539297)) (node (node (lf 12148121769) (lf 9371909855430677545006) (lf 12148121769) (lf 12148121769)) (node (lf 8634058124478159274122) (lf 17247879210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905641320629) (lf 115456103563284) (lf 136905641320629) (lf 136905641320629)) (lf 1144021519950659638)) (node (node (lf 3288702993) (lf 9298077857433082495048) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 134151224066158) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658419772) (lf 1098962979258777626) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 6862900447727854010392))))) (node (node (node (node (node (lf 1597579) (lf 7600842268271616311320) (lf 1597579) (lf 1597579)) (node (lf 11879702701) (lf 9298086866831360507980) (lf 11879702701) (lf 11879702701)) (node (lf 1089988771796639938) (lf 141304022384750) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664527037) (lf 9224254827052323602458) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 113810124972175) (lf 9371900838335818137628) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126004373065261210) (lf 1157507577001721868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195851) (lf 1107962482066341900) (lf 67626341195851) (lf 67626341195851)) (node (lf 3424553) (lf 1062958371093446726) (lf 3424553) (lf 3424553))) (node (node (lf 2080612379) (lf 9371729710346070769708) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 141304022384660) (lf 1614019) (lf 1614019)) (node (lf 16644964520) (lf 909811792090447892) (lf 16644964520) (lf 16644964520)) (lf 3309935)) (node (node (lf 11544100996) (lf 9150666020136072118318) (lf 11544100996) (lf 11544100996)) (node (lf 42336231399437) (lf 107756703334433) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135043461982863572) (lf 1099008059235991572) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 981891933633462330))) (node (node (node (lf 92919001325701) (lf 6346391615862070296604) (lf 92919001325701) (lf 92919001325701)) (node (lf 1499191) (lf 9298140911126400680014) (lf 1499191) (lf 1499191)) (node (lf 118761551708356) (lf 882780298318872584) (lf 118761551708356) (lf 118761551708356)) (node (lf 1056895) (lf 7453367402570055188518) (lf 1056895) (lf 1056895))) (node (node (lf 82209907429036952849072140) (lf 9371720695450234617886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 141296640311308) (lf 12685058221) (lf 12685058221)) (node (lf 137453651968154) (lf 1098956382188765198) (lf 137453651968154) (lf 137453651968154)) (lf 3506487)) (node (node (lf 981886983952629915) (lf 8855364991469339918380) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1630279) (lf 1157559254720086038) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 1107976775717404692) (lf 8389500973) (lf 8389500973)) (lf 3539321)) (node (node (lf 1333096279248805896) (lf 9372080995515052818484) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1062963875027697860) (lf 141303619682354) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905775308983) (lf 747680004871340054) (lf 136905775308983) (lf 136905775308983)) (lf 5829873768000938803216))) (node (node (node (lf 13624369291) (lf 8043537106642709839900) (lf 13624369291) (lf 13624369291)) (node (lf 1107986675685179542) (lf 9372081016405773746266) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116164807) (lf 74774173073416) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 945863679390810162) (lf 3178761) (lf 3178761))) (node (node (lf 679963) (lf 8043618172535514284062) (lf 679963) (lf 679963)) (node (lf 12819325111) (lf 882794047180668942) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 882783596854001678) (lf 8523604055) (lf 8523604055)) (lf 3293511)) (node (node (lf 1302559) (lf 7822239238048180518958) (lf 1302559) (lf 1302559)) (node (lf 14027399367) (lf 91270269976614) (lf 14027399367) (lf 14027399367)) (node (lf 62129856700463) (lf 129749620244500) (lf 62129856700463) (lf 62129856700463)) (lf 3473791)) (node (node (lf 59926672416811) (lf 9298140897932261146678) (lf 59926672416811) (lf 59926672416811)) (node (lf 113813078204559) (lf 1157554859894734918) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114361) (lf 8707745990788493377558) (lf 16712114361) (lf 16712114361)) (lf 7600833256674315042832))) (node (node (node (lf 112711552966797) (lf 7822257242551085383708) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622745) (lf 88519813185544) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1062926485121302540) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 1098989367538040882) (lf 3490073) (lf 3490073))) (node (node (lf 118209782161559) (lf 9150566932148176764958) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 91270269943828) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 82466190835732) (lf 1777825) (lf 1777825)) (lf 3424599)) (node (node (lf 855771900802187406) (lf 9371864819434403758126) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 129206509478091) (lf 1157562554328760358) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880275) (lf 108859033698324) (lf 16577880275) (lf 16577880275)) (lf 878304192388087836)) (node (node (lf 61026049777679) (lf 8855419042361449857082) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 1062964971585765458) (lf 14027448525) (lf 14027448525)) (node (lf 138005018534075) (lf 9076545766473557393434) (lf 138005018534075) (lf 138005018534075)) (lf 9371864802941729341456)))) (node (node (node (node (lf 13221568645) (lf 9371783742546483036184) (lf 13221568645) (lf 13221568645)) (node (lf 11879686313) (lf 9371900864724097204300) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158341) (lf 1157562559563251828) (lf 64327135158341) (lf 64327135158341)) (node (lf 2089087) (lf 1098962979259269146) (lf 2089087) (lf 2089087))) (node (node (lf 113811198697611) (lf 9298140883638609985564) (lf 113811198697611) (lf 113811198697611)) (node (lf 4094124085) (lf 88520081621004) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 1098955282677874700) (lf 50033349713947) (lf 50033349713947)) (lf 3244331)) (node (node (lf 3959676955) (lf 8043618180232095678508) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 88520752709654) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1098962979258581012) (lf 16846266603) (lf 16846266603)) (lf 3441009)) (node (node (lf 30239724216359) (lf 9372062977818008420398) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 108862456250418) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135043461982617780) (lf 135247849963540) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 963882483530252364))) (node (node (node (lf 110512261177481) (lf 6862900449926877265948) (lf 110512261177481) (lf 110512261177481)) (node (lf 65425170161703) (lf 9372026966613175435342) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106587159) (lf 74774172827656) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105599) (lf 108856349179946) (lf 2105599) (lf 2105599))) (node (node (lf 7674566190327676371080) (lf 7600842271570151194654) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091053) (lf 1157562552583929868) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 675618012786769934) (lf 6241869853) (lf 6241869853)) (lf 3408193)) (node (node (lf 15944730714125) (lf 8855419034664868462636) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 1157516374034399258) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507057873069) (lf 108856349114388) (lf 132507057873069) (lf 132507057873069)) (lf 3309947)) (node (node (lf 1384615) (lf 9371846809433940754486) (lf 1384615) (lf 1384615)) (node (lf 1695823) (lf 909834887673495620) (lf 1695823) (lf 1695823)) (node (lf 1144050661371822262) (lf 882787994900512790) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7600761199080276983824))) (node (node (node (lf 42333143965709) (lf 8043555121041219354652) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 9372081032898448162936) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068102) (lf 8707754990291166740488) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326221) (lf 1107993268392067122) (lf 3326221) (lf 3326221))) (node (node (lf 46731190542357) (lf 9371783745845017919518) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292335) (lf 909815644944941070) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1062927584633176078) (lf 8523603999) (lf 8523603999)) (lf 3195211)) (node (node (lf 34636696870927) (lf 9297978763947629002798) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027399365) (lf 1157532867514368038) (lf 14027399365) (lf 14027399365)) (node (lf 1648386740299874350) (lf 137447141163028) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 878287698908119056)) (node (node (lf 11879686285) (lf 9372080996614564446262) (lf 11879686285) (lf 11879686285)) (node (lf 114363102445710) (lf 1157559257941311558) (lf 114363102445710) (lf 114363102445710)) (node (lf 69827377979451) (lf 8707773012386257649686) (lf 69827377979451) (lf 69827377979451)) (lf 7527055287578597376016))) (node (node (node (lf 7527046286980976582794) (lf 9297996768450533867548) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622809) (lf 1157533965012746248) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 675616913275142156) (lf 16711885015) (lf 16711885015)) (node (lf 3490077) (lf 115456103563314) (lf 3490077) (lf 3490077))) (node (node (lf 963870386419859607) (lf 9372026940224896368670) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105535) (lf 10804936724) (lf 2105535) (lf 2105535)) (node (lf 1990891) (lf 909809593067159572) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 270365) (lf 9150512897748741242926) (lf 270365) (lf 270365)) (node (lf 129206375243915) (lf 108862456250410) (lf 129206375243915) (lf 129206375243915)) (node (lf 8389599349) (lf 945866977925742612) (lf 8389599349) (lf 8389599349)) (lf 878304192522305566)) (node (node (lf 104465417232550) (lf 9298239979323086733370) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027432137) (lf 1157560358258262098) (lf 14027432137) (lf 14027432137)) (node (lf 9372081034555501002938) (lf 1062934181702877210) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 9372062961325334003728)))) (node (node (node (node (lf 1122313) (lf 9371864807339775852568) (lf 1122313) (lf 1122313)) (node (lf 1378133375436881971) (lf 9150666036628746534988) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 51132995510293) (lf 630578717978099720) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826975227999) (lf 891803990382493734) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 927837190414786698) (lf 9372062967922403770396) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094074909) (lf 1157532865769537548) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 78068144308238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375405)) (node (node (lf 102815008792731) (lf 7527172396562072010796) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459212463857270853) (lf 1157532866440626198) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1941613) (lf 91262820859924) (lf 1941613) (lf 1941613)) (lf 3539313)) (node (node (lf 100617059377319) (lf 9297978767246163886132) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114897932) (lf 115459526115378) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528440148023) (lf 6125012669280108625942) (lf 66528440148023) (lf 66528440148023)) (lf 981897981551394894))) (node (node (node (lf 900812294115631236) (lf 7822131141761518780444) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 101717107859607) (lf 9372062998708729348180) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 693629112761401352) (lf 65427317907527) (lf 65427317907527)) (node (lf 3219847) (lf 7382384682) (lf 3219847) (lf 3219847))) (node (node (lf 188437) (lf 8043591150937750011934) (lf 188437) (lf 188437)) (node (lf 4228341807) (lf 1157507577135939598) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 675618016813301774) (lf 8389369933) (lf 8389369933)) (lf 3522881)) (node (node (lf 51129237069837) (lf 9372026947921477763116) (lf 51129237069837) (lf 51129237069837)) (node (lf 117661570228418) (lf 1157536165243994138) (lf 117661570228418) (lf 117661570228418)) (node (lf 139104127393965) (lf 7382319124) (lf 139104127393965) (lf 139104127393965)) (lf 3416479)) (node (node (lf 1450153) (lf 9298077847537477845046) (lf 1450153) (lf 1450153)) (node (lf 43435743043599) (lf 107762944950340) (lf 43435743043599) (lf 43435743043599)) (node (lf 2039929) (lf 1062931982679687190) (lf 2039929) (lf 2039929)) (lf 6862900443329807499280))) (node (node (node (lf 95117487743115) (lf 7822203199355556839452) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825541145) (lf 141304022384673) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 693631310173995020) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3408145) (lf 1062958370958917682) (lf 3408145) (lf 3408145))) (node (node (lf 3691192343) (lf 7822338308443889827870) (lf 3691192343) (lf 3691192343)) (node (lf 17114325167) (lf 1157554856136638478) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 7748515294555805351950) (lf 761945) (lf 761945)) (lf 3342667)) (node (node (lf 86441664234464075638292494) (lf 8043618181331607306286) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14027399305) (lf 1157536166049300518) (lf 14027399305) (lf 14027399305)) (node (lf 16175177937) (lf 1062957271447273492) (lf 16175177937) (lf 16175177937)) (lf 900827137522073616)) (node (node (lf 15906349229) (lf 9298077849736501100602) (lf 15906349229) (lf 15906349229)) (node (lf 5436465225) (lf 1157540566511796298) (lf 5436465225) (lf 5436465225)) (node (lf 1702429936633724986) (lf 9002956946363166375958) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 9371729694952907980816))) (node (node (node (lf 25840603766799) (lf 7896125283639350624284) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624193450035) (lf 1157559253780561928) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368537) (lf 76969169731596) (lf 14564368537) (lf 14564368537)) (node (lf 3490079) (lf 129749754937394) (lf 3490079) (lf 3490079))) (node (node (lf 48929945346057) (lf 9371783751342576058408) (lf 48929945346057) (lf 48929945346057)) (node (lf 2105533) (lf 111061479538708) (lf 2105533) (lf 2105533)) (node (lf 892997) (lf 1098960780235292692) (lf 892997) (lf 892997)) (lf 3473761)) (node (node (lf 1319069) (lf 8855392014166615818286) (lf 1319069) (lf 1319069)) (node (lf 8043708269824413548682) (lf 141301337702442) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528305913909) (lf 1107996566926999572) (lf 66528305913909) (lf 66528305913909)) (lf 1135014319756378152)) (node (node (lf 104465350049934) (lf 9372080998813587701818) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027399313) (lf 1157560360003092588) (lf 14027399313) (lf 14027399313)) (node (lf 2072701) (lf 945840589646479386) (lf 2072701) (lf 2072701)) (lf 8043483061248158040088)))) (node (node (node (node (lf 1188989886728896521) (lf 9298275989428408090648) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11363716799950966136852) (lf 9372081008709192351820) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311307530437) (lf 693629111150739464) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153061709118619838) (lf 91266847490086) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 9346855575561) (lf 6862963501421172195358) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 945844441829752844) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 909805195020632078) (lf 138003407790235) (lf 138003407790235)) (lf 3277107)) (node (node (lf 102815008776331) (lf 8855355984270085161004) (lf 102815008776331) (lf 102815008776331)) (node (lf 954875284611965122) (lf 1157540563022135318) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 68727060930637) (lf 945847186716147732) (lf 68727060930637) (lf 68727060930637)) (lf 3424633)) (node (node (lf 12215189671) (lf 7822338320538517733428) (lf 12215189671) (lf 12215189671)) (node (lf 112713566560397) (lf 10805428274) (lf 112713566560397) (lf 112713566560397)) (node (lf 1684415537855774774) (lf 8707556839604143472662) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1144031966183538774))) (node (node (node (lf 10403029131) (lf 9150296715071022415900) (lf 10403029131) (lf 10403029131)) (node (lf 135801968320663) (lf 9372062999808240975958) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 891787497708077064) (lf 119311441748167) (lf 119311441748167)) (node (lf 3482023) (lf 1098989367538040874) (lf 3482023) (lf 3482023))) (node (node (lf 221207) (lf 7527109338470707314718) (lf 221207) (lf 221207)) (node (lf 4228309023) (lf 1157516373229092878) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 693632411296284686) (lf 6376087631) (lf 6376087631)) (lf 3162439)) (node (node (lf 85837127663781805736230924) (lf 8855247898978539700270) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912455614661) (lf 141297579835418) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930401964) (lf 107756703334420) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539325)) (node (node (lf 163830319906859) (lf 9371873831031705026614) (lf 163830319906859) (lf 163830319906859)) (node (lf 100949364644900102929465358) (lf 1126007669787672644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130805) (lf 1125982378402398230) (lf 16712130805) (lf 16712130805)) (lf 9371702673355143708688))) (node (node (node (lf 112711552868493) (lf 7527091322972686172188) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 88519813005320) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 882782497342128140) (lf 5973385289) (lf 5973385289)) (node (lf 3522833) (lf 1126008766681628722) (lf 3522833) (lf 3522833))) (node (node (lf 3691241495) (lf 9371864810638310735902) (lf 3691241495) (lf 3691241495)) (node (lf 499761) (lf 1157562552718147598) (lf 499761) (lf 499761)) (node (lf 729121) (lf 9002920913168100835342) (lf 729121) (lf 729121)) (lf 3359055)) (node (node (lf 87421577519247) (lf 9371783754641110941742) (lf 87421577519247) (lf 87421577519247)) (node (lf 181424653697099) (lf 91270270533670) (lf 181424653697099) (lf 181424653697099)) (node (lf 16577896691) (lf 1126007667169984532) (lf 16577896691) (lf 16577896691)) (lf 878304192119652376)) (node (node (lf 1433647) (lf 9298086856935755857978) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 1098989370558283850) (lf 5436448785) (lf 5436448785)) (node (lf 139105067163867) (lf 747682203894595610) (lf 139105067163867) (lf 139105067163867)) (lf 7600959357463881646096))) (node (node (node (lf 1216014783430656015) (lf 9371864809538799108124) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67623924883483) (lf 725157614727577612) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 945832893065084940) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 134148204118066) (lf 3227943) (lf 3227943))) (node (node (lf 972878685320454294) (lf 7527055302971760164908) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1450145) (lf 141303082745876) (lf 1450145) (lf 1450145)) (node (lf 16712081577) (lf 84665214124052) (lf 16712081577) (lf 16712081577)) (lf 3506533)) (node (node (lf 11611218053) (lf 8855419035764380090414) (lf 11611218053) (lf 11611218053)) (node (lf 1679437) (lf 134151224066090) (lf 1679437) (lf 1679437)) (node (lf 139104933028053) (lf 1098993765584617492) (lf 139104933028053) (lf 139104933028053)) (lf 900827140340645946)) (node (node (lf 7583703085) (lf 9371864833728054919240) (lf 7583703085) (lf 7583703085)) (node (lf 133605092925651) (lf 141303619682414) (lf 133605092925651) (lf 133605092925651)) (node (lf 114852675792889672658288700) (lf 1107970178647736346) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043492068447412797464))))) (node (node (node (node (node (lf 13020250244) (lf 7527082313574408159256) (lf 13020250244) (lf 13020250244)) (node (lf 11879702697) (lf 7896161338824648720460) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970819895490) (lf 1108019659557224564) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1153060609606975676) (lf 7748524308352129875994) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 113811198713999) (lf 9371909845535072895004) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126004373065261210) (lf 1157509776025010188) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909840411) (lf 1125976880844259340) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 1098987168515080262) (lf 3457321) (lf 3457321))) (node (node (lf 32437673631771) (lf 7527091331768779194412) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630403) (lf 1157509776696098838) (lf 1630403) (lf 1630403)) (node (lf 16107765928) (lf 945840589646282772) (lf 16107765928) (lf 16107765928)) (lf 3342703)) (node (node (lf 12080971908) (lf 9298239972726016966702) (lf 12080971908) (lf 12080971908)) (node (lf 59929625469003) (lf 107762944606258) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135043461982863540) (lf 1108015258624950292) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1135014320964337722))) (node (node (node (lf 110511187370117) (lf 6420178592157042720796) (lf 110511187370117) (lf 110511187370117)) (node (lf 30239992635415) (lf 9371927887421373104206) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154915848402) (lf 891787497707831304) (lf 134154915848402) (lf 134154915848402)) (node (lf 1056893) (lf 7748524314949199642662) (lf 1056893) (lf 1056893))) (node (node (lf 82209907429036952849072136) (lf 6715398556030482104350) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 1098966829160628236) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 1107963581577723918) (lf 6241869909) (lf 6241869909)) (lf 3522871)) (node (node (lf 981886983818403978) (lf 9371873825534146887724) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 179225630408775) (lf 1107974029086474262) (lf 179225630408775) (lf 179225630408775)) (node (lf 7315497005) (lf 1125991174495322132) (lf 7315497005) (lf 7315497005)) (lf 3187075)) (node (node (lf 11879653543) (lf 8043618185729653817398) (lf 11879653543) (lf 11879653543)) (node (lf 936861435992506508) (lf 141303753916466) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140204310421719) (lf 7453232285785140805654) (lf 140204310421719) (lf 140204310421719)) (lf 6420169578360718196752))) (node (node (node (lf 909811796654784651) (lf 6862963500321660567580) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 9076653869361651826838) (lf 9298276037806919712880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1098953083654127624) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 1062957271447273522) (lf 3293449) (lf 3293449))) (node (node (lf 679987) (lf 8855274911780210950174) (lf 679987) (lf 679987)) (node (lf 12819325103) (lf 1157532865903755278) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 891790796242960398) (lf 6376054815) (lf 6376054815)) (lf 3342663)) (node (node (lf 17044242358287) (lf 7896026214343152943150) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614601) (lf 141298384584742) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438094895) (lf 7382384660) (lf 69826438094895) (lf 69826438094895)) (lf 3506559)) (node (node (lf 59926403964941) (lf 9150666024534118629430) (lf 59926403964941) (lf 59926403964941)) (node (lf 114363102478534) (lf 108862456578118) (lf 114363102478534) (lf 114363102478534)) (node (lf 9445854497302812229816) (lf 9002893895968383074326) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9371720687753653223440))) (node (node (node (lf 6346382602072256233604) (lf 8043618171436002656284) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622837) (lf 141296371318792) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 76973196083212) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 1107996566926999602) (lf 3522841) (lf 3522841))) (node (node (lf 118209782210711) (lf 9298140884738121613342) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564857) (lf 141298384551956) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 82466727706644) (lf 2105553) (lf 2105553)) (lf 3539287)) (node (node (lf 855771900802154638) (lf 7822347324439237607470) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 113813212455051) (lf 10804936746) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315731) (lf 1098987168514752532) (lf 16846315731) (lf 16846315731)) (lf 927848736091652124)) (node (node (lf 97318524477583) (lf 9150566947541339553850) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 1157554860700041298) (lf 14027448521) (lf 14027448521)) (node (lf 138004481663163) (lf 9224119719063502241818) (lf 138004481663163) (lf 138004481663163)) (lf 9150666003643397701648)))) (node (node (node (node (lf 1155205) (lf 7822338305145354944536) (lf 1155205) (lf 1155205)) (node (lf 11879686289) (lf 8855419052257054507084) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 1126035157578367094) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243729007) (lf 9076897047244492931098) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 113811198828687) (lf 9371927859933582409756) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124077) (lf 141296639754252) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 675618010907705358) (lf 67626072694811) (lf 67626072694811)) (lf 3260715)) (node (node (lf 6107160603) (lf 8855274919476792344620) (lf 6107160603) (lf 6107160603)) (node (lf 5167980613) (lf 141297310842902) (lf 5167980613) (lf 5167980613)) (node (lf 15906726091) (lf 1107970178647539732) (lf 15906726091) (lf 15906726091)) (lf 3457393)) (node (node (lf 161631296618535) (lf 9372080992216517935150) (lf 161631296618535) (lf 161631296618535)) (node (lf 100344827939109294114947140) (lf 111055640870945) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023543) (lf 137447141654548) (lf 2023543) (lf 2023543)) (lf 1135019269370642508))) (node (node (node (lf 110512261243017) (lf 7379409283991684235292) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633159703) (lf 9372062995410194464846) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1107960283042840584) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105597) (lf 111055640870954) (lf 2105597) (lf 2105597))) (node (node (lf 7674638256168252850316) (lf 8043564129339985739806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091037) (lf 88520215658510) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 7231799294908138962958) (lf 6241820749) (lf 6241820749)) (lf 3440961)) (node (node (lf 33537051025429) (lf 9298140892434703007788) (lf 33537051025429) (lf 33537051025429)) (node (lf 963883583378350274) (lf 141297579278362) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 139104396091597) (lf 111055640805396) (lf 139104396091597) (lf 139104396091597)) (lf 3342715)) (node (node (lf 11879653543) (lf 7822338321638029361206) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139655) (lf 1157536168062566468) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117028513516011702) (lf 891795194289471510) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8043483056850111528976))) (node (node (node (lf 42334217707533) (lf 9297933718055750565916) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 10805583892) (lf 8120639543) (lf 8120639543)) (node (lf 972895731106496662) (lf 639588114242846732) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211535) (lf 1126007667169984562) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 7527172388865490616350) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 1157536164438687758) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 78072707956750) (lf 778333) (lf 778333)) (lf 3244363)) (node (node (lf 52228882915343) (lf 9371765740242601426990) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912455598217) (lf 891803996489564198) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 891820483057057812) (lf 1974385) (lf 1974385)) (lf 878288798419763216)) (node (node (lf 15906250925) (lf 8043681238323460374586) (lf 15906250925) (lf 15906250925)) (node (lf 113813011087502) (lf 1157560357452955718) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727731871803) (lf 9002920917566147346454) (lf 68727731871803) (lf 68727731871803)) (lf 7600842263873569800208))) (node (node (node (lf 7527046286980775231620) (lf 9371783744745506291740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1531963) (lf 1157554855733985288) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 693631311784656908) (lf 14564384921) (lf 14564384921)) (node (lf 3522845) (lf 1098993765584617522) (lf 3522845) (lf 3522845))) (node (node (lf 117659959230615) (lf 9298275992726942973982) (lf 117659959230615) (lf 117659959230615)) (node (lf 1548473) (lf 17247387668) (lf 1548473) (lf 1548473)) (node (lf 1925315) (lf 945838390622994452) (lf 1925315) (lf 1925315)) (lf 3375457)) (node (node (lf 270361) (lf 9298086850338686091310) (lf 270361) (lf 270361)) (node (lf 129207314800843) (lf 141300532297770) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867093) (lf 1062960569982205972) (lf 68727597867093) (lf 68727597867093)) (lf 927848736225869854)) (node (node (lf 96768768655502) (lf 9372026955618059157562) (lf 96768768655502) (lf 96768768655502)) (node (lf 16174948557) (lf 1157562557281550418) (lf 16174948557) (lf 16174948557)) (node (lf 9372081034554964132026) (lf 882790193923768346) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9372080975723843518480)))) (node (node (node (node (lf 22541666230281) (lf 9371909843336049639448) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 9372026965513663807564) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 639585915219591176) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711704186634616894) (lf 909818389160411174) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 927837191354318991) (lf 9372080982320913285148) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107765) (lf 891801246301208588) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855819) (lf 78068681179150) (lf 138003407855819) (lf 138003407855819)) (lf 3391789)) (node (node (lf 120407194837147) (lf 7600977387255553949740) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747322053) (lf 891801246972297238) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389533805) (lf 882796790993436692) (lf 8389533805) (lf 8389533805)) (lf 3252619)) (node (node (lf 100067236446375) (lf 9371765743541136310324) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912724082885) (lf 141301337702450) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826975031351) (lf 693636808805924886) (lf 69826975031351) (lf 69826975031351)) (lf 963886881576763476))) (node (node (node (lf 900812294652502148) (lf 7895918118056491204636) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 135802102669479) (lf 9372081013107238862932) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 747672308289945608) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 134148203626538) (lf 3350935) (lf 3350935))) (node (node (lf 221205) (lf 8043600158137004769310) (lf 221205) (lf 221205)) (node (lf 4228341791) (lf 725164211931660302) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 9002686725987477143566) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 51131384569883) (lf 9298276000423524368428) (lf 51131384569883) (lf 51131384569883)) (node (lf 1646665) (lf 1157540563290570778) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416012) (lf 134148203560980) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3441021)) (node (node (lf 1515689) (lf 9371864823832450269238) (lf 1515689) (lf 1515689)) (node (lf 61028197556239) (lf 141300398407748) (lf 61028197556239) (lf 61028197556239)) (node (lf 113643749955258445950812216) (lf 82470754467862) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7379409277394614468624))) (node (node (node (lf 112710479093899) (lf 9371729701549977747484) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639529) (lf 137449759055994) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 747674506507747340) (lf 5973401673) (lf 5973401673)) (node (lf 3440913) (lf 108859033698354) (lf 3440913) (lf 3440913))) (node (node (lf 30238650343447) (lf 8043699237328807100446) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325151) (lf 88520216395790) (lf 17114325151) (lf 17114325151)) (node (lf 761937) (lf 7748524301755060109326) (lf 761937) (lf 761937)) (lf 3391821)) (node (node (lf 86441664369572614550798358) (lf 8855274920576303972398) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7969930299079227113608) (lf 945847192018108454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177905) (lf 107759522054164) (lf 16175177905) (lf 16175177905)) (lf 954870333050617872)) (node (node (lf 15906218125) (lf 9371864826031473524794) (lf 15906218125) (lf 15906218125)) (node (lf 7583965263) (lf 1157554860163170378) (lf 7583965263) (lf 7583965263)) (node (lf 140204713140459) (lf 9003074039953478221846) (lf 140204713140459) (lf 140204713140459)) (lf 9371765723749927010320))) (node (node (node (lf 43432789811215) (lf 8043699236229295472668) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439015923739) (lf 1107974028146950152) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 882782497342373900) (lf 16711885001) (lf 16711885001)) (node (lf 3522847) (lf 1099008059235991602) (lf 3522847) (lf 3522847))) (node (node (lf 84628054252200188107210772) (lf 9371927866530652176424) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515697) (lf 115459526115348) (lf 1515697) (lf 1515697)) (node (lf 958533) (lf 1107967979624251412) (lf 958533) (lf 958533)) (lf 3490145)) (node (node (lf 1319065) (lf 9371900848231422787630) (lf 1319065) (lf 1319065)) (node (lf 8634004080183119200394) (lf 141303082745898) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389566517) (lf 1126010965704917012) (lf 8389566517) (lf 8389566517)) (lf 1135014320159031342)) (node (node (lf 3288719377) (lf 7822338331533634011208) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 1126029660020228204) (lf 16174948497) (lf 16174948497)) (node (lf 68727732084845) (lf 1062934181702942746) (lf 68727732084845) (lf 68727732084845)) (lf 9297861658262689251352)))) (node (node (node (node (lf 1188989886728962057) (lf 9372062965723380514840) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16443187381) (lf 8855401038958056620110) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771155) (lf 747672307484491784) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754603163838) (lf 1098969576328544294) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 26939175854093) (lf 7527046288075924013086) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107381) (lf 1157540562351046668) (lf 12685107381) (lf 12685107381)) (node (lf 137453652033738) (lf 945833992576466958) (lf 137453652033738) (lf 137453652033738)) (lf 3391797)) (node (node (lf 120407194820747) (lf 9150503889449974857772) (lf 120407194820747) (lf 120407194820747)) (node (lf 918844288368394372) (lf 1157554856673509398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68727060930605) (lf 1062940778772611092) (lf 68727060930605) (lf 68727060930605)) (lf 3449251)) (node (node (lf 12215238823) (lf 9298077846437966217268) (lf 12215238823) (lf 12215238823)) (node (lf 130305886871693) (lf 8657944626) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775538391) (lf 693636813369327638) (lf 136905775538391) (lf 136905775538391)) (lf 1144046259834699888))) (node (node (node (lf 13624254603) (lf 9297870667660967264284) (lf 13624254603) (lf 13624254603)) (node (lf 855785096552431766) (lf 9372081014206750490710) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415315) (lf 909801896485994504) (lf 135804250415315) (lf 135804250415315)) (node (lf 3514795) (lf 1126029657402867754) (lf 3514795) (lf 3514795))) (node (node (lf 417815) (lf 7600896314765679738910) (lf 417815) (lf 417815)) (node (lf 4228243487) (lf 88520215838734) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 747675606824828942) (lf 8523604059) (lf 8523604059)) (lf 3211591)) (node (node (lf 103364831715482) (lf 9371756733043346669614) (lf 103364831715482) (lf 103364831715482)) (node (lf 119310502125765) (lf 1157559254988521498) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135039063399170220) (lf 108856349179924) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3359103)) (node (node (lf 163831125213227) (lf 8855392018564662329398) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912858300615) (lf 1157562556342026308) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905775554777) (lf 7305793441184017317910) (lf 136905775554777) (lf 136905775554777)) (lf 6420241635954756255760))) (node (node (node (lf 95118293049477) (lf 8043600157037493141532) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639129) (lf 141296371138568) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 891789696731086860) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 945866977925742642) (lf 3408153) (lf 3408153))) (node (node (lf 47832447049751) (lf 8043735266125826129950) (lf 47832447049751) (lf 47832447049751)) (node (lf 466993) (lf 88520752545812) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 1098956382189502478) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391829)) (node (node (lf 7010483411371519295630) (lf 7600959373956556062766) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 181425459003467) (lf 141298385141798) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846332147) (lf 909835981346619412) (lf 16846332147) (lf 16846332147)) (lf 900827138058944536)) (node (node (lf 25841409253391) (lf 9371873833230728282170) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965257) (lf 1107996569813041226) (lf 7583965257) (lf 7583965257)) (node (lf 139105067163835) (lf 7231871359099246788634) (lf 139105067163835) (lf 139105067163835)) (lf 8043681215233716191248))) (node (node (node (lf 1216014783430770703) (lf 9371873816738053865500) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001528610971) (lf 1157503178955145228) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 1062926485121548300) (lf 67626206978075) (lf 67626206978075)) (node (lf 3260711) (lf 135247849963570) (lf 3260711) (lf 3260711))) (node (node (lf 7969822190145161576584) (lf 7600842279266732589100) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105521) (lf 17247879188) (lf 2105521) (lf 2105521)) (node (lf 16174882985) (lf 84665750994964) (lf 16174882985) (lf 16174882985)) (lf 3211631)) (node (node (lf 12148088965) (lf 9150566940944269787182) (lf 12148088965) (lf 12148088965)) (node (lf 59928820162635) (lf 141303619682346) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104933028021) (lf 1108000964973576212) (lf 139104933028021) (lf 139104933028021)) (lf 918841538850160698)) (node (node (lf 3288670225) (lf 9372026963314640552008) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 135250735710318) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672121417788) (lf 1125984577425653786) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7527046284777389129752))))))
set_option maxRecDepth 524288 in
private def p25751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b438e851f0a3a18ec48489b70cae0eac02e87d709b3080c26bc3e301510b7e26b862d0c62272c319862f09c614dc26c82df08be118c4e089ad062e10927bdc49117a93de610183e30aa53b4614b860085bf1364319862f09ae14dc29c862d06020bd476882df07bf2184032814285bf14543168631139618cc4e4862f139a188c271830105f612e414e86011eee1ccc16f825704b218e447888090e1604042a9802f07be26b2768c62d0c62272c31789cd09c615ac2b78ed09eef0a7425c85bb0c023dce38d89ab8e6a1cca26ccf770c5a18cc4e489ab11e2080431889cb04ae145431184e306020bec7b985bb09b2119c2a988090e1a040431d80150d0a06927bbc62f0c5a18c44e5856d13993dd608088089ee3139c18082ff1ee13dce31686331392080431889cb04ae18bc26b85370a72145431184e706020bfc38e87210c7618f438686870aa606941f180150fae3dc602e80b28d771bb435d49ab8c6618bc26b85390c5a18c44e589cd0ef60bd41768f6509e2159c0bd89970ae23d9c4d54f658ac213c2333c6410ccd135e3168631139618bc4e6856d09ad2aa628786330c6218bc27385050a0605ec79f853e89af2aa428a862d0c66272431789cd0c4601240eb890903fa0a6c0e586970d3218e431e870b0e72180426b855295533d9428784ed0a2a18b43188633139218bc4e6862309ce0c0417a814310c212e414e86010e6618e43858aa90b0a3ab479f853f136e05ec1ed88f10402154a7b2c4ed0c5a18c44e5862f139a265c2c385711eca2aa27b7c17b0a093db6319850293570a0c4d54f6b82163da62e78b429ecf30345bf827917493d9602485150c5a18c44e58633139218bc4e6862309c6075c484853f03fa0a6c0e583a30d3210a431e89c10e7215bc258860095b718cc31784e7002614e429f850f074d2aa631682f50602050c4308aa9160204b456d8b3e9ec70c0417a814295b718b43bd830105ea2c040a1886115b6001c31684e306020bec763800b13820404066880895b72aa456d80411ec606ac0ce4adb96c218b417f82ed00822dfc56d81eb03be253a7b1cadb0c5a139c18082ff14ea02c404e87d69db7159c76d4f6197a20ecc6024f5f808204a27aec28302513d6e0ae81228e4f00f40034679803a19e4322c7270c893b6e317862d0bd2126c4c946838d063b6c1944f5984f22e6a7abc44706692bfe0208006909f2bfc05d8be885932bfc05c8ba0823b0b2408e8164908f211c149828f109d211e423829b10d93d5631484590976137a19ac30706693d161f68f449ea70bb40b24f518232001a7a7c03d00d53d360ba813e9e57137c79586f29e97137c30b873f0ddd3d262af84f09e8f08140ed4f45862e0d5a7a1c34d09d53bce0ef8ef2952b0c141f3833f09d60d8c238832295272a4c54a83029e83158c1214f3f862e0e9a79ec36307913cee2b185ac92bf1ab4171433f87ce0cfc27548d1880610142b384a49157234403c807711552346468807512bd3ce618283209e6f0c141914f358aba16b219fc33f07913cce18380069e6300f40334f2f8ac616aa796c6410df53cae2dc8f298c761c72793c4df0cd21cd437846f78e6a1b7a36dc63f0dee137a34dc4b50a52072c1ca869b0df21b6a39fc7410e7d3c9639a869e9e47143429e4f218a1a14ea350c17701fe138c181466b827a0874335871f0d413c7e2b184f082bf05cc0af4f1d8a1a13c2573c63f0d652b965728ae706053c6e71984f31c6d3c665b48b6706053c5e70f84f31c353c565a28b4706053c4e16282809e2334cc2798d369e1f2ba457583029e1b0d7475f81be81ff05dc07f464f8c9e1ca43664f0b860a13c2396c6ed0e593c2603f8f078ca21b02782ce970d99194638b8650865f0c1c1974f038e6a19a2780c62b0aa23bfe171870f0e221ac277ec7350e153bee00283349df31c243a086dc9def3afc1af4ef58d1606f2779c6351dcd28ae319862f0c5a28c42a18a2a9de307840f28ac09ddf0bfc17681ec9ddb139c003800d1dd700241d54ee989ce0c0417f805d015d26562b289948d8b1bb43624ee783be0702772c03b15dd18de31b86929dc70d84770cebf03813ad675a83269dbf18dc3414edd8d060cac76dc6370d8d3b66394864e9daf111c0784ed58c6618c42818505066e0684193818f1da71b1437686808d9f1c5c3674ed1884e2702765c6330c5e3b2a767c3410a053b360f081bc9d970e6c29b4ec983ca064a746cc09081a2eea577c011000d2656318862d05f60bb42d585ad089208fa4c9ce8d166602dc57749918c6618bc4c889930a3a2652763c4e3002610a2762c2271651192639386488d3b1c0c34e4ec3815600ec04a4ec18b2e2632755c595145d240e319862f1d56240a75fc6911d7b1bb43694ebb87663ae61b08eb786563ad635f86cc8d731c9c35c4eb389ea2eda758c6310c5a11142d54eaf838606f2756c6330c62140a755c6330c5e14842948986975f13d45d7490392061474480467b83c23a4c31ac68b0c6a19ec0c74ea985ea0bb41404ea78076001a35fc7290d7d1a3638b868c9d4b2cf45ed848d17d113be27784ed1d47111c2044ea18a4214a45204e9f97d613cc5f34e9d83c23a4c74dc1931d331a2c74bc7290cf53a561d9832a9d2707840e04e9197d207845ac4e8f818e02fc5ac823d16393a3605c80c315c5) (q (ReplayFast.packedGroup 6 0x19ae5d38ec516c5133e31986310a150a5e28e8529126909d6319863109ce138c1ab8502836718cc31881b30a090866320865c839715c40658b0082ab18c40d0815480b7016c4db41558c66141202dc6310c66016c28141538c6218bc27185870b1a1584212406b83fa147c14d81cb0aa63bf434b405b8db20124316862f143a18cc50b805b002a00b43f2817104060f8c05486550c721a5c03589a102f6248c28f829b039501ae316805b005e205401687e50c62286c3178a1d0ae2054a02dc6d9001e18b43c88631143618bc50e830105ea016c2b889a102f601ac393813e80d7139c18082ff00e201bc01d80b080b71b6400780490c6218b450d862f143a139c271830105fe0bec03587e5016200ec02d887d00de12e414e817b1342094c0aa80cb12c905560b6866a80b7139c17f8301016201cc36c80490fae18b43178a1d0c66285c31184e305f60bd402d892303fa147c14d8a5114de072c34a86990c8618f4338873902022bf409f8601102a03cc08184cf163e05540ae88dc80d71b64007830105ea026c10c817b00e201ac01e813e843318b4271830105f626844b281538c6218b450d82530c5e287414b8633142e080c0b886d9001e188c18082f508ce054c065887d027e270c31c869f0e66086413a89c985c61abc31d871d0b7509d6316862f143a188c4e488dd022a045c4eb8a1304ea12ac2fe49c98c5a1e4415b8f5113ad270e318862d1436094c4e0c623043b1c6c2dd41538c6218b450d846704a618bc50e82970c66285c1f1820302e21b64024862306020bb410e869f0c72195432f86ad014a03dc171807301a6054c0b388dc937b139c18082ff005a02ca36cc62d06020bd44db86d9028621f24dbc6330c6214124b2c10110291b66316896513421f5c3178a1d0c66285c273830105fe05ec0bf81b9124602cc36c87e4935b18cc31881ad0a0925963eb86310c5a286c3178a1d0c660bec17682170ae225945f98587173615742828bf5035a265e4848b5a92cb18b43178a1d0c66145c50b4909848223c6114805c8faf1f5c31786330a7e18c47b747d78fae18bc3168631143628744d088b90ae2061c0d68bfd16fe18b417f82ed03da2d840f08964917318cc318862f0b0e13b429b48618cd21cd432f470f8c7a1c3a404c1d70a7d1f5e31786330a7e003c28a86310c5a286c3178a1d0c46138c18082fb05ea002c0c089a10202050c2b88253102a21f43bdc4671eed1b6609581c30a3e012c0388aa085bf18cc3188505005e140a032c00f000d017675682df0c5a18cc4e4862f139a1dec03289b70a3a01744e082dd06262eca16ec01306450176404830d0c5a18cc4e48065136e0f6c31789cd0a3a12d431889cb0c46017402483950dae1b6431c863d0e161ce42a982dd03fa0804300890911e215c40bd899680bb18b403289b700ba0054273830105fe02cc4d687d69013017400a84e309ce0d5c3168633139218bc4e68065136e147416f830105f62bf40808425101203cc58f844701dd019603282df10c22fcc45c82df0c5a18c431784e3138216142ae856117ea2f9c4de8bb306822f142268431138526f62078afc91730b7c032886117e6017400a862d0ef6139c271830105f60c5c7a283a515fa040421288090ac203cc2788b1f06ca3d5a430c62d0c62272c31789cd09c615ac2b789c107bf0c5c214406580ba005416f862d0c66272431789cd09ce138c28f8f8912123dc43eb83df075601240328861137a27047768f8311713bb602e80150c5a18c44e584e306020bec2338f74917318bc31689cd053a12e431989c907c6080c0b886311396188c18088b8937b18bc31689cd053a12e431989c907c6080c0b886311396188c180856f08be22e62dd871b0e3a18e431d86690cae1bcc09d80a509be040c0a780731ea622e21efc62d0c66272431789cd0a3e24247c4805d002a18c44e5862309c60c0417d82f5061a0c5c4e0856f08be12c42dd871b0c721b7c20d8101101203341ef49ad8c5a18cc4e4862f139a147416f8aa1009a3d8c43044d7808a001a02ec2df0c5a18c44e58633139218bc4e6877b09ce26f428f851d121226dc7c48f811efa0e941d5803f0092017403287d710c205c410184b9053a135c32a86390cd204ec09e89ad08ce20247768f7e9f1318b431889cb09c60c0417d82591f123dd27c3c059000d3e0631686311396270431789cd0ade18cc4e489bd0a3e24247c08a751ede16327c0c62d0c62272c4e0845f0c5e27342b786230b761c7431d86570c6627244de851d136e147c48482df09ce3e0426b83530755135e024805d0fae05c426b49bd85be18b431889cb0c66272431789cd0c4629bc1a583531f0226f4386863b0e3a3e247c389c10ade117c2dd4f878c5a18c44e582df14de3e241a583530c6627247c089bd0e1a18ec3428f8708ce202401781a511e13e2e35c86bc9f13095c12c88f1005e20227c3c2df14de0d2c1a9862d0c6627247c089bd0e1a18ec38e86311396188c2718f858b763e0e2b58428937b0b7c31686331392188c273855307b60f5c1f189b7137a1f5c1d580ab07993e06100820311e200b43eb4f7f89c60c0417d81009efb0b7c3168633139218bc4e68317136e14741a98a6e935b040c16f862d0c62272c31989c90c5e273431184e709c60c0417a8429027e15ac43085bb1eee) (ReplayFast.packedGroup 6 0x292431184e706020bfc2b7845f0bfa1ccc39b873b0c7218ec31f865f0de21b8433684df0836275c1c6805b06c628b41ec83d50fd227fc05989bd0056005447c881b04ae03ea04fc2f505da144414340298b5213c2012c0250c721ccc36b862f0c5a18cc525829d09723e043cf86311492188c27384e306020bfc014800b013e038c28a86010bfe15ac2b785c91466047402d85370a1e10a41868343078e28b44e5838f072a0d6c0268a430fd2129457f80ae823b18cc316862f149618c4524829d004a18e439984b90c46038c28a86010ade28cc2b5809f09c60f7a071c09f0052002c01286390dbe18bc3168633149612e47c086311492139c17f82f501c60eac1868317146615bc22f841b019a206c01781db0309038e02d80e300b63e0417f82f51542076c14b40e39f0218cc31682ff05ea01440ed89348143145427382ff05ea01140ed83a9052e016a04fc0290372133a014c0250c7219a4317862d0c66292c25c816d1f0218c452484e706020bfc05987e9014215ac2b889a3013e275c025893502f6133c3168633004a18e404480291465027e319862d011228cc27382ff06023e0405987e90dae18bc52584b909c60bec04f81010852206c186831700b601341ee80e307290286319862d004a18e40448a330e6619a43178a4b053a12e431186010a2a0284014809e81c70a5c52d817b002e23e204fc62d0c660c0417d84e30202206c06589a309ce0bfc7c080b30fd227fc267809f01c305ec0258934814318b431984e705fe0c047c080b30fd218bc52584b902da275c026805b07560c5c4ff862d0c66139c17f83011f0202cc3f484e305f6040452f801910350226316863309ce0bfc1808f8101661fa439986df0cd218bc525829d097205b43188a490c4615bc22f86010a2a02244eb841b009a0c341d5805a811318cc31684e306020bec0668088813f18b431984e705fe0c047c080b30fd2138c17d8a5b00320226080881a805318b431984e705fe0c047c080b30fd2009431c86690c5e292c14e84b902da00a418b805b009a04ec0818992805326b4316863309ce0bfc1808f8101661fa401286390e6618bc52584b90c62292431184e306ae1414014804b009a24d402d817b0756268c28a89c28053138c18082fb150a04042128429088e237407740258c5e18b43198a4b053a05b47c086311492188c27384e306020bfc32f871b013e268c012881b08ce096407c80f7002a03340598a330fd2005c00c88f913fe05ec49a804b1f0a07ec186831700b60f7434d402589c60c0417d80fd1f0218b4318863309ce0c0417f80250fd202cc014802b0a15009631686310c6629240508a3b013e268c339808904ae009447c40898c5a18cc04f89a3014228ec356816d0c5e18b43198a4b053a188c33982e30de2138c18082fb02020094005830105f6138c080809b0c5a18cc3cf8035000e18b43188633149211643178a4b097205b47c0862309ce022447684c7057e137c4c483dd07b2016c5168ed1011a0d9c1a183c8811318cc316830101c2017415982bb13de2624044811c804b0c0417d84e30202005431686310c66292422c86f10caa18bc52584b902da1e7c311802f004a27fc1f084df1eaa029c2638a4300e623b47a9811f000d028631686330d5a18bc525829d02da18c4524862301c60394476805d049e0af4171862d0c66027c4d1863109c60c0417d8101014219cc3f480290a1519ce319862d03fe07ec47c817b12690286319862d005600bc3f481ff11f1027e35686730cbe18bc316863314960a740b68f810c62292431184e706020bfc1298f9110362704268845908c628ec4ff8efd01c60394476805d057a0b8c0ad8073015e1fa405086330c5a138c17d82db03fe027c47c815b005e23b407180fe814318b431986311492270423189ff08b228ec268865f1f22206c12986ad0ce618bc525829d02da3e043118a8501c60394476805d057a0b8c0ad81ff014223e40178a5a938318b431986311492094c3178a4b0ae227027c9c6230b753e46129816d08ce032c07b4f8d8e4e3e327c7c16f0972032c4eb4f8d86020bd409f4f6982123da2343c7110d0d3e2622282429e6b18c43168f349f0718c431784210ac21612330c71f0cc11abe35782e292470c0401d89229f0318cc316879f001e3dfc003421d8c7208727bfc03d13253df61a585029eeb05bc07d80a90cc21c7c32b46a78c821a9a7b8c1e316bd3d4614389ee8d471d043514f2789c60c0417d800902013bf618082fb09c603f2776cf2702753b46319862d09ce0c0417f82f5074e0dac021804506ce290c05781411ea628b43f4889311da01dc0848ab89d8b1c8c528c6f90cc9286e5a88b6f03c22f2250bcb6b176e07845a64a138086001a4ebc29d0279272e319862d07b60f4c51649c38ae23b424d0c6330c5e14e2338c6710ddd1966330871f0de518f631e86588e131c24338c7410ce121f6318862d10f9265e58f8b9b05f60bb41218bf5045601724b2c6310c5a16b2491c03d1ea52376318862d05f60bb411f82410aba21f622585aa8d2f015400342978c6618bc31682970d2e292a40ac4ed0b091f965cd8bf505f60bb44cb47d797760e0c5f04791903e165440b46d98c6218bc3168a4d0b2a28fa34fc4df0b763ca437946978a4224ea14bc6330c5a0a5a34ac2591eed))) (q (ReplayFast.packedGroup 6 0x22944988f691225038e0b6802503f218c4317862d0c46138c18082fb002a00cc07e80e500ba0dac1f1804b014e24ec49c865b053a2b9c071436b8c6218bc31686230fda1fbc3f0824f08c63dda050c043060e139c18082ff0752016c1ad82970166020c5eb8aa106620e141a18bb28103010c17a8301028218b427389a10752016c1ad8297099e020c0408857004a18b45f8854510fd011e17a830101120504319862f09ce0bfc17680af0142011c1ad836b06ce0db40f886390a72142a31cc2f506020504012862f0c5a18e444b851f10a118e61808f5309ce0bfc05780250c5e18b431c851f0fde263c518804b00f229fa31cc0250c5a249c48288a5126215140848b3c8a170bfc17681f109ce0c04057862d16ee2a8456a8bf103c61f5442b804b12090d6e319862f00b614fc14b835a899f2ce4550812d15f9117e012862f0c5a188c44b87b110a2211c1f182030a3e117c39986390e16154a22fc62f0c5a225c31186010bf612ac2e484a5111d0f7e12b83d99dfe154a1eac34300690e56085810711d10e3e18386330c6214141988341031b05ec0a940a1935a022417a830102820bb417f8281008e18cc31781db0a1e14dc1b5862d0bde07c41c688dd00ba02840c68b4716be078c55e40a185ea0bfc04481db008e143c765815309ce0bfc18080af0c5a05ec05087bc871b18b41c78856832f09f40df40a185fe0bb417a81db0112011c28786330c5e14dc1b381f10c5a0dac14085ef02f602840cd88dc81430174012820307c605c417a830102820bfc17d82ed03e2065c1c680a1071e0e54596812d15c90e56317862d031a3bc447b88fb11ea173c602438f8c5e18b44c789831ed62572050c62d14fe2a2c5478aad150e077c13e895c811318cc318862f09ce0c0417f82f50142010405781430112016c1ad88b91ede14fa1c6c0250c6218bc3168895112e21bc43f8857049e0a4c15985451e010d6e31682ff05ea2a840ed811f81c21ec402887c681c3013402788508113011427380010c6618c40448f3f0a05022627383a7060e0d0419040258c6618b418082f51f0200940a18892805314342f740259f0218b431984e706020bfc17d82f505da0094069808901661a843f4881b0052016c0268a5b01e62a0a04fc53f052e2a82014c62d0c6218cc52482ff05da0bd417d802501a60224350881b09ce0c047c080b30fd200a43178a4b013e15bc2b88a3313463cfc4ff84cf0032038452d409f89ce3e0401483a90a2a18b4318863314920bfc17682f505f6009406980890d42206c12c84670c5e292c3118f76811300a4317862d0c66292c7c086311492188c273838f1036119c12c838d0ad6022402d83a90a2a3dda044c16d0c5e18b43198a4b09720a7400a80891466027c1ad813b1f020bfc17a8051126a076c316863302da18bc52584b9053a00540448a33013e0d6c09d8051126a0e3c40d86311492119c12c811f0196268c1c6856b004a034c31182fb05da1454300817b0e6618e438d85b70b1e090c02e819d045608bc5a5438d8c5e18b43198a4b09720a7400a80891466027c1c7881b0c6229242338259023e032c4d182fb05ea088a1adc62d0c6600540448a33071e206c3178a4b09720a7404f86311492119c12c811f0196268c17d82f506b615ac111435b8cd218e438d862d0c660e3c40d86311492119c12c8f92843b2cd41c58a86823f05b410e409f8052009406986330c5a138c18082fb05da040c0b188ed020e04244f78a43094a179c1ad408980520094069862f0c5a18cc525829d097218c4524862309c60c0417d82ed0ade117c044810302c623b40848a43094a12842e483f90bfa1cdc31d86e10832033408f40898c5a18c43198a490c5e292c01280d3053a12e4271830105f60e32014c02501a618bc316863314960a7425c86311492138c18082fb0052040c0448015013e28cc1c6c11f08be05b412c80cd043b03ec4308138813f022401486330c5a027c5218499008a138c21286330c5a1e7c095c00d000d0226319862d011204ac51940898c5a18c43198a4905fe0bb417a82fb004a034c350881b04b2119c3178a4b0c4615bc10e8088825718b43198029008a1e7c003862d0c660bfc17682f505f6009406986a11036139c1808f8101661fa4014809f1486126409589ff099e006452d804b02fa24d2095c4e30636109204fc47d005201140958127013e0aee17a82ed0505038e12782bb05c5027e23e802501a618bc316863309c60c0417d82ed0a2217a42b185670486114402e8a3b01b6047a014c02501a618cc317862d06020bec176816311da00a45218109071e206c06b805d013e2d0c2888f410bd1027e317862d0c66292c17a82ed0b92173c7a84029804a034c316863309c60c0417d811f01c618b431982ed004a034c180816311da18bc27180d901ae28ec02e8029071a28cc1fd84a308a214442d485ea805318b431980e3013e00a4519838d819a2b8a071c62d0c660bb401280d30602058c47682f50296041c4f7838d14660e3c40d80cd01c61724143438f804a034c77e438d8c5a18cc176802501a60c040b188ed020e27bc04f84e305f60d6e014811f81fa206a014c62d0c660bb401280d30602058c476879f09c6036406b8a3b00ba0fec0148450823b3dcc2db40e38c5e18b43198a4b053a12e40b68f810c62) (q (ReplayFast.packedGroup 6 0x6ec00b8a0111f60c5c0fe40578c5e18b418084e705fe055405887ef135a015a0f9ca8314be027455841bb88ce0f8c1018171003202a419d865d0d6e1b220d9c62f0c5a1e847c641558c5a18bc0aa81b911f504fe33286f90d120692044c0150c5e18b4271830d082e022202bc4e705fe0bb402b40f9934a15d451b4089885228da02bc3cd03e618bc3168a31004a263c2a2862f0c5a28c44c7807915b1011e37c865a8057080c1f180a4802b18c4319804700ae3ab400a802b005a26f4282402d837200c2015c2df008d00560238ead00ae06cc00a862f0c5a18c452687a1004a188c17f82ed009200b4410802b005e1fbc47d817104060f8c12b80a90cb6001c37c803b0d121c4c0f581a30aa23bc44c7402d8092011c00a856b0c5e18b43188a4d004a188c0b7825908ce16ec38e871f0cae00b426c87ee805b18c40238ead0c6600b428240578016011e2b5862f0c5a18c452686230602139c27182fb02022084756804701a6117c02b83570042003c316862f10421e8418084e305ea1c9c09f8897019a28dc2128447000e248c07540578c5e18b43188a4d06020bec27181011042119c12c856b0c4616ec39186f90cca05bc02380d301f23ab438e871f0de61c6c39a86d70f42139c17f82f5061a3e0c0448057062e28740dd81430166225c3f78f91002e01344d288fb03fb05ec04f41bb804a0f6c317862d0f42188c18082f500921c9c09f8897096e137c1c88359094229142408487166d015e317862d0f423ab404486230ad60c0417d84e3020220843188a4d008e034c22f82f5146e0c8c06688970286015c08e408986320c6c16e40479d5a18bc3168631149a15ac18082fb09c6040441082590c46119c2dd871d0e3e1c340448341136e011c1968a31004a0f5c0a9862f0c5a188c0d6817b127607f42a885451dde263a023c62d0c5e0c0417d84e302022084318804681133ab4317862d06020bec27181011042139c1ab8f8301110386318862d0b550226271844f0c6218b4023c0470aba16aa023c62f0c5a0bec1768243071e2732010c36d0112011c18386330c5e18b4273830105fe0bd40a180e10376016c29f809f023e02bc059815d000e18b408f800d00420afc14bc44701d506ee08e836a813f18cc317809f00b50476009800681c30db417a8301028606ec070811d00ba0bec176836b04861574318862f0b0a0c5c7b640e186020bec27180fd05ea050c319862f0c5a139c17f805b0a7e0a5c57e8b1f1542038415f83bb016629bc07987a287770c1c0068343063d0afe14b8be715fa18b427184251766103c4428051125106ee1b68089008e18cc317830105da3e0c1b5805b0a7e0a5c5508bb3070a2f5c24c81230376059a08ec36d044a3cd408e8f8306d6016c14b862f0c660afc1b5c4e7074e0eac28789a0857f14fc4cb411d844a3cd418082fb09c603f417a814306da15ac01286310c5a114408e838f0776147c1b58895057e221a1ddc6310c5a24e449582bf8b2a0afa1b5c2251e6a138c228856b06da0bd4180814305f603f408e838f02de022408183070c6618c4317862d0c460dac1dd8a3d019a036c51a8b1f084a14fc18b8332871f18bc31686d9057e28fa1b5c623071d047601286310c5e18b431188010ff2207c410881706d60a6c25c824f0a3e116408e860086db011c183836c88bf05bc12c846701ee3b142dd43bb89720a7430081390e760e5637c866c871f09643bd438d8aba13c21b6c181000d0dae318862d0f2106060c0801302a50afe06d8b2881133aa404441f983f2223c4378111108107e61ca88cd021227aa071c30709e1022617a83010282011c18386310c5e139c17f808903f2129425185610b0e001c005818101c602cc1ad41f981120bd41808141008e0c1c318862f0c5a139c17f855f0bd61444286858509420ea40ed83fb06b60ccc00380230165038e273836913423e0c1d54089811218bc316855f0bd9022617a8301028218b427382ff05da022404089eb01c602bc7a987db119a042455c807503e20e32071c62d010227ac17a83010282022402384e305f60bb40718b4303762cd42458b37014203f40b18b07101a233406b80d900ba3e244f141bb860e18c431784e7078a0dd41bd84ed0a1e0cc42c28159862e0eaa071c0730c5a18bc4fa829d097227ac2b58325004a188c18082ed021223340b180a101c62fbc2fe848d09061cc45f18643078a1b744ef83d70775038e2478a9f025a2be2050c3070ac23a8a040c0a1010209ec13e8b68811318bc3168897111e21bc2e780a101032e0c13b8ba8808f15ac18082ff05ea02240a080470102076c1c782f505da0a0402180e5005201cc317862d011602341c680e3112e2104447886f0b9e04445a140298c5e18b401440e58c5e18b425284a10a1a159c2f540e385ea0bb414085150c5e18b4072802901c503960b6862f0c5a188c4fa89eb119a12e414e860109820afc084873d02b2190433b40e38c5a0e54050cb2f168609e45994081808e010c03982f5060202240a080010ad60c1c31986310c5e18b427382ed010213b42c280a10a2a14fc28683a71e7e12941438f8306620ccc041808b011a0e3422f80e501c62a6c5478a87153e06ec24689ea81c718c4317862d0c46138c18082fb01c6040402587ed0fde1f843d184630d290396317862d1276) (ReplayFast.packedGroup 6 0x23b60078ada91d311c47a240b382f202ca056c179015902c60bc80b0863f0c1418f40af82f202ba0a0c17502810dde184837682cf05cc0b3416382e6058a2adc6330ab51016185840488070c2c20144018616100218ec30506390cce183833286630c1c19844078616101a204c30b08110dce184837286f70c241bd410182ee040207ec17701f90dd6184837486f30c241bc48cd8a1e3b2a305c62f0c15188631686208b8f18c42e3416182e605820b2c17302c9187e316861e8c3b18b430e461b8c5a186a304c62f0c11181e31786068d0b1c7c34246b585c6137c79686b48d571aac17148b985c61adc35a48b182ba024a364c15d1ebd07d602086c883df07bc17481f4914b0bd417684a5050a199244bc66d09b20db244ac88716bd224e1828f48911f065428248418ada2d82396cbef018e2ea2386cbe108622f52369c56709e119b642086310c5a1c322eac5d50e5a1b4a332c6650ce218bc316866c910f2e841148c008cd319c43344885813a01f243fc0090e4d21be0638b4a90af18c431685ad0b560894215869a8ca71bb432948518c5e18b44a8897112de250c2e687b18f622d92420c6310c5a2104755805c908316442cb89ba86030c0427382ff01620024057482189320dea40dc81b1285207e2b78976903718c431689710b2625b238cc62f0c5a125c2f4459b8656166c36187038e061c62395c7030e551c76040871c8e1b1c3451147e38fc63002400c80116c51f863f687e11791205e319862f12d6147c4b7480d901a077c0f28b7a901b3dc45a3480196a210c45ac47f986561fbe35f868a8fdb0edc1dc8bc28fd30ed434d47e3979210c45f447e1876a2f6a3eec7dd1ef62cda3eec48f09162cd2339c6730ce218bc02e86730b9a27123edc6330c5e009452085cd13c91e7e195854b0e021b023bdc79f06551c5e3bd86c08e031c5c38047d58ada2f323e9c0150f9b145c01247c789220d823dec4f317d51ee67938f628f632ea41138b2a8f47031c5f447a1974e02fc594479f8d821e46307877b8e2e1c042a64737980210dc5914733945e25b42a18a288b2b18cc316859512d11c364dc8593144119ae212858484571c34585866b04562d2a397c15d01e11ca626c86330c5a276c2a189de8d271a4c2ea86a90e5d1c7631986310c5a25444ae895912ae25042c9854118011c363358229045e2c4a37fcb8105fe0bb417d82f51e2a242478c46df8c5e18b44b8896f0b9a1b762e58ee28db3183c2a6436d8c6218b41b645959446150c50f436d86da16542c98591128d1656316863106da01742ca897a8d93057404c46ad8d9a1534350c7290dfd1a6e76e81928d2b2d641148b968cef30245f68f83177519ce317805d134e172c4d446718ba2173c00a466d8cca289c2e68a248cd313643168a2b0b9a289a332c62f0c5a27644ef85cb13b9197e317805b13aa172c4e8465d8a821f4c03b88b08cb724042a088fe8cb32a2c0e38b5a8cab18b449384e706b20ea43198917124a23fc2a1863a8c870e2c0e3850a8c8308940c9463f954a071c5f8463b954a0e2c5f846398b9617444ea4551921a17344974545955a0e2c5fc450b9dee06fa26cc5470a8a0092267c7cd0fc601ec3dc448196ea02ec57544639422283c28f891a88bf016c319862f1406150448b851f140911664fd89150a3e27e21edc8ab0fb9083e10780ae8723152c1c7c35d1d7a1c121b6c94b1d8225e21b5c3e51e790d6e1f684ea867718ac2a843238b06181a16fc62f04ce15fc2e3414382ea050a16ec20f03b50afe14e85fe84eb11ac1f384ea83fb137c338815a827b05c402684b70279029e0b68299009604f204fc25908ce137c32c80f680af00fc1ba4015802a18b4317800f00ae00ec0fe4015802a06e44db40158c5e18b418084e705fe0bd405987ef014e027c00a81da813f18b43178a1d1276013c04f40158c5a18bc0538a1d09ce0bfc18080b30fde05c400a805700e60094319862305da14547bc85370e2626b428786f903da196c4c7802b142e0e145b98b5504af07845ed40a789ce0bfc18080b3002a015c17683a70086029c1e2809501f326b40f640a784ea005602b80730c5e18b401286330c62188c18084e709c60bfc17d82f50366004c12b803b0082010c0a0889702da03e405987ef04060f8c15f85151ef21c4c37c865b014e00ac0268a1d002a04044108019019a28047a28a36857f139c17f82f503b60ea41ad40f986a6140a00ac0570026095c01d8a83002a2c04317862d00820bd41808141112e06cc3188a4d09ce138c17f82fb0166040452f87ef1042005c00c804d009623ec5008a1d12763d140bd80f884af18bc31681fd8f42001a0f9c683032106ce1a08eac82ab1594070408984ae069202bc0570c5e18b431886330602139c17f80890fde3df4058408980ae02241a580890016026c0dc80348113015c00a862f0c5a18c452684e305f60bd40aa8049001e022450081b316020d042148a370aea088c4d241bb8aca3ac20d9c62f0c5a01240448a0106020bec27181011042015c00a81b3112e033451b834108510226316862f06020bec2718101104200543188a4d004a00640dd8a750112297a0aac62d0c5e0c0417d84e30202208400a82f5028607cc44b80cd019628dc4d2842902aa012c49d817b136d0556186862f0c5a18c4526802514b6)))) (q (q (ReplayFast.packedGroup 6 0x6441be80d50a6e2c3c28681f50dda2e0a00ec6330c5e0bfc17d82f505da3c545458a63064e1af436086450d1a1b3c00e835d06c20df4027847d0a6e06fc286866916c91b7e3ea86330c62140c19b850503421c345378a5f14b60d4c32384e7078e18bc17f82fb05ea0bb44b7896d1daa3c5436f8b650a1a224c42047d58c6618c428183370a0a06843868a6f14be296c1a9864709ce0f1c3178a1b14ea25bc4b6850d11261f52323c6330c5e13641d98b6f16a229b454c818f0d0219f43238ebd0d1a00740de81c10386013c29c835f0a1a19c47b045958e1a1654336c3b707662b2a2caca5f14b60c1438684e7078e138c17d82ed153a143427885670ac6113412085950cda20045e78ef11da92a7617f82fb05ea0bb453a8a9d15823c5454fc80d1da92a7654d86df1daa2d9254dc1e303c22af253acb6f14361b7c5e84a6f8c6218cc2828503037220224c2c56f18192026319862f09ce138c1ab83a310111c3652f870c92c71fbc0de465b8c6618b432d470d96e62f0c31886330a0a068428183370c5e139c27189ad03722d541ab81e1031e1a0433e86c50d1a0ca42158eaf0a7e14e418b84ed01c21014386492789b218cc318862d130a15044c649258a1a3d22482c54112c5196e492865b1209249626c86330c5a24942a1892694bf233452dc6330c62139c27185030a0a06e41ab4a4d8a1e0dda2a9c20307c61c4c2a94a4b80260c7a524c2ab03b5236e105855a84d3236c083887a805f00bc1348100948b11c4234832e94872b1456384ea944f159c24d840693430cdc2834321864213d451383211341283e10480b293df026c029451b87660d72190c2490026290c507832113de29140618e1903c2146c1d98e52948b37845208e0693df092450789ee948307841d9851a93df0c840098a4312720c144f781e10a360ecc57f8cd693df2bfc66043218026290c18281b30bde25641a083ad06420c7c28d846907ca07844f74a0f8492004c5218a41141d290e28a81ad135a280c0ce8185030e0774102825b059a0a9428d81f10606076c1d6817302f200ec0494a0f8a2a09240638a0f1486078428d83b3018a37c2521c0c51bb9290628a8249141e004c18280c715fe24e466383b30a3607740f08a03197d2816166824292730edc0f1851a8a4f17f44d5895e8493092400984f5148a3922124ca05127213d42798e490a4e040c4c9856706162e7473e842104920c8251ecf0506b9149e2b38df91cfa126c2934a0589ea291449c80c306b2145450284f3147a29045214a458172355a521ce871c1a126c51a89c119be10ac4954a418ace0c2c7c1842106420d341a8840709362cec2754a3d89e613d41be838b147a27346448a371c0128fe2058404947b323451b8e0c9477126c4e04931838624c251bc30b0e4d28d61858afe927324e47368a33817235ea518c2a5040a0c0a517ca9f153a0c0a516cef90675268627a89a0945711340754a298422156a513ce45144b02e46a94a238172318a33fc7030cfd28866e580b51acd287e66283391831287679485ba941f0d640098a058bde0d0418f83e5075223e41e54a03835a066a500c0c71c2927fe0078ea693f7031c05d8d1493f3071c02949f583720d2c28349ef96ae13aa4c4c9890da9149e21084068a37146c28c85270a9606f44ebc6370e0d272e1d989cb1d2925e61a9897880e3111c7ab833307ce275c199406d80e2000403649db8ace276c20249eb8bd60b4431049e384c2171a4efc3b50e3d0926202846b1e85091612482e704891c7e38f83269397272c1b049db887a13aa4ecc34513af0d2427549cd88423cda4e5c47d085627024e2c011063d270e21084049383159c20449bb836208d40ce49b987660d7436686bf1d2926961f4855a9347048c0ba84ea9343031c4cbc0bb1a79263e32986908a370d741c886d50a36262631b81bc93070cf419845ef86820cc22f6c5ef09da17b24bdc1e3037925e60068f3892e3077c0c949698176316a4acc3410665251e23685c69277077c0de4939818e24d605d8d46926306840c2492b876a3adc1ae49298daa0d7248bc04102ba024248ac21f0352061a489c3f101610abe15781429213069c0cd4901813a014a47fc64b0d2123ee01e8aee91a300f4452c011060a001a410c2a103b51d0618386fa8e6b004c0c4471f86ba0cdc1be831e8e230c1c3934343868600ca37ec38b06b91bee00787268cbb0ed419543df8e1e1bca100c20107bd151e2a3865c813f05bc04f46f98c4e3dda37ac30b11a11bb62e488a480d7189c03546eb808a20821eac00d07a90afe31382be8d6f05b44eb45bb8c5216ea2dcc6290b7104ee0b6813a827305b409c46178c4a185a30cc6250c3116de31485b68bf7189c2fd40a982e202a2052c1710149154e315855281f705bc07d40f782de03da2fec6270bf9180631386008bf3189c2fc45ff8c4e17fa337c6b70cdd1aa637c86ea8ceb1be433a464d8d521932325c6ed0c95191e37686468d331c4434c46e58e3e1b92370c71f0dc11b5e39a86d68dd31d0437444f98dfa13e226fc6fb09bd1bce37a84de8de31bcc26f46ef8de2137a359c6ef09bd0b8e35982e28d631ac417148f9860a3b920abc16b02ad056e0b5815a864718bc191420f82f2083a190c0130641015e184805691ef0a847a3402b82e200aa47ac62b1ef1) (q (ReplayFast.packedGroup 6 0x2ecc1c28aa08cb7139c17f82ed079607c432d47a18c6218bc50c851f123d1cce012851d00291ca6022849906f11c9e4c7807e8e331ca43ea470d8a42147c4ea465589ce00741d2837d05fe0bb40f883cb0c6618c432a881703c606cc2818b6f066e1bfa32ac4e7003a0e941be82ff05da0bec17a8655060206cc4d68b6f0b2a3c5232ac9ad1019117e00e84e705fe0bd40ed83a90caa205c22f8aa503c62a3a22fc38b038e117c5bd463f85fe0bd400e81db076e2dec31f87c300f223f237fc3b5003d1bd654280b515051bb64068ad88dbf0a7436ec04d1dd91aa617a803b008205021b6c00b06d91a4e0a181208cd318bc31682f509423c4c2f6464797c60e0c5df45a98c1e2ff22ccc00d063d154e3078598892b3b841ae436d835606121b1c66917621044578431987f6127a180c98906b90b2637a8b7a803b007417f82ed01f103962b3871880531a4c0e040218486067200ec0210a1e00a4071801c805f07940c7402180420074183802909e214345c18319177e0b24318862f09c60bd417684f7181a16142c38ead136e26b40dc8283160a109455480e5005e2d9446e8a7b03762cac11581e101e6200a164c021005200741838f1d180907ce17a82ed01ce3d72010c0210591063618384e705fe02bc180872681c3008c059409593561bba010c5c90042025437a89ad0dfd025617682f505f60bfc0108f19003a06ec0638b748043172417a82ed05060c6407080210c5e02545d38be104f2063437686dd12b506360f089ad16c5008604a8bbb004213dc60440e18b1e0bec17680e1135a0902070c3190b920bd417682830b1e183c010818d033e13dc070402180520074318862f0b0a07cc46e805d0456039401041f38c6200a43178585003a0bec176819f0042090c072c4e30e8203940508424831b183c2e482f505da0a0c3168f6712ba07844d68b60812b0bec014801d12ca0bb443e823f031606ec04a8e8f172d025606380c11625018e49386330c6218b43994029803a06cc319862f09da14e429b84e70dbe00740c6819b00c600a40f986330c5e13b429b84e709c60e7c04a8a4303c62daa0c6c06300520c6450b4063935a00a400e86310c5a138c0318015131a06340dd855d06320d8a0c6c029003a06340318029003a06cc07043639772108c40f40e1969a0bec176824111e22e2a031c02903e618cc318862f09c60bec17680e10abe159c2b1824106322d345c58bbb08462ee41148063129615bc4a6431983660072070c029003a0bec17680e111ba191c12081bb066a0ccc24a83191716031c5d843198c5e18cc2768537003a0c1c27382f505da0e6c18c83cb093e2bfc14287dd12aa17344c040e180520074070836d08960d8c24ac1b3177d0db600e80290c6218b41b685b103190d8e0f98029003a183c0c6c1b31775038601481f30c5e18cc2768537003a18c4316818d037615742d884950b521ec407089870b96154c4be8b8b0736127a070c7b10c6618c4317854106c603844b743638a8218c42e5856d12fe25b41b1849e8b532e94592822716c1154e0638b1d044e2d6224ac6330c6225242a080e11285063631986310c5e138c115894b129a1e84307836d177e11441fe8f83130a018e4df8543128900a60c6830d0c6618bc27685390a6e007428a862d09c60bd4176806306b20e7c38685a90b92159c211802906c60f142f68ee90502040c0a1871d12ee25d442a89730fa212b42a984bf0d52125238ec66917d6103c5804669881a105c57c40298b52159c3868063031a07cc27682f505da00a414085e5008a0dea014c30d09c6108c38e8029093a19a43eac6ed12a119a6334840d16ea2e5c13b8b368e3b18cc316897712ea15044b3466996fe2e9413b8b3e8b531c34317863309da14dc031818d03e614e400e83070c5a0bd41768283136e05ec0be871d0cd20cd42d4844b033e214449386ed1ece1f5400a8571127d1f56319862f0a82261c2bb893c8ddb18cc31686ed12b91c762768569135a0bb418382fb048219a438e47a3845619ca38ec2f505da0a0c375871c8e1b18bc31984ed0a6e018c1cf81f3003a26dc04a89ad0e19191e2d48647088e15a204ac043078a02544de83308e6f2fb43078bee8e1b0bfc17d82f505da3bc454d8f148deb2e0c3078b8080c70c34319862f09da14e429b801d060e139c1d380631f0d1bb62a089568dbf075c1d3466986ce001a0c6c62f0c6613b41868539031a26da0f9c1f317b623345db8ba109ee2ff42b087a28c8f0bec176824283e718bc31984ed0a72075c1ac86330c5e13b429b801d09ce06cc1d340e1865a140a00ec6330c6218bc2738a5f078e140c2828337034200745e489ad16be165456c8a5b06a60384182853709e223a4322889503e610ac39b87e303ea1bd2322c565109d03864d686310c6614142818645003a2d7c0d083370c5a13b4286864711da062455480e1044a16b444340e1979207cc21580e1080a1f8a323cc0517922d7c5bd81a103862e8413c81bf0d161afc74b8329032210ac07088868c8b007452f8bc9135a2d7c2ca8ad90c6218cc28184e7078e3b0c40445958fc22a7a00ec9ad003903561d9801f9d6a0d7200ec6330c62140c52f8a6f14b60d4c386850503420cdc27383c70c5e165432387d50dbe00740f0832714ce1af436086c70c8a1b3c76f801f06ba) (ReplayFast.packedGroup 6 0x136643b88d7020e274214dc49b0245046612b80d30cda017c08c8f7f05361514020818d09b2117e17f82f5003a076c2ca84e705da0f2c0f8845f14fe2b6432d81c71581117e00e84e70752165402e863f08bd136617f82f5003a076c27383a90b2a0174176838b14fe0f2c0f8845f09b218ea2a2c2ff05ea00740ed84e707521654317862d1d5217b425086f50a8a09a6319862f0fc209a438689d284d318cc31782690a3e236408388788fc3242c4258107113d1bd612b81bb05fe0bd400e81db09ce0ea42ca82fb05da2cbc5a0821d150e164c0e38243120d15162ca805d07161bd214dc29b01422ab400e805d0a8a12945a184e70752165417f82f505da076c5c1828708c6071c3dc811112151ee641288a3021622723d1c5670e3b0a0425085ec82370fec250411985ea1c7434a811902363d3226cc4d912061e8a08cc62f0c5a0bd42f681191e991e8e31984d912091c7617a8f4d00be0a6c34a46e983660e922b7c51712390a6e2ca80a100ba007427382ff05ea00f40208b8303b60ea40578545155a2b7408bc1c7113e1f0c08ac07700ea0c0202fc0d304ae0c1c317862d05da059c0b1804100be0a6c08a81170bda001c050862f05ea200c3dc83190c8e204c0a18b0501e6002453d431985ea00440a1429b84ae06cc14d80d305da058c0b3804106321a52249c4f5177d0c6627182fb01a603f4273801d074a017c31986310c5e0c6440984930fc2267a249c62f09c6085c0658153160210a42ba8a0a8633017400787b08537017c06982ed02c6059c020859504ae0c1c02e801d0c5e139c27182fb02760e9443d83830f62001c07e8af100121fdc0798a6a827706cc12b405f81a60bb40b18167008204ec14d829d0ade1a5402f86730026017400781810f62212a09dc0d305da058c0b380410cda095c02e86310c5e138c17d813b0d2a19cc2b7805f0632157c2c38585036610940dd8243001e05fc3d8819d0456217218cc56b04ae0c640d981030142138c3238bbf10ee12fc25585fd0e621ba424983f9160a109420788728633028412b86310c5e127c0dd8f830ac2304432385850b220c6443a405f81a60bb40b3816300821a543398595014218cc317862d05ea1ee408a8117028617b447c800900be2c143238a7b01e6204428f87fe8adf034c17681630c5e18b43d1856f022a045c2f6456f8f46034c176816702c6010434a86730fda102c2b78a270e3a004c5dc47ed8fda0172339c01d09ce19cc1d447ed801e004c76387b110e51e8e0508595039713cc606413b81a6138c17d80fd0972034c176816302061654050805d003a18cc31884e70f460ea40e5856f0bfa1cec1ca813902760334068838b1022201c28f8f6f0ffd072e06982ed02c6059c3d1801d09ce0ea402e84e310121fb400981530f6210a44ce81cb101d205e2b8899c901318cc31887e101a60bb40b181670fdb010434a47e182fe14123d1c0d305da058c0b38041001e1a5679982568ce723e41d2466d8fa6165232fc0bf163d016e399805a88c718cc3178463123624bc28e892c88c7070c319862f1d42118a050c595014213d412b81b3057713cc5dc40a18b2a095c4d688dd1e6a139c00e81b3074a18cc318850306960bec28285c900ba18bc27182f505da0aec2b081530b0a04040bd817f05060284252831901de28dc11586598f6226cc4da851f120d028646e8f3501421e8a15dc257135a237479a84e7003a06cc1d285c900ba18bc24f82bb091610cc5f6805b0d2a172c4da42bb84ae26b446e8f3509ce00740d983a500ba0aec32f867307061f5c5a6822917150aee2e482ba8b2b007457e80b9173510de0098184886700745f383831761095e32c84370316017427383c90cda095c5b785951581095e0c582ff05da07ac00e86330c5e095c76a896b12de2f1428f84328cdb017433687e115b119664c980410c6618c427384e30a0a140c0dc8357023b0c1408e443789ce0f1c02e801d0c6618c427384e305fe0bec17a82ed0a0a140c4d68f1503720d5c21b865911f22d4400e8b5b05fe0bb40f58abd076a203440b4437935a2d4400e8b5b05da0bec17a82ff1e2a01743f681eb157a0ed440684368fdb26b402e801d16b61fb41c58a8b0c6218cc28281b909ce140c27188f906ad1fb64d68b510c6218cc02e8503066e03545af46ed866e0c9a21bc6330c5e25bc219c3010a3a25aa12bca9b0dd901764d68eef00b9055602088b080bb2d5402e825716e501765aa805d0c6618c440487ed1786141428181a1066e063c34086c50652055458d81f5132505562158433086e2f540aa8be08fdb00743f68bd6901300745eb84e7078e1fb60d98bae80bb2d5400e8bd70c6618bc17f82f505da2b3c5b981eb03be01745f18283172609e44ab851712b5017602e8edb101101765c98b55159e2dcc0ef82ff05da07ac27382fb09da2f6c1e5805d048208fc43e8bc30fda215a02ec6310c5a017479d8be080bb18cc114881b00ba15044a4481f88960902404cb93018e2f52401c01d09ce01841d4480193d2041c44647e3888e1022323c01d0c8e2fe23d0c7a114291f765b582fb05ea0bfc1768f0f003a2ddc319862f09c62dd4212840f12321f56505851f1411197e317805b1422173432f44638c6618bc23147d1838e0c023d8c2ff05f60bd417687b107162a4c1c187b1803a))) (q (q (ReplayFast.packedGroup 6 0x2dec13c805f0bee2ff42c380851ede243a042c51700bf016c5bd805d174209e417a82ed0506020400e862f05fe24440ed862f00ba09e431989ed00be01541ce8eb281030154319862f01022e845bd8279038a02144f6870d06ca0da433289e9097a26b4317863313da0f5c02a83591dde256c4068a2d0779021602a86330a3e14a401289d30b960da43ed408180aa0c24278405b80aa0c24278805d00b602042e587cc8103005402e805b0ce20154319862f05ea0bb414189ed0a8227741b2805f8a32275202dc4f300ba18c4316805f0b56016c5d380c709ea19da02dc62d0c6216ac02a830905fe0bec176860f00b626b412081ed112e018e1b284f080bf017c27a87d300ba138c307867717760fe40d9844c80bf017c5d280c717d626b44ca405f8c6218b42d682f505da0a0c31782ff05f616144d681ed132a08fc24080e700be018c251808112a9018e02a830909c60bd40228121028623ec212405f932a07844378e9080bb00745fc81cb003a2fe427a8bbf1f061cb202ac13b00aa003c042825700aa018c02f856700ba0bb43d889b702fe054c763865b144e111c0b180d0810b004c02a4063803a139c1d480110749017e02a800f00aa18cc318805f02fa141202fc05500be16540318085038e004c3ee40858b2a18cc317856f1241018e02a805f0b2a016c02e8633151e018c0798aa480c70bb417f82fb05ea28bc319862f09c6004c5498a83084a103c3ea405f84ae01740d987b080ab017c02a859504ae0c1c02e801d05fe0bec17a82ed000e018c01d804103b602141c5821d0f620eec04384a1145e1234231408784ae138c17d84471eae022c08080ea810b095c183800700c6010404384f105fe0bd400e803b03b61aa42ca805f00b6015402e8633010a3d5c277808b0bce09a45438b3d165e071c079408584ae0c1c003806300820bfc17a801d0076076c2ca805f00b6017431984a108c63a9405080f3038e0212079c22b123902865ba848d165d021e317862d05ea0bb43d1408580ba16541908a8e80c7018c17f82ed03e2165412b805d003a0bd4388818d03b6117c1c589030c762a3c0f18a7e80c7095c02a84e707963d5c176862f0c5a0bd438e405f84ae139c00e86e880ab01542ca805d1646018c02f867306322ad2031c0550b2a095c02e838303662c5202fc0550d2a2c8c587805d09ce0bfc176805f00762ad41e581f1076e078c4b0405f8b2a016c176869500be058c00e86330c620bfc17a81db028215143d0405f80aa2c3c2ca825700ba007427382ff05ea0bb401e804107522a140ed8167031a2ad41c5811680ab165400e86330c6218bc17f82f500be06040318a470a4224dc0ed800f0d2a017c03186310c5e021447782ff05ea00742ca81810c66291c290893703b60bb401d805506c607c43f58ad900ea262a042c62f0c62017c03182ff05ea00742ca81810c66291c290893703b6003c491869480c7095c31989f504ae034c318805f010a18cc0c085950a3a28e417f82f5003a14a449981db00ba0e0c1be84e305f60bb407f8087014229ac5398a4b05760d8c19688eb0076018c06b81ed0c7e271a050c16f04ae0c1c318805f0c6606042ca851d05fe0bd400e85291266076c007805d070e0e2c1bf87330142188c07980f5037623ac26682c30db6137c3a3866f0c321adc00383630d5222420ddc0d30c62017c31981810b2a147417f82f5003a14a449981db00ba0e0c15d8af0814b13341618f4a810f18cc318862f1032147440e40858b2a060412b842b066a017c00e86310c5e139c17f82f50796021428e8521126e076c007803b0d2902162ca81810e6602142cb858f00be034c319863105f60bb44e389ad048d021621581810b2a028412b8085085a021c0dd81b30fad021e5f7842317d90216050842b0866095c19a859503021ccc262805d070e0e2c1bf805f0c6218bc31184e70db61bcc3a3863d0c2e0b6c16182c1079601cc05280850a3a262c04387ea810b18cc31888eb010a1f9a219ca550846294a0c0c257003a139c3748180884718c43168f2e86c7017c27382ff05da0f2c0f8806286330edc32a42bb85da23e40b3422b8a82150c180418180be18cc3188a150b2a18bc28b8a1882771654050813b0925046627a82ba81a3000427382ff05da003c00580b308be03e4048405f823219b406980a1003a139c27182fb05da034402f8013074a08ac2ae855f08a2090c6088647030108ae318862f09c619aa02fc2570456046406885750002017c12b83070c6218b42b185ad09e219a41b183190246179c090436381a2165402e8363070610cc0638b8a86c703442ca836309ea2ee21b1c4e30846139c00e83a50c5e0bec17a822306c6205c50545758142007431784e709c60bec17a8c0d17de04ec1d28423177e191c2068a0b0ae2088c4ce422b83660bb417d80d30486034402f866d00ba165400e84e7074a08ac1c182ba8457138c21180d308a206045f68e8d11aa281c06f89ae830316442c989b081a30bb417d80d304ae06ec12181190b2a017400e86330c5e139c4d6822b01a23e0c1d2800f03021962068c0d304ae06ec4d6822b05da0bec12181190b2a017400e84e705ea088c00780131d8e0ea40a187b1135e264442e857501a22c0232dc25709c60ccc202831b0851046608c86948c7f18cc318888f0131) (ReplayFast.packedGroup 6 0x1184527844f108a13f444482030d5e198407d80190a0221c2227c01703fe113c07d463382ea00c444685cb111609642338175111618a4179860b0ad605cc41c82b702f21ebc0b484e905fa16ec2ad87251112080c45c828f051a21347b7885a8c5f0bac2eb838d0c4100c60b9817510720adc0bc87af0b9613a41498031111618bc23382590c4e05d417c816905e622e439285bb0ad615c4111885a8c6313a417e855a8c5f07ec101884d14522222018c5f50b9618bc2f6810517ee05d40bc87af02e618c4444851d09b200c453c8019002e21c42808844806305e427481770c6614041a98eeb006118ce0bc8177037200e2318c17502f21ebc0bb84fd09f6211401c801714f118be17586210526189c0b9817510720adc0bc87af0b9605a427482fd02ee163c2d185a110be03b406b824d0ab62224586820304ee1aac351823088731bc437284388b9f05cc0ba81110216173c41f462d85d6187a311c17902e61ed410188c68c2705cc0ba88c9021221aa02fc17302ea017a308c17302ea05dc3f981090ff517de015812d01ed04162e482eb0c3e04122f9c88b020e23922e6c1070972239a2e5c17302ea05dc3fe81070fe916de314825908ce3caa082c17302ea07e417985c90c1216c42d68173118a05d408288668b6305cc0ba85d10b9a02022d6c17302ea172c02fc05f119516a60b981750c7213622cbc33f00a9165623a81008b270e6c1bc424f876e0794127459186660f9c19a45878e4e07022bdc37907ca0dea2bac3990e5115be286855f0c0617c22a2c03d00dd14a60008f5a8a4f0c2437584990a4b13b42044523873a0dd2290c3e50ace27040f984068a33107479c44eb8682141a273c1ad0a0d138e27483a502f205d4007806889bb0be40b982eb02ee03a440f80ea899305cc0bb823d01d1124e3628326891b05e40b98092890305e40b983c5012511ee19b8032852f05cc0bb829688c716f42c3445f89ea2f92227c6610d5d10ce14e85fc885b16f4284442382f205dc0d08017007229621ebc26304b606721dec00f03ae06221ddc04102ba1a4a1c3c34b0661083e28282670af6088a01bc031006e0fd4107437f96a608bc58c437184b6061a1b7c20307c60cea1b4c30706120fa41e34365899613243b882d70f390d8e1ee84af0de10d6e3b7879502121d9a19fc47108d20cca0e9c1d5039e00920e6c1cd03a60092191c2a906450c8602183c506ed0c660d5800b1406061c1b68303833a0b3412d801485ff01f432886c1064d0bd617a82ff076e0ee472842ff9cc60ed472b42fb85ae05920bfc17f03350bd66678cc707663322176c1ad04c2067216dc5ed0be6157c30542c9812a17f2160c18904c6061215dc185054a061a145c1ad03390a261f283ca84eb125c4e0408788d6021a134c3b706c1095e16780e702cd094e16783cf0796059c1f380e70665093e1b0864f00fd08de0d68508846705e40bb800b045706ac018421d850604820f9c46900a9072e24b8378838b16944f141bb89aa136c26e85cd0572149a0d9c4490aca10120c6c2530ae216da0c0c39b149905f623d826d020105be0b7804d00a21f020b7c849009e1eaa0b1c213016503f623d80fc82b713c40a9c52d0ab504ee7a4860a8233112c19a411790c203da07fc1c713f223fc0de40f9892e159c20340f587462712079c1b101cb08dc0ce4015802a28c2068c01513b101c600a8070814300544d1408b802a276a043c01506b5021600a827480bb005454a405b802a0cfa02ac01509d5009600a8302803b0a24172828a802b007400a80250abe01540638ba480ab13cc2ca401d802a00942af80550a22039400e8e9e804b015400a85110c5e18b417a82ed0bd217ac24e8280802b021400a80250a2e016c02e8085003a1574068405d85ea0bb41418085002a009400e805d0a2e2fca02ec05d010a00540458087003a17dc7ac8b76811700740508bf0810f021431682ff05da021c5bf89ad03da2d840f0895c810f18c4316808513e615b400a4085803a021c5cd80c70109021e02d808705ea0bb4141855d00ba03cc04585cd00aa007431982ff05ea04642928523121e274c1ce81da81e7145c045c05b010e022c2ae84f31ecd022e02e808b0c26184417a82ed010e0a0c04283f900aa18cc318862f05fe27b42a1854112b627740f681f1031601cc1e2808f1196223c317863113e2163c31684e30b6226a4227824f01a608cc0ad86750d49022e02d8645010f021402e80c7010d021602d805d003a03cc04285610aca03d40458bf10c1e2fd207ac5a91811022e079805b010a1594164805d010e09e42fb808a810f021c5d0408b85ea0bb402d80850506159407986330c5e0bfc17d89ed135a07b4120895b1352150c44a408581e6007402d8be701160212079c05b00ba007400a80f30aba15945f585f717cd03ce00e87d301a326b43f240a18bee2ff2045c55d0f79021e3078ba6810b1cdc5f440819002239a02fc10910d9016e02f801d00b62fc45bb805d05fe0bd41768b9b050609e407c871880bf007402d8bf116ee015418482f505da2e6c14184f106de017c0f18ad5017e030c58f86c91671017e02a830909e20dc41b783ad00b600740618b3916ee017413c86310c5a070434586a10db22fd42d585ad03e6197a02dc05d00b60bd41768283010218cc318862f1742)) (q (ReplayFast.packedGroup 6 0xc4044811102e605d408582f30c1620fc318883b020a17b428b402b825a05d40188089022205e40b9810b0f4a18c441d83e3040618ac0bb87f1020a05a42b5802b107e12ac14985fd0e761b6c230845b08ce20d441b883d0b020b6441481f904a206ea015c56b025a05d40188089022205e40b9810b0f4a18c441d83e30c5605dc3f88169005615fc2c1883d106a096423384a70d3d00ae1798609025a05d40188089022205e40b9810b0f4a18c441d82030c5605dc3f8810502d213a417e82eb10520a34128813103f20b6c15c851105c622e402387490c32150c41381f100e600ac02483a903b620c402787b8826305d40b982f30c12157c3b185d709e104b60188089022205d40b9810b0ec60bac25d84bf090e120c25e883703f204ec419408982f205cc27482fd01121ed409683e30ab6231a096c4e905fa156c0188611025a184c233816902e605d4044882d095a051c09881f9097e1b6c389872304b205e43da88c70b7613cc47a413180621844096861302e605d4044882d095a05a417581310c42163c2db41498cce086431d413b8c42187c2d3813b0a2213c209dc4e9078e11145e94131811205cc01884bd117e18c431184bb11861844096861308ce09640bc87b502ea20b43b682f309d20bac310861f0b1e169c2dc8723056a22ec19683c70a220e3430585f0825b051c0b98089006205d4098813b025a12ec25f88c305b207e20a3c17301121db4082817505e618943138a5703f21964465413b82e602240ba80310c22118422d84651182230c45d82d903f204ec27d862302e6231c09881790f6a0bf417585011132005c12a80a90cae011c342871303460cec0c5854303da22a209dc17302f21ed40ba882d09d201240268159117904c60b981790f6a0f8c1f088c709f622ea096c03102e605d4044882d095a05e43da861102d21b6c37784df0e761a2478186f70432199c09688c709fa13ec44c88bb03fe095431f412d806205cc0ba8089105a12b40bc87b50c22041417984e90a9e080c096856b0c16017c15f851d0a3e22f43dc8131118204ec45982511f1e18fc0248159117504ee0b981790f6a04ec02480a9002e05ec44c413b89d20eac0bd83170a0d04c60b981790f6a15e4459817b1132005c12a81a4825b05cc0ba882d05e610cc465860b0afa2304066841b013f13d457d4089821e00c601884e905fa02242ad89e4811305dc018880b0112279c2338259027605d443381790fb205cc462816905e6080c1f1809f10021824305812d014a0a5414c812f0266266c4868f75002e05ec479412d8f0a05cc4628175058618bc0fc40a5814a0f8c10186b505c604c409a804714a200ac0a380f6814b080c052409f8406119c12c829d013e02960a8814f02960b8c0238a510bed027e14e84b907c6080c23382590d6a137c0a68149043200ac096809e811304ec0188177101605d443381790fb205cc462810509ca0be40b482f306de022412a824d04a223cc4d3899b09fa15c44f281f907c61334164860b0b8e1404400858f139e12e423280a4859305dc405817510ce05cc46281690ad616042bf89e1100212cc23082c8827700c43c28173118a04140ba82f30c4a189c52b81f91002175c09d408980620af41b7808902ee202c0bc87d902d21abc342844f11e6005c0d2444f80620af41b78089089d0af60b988c502ea0b0c15e81f90ae2269a1b7c1750062219c0b988c505e60a5414e899b06de2002227c177101605d443381790fb205a417182b50a02273a15aca51008e119431f408982f21f640ff820311e613f44f24031820a05e40b9816902ea172c018810705221eec04484d109b61354230845b08ca119c46f88e111a6239415a82d903f2113c26288b903fe080c44d84ff11c513160b982550a02226a227c4e505f205cc3a4873d0c2e163c2e3856b0afa191a16cc2eb0b42188215ac17302ea0acc15c88b70ae207e2044c1730062041c0bc87bb0522172c0b48175056a226c00b81ff05b207e431888e30c560f8c16f82b3116e15c4472844f0152195c3428088889f09540ff8017025a03ec331868701110b7e12a81ff002e0b8c22780470c710b662e5825502f205cc08387bb03fe005c148816909d20bf431282b9089e0b8c096804701520f8c32a42b582e600c408381790f76172c082816902ea0bcc31982b505b2093412c8251116e239445a84fd11c60f8c2b881f905be163c2d288e1098a185c3a386db0b9a0dbe2bf860a85bf05cc0ba81070ae207e40bc87bb07c60a44272816905be278c2e688e70bda15ac60785fd0e721cec38786db0c2a0dba2b8c2eb0b46188215ac031020e05cc2b882b5056622bc45b81950cb5145e28b8bf68cb70bf417581ec8cb318bc30545718062041c0bc81730f7613a417e8571040619562ad88e28ae300c4083863302f205cc3dd82910b9605a435782e30cc2011c31f88d30ae2140447246478bfa239a2b8c031020e05cc2e581790f7605a431982910d5e198417180470c7e234c27f88e311721cf439282f30ae2182c322c56b0b7515c60188291020e04140b981750b9a239c15f85fd0ae2147c45a817b0f7118fe00c83e10c7703ec31cc12d015118ce0b9862b0c52238c27e88e48063172c0bc817302d205d417988390f5e0adc018888d0c1618cc2bf857d10b622041468251019e) (ReplayFast.packedGroup 6 0x17c05184910912029c45e852f118e0f8c1ef88f4814f0f7402686ef0dae0e4a051c17302f21ed4015804b0ade15ac092851502ea16ec390870f11ea231c297853100da22f43dc804f1555011e09286110036184c12c84670056012c2b585150df1006e015804b0ade04940b981750036011c30880a7021218b40fc80a30b5a02a446080cd160502a60b985811166032c58140a382e605d4092802b0ade011c05381090c5a07e425f862502f21ed425686110ad605a42be857f118222cc23080cd04a2028a053c125008e1844015856f0ad614540bc817302d205d43d4882d0c5a13040fc8625014e15f42bf886510b2129c2308251019e028e5818491091e2bd420c850f02621b8c37b8a810cce1bbc05180fa814f05cc0ba882d058613040bc87a90c2205dc02f85ad095617e439887390e7e1c3c30b858f11ea21a427e84fb0346210a023c02b0ade15ac092851502f205cc0ba8177021604443d287f10c5a07e42e884bf0572011c41f82930bf61cc439c873f0e1e185c2c788f5107613f427d81a31045011e0b9817702ea1fc42be857f106a20a40678b02803700ac025856f024a14540bc817302ea0bac02385cb003600e431580a70c3a07e415c818d0f5e080c47a80a90e2a1c2c4d5813505260a34099888c831b18ac09285cb0ad600ac28a817902e605a408382910f76080c47a87150e1622e44d58251116a15fc04085cd0c0104d62b5816902ea17ec45c888d04a204ce2bf885a815305cc0ba8125005615bc31681f910720adc2e5856b02d209cc2d8827b0afa15fc440885b04a2033c4af8f250435006e023802b009615bc2de801a807305cc0ba8889020e238a00dc17302ea0494175861d03f2172c0bc817709fa13ec01c80a9031a005c00d87de815305cc0ba8845020e226a023c02b009615bc092817302ea18b40fc804713ca16f40dd404782e623140ba81250056012c2b7862d03f2133431282bd02f21f640bb880b10ce14540b4820307c623d43898715008e04cc4798501139e006423280a9026a1b6a099c01704aa02a409988b8837705e43ec8177101613f427d88f3034700e400b818d94f229dc3078a70814f16f4025c2f3031a181c05381a3010215b402581a5824a08644f3404b814e0bcc0c68607034602042bb8627024a05e40b9816902ea05dc31681f90376219c40587d9057a266c14e806b11e614040dc804b139e006453c406b83fe005c12a86b10d0e0692025c1790fb205d443380810a0213f40bd89cf13ca15441f0804b00d506ee0b98175024a063417986070c5a07e42d882f909ca171c2c782f3031a181c0d180810c4e029c27b812502e605d41758bbd0026187c0dd81f8810304940b98175010106ee15c81250b9600ac28a817902e605a414981bb020e173415f87bb0e621ce439f870f0c2e23d426884d311c60b7c27e889a83770494015851502f205cc0ba87af1072133430b87430e8a26ac38785ff11ea12d444484d909fa14cc0c241a3814e0bcc0c68607024a00ac28a84e505f205cc0ba82eb0346173c0858111107e0a4c255856d0bfe20f439885c70e7e163c30f81f9097e0ae430b41a385e606343038125034602dc58141a3824a05cc0ba82eb0b5a04f630f81f8814f063460582f30c0e0494015851502f205cc0ba82eb014e143c5ee8b7d0c3e124413e81f910ce1f644f4829d0972180439c870f11ea2794296852b0aa201b40258aa6814f06346058125174609ec1798607005614540bc817302ea0bac0bb861f17f607e430785ad180e1e14433880b0fb227a4278829d097218042b287390e761c3c1ca88f513ca068c053813d121a14cc2d441a389ca0be417980cd0196088c2138998831b04940d182f909ca06342e382f3044604940b98175037609340858111105215cc41e424d82e605d410c8573116a041c42d421982e605d42f941bb824a06ec4f38573133506ee0b981750c2615cc459810910b1068e0618ba2831b00ac2b1812502e605d427481a317f63c741848307078e2f740c68bca834713dc01585630a1a04940b9817509d23c2c78e8bb506120c1c5d683c7175606361d9835a82b305cc0bb80ea82a313fc29d414b8aca1114204413b82f205cc0a5412582e605d4092813b1661052e0028092828f183c2ce413b82e605d4092812c826300fc1cf8378825b02e457041058ac2101a015c17302ea04940158ae101722cc2044c1b90309018e2de8502809316f42824031876e078c180402b825a05d40188089022205e40b9810b0f4a18c441d83e3040618ac3b181770fe2041427282f905e613a4015860b107e12ac149804903f217b415c8bf7180614742a08831106604c4230845b08ca119c41a8837105e20f418b85c70b3e018c1d2413182e605dc0ba87f109ca05a435986b50e7e093412c8617105620f42c789e2809305d40188089022205cc085813110520bcc305883f052612ac09681790f4a18c441d83e3040618ac0bb87f1020a05a427482eb0c42187c09d85630be21bbc3798511135618f42ff851d0a3e20c43dc83a9009205ec0548017104504c6044817300620444085817505e6182c41f8293095604b40bc87a50c6220ec1f182030c5605dc3f8816905d6094409886210b1e04ec37886b51e520acc0c6882b0ae220f209dc17502e605dc3f8845b08ce20dc16c883c8263))))) (q (q (q (ReplayFast.packedGroup 6 0x11a629d8537055b0ab430341d188d20742256c17b0a0d021e0438f3889570e141af4087810e3cda254c1f31e71129e1ce831e8947077c0f28e348867003c219415b87e6056a14ac3090529042e288810a868700341a14265808a099210dc045043502ae00480ab006900ae0b8802a891f01fc23e826f028a04a2244c55f0a1a038a243c6030bd1120e0058c16890306b4025447f87e628a2236c3f308d60d5a233c1b90016061a231c1dd1405118600182b481f70f1407d43958612284a1bdc37b0729116e3018f2288a708a44b8444f8c0614e21cac6bf1d2e0c9c1ca818e86e3157c1b842658a22099210dc5110435110e2878e328867061c0c481a9039910a62ae8462884b143c1c6441b8aba16f42c2441989ea39521f1c1b900950f7e30785d2878713d41e143d989ee35221e1c4f71ced0eae2bf853e874b0e94286850f1cd10e9673d85111cc1051e33f8146873f183c0144395834226821c9c2d70c410dee2a7854a853b180c14e856e86f33a5c76443718c06162a1b7c2291d910d9627a8d6e86c713fc29f435b8942006a1a8c1ad03090cee27b8e3c865313dc6be427b84f638fa190c1e303810c661df8054862713dc6c9430389ee3612171c4f71ba90a1627a84f71bad058e17582f3050a058a076c22501d903ee19880fb06690b7e15a82db94060bac17e81f085b315742de858881f703ec043832085930eb408c42bf83c206f4498818e857b16f42d542b989220d7a15bc3450ab50ad650181ad030e0c0c0c242b387ae005212cc5af04b216aa14ec5e905330b2c31042958a221b4a147c277044e3a72146c29f044509ce1178d4a84db0f0c02a4265893a0de212ec5af04b30b4430f4255876a3ae2128c279038109360e381be84330cdc10c42339e120c9a10dc49d06f5086604d8034840f078c1dc879e84070ce4193420188d21092037c4470665019e033891300dd07ee0ba817900cd02c615382a503f60bc415382a50162019a0d7c4690851008617482f7035e00820ffc4e108a507ee03783f100cd07e6162802483b30ce419441cb839602820e8c57b00a9072e2708428839310a4202416785a6059a0e2c43d06920cca0ddc0bf0172323a0d2c1d903a200920d1c0bb018e325a0cac27d1d2506361a48443066505a622084048217125c085852106f5058e251801a80d705c4035415b8416056a050c03d0141054e3148200829315844e1413d854200e209bc25d06e104d628785928267130c1b2413186a21462097c50f0ae9049601f8522822308140a9410b8a22072a084c30b0dd503f625c82be81f7010c24040cf84660c62065c46d038902a61fb8162814f09b407e40a588fa10ac20440a38442060a040c3b903ca1a6a036c20503d5017e13282228097003c0eb8184808f081c166819503d500e62f38282805700641f0814909bd006e092802b02f205cc0b4817502ee012c2b5856f0036011c0d2862900be00e4462880b0fb218b423381f9099a01b414c8295026e04bc14e890d133627a42c1853513c2274418983630dc2106a036c04702e600e44628175024a00ac025856f0c5a07e4161801b034a05dc405825908ce05e43ec86290ad605a4036890d03f62722036c047007205a40928173118a05e43ec805f02ee202c00d81a50c5209640ba802b009615bc31681f90586119c05289e5099a15ac28a85310a6602044e884b90c020f7404a403980be006c02381a50056012c2b581250a2a172c233825900721be40404039824a011c0b4802b0a2a006c0d2805f0522172c12c817902e6041c3dd8175009615bc31681f90572028c01c86290a5e14c446b87b900da01340fd8aab0d6209f434c81c8814718a410183e307b1017e00d8047034a18a4015804b0ade15ac092817902e605a40ba817710ce1ebc3fa883908ce096431681f9099a017c1478293051a2134446885b0a6a160c43b8881143a0d8a02fc0a302e605d40238839024a00ac025856f0c5a07e42668867056e006c0d281770fea096423381790f5e18a42b5851502d2029c0fd820300be213401c80810a6617ec43b89ab07ba12d437740a78c5205a44e440a382e605d4092802b009615bc023862d03f2219c41c82b7003606940bb87f504b2119c314856b02d209cc2d889c900bf05d40bc87af10ce049401581fb040621342988038808f00ac025856f024a05cc0ba82eb008e017c2e8813c80bf0494023810b02e605dc0ba81110fe2006c41e825908ce18a40bc87a50056012c2b7856b02d20bac02f883107ba12a42dd87230db612fc09e405f82e605dc0ba87f1107a0964233856b0b7605d40bc81730f4a145438d872113561c3c054883f0a5e23d441d4047803600ac025856b024a14540bc81750c22184c2338259008e1ea405180a710c616ec38d872113561c3c47a88690a5e017c054c4ab0bf1029e0b98175105a13040bc87a90c220964233862902d20f74254869e814705cc0ba8047105a13040bc87a9024a184400d861304b2119c314804b0ad605a423f80a310c60f7434f40a3824a11fc0b98175008e20b426081790f52184400d861308ce18a4025856b005614540b480a30e361c8c4d586db07c621a4297853300be211c30040a3824a184400d861304b2119c322804a808f0494308801b0c2609642338629005614540bc817302d2042425687b5008e) (q (ReplayFast.packedGroup 6 0xe206bc2f305d6006c20385670505025e0b9807502ee03ac175830b05e60c6c1fd8aff0a3901de03a817302ee01dc075809701ae03b605c8aae81af000417982eb00820a042a58f38812f01d403b817302ee03ac0768359012e000408d80d70035046e17980c985d60a0204bc07300ea0a5c274807702ee05cc07580ed06b20f241da842b000205e4019803d019202e452e8a81013a025c49540ed823603b402280b915e9046e0008f3881db0bcc17583fb0a39035e08d8f3880f70e6c18f4077825a087403a402d801600b203ac0c701722bda028c16302e605d417982eb05360a0c0228120809f0e2c0ef87d0809b05e40b9804d013a133a026c17902e601d4026804f00a21ecc03d87be809f05e40b981750f4e01ec3d2404d82e605d40278077009a209203ac097009a01d204bc17902ea1f1402887ac81230be417982fd05d6296454b8339152501b61ed817902ea29f4569816f08b1006617e82eb09d200641e3809103e201b2048c09702f205cc17982fd012604ec020803b047e076c046c5631e39006600c80970122111419a833301ae13a41e58a03011a15bc08c4091812e0a3c18380d705363c7404882f305fa23440ed40d78aca158c14d40978192025c11f80410231025e04b85670616032417982fd027a025c2b380c901da150204bc01901920be4175828f0082035c04b413d807615c2076c2f305fa0c1c4ff857081b30edc0f186d881af006408c817302ea0bac1478121024604f426440c985b6006204bc243051501b65018018806302fc05a8aec803300c403681c3019205cc0bb801901d60d6c2158b53168a2d745a7865d0a8e258a00cc17902e613a41e382fd05d607b404b80c906fe035c076801903be078c5ae4019800205e40b98177037a20143e788ad0d161afc193832b066e006406c803314c10dfe1bf8bc10ada2f1a1bfc3b507722f621adc17302ee03a4075822508560d6c5bc808116d90d6e49d82879d3225c2064c17902e613a41e382fd05d607b404b8ac915ae2afc5668abb0ada0784064837e823308fc10e829a81db2c5c05a8af281af046458640c99dea05cc0bb86bf1d2e0cac0c9842b01d901d60b9817510a601d4419403180da0be40bc817505e613a417e82eb02ee0f1c0f6848d01ae075c0188b7116f23c545b68abf151a15b40f288530f9e02740268a650dfe002c23d403181ae075c274806d078e123417e82eb03da070c0bc8175019200c41438bc716ba2b5c55183b503be0d6a143c03105fa0bac0f6817902ea15b41438abb14fa07841adc853009a1f3a143c2fd05d607b40bc817502ee151c0de8853100a1f3c345804d0d7e3a5c5448a97031e1bb421140c989d20f1c0ba817717822d4c5ec8acd07720794429880501922bd206bc2fd05e6076c45284e28063147c5648031178d01b603680d7173a030c59d423f85e60bac1434119816a2ba2048c2f305fa076c01e84e280db035c0e182f902f205cc27482eb012201cc0368b7916ba2e741e581df037a1a2c74b845317fe046411f8b21044e250c3e48077114d0a6e17982eb0506127c00d409181ae05e40b982fd05d607b456b804101210a3e17982eb06b5035e06b828f05360a5c10e804106fd0a6e14d82f305fa076c14780d7060e11440208ac3018e2b42228c17302ea048c24f85351e390a6e3a0828e843b05cc0ba82f305d60a6c10e428f81ae0bf417581ed060e05e40b982f30502006c25284a10ace0a5c78e81db051e00ec048428f957e2aec5618ab7051e2aca143c287094a006a1bfcab3016a2aba06bc4e900e60f2c06b811905f20bcc175823f08a2187c141837f0b66006c222849e88a313a403983cb01ae0c1c17982fd0ac60cd422284510aa215c678e81da8aa300f42a8445189d201cc1e580d7060e158c22883308adf0c1c228c2f305fa3c741a084e303b5035e274807307960c1c27284dd01ae28a429684f106fe159c228833486ff05cc0ba82f305d60a0c00d849f094a0ffc77d8120848f11f413440d785d618842a384e900e60f2c17e81ed05f205cc0bb824706fe2014456894301ae2c9c58482291621151e17c82f305fa0bac2b7437f85f20bac123817902e60edc2a38bdf06fe253a2b7c1e303ca3c522b6c3b3076e2b222a8c4a10a5d152e1fd801a86b70a041ad452b84aa2e321edc17902e60f6a04fc1df031d016602c81d702e605d417982eb013e152c00d852b05360a02295c01b09ca05cc17984e905d614aa2a5c1d7061a138c2a1c49908bf117c096c0c30259117e57680b71661027e22f80bb013d0f6e45583db0f9601ec3db43db82f205cc1ed454182f205cc27483c7012514d60b981750942127c2f281208a5f13940b982f309d20bac00d80a1050114ae05082868a470ce400f451f8a3e2b5c55d852183c20ecc180451f876a00c418081df16b91476140801a89931794272817302ea0bcc175817701c60a0414d84c9145514660bd858a8a2f00f401f84a482c30b3c077816089af0c2426b45038a7214f41f783a68a03002c0c240af87ee02ba26fc3f1074d13661068a4889ab0a9c0a141f984b607e2269c1e1031d13460f38908898b08f40ce44c383a623da260c597079912fe0098186897b0fa446d446b8d9a115635086d884271154228846b066102be10980ae89770b341058024822306b40c181111405) (ReplayFast.packedGroup 6 0xdc4152855f0b0a099c108802506160c2416584a105f108ae2af860307c20c14184850d0a6e1464025850707da0e9a064c37107c20a942af86030b0a099c286822b0a6e0fbc064817b05ad005616a801485af001404b804b02860b2c16b812081930c14184850d0c06157c2f5827f01920e9a1f7c6030a1a157c2c2837107c208ac29b83ed095908ae2aa822a87c3116c28686030a720fbc2af822b0b090f76222832e86e7144424b837287b70e6c03d84711e6d04a61df805508e604a21e4c32103c6115434540658aca102201fc03f00c90ea60ef8635127502260dc8353011104b624c80450e520dd427683bf080e04b42044397872e030c05f8d9e872f36dc05e8df8832308a40c8437f87da0d0623b8356827f0d0409f436b98f6143c27a8c7e86c717442a6435b816e31ba1a6c00102e90d2e1f086ee86870d0c1a584b1096621ea1a5c34310e612e45054343895e12d425b8882867f07ac673432383c20794655431b8366060a18ccd431a92103469e43178bba205217ec39700a90be62af850d090d0bde1f383f5012504fe199813f0661059e047816680230044253428f844e0a3c364417d802603b2077c0ef02fa16ba179c43d00a90b1616282cf02410bae356826885cb051421580f085bf111416dc4050b220cfc02a4119853e0462164c3dd0db90ade31383d30dbd0ad61f28054856711dc2e342a38a120adc282429b868211141994297821613c2094c565080a10fc02a41238252048c147c2a302850a1e4bd83b90fde0c9a140c3eb00a909b61db838506b903fe04e838b01fd09ae329807c84bf0fdc1f8853e84830e0c37f4139859235fa08bcce519ce09dc06684b3022e04e211fc2e505e207c2102cf47040a0b940f8416d9a1a13cc68440fd9d9e13ac135894712b102560b684b9012a03f2115c5c300a9089e2948afe843b0a7c163802482a30b340a8405d830204d402e807a83f7107402a41f98af6111c1e28115080507ce1f3805483d7089c1148cf682c305840b241d389ea34f20e8c0b91af9073672383851cc106f60de8c8704ee31c20dec27d04f231ba0d9c2f105ee088a036c0eb01e211d403641a59a3e02e470d4179876e11ac1b04177869a0c7a09fc31f07ca04fa0bac56102e7108400c416f8616159c78e4009860e002401681b90d2e058e1a5803482b3077c2c3401980321012043cedd031d006600c808682a30064159413f803212a209ec019097504ee00c81d0825b00640f9411b8032130a08cc01903f1045600c84c08217006423040f7803210ca076c0190569036e00c831881af006413640d18032042a064c0190349028600c81cc812f00640e9401580320052048c01901a101c600c80708117006404540858032021202ec01900b9016e00c805a80ab006402a40258032009200bc24b01b6005c09f80f68113004c0c28a4b0a66141a03cc32306c501de0ae872f00eb03ac036c25f020101a62228a3a80b30e6c0c08001063d01461da835c809b0ecc3e340398736143c29b403389160d7a018cebd0a3500b600580888057119401540198062006456f801901722c4200dc6830325006602680190072006c0b9817505e60bac0168281024600041a8402d82f205dc016817302ea00e4019812300a100ce00080050065014617980390192006a019c04d0072006c019817905e613a417e82eb16ce0a045c8852f169213745348aff15220f245c68ac303d60ed40ef809d0f9d013601c801b02e605d417982eb050204ec0914047850e3b9a01cc47d006605cc0bb845f009a2e4401c80471586016407540398066117c0268039170e0c145c8801916ce05e40ba84e90536004c57f81891e622a4403680510752143418282f905e63d241114051802606140bc8a4b00d22e640e380510f8501b6009818506fa0e2c5258b9900d314340a8405188fa0d7c36a8637037a1b2c324817902e605dc5618901022a29a403c889f06860dac450404d8932127402840398066117c23e817302ee2e4401c804101d62b0c0268059885600cc14b852a809b2e5405d8aec807313a4026830d074e2e4400c8a9116ce11f40b981750242046413785e10072190c29e8b98809b00f4007817902ea07ec02c8068808f010410e403380ea0a5c01980b915e500ce03a82970066011c0ac842b0a8600042a0847d0099011e019847d00ea0c2c0b982f305d605dc02380eb0856001c28b828300da150c026c0b9009901b617983bb072a1292026c12d155d011e03a811b0067117c0b9817500ea048c0bb82f901d20bac07584490482010417e803303e2066a019c17302ea048c020817701d2011c0bb817300ea05d409180eb01ae0ff4185801b05e60bac1418f1d000205e414b807705f203a42248241012e00cc274804509ca02841d380410792006417e84f10bbe156c036809101da01d414b84e90792013405c8a5c812f13940bc84e902ee08ac1ab407780ee0d4c04b413b85e60bac0228280825b095457a409780ea05cc0bb812d012e0fec075409780ee04b418b8075052e13a404b80ed05e60bf4175801b0a5e0a0410e8045079200640f880b914ba0134540412d80ea06cc17c817305d605dc096824101d104b603a8097025a087400082de8237126c096409780ea01dc0b982f302ee03ac47c809701ae0ffc7858039077604b201cc2f305d6))) (q (q (ReplayFast.packedGroup 6 0x36b2246c4450795036e06d8958874f0e9c67f447b88f636a220ec4f51c990da605c8d1684a70d6403a847708d9071603a80d308d901d6004828b028200840e28f5704a601d2010c28b035a066c166802103e10cfe009813e83e7033c19f40fd883a07ca06dc0db01f902661868098810f021c1b44039873600e20fcc1f91ead0a4620f829082e315940b8437b816e0dea199c0c50665052624c814883fb0c2c7b2416b82d607f2236c47508d90a6e27a8e1a81fb0a6c07e448789ee38da23dc0b51a510f2e1e5833482f3078c0bc43cb8b220f2a23bc4470b220f2c7ab4475817e02e4671442181b2275c4bd42fd8bde108417e83ca88e736ec05a8d4a87d336f405a8d4c851336b405a8d3c81fb17bc14483cb07d2021407e446d9b4a02d468a446b89360a3a234c0e104251196020812a88c310844bc445f89ea390a207c42d08fe012218cc9971c89026618c8099081e39ba22ec0b51b6d116e05a8dae88b323e41474457816a350222ac0b91855114e71880bb1a5103860ae80e088a302e4728444f801a35ba052c0a506c1109621581d881af0ecc21284d28123024406b42998bd20a642f840e38abe038a040c0811a69113605c8d2c889733ac2248d68887302e469544339476112409944298a1a116c227837d07f7153c1c84015802a394a1aec4f51c5504ae182812a86870fec72f4019876e0d72006c00d0ace0d0c0fd801882cb030c05e8cac80db159c223840501d601b42ca82e702c9109676982028847392427a8e74848f01b42024083805e020c340842b1d7a091c204408b82de0a6c0458421083a03f402a8559134a17ba20dc0b71a7d105e20c8e4088230b84715440d89e63332200c45708710ffe2798e54822713cc743410f83be044c76c807f021a043c77141138d161b340898ee687fb13dc66e43fb81763502089c11306c10fde1128ec8844f02e4648406195fe018411342e5818e02ec0608ce682b30ee415482e502b10fbe27b8e6e87cb13d46a243e1818602dc64b43d3816e34f21e0c3b90ff23b321d3c0c3016e02f467343a388fa1f8a1d0c1e50db10a8e06382a2872702fc1bd8ce0871b02e468043878ac2038a1b9c5d506c10c5e2b283728523159414885bf062d0dee05a80b91b3109662de855d089609621b9c44504210dc60f083b306e105c6224817108110dc6350837a866702ec0638cfe85b702e460e42bd81723442151c0b91a0d022e17e808a836b07840da420b888e0b6a0dac1930766058e3c8867c81af035c19940af89ea37da043c1ad051603cc043823b020d021e0cd80490b7a082c1514083877207940434009860e002c003800b03720e1c00489f502c6020c0574107820e06d40128557009105c618582bd071a178c0b84369819e06b40be81b0867f06b4282846d046d0cf619e8df285b7158416d40d781ae0cc219ec0b91a090c7674a83b30e2d0bce184842484030fec10042f1876a3b8a160c0bb1cdd074606381d084e70ba4178828283d707ac139833e81af10f406b4161817233f2075c16101d50ab605b8d4c84f71594203813b00c909de156827704f637b213bc27904ee382a156ce331cf609f46fb4075888e01d20a4c5250e5101661f483f300b102162108149010a0c7201cc50f00720ab429d42a58a1e11a2078c3c100a901d603a80f083b706cc15281da825315940948258851b1cd4160828c81b70bcc21e80da85e7260c179420d841a2082008c08500210c7e1a2805485fb0cf418e83e5130507ce17e837303e60c7a1a7c50f008a036c1bb434b9c9e183c724434387420d3c2cc40e195fe01040fa80930412038217cc421000904c6098805502ef0e840bb42eb89ea36d2170c4f51c650b7e1cc805485b338ac66281df1c250b5e61c8c1903be30da07bc1a7035203dc11080248597032c13082b306650b260c983ad03ba07d215ec56504210ade157812685530ee43fc8320853b08a413c804681670114068402380460fd40594293876e078c7714291883e10fc200426784fa0f2212ec98f00f908ae05a8dbe842316f412e8170836b041c0db81b5004907de30f85630c4106c62de80490a120fcc1ab40998ad602620c7c3b705d504ce286813280f301e439a411b858e046a01fc309007d05c62ae82bc8283159416f41338abe0a7208bc5bd0aba161415482d8820f0884302842881eb03d41d181d700960ef427f8f2100f1037e0d885c50a0903360ef83b5147a063a03cc43700263cdc03c8a4a819319e40c740a79aae078469540998632104420b8e44812b30ec035c4f7188d00ae6dc82291bb1005e1f98504802b02ec69f4005924a0dc41f082a50abe180c2c282670456084401282b109f613f429985c308360014064830b060e143428a856b0b92012c0a082cb0bd627ac1b48015089a0e4c04c80f1015e029c0838133002e1d743c387810efa1d943bf84650c4e0f4c04a4017802e1d6c3ab87530e961d3c3a887550e9a0a4c22e824b01be033408b4017868600ac31382e109b61e643ba87790ed61d840668016805705c403589ab0bf21e2c3bb87750ef21dac3c7876108ae07dc125829100560b22035c06b056e0a4c3c541338266131c3b7406b856e1dcc035875e856f05c422b834a820f0d0c3b8878d0f361e5c3c987590f121e0c3b4816b0996041c22e82b685970f8411586030192) (ReplayFast.packedGroup 6 0x43478443a18772078c12e897a873b0ee410142a381860a8a16dc0c305b50e4e0618392872f07f468641b1818e35ea0a4c4f71cb104ee24c8104824b10fc0d841058ac204ec0824011873a12640a4801102490e3e05d8c22870f02e464f4373884e3cda1b7c39b04c90d3605c834b818e35821a3c0bf017233aa1a2c4f518ed0cee05c8d36865f0ecc36c412182ba0482191c50f03f9072e1858a3b144e126c0ae8253088211640e5431f89ea390204cc40b000a026218bc34b1c990c3e17282ff1b6602e467742e385c6370a127c24f0a0d08ae1158d4e85ff02d405f8d42832708842c54147828e064a080c38f0db1009e23c802702010bee046805a85d7023c0914117822e18220a7c14f03e90b3e187851a857b0ce415ac38501a909ee24c827a8073021401c416982d205320c0c09d04d500e60c0803900b20f3202dc0db00b503c6363820280af015c07842b38ac205a620f8168855b091414941af8ace27042038133035d0a563f7820284cf0c2c1474253861611aa09dc13b081103c61858499051d01861dc83c880af0c2c24c80610292015c22080f0849b0ce404e83b903c60bfa125c3f1056a0552122c47d00cb112403240ef8aca08f422480ee84631b1c36a89de82071a343678102845f3c1c03e42138772078c3bd415984f2183c1b94047808e08940ac420b83c6027403e81f98ca23b6436086cd13bd07ae13c824c83231c1c0b2c3b9074102161cd834d0109058605b833c810b02140c0414f941e05520a6c50f008603c416f8376828b026c0aa4141876e2212096c34501c104a605c8d1c822b02e46bc410384d20edc0f1848f064103ee327807c80330dbc782801881a700740aa8213066902f600c8ebd00dd02460e28e4280eb0f4c6f7407183c2052a036c4f51c2501a6061833c80b728ec0d78a26805f070c280402b890e38aa010c50f01f5007604880710042007408a8cbd017e32a2010c165003b0cfc02d830700ea0074010856500e204546cd84f509e2143c6ce4021803a008403a806900b600bc036802b017a13dc27a8dfb04a637da05ec05b005602f40b080d309ee13d470782531c11034e14e82bc817b37946f38ddb03d6378a036c1151b42368c6cc8d97053a3652017c01d004201d4034805b01a600ac6ef81451bdd00ae24c804509de07e200ec02103de01d403483f9064a040c00e802b0b1e11142b28071017a030c6d28da91b6e36f4251819504fa254c45480470d16053c0a68e97087600bc373824b0d4e08c2015c0c3005602dc6a5402b825200ac061812d028201b40afc0b71a8d05060618069055904b602d84f709ea38dc2218386805704a40348103003a016c01081ef00ea09140618da51b5236f4251827d128213dc27a802b04a636d2094c07500e2030c6d640d3822a366a010c14100e2008203ac06900b601d42b284450252101205ec2fb02be0b3c2d94075822a01d405e80bf1bf901d6034861b01a6045403a824503de02f405f8dff1bba37e411784a30c1e253a08ac05b093204b42938403077e0452096c05b025a10f40c7c055077e0fb4198407581a60082034c29500b701d40348cc9031e01d4034805b017e32c20c7c07500d206446588cd304160ff206dc49b026501d606d819100d2099c03a8db10416071203ac06900ea063c0c8826705660bac14e84771ba20c5c17ec4f71b9d0bae03484771ba50ace6d5820b0675099e0388dc0838b13dc732407580ea01a471281c51b4e082c133418f80d201c40b78191031d04a609483dd148a0c7a136c4f31cc1099e27b8e2884a7143c1c3406d80da099a127c2b30a0907ae7ab8279075a0f220c8c069017e115a0c7cdc109ea37320a2ce051c060a746f5406d875a3d5a034c06906b21232034c071031e01a4036814502de32ca0a2c06900da0d642798cb705fa05120c7c07100d2094c0368cad196a32e465d822919560c8c0a5ce9b04a1051627a8cae811732942798ca080df1a0434882be80db01a405f80b5192d01a6037806d088a159c129814b00de01b40348071072d01b6037816f00de159c129835900da022c17e818f028a030c05c8cf7088e28ec687408b80de022c0c841459cfe36ec1d18144832301b40c88071050a37220c8c06d00de022c0c7c0bf083a39e2036c06f0ace094c1ac818f05fa07ac12784470fc628ec202847d00da107c0a2805500160d1c19783ad07d60d8401a86cd03423a5c0c88422849f127c05c8cf109ea33a20f5c0d3017e02d46a284f50511063e037808b031e01c414281ea831f01bc04580bf06f101be1ac848d00dd052e0f2814b08fa09a40c786cd0c1a3a5c1fb85b2828b0794134824f0d9a051474b86411dad01be1ac847700de094c2528dbb1b7a36dc1db81e50db21c1438386531d7a3b7c03e8019005e026c1be81a105d6012c636826d013a36b41ea8c3285d736d417584f31b5a36e400989cc82e7004c0b944a580de1294129437987860de2252c0b919ca33e414e8cf688e735542798d58860713d418141eb9b8e13cc6e2406f817e094c0f580b5029611f40378d4687d313dc73e41eb81a6094c05f80b51a8e07941f481eb1d910fa61db867d0e021534239860f07d112860c384d903110de672584f31c8d058e31b8ee681bb0edc0f2816306dd01be134824f0d9a03741bc405b9eae016c037449f85d6)) (q (ReplayFast.packedGroup 6 0x2cc0f680b30329018e00d800500c60264068833909ea03540af82b502c2350206ac4f706721724185830d1476289c215840b03b21af435c8315070a07341d28e651e3e036a068c30d092e02cc117806504ea0344215800103b213d43638231035e39d204cc33909ea026405c80c3017e13dc0a583391476289c24d842b0816076435e86b9062a0e146b78ced086635ca04cc497016613dc05c80c3045e342468680650265018e00d800500c634a418584f509ee38cc71b850d1e3e036c1644063867202641e483850dfe02e405f80e9192a094c672401b820a006c0b4838f02a6312c61f838509ee311c62281e1076603540808391066e018c6244153817230c46148279070a30b40f083b30929006e082801b02d6054a0f6c35b18b5065605c80c318a905ae0b58c8718f632040f083b3040603c436086370d9e1c040e0836306c105ae05c8c6b18c2319c0f083b3052a09420a9c3d9003707ec19c81050036054c0b580b7067a0e1406a8df882d735346a08cff070a0ae436a86370329054e05c83390186052e19e8023870a0354685401b89ea07ec19c8105000a062c0a582df09ee02d400d83850dfe035400f83ad075e0ec473e856106160c346db8b9f199e057457f81f502aa099c123820909be008c10081ed13ee233c1588415082605aa00dc3391cd22e3c7328db10ac2398c0f082cf19920574133824708fa10ac224844103b2006c73380550d821b0c363822d0c1e0e7c1e887010e063b7c2a482710aa6054c269414b867202e405f84f706520e1437f80d5003e0eb41b585611b1e33cc651815d03ea091c0ee8449029608a46c6436b89ee362a194cd771ae633b413c85611ae2078416781c1193a1a2c0ae86bf084a091a0fdc339020a07ec717838501aa38d20fdc339017234bc1c280d51a6905a660980b9182904161948105000a05a40fd42f3816e30d20fdc4f709ea311c1918c4282d30b6c24c80b9017e30c460d805700ca305c14e8c2e820b0ca4002816903f6316c27b8c8306b60d64022849906d604120fdc0b9018602fc62a84f709ea051a0b4c329000a13d40fd82f3045e13dc20f80b71bee37ec2b08df903c20b3c0b48cbc883f35241918d4487870f8465e42f389ea011424c84f7086202d41e181050a1e0bcc6da81e100ae0b3c66643c389ee0f0c6dc850f00ae042466883ad083d10c66a48d450a1e0412179c50f1ce906566a68cff032a351a0fdc4f509ee02e406180bf028e34446868d0904f20bcc68782291d3a342a0a3c49903f608a40a381fd1b2633d414e80571949051e276850f081236246c1842b03c2051a0fdc499086207f40fd8d90886313b428784091b0e112467843d998ea0e6605c8c58871f30e41bbc0b918410ca604c8004859302dc6f440e98172030c67e409989ea026422184f703fa38da04cc0b909ee34cc1918d36800b001404c8455188102660028085818e0e3a002c08501d20ce4002809901720e6463e40998672318c21e8d6c800b001405c80b71bea13d416480991cd500166a184f5018635e468382c90816001419440e9867202141bb80c701760d0c0748c5a86ef031c05d8333059213d404c8d4485930ce410d8265075a0df41018f8b0629021621d8085059231f4620833906ee0e6672f838501aa39b21bbcc7d188239cc27a8e6b09ee39bc22382e505e639c473681e10c1e0b3c6658377075a1c5c10143778a1e01141cc83768593021421d80b9087e030c6838d8104f202fc6778c2b09ee13d40e88d7905e635fc14e8229193e0b2434581c103c235ea042c0c7087602ec62d8c2306720f6404282df9a8203a61c280d51a8d021662d8c230182339c6a68333010a011464b815d09ea351428782f31a96351c21881e1028e1dec11283ad0e5e03a41bb846f05bd0b2635f8e970592080a1ccc399029d112e1998445888a111e6a180b71be9111605c80c31a0d10fe6318c2b1ada0ce421ec38501aa35ea042c1df010a0ee46a3443b8746114a213c1651c9901661858058883f077c042427d84fa1244285441d9c860dec715440380de0ecc2494031806201ba1fec1491c810fde0ef87e886f701bc3628ebd13950b3e1dc8084814302840c242c3876601bc3628ebd059e0c9a135ce8109ee3a0a0a0c09d03be01bc1db826a822705040898e84828307840378653057e3364626814119150afe49c837a846318dc76f82be813f08c476f86370586027a1f8ce8b09e63a2217fc2ff1ca909b61368e6487db2bfc19e43eb9dbe027a106c06f07661b1475e871e8313062425f84a1041a049a1bdc4f319b50bfe2798e58858724c449d42a5831212fc0e181a107510a3600e844a84f7004c14642118aba084203ac38d00e9092e270824a845f0e4c1bd420781820bfa0fdc04504f503ee07d836082af077c12840858406027411740598aca13c201cc01d010a00e41cd80011e6e0a9402c81fa80ff078c103807d00fe153447a84cd05861c240ab43cd807a040a097c50f021204bc1e6415f82be37e2081c6510205018e2a7806287bb031c51243d5876a1bf21c6c0c307190e9e4b48c7c85cb0b941ea437b86f60e9a02ec04500b90f5617f8db287a724d473643c9817234ba08bc5bd0ac2045c2c243bf813a0e846bd408d861212740468132874702e40638d30865702e40638c2a8553078c1dc82a90656) (ReplayFast.packedGroup 6 0x15c097837880f30c2400280b9018602b40098079087603a40388499008a01740a24079800a02b406180b9027201e40b68005015a004c26b416b893205160c481db09aa09ec093414189e635e203dc1811acd01e6009839b00f6017403c83371a16324468181c3050d04e60098394815b02fc05c80c7071a34ac6a98d5d028a33a2053c005014e10ec18580ad1c5634a463a8e2d1c5e004c05b8de915fe330c04e83b503f203ee251807c815b0c2c05c80e91a5631646968d2f00262bfc64a809d076a07e403e81e51a69029e0198005014e03ec09c816b032602b413683ff013e1032056c0a702d6001407d81390316050463d8cc902ee077c04e80ad03de0f3c17a87ce836b34fc04f8c968283029c07d8005027205ac0a081af841a027c6674141814e05ac07d8cc718f2050472b41939cca396404f8cd082d7001407d8139060a05ac0c8cd41016e0fb20b5c16b031e08340af418f883637c20b5c30500e628d409d415788b634fa09cc31918ee01d4721830b15fe33140a08e4881f700140c580131c820c647278c77051201d4721813905b2331404e83b500fa03ec329847d1c921c140328426827305740ab8e4d1c9e390472481e1065e06d438282250d8a04e20abc5650892091a053c005014e05ac0ab418189e6358a0b5c0b902d605e60bc818d1ae2318464e81e100de0ee40c0418d841a027c65141799936357c62f81411ac905ce6b98ca5013e359a0b5c0c3017205ac19e8d03041a342a0b5c30515fd05a657f8d0c82af02e4063838d1aa231746a78d531aba0c2c57f8c9903be055c04e83b504b9029e05c8005002635446a78d5d1aae029c12883710d15058605b8dfa82ab02dc6f741398e5e10ac74a8e48806700cc00e80050272054e19f831882730074031c0c701720cfc6a94033806604e400981750876018c0a5c015074e0c14009813b013a052c05d8d45038e0e846a3414b860a004c09d8e6b038e0e847364063802605d418280c701720d3403184451af22bfc0e383bf193d04e60198005031604e403a81531c8e0c6414480b30296390a0a9c0d1026504e60198005031601d409c8e471c8238ac7278319051215840a58e430932015c2048065198a10ac72682131c91052e1858e2b18ee03fc0a58afe81ff38ac16c80ff1989052e000856104ce057423e82470c860804137812107760abc0c94139818e02e405f81331aaa357462e8d4f19d2354c0f586910c963af409c8d51028b126402b806519320a746ad413987161bf41ea89f9075a051464c4033806604e4009830502ea10ec00a813b00e6027c1a1805d089504ee09d80bb06662bfc64b413b888a2bfc66541398066001409c855f0a1a180c18c828900ea126c0328298827300cc0028e2b1c82393c18c828900ea0c2c09c8aff198a036c7248e4d0462064209cc07505120c647278c77170a2e2472085150ad6000472480db1c9a0c5c09d81391c8504ee287813a827307841d9831d09f2040421a842f07020e2436d4033800a00cc06380b902660344182801305f20d34222836f15fe35b404f8c9e81a302fc05c80c7071a353c6748d530936094c0598a3b00ca32646a8842b01a2356a019c005006604ce1d180b91a5604b6009817480e32bfc67e4033800a00cc2b08173017e02e46ae8d5719d2036c6ad822900e1041657f8c9e806700141a680c70172354c222830500262bfc64f805d013e35b200dcc23003a02ec6204005800a006c0198105060e13dc27a812d017635144928d48825b007473784891cd5041669f830d09ea395428680bb016e394c6f880d580b2016a019c01b0066031c00e8307017213d46bc84f7124a0742019c0050066006c00280d5069a02e406180b31a0503561a680b9018602fc1a38d5f1a06094c1c28a3b19360a3400c8d648037001400d80d518b631e400e80bb18f90356019801d00c7031c51140338172317a00dc063000a006c06a8105003a0d0c1728385025a350c6a68333091600cc27a84f70d9a1b4436a8d451a921a84395863704b2352c6a381e102f20f7c76686d9192e17d40e183ad029e097c0aa412d803a0d0c1c282e5060e02ec739844509ee39bc12c8e711cda078408083ad076e0cc40968cca820b0c347288e5d1a7e0e1427b8e59017602dc05a8e531be236bc18585611cae078406d8e5b0c1e04041d682f5051e053c020815d04960bdc123861b13fa08041888a0c81b7112410840d581aa007406380b9017e35b46c08cef070a09e46bd81e100e21254114813881ab0d3405c80bf1ad635940388229013313dc6b4828d0422359a00dc09901b60074172801b0176111427a80d51cd5006e00e82e51a860ccc0c684f50036351206dcd3f0176394c27a8e550a1e07f40a44099813202e400e8207018e111467784f51af203560c6801a81330d3405c8d6b017e33ac0618d030932015c0328c9b00d70a746b44063800a10ec00e844d1c59006e0c7834e800b018c0b480630036001404c80d501b630fc1c28c4503c2290429083b31886070c214806a81b702e406180bf1852307460d83851476094c215892b182d035605980d505e6308a06ac0b305b502661c7806380360014185806307b2026406a8c5b09ea13dc63f8c830a1a3c7c06d835a81ab02e405f819518c2314c51d849b00ca094c2158c69189e034611483f68133)))) (q (q (ReplayFast.packedGroup 6 0x27c00c4073810a003c024807b060a01cc00cc0c7003101ee024808500f6012c0dc83bd0096098c111800f012a02c401e844a812b0ef4025826304460a7c153803b05ca0484225407b8092034416084f3017639aa024c049010a0f8c03d4049809205bc03d408b8172014a024c01d010a01ec1de804b03ae03d413181a104460a9c04a80b900920784269867d0d1a09446b5808b1861025600e80f5077a012c1318223054e06840eb8095015a0ff4045c00f01ae00c403a837d0a8901ee04280a10172014c05c801d001e23e403d809f011503466a284f31a9102860508378814f331457f80748143007417f801d010a003c04f80a109e623e40c940a191f23332042c085001a38dc002804709ee38aa042c085001a0014732804709ee390a042c085001300240024085810a0014006800b0142034406a8e59008e029a06ac20d00620e1420e8318810b0214002800d014200cc02380d100fe0ff2053c4f71c8101fe0f083f9001614541d98031058601bc11883890702393c69e8b89170a029c36286531d7a02d438380b7065e09a403f8327090a1002068c00d000a011c056c3e91c91029e0aa8a3519890286002800b001a31e40238c77013b0b0c640409981720d0a044ca351be10216040800d06f102060238004809f0ed40274079801e0282038c1b7030501ae69b84f71a55018e184850f09e101760288d4e80a70c0c239405189ee359a024c36b1aad00ce002800b006600e626b844a80670014023800d002a0014005831906860b0c1e9401b805a06e4019801a803302e4031400d801a0064074401b8372103c016401980360064186800d017204cc788401b800a022400cc019000a002c26b4019801a0014005801b146a10e4006839909ee003419d80b9017e34bc6728c95070a05c469a80191a7100ce02c852d0091006e21d800d800a002401c801b000a002c006803301f20a8a023c089001606e4016835305760b7401a4033801a006c00280c70172011a006c0390036001401980b900a20a8c061830500160cf404f800d08c2324468484f302d101460618d0280670014005801b007202e402880c708ca00cc230817300a6027c279844e80a7002c64e820d001a09246504033860a002c031809f0065014600583051abe2bfc1a6800d08c2358c15f82488073006c0028039018e02e4061844508c2006c002808902d900e600d8005018e02e42328039008f1194005835900ba00cc2308144807302e400d80050016014402380530071011e05f80b90016027c6bb8ced1ae209e40234053817e02e46758d6b1aca357c1a682790559014664d818d193900e60358d6a80370014004803901a20014005803900a602fc06180b9005a070c00d8071017201440ca4071801601c403c839504ea02cc648842b0782342a03cc33d19da13d424d8d6f00ca016a038c30b070a0dec6858a3b15fe10ac4958ca280a7030c05c834d068e317c68182530166326c6af8385017a3592028cc6701660b0c63040398072014405c8c5c80a300e4002800b0172065462f84d718c20b0c633403980720c2c002800b00a202e405f8075015a353c6ae8ce915fe354413c8c9903be0a7417882451ab50146002800b017e02e4061807100a2344426b8d770586363a028c27909ea030c05c8005017e00b423381c3042e06fc34784f70d3a0854114805100a6051c1c98d0d01b6343a029cd751ae605c46764051805a070c0df86911d7a192c0dc830b00160e1416184ab00a23c340298cf308fa0eb404d8065006a343c653835501c101c606180b91ad6340c51a8c9b053a026201cc3dd000a006e00d800b01720d3416180c70067111426b8d6c8037031c5194005806601c400d8033000a01c461d8013187230f401c8085188203e461f820d188900e60198071187a001461d8013060a308c61c8085188202dc0ba8c3515fe306404f8c3f00720512038c03306ee01c40198005010201e4009817501f2004c00e80b9018602fc6138c29183a306c04f81cb182d01e600e80d080e300cc1bb8005006601c400983050102007405c80c302ea309c60e807915fe30a404f8c16810300cc195407181723092031c105088900ce0028033003a054c019801d000a018a019c033014e01c406a8013013a03e4040814b0875027603880a7006603fc21d8e2f1a5231d4716847b016e37a40e58a3b198610ac04e83b50cba1b0432880fa81ff03540098071014e00cc07e811301fe043c098826c822703f40098e5102ae063c0e581310225043e00981ae81ff004c1828191041a057c6a381cb08b903f600983050686005404f813a81ab01c40538033000a34f463b80d51c8602ec72280b300e903567158e41031603f466280ff076a391c087850d1bde035418c40fd80ea0c640e5828880e3029c019800501a2004c03880f90102031c05c814103a103e607e80f881030e6c1ed837280e3001405380d100e202e405f812f087603a464a8d2d19ca126c51d8065085634e41148080825f004c0bc4071800a029c0688013060a031c05c80c300e22bfc222833d1a060dec68540d18172034469540a7806600140538079025e04e401c816b087634a40a282c882d704e4009814b028a0f0c15281db086e06841d48ef304ee071c0de4145802601140b54039802601741998039088904be18c828900ea) (q (ReplayFast.packedGroup 6 0x65a041caff0055020669180b91c3d01fe4f1850480fb385c05c8d1a80f727ec03cc1291c3101c61ee831880b313842e38236809301c402c804880e7075404b8143058a0664169811b0d2501c60d18387199501be0d681070476067202cc0710ad60164023c1ad008e01ba038c17d09ee33542b581ad018232bc262806f833626ec145806b847e04f41274069833a066c16681f1039e0c6a033c1a907ae060a02dc55f052d0126024803980720f0c1f08226807304b4002802b003a0c2c01c86fb00b602e464c8c9b189e0e140768483001a328a02dc00500560c2c37d803906b204b400e8cc5198e31441c280cf05ea287c00f40598376325c05a8cac807304b402c83230071016664e80b91991012665280b919a1011e06780ee80231264022812d026a00440a24033806605f40b78039807213d465080b9199900e664c80b9198900ce002802b992602e465f401b803a386200ac23500290066007891501ee01e200ac239012d00361d98522801304941084005801200fc0048005001600e4015800d06460022006c00d002a0f940028015001a011c69e401581720024002800b0102005426b80b7015d0056002800b00ce002600a80091a8200cc00a80091a82025400a80091abe00646a0800d01ea354402581b918520ce40d081d7001e34bc01585611ae2078426980c301921a0419e809b0d8a1aec7a781d906fa10ac51f83148013012400d80088093012402c80150032002407a800f00d206c41a682c30875012600c816f002a006402c800903ae00b402581a101ea016c05f804900d634b46b282790cf501ae007802b00d600ec06d806f1a7234d406e8c9480df0b0c13c8ef3194501ae67282c319e501260248d4e80b735ac6ae8d3b1b1e035c6184059802a006400481d7005a012c0d080f51a7e34a469e8c2301ae351a024c06f1a550026004800d002a34fc62d8d29000a011c0168d3d03860e142908d468067007404a4019802a00640198d51002a00641b24033802a00646a0802b025a025200cc0150066012400c805b00b235546b18d33001e0b0c6c1405b803200cc00a806b0032005402d8019002a01c427a8d2a80e3290427a8d5680df00ac2b0830b1aba09e44ff8c9902c6013a02cc01d00b10066024800f027e0124019801500de0d2c007830d060a00ac00c809f026501be0158049001e05d2035c01d09ea01a60638d5280b713d46a74059818e35e2024c00d006700546a281d3002604fc00a806b1a8634a40098305036a031457f8cfe8063083c0c140158062002400a4031802a006e00e8048802b005422880b9003600c400a809901ea390c717804b034206e461f8e6309a61a0401d86c505ea080a018c0b9002a026400a8e6108be016400d4015817200c400d80151c5a00ec66380331caa012c0d08e57016e134c6f883cd0cf900ce015800f02ea0c7a018c01b006200cc01681d700b60b8401681d7001e01a405d8e6b19960e0c03f40698372003c055833700d1016e01681d705c200ac01d8561061600b40e1805b127618dc02740338062006c019843b001e02ec620833900d3100c1e940338062006c0158561006630e419c803b19860904719804b0342020c71a403380561584018801b016e00ec019804b03420bd403480d701e20fac66740699832020c6224033801e00cc19c8403146e37e2019c18b1832310c16b83830065016e43f83c28063006c0188319001e28dc03a4031803600c402cc00f00d1013e1da86c70daa029432e4033876a01ca018c0fd0875006e00d8451017200c400d80331c5900c605c803100360204027850d00b2016c05b8df0809f006c04084168063006c01880b9002900c605c8081003600c463c8e5d1cae0e147168005001600b405e81c3198e09f404440318172390200dc0b9003500be10f80708037006c73180051c5e002c05b823100de078419e83430d8e194c51a8cc905ea0c9c03e81b90431006e05c807b000a002c0278085070a0204017802b0036024402d80b71bf200c46f44091800a002c0278085070a00b40e1802b0616006c048851b006202dc3668e3b1bd238e43508aff02ca330a048ce35016e37e451a82f5199e128c1804085800a002c04e8c7480ff0ed40ef8073819a24c4180404f81020c64040802f1c9231dc0028e2b0016035403f402f817202ec0408005001601cc05b804f1cd638cc0e68df7146a33341da80cd03be06840178300809f02040398005009e01ee019843a809f002c03d804f06b901ee18584f5014d01ce1a28c7e80d7004c034c1750055017e24c82eb021100de27b8c82805700ac01f800500160e5423381b9005a0aec02f803680cf135c03a403b861627fa015c067007601ac05c8067007600aa033c03b010a03d478880b9010a03d401d8f1a80931d04225403b810a003c024807b00e60ef402581d70366098c11182a7007601a40dc8067018600f419e4069801e35041a180b706160cf401e887f00cd00ee1de804b04c6088c14f82a70076024405f806901860cf409082fc80d337040908068812b02e40638d6c80f7021407a8073809201cc03d80c707e101ee0398049010a003c0618a37067901ce13680498092021403d807301ea022e05c81d1018e13dc6a9407380f6022c042804900f6003c0398095014204fc0c08172814302e403d4095860a) (ReplayFast.packedGroup 6 0x24726831700ea0a2415980ed1376066c02a828b0002186c0ee8555002a030408084e707ea047a009c48109ee0ecc04d816f003a004c6438c83019e06b460a800904063214360860f03361c040ee854c802713dc1d982b5070a0cdc4dc89290856193401d81ab06da002c009403b813601fc2b081fd046e139c20285810aaa044201ac0050136384471584f71c6e158406781ad00c638d461c804b1c5e0ce415a8c748053070c2108048804b001c048402389ee05846a44013806a070c4f7401181da003c00080cf0516280c22080e700aa031417b84e7015212f4049400d83ce07a40124007803a001c1a38007002202fc05c8ced001a001c05f80b902fa33a427a8cf1019e06b46798c1b00960ce415a8c52801b001c0028474800f008c00280b9003a0c2c0038d190df6003400080130016353c4dd81ad00520acc27a80551ac601cc2aa8183015a14fc2bf85048053007405c8007001a004c02e400d800a02e400e800701da3462003c0070002001405c800d01da344a006c0070002004400680ed00f50036006830d0046001c020803d017200a451d801b006610ac27a8051125500a60118007008200140148049005500a60068023000e00f4000800501720ed40768d2118ae01a40f1838504f21252006c0050172003404e8d16801b001c00080ec800f004401180b9061600ec23e849b001a00a402b8007023a002c07780d71aa2355c0308d5a80af001403d80691a2e348413c80130526020a014c0b900460044006803b093611f4002802900f601a469083b31d76056421584f71a4a084404040298172008c008800d0076126c23e830b000e002c07780571aea35c46bb860f04f2118c01440578172008c18586fb00ae0e146358c6918ce01861d9815880af0d7c36a8a030c6e077406a400d861634d469786fb000e04740058d2b01860034610403b8022008c00280b90616019402b807b1a4a344c04f81a5003601a413c803b18ae02cc68b801302562bfc60f802b012a348201dc005003601a4689803b0056018469040b3800a006c0348d1300f6315c1c28d210766018408084f70056077406e808080af02e4008802306161bec003811d0016015c2b0840904ce10ac01c80b30cba24ac36080c30206355c1c28c66818734ac1c28c58816734bc6a88c611ae2093461440578616008c37d828f008d01466aa838518c9004605c80230022007402b8d4f09ea358c191805080af008c24c80c300ca015c0598011017203846958d5d1932356c13c80611aad038601184990186019402b80b3017213dc27a80e11a6636246508d8704f201846c140e180ae001419180470101030e0118011017e02e467484f709ea33d41918cf08047008c00280b9018633ec0be838d09ea342427b850f072d008e07080c3067a02e40028cfb01da033c0be800f183a0e3462a83390045038605c80c3003a340a06ec2b303ea0a0448b40d58382035413c800500d202e418980ed01af004c6ae40d584f202e4061801d0616158406a8c311ad6344419c86fb18d613d46c480631aee0ad46c740d5825a3572069c1ad010e045c238842c8123007404840d1846e11fc28240cd846a08e401240ab8156019a05ec3f30ab5016605581ad049e11fc02c8a28816313842e340ab81320bb423f8236814302e470c409983520262046ca3b01d50216020812080f7001403e40699a4e02e4711403782f606740a8819a8037006c0638037064a006c03d850d00d2120405580cf02163d2403f84f7132d01fe73e8c831cca311c15e8e4a80d3006c02dc00513f500de002807b0a1a016c01b8e130142038c0424037800a016c03d850d090206b40858f1f1e9200dc10d80ab078a01a201bc0cf035a00dc720828b00d20b2c05782371a7a0cb41a480b500ee36b201bc037038a0e140d684f71cb239f4145819b00d20b2c0ee80af0a0a0eb41fd401b800a01ec286807f00b6006c14b816f0abe0fbc722407f816201fc192800500f6386472280cf090202ac6208e6d18fa0af472f407f864a01ec286808d02160a5c0b78f1f0902157c05580bd035a0c9450180c905160334270855500fd0336067828b059a07c40a780bf05c503261e78041011e0f1c062c55505ee139a055c50d052e157c05e8481035a033c03d849d043609941b380ad0a6606140c183d702fe0874055408d800a023200dc0050142016c00d40c189aa01cc0c140bd839e02960d3831a811b02340638085014a04a2046c07b06d1016e046805a815f007418380d306620cd41fa8468811b0074244807b0115016e03d80a100b602bc05e808d0a66033c03d80ad835a139c1bf8504814f033c0d684e706821412046c0ad014e0304022849d011a06b4145818306360464055c127055e02ac0fb85ec8183143414b40a7815a029a05ec26504d502ae13f85ed05a20b540cf405b8a1a016c055807b0516005411584f7144102c603d830b05f502ae05680aa815f143402d40ad801e0d42055c359014f01ec286850306a20a5c00085db0bb20ada050c16f0141029628681fc80f705bc03d40a19402389a03dc17d000a01ea04fc005013e001468a409f89ea345c04f80c71a39027e0028089825a022204ec09b025a02042798d1e8137004c098409985da141204ac3b3041502460028e14811313cc040408589ee0202026c04d1d7e))) (q (q (ReplayFast.packedGroup 5 0x60a003c005000e0024008829b00160a2a008c0050016001c008812d0516384a008c00700120de40be8005000e002478b400b800a002c00380091c3601b400380050012022470d400b8012007400580110aca05f400b823703e600542388404802f159406585c1039100560678237002e0d5a005c00903fa002c043829101a5002e00f8007025a033c0d68561044a00740058025002a008c00c8351005e060c051800102fe04f427380ad014e14141f385b50b020dd42028499085600e40af82a90772166c6fe4019801208145014015825a06b4004801d0032003c1748351030e034400a855b014d009600f8007001600240fe85130066007417a812d019e06b42b08023004a00a419081e312f6070c1a8802f0306028c0bf813d140a139c2828337004e1604119808d080e289c086842b08fa095419e4029825a001c0048422804b1584096801f000e1a2c31b86bf009e0c9c7218339187d002e0d680090156280c502800d01460a841558085025a002a011c00700121042005c007001201d427a800b1bed007e012801d000e05f4720801d0012106200bc1ad002e08da00ac561003a08842c080cd03fe1012008c1ad00b202940c1825b049e0044058855a8023093c05e85088017002405b8d4480130024012801d0012002c0038e2c801700240b7801d0616001c72e800b0022396c00a83231cae3944011800f003d008e00e809b0012001c720816f002a002c1918e510022395c72d8e5d061631e41c281ad03fa007c0008a0303ba040417a802300ce028c0064023835a01cc29680de803f2bfc0148350802b001c004801d01360ff2008c01d0012001c04d8e41029203cc037400b803a001c0c78009800e026c0048e49001213dc73e8009001600742b08d47019e06b4622804b00c60ce46408e63070a007c05b82f51bf202d46db82b3002201da005c0051c39002601a800502de00240348015186e002c0dc802d0386008c0158395146a01ec0268ddc80470a1c10c83a0802b026c00280091c2605bc27b808100d200d400a802b049a0e7463986c108da00fc38080db00f603647104015800a11b404d80051c260ce418589ff056631cc15a814d00f9002604d80090a1e00fc00a81fd140601d424c8109008a048c02f804702cd005606784f7001200fc2878035002a01240fe8c47049a320a00ac1fd0086280c02f8022801300d404d80091c8613dc06781ad1cca30fc0258c7b1a82093402484d1051602d46d88013802a028c0664009819e004c240809b001234f405b8def051206b400e80ef008e26ec0cd804102ba093c06480a9012500260d6809b18ee05bc72783b3003a) (ReplayFast.packedGroup 3 0x52008c007061d003e00381ad0306000c50181e9012e003415580110236003c12180850895003e20784c500a602d414240038352000c0078185006e061a001c1a901ca0bbc17380ab051604dc0008a030006005400d80af0506023c3494015800e112a001c00703520394055828b04b6060c09b80030132280c130823702b614c400a84710b1a15a400d844a802f02b400b400984e606b4501828b058e046400482828043001c038401f803e016c00380051a39007e00280070176028200ec00705c90066031802103e208fc2ab81cf0061005e0d680990a0a025c1d581828023003c076400b93f6001c03c400983aa)) (q (ReplayFast.packedGroup 2 0x8f411a81ad00d6280a000c01f001a000c010800709ea00240008d79000e02e47354009801e000600a83070df6006c00c80ed14060024000823f0d26095c1e54019835a280c1668018801f031c05d83e4801b0a2c00f4003803e00841458007001e000c501800d0442134410e82a70046022c00e4023810a) (ReplayFast.packedGroup 1 0x800502fa002a000c007003e00840678003001a000400484f50022004c00781150029004e0d682390026155c00b4015800e003c73540098022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25751 : (runProg 6 (evenMask 217) (s25751,get4 s25751 0) p25751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h82 h85 h89 h110 h111 h115 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s25751 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4965,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1219 32),Z5788,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2130,(R Z6696 u119 119),Z2130,Z2130⟩,⟨Z3184,(R Z7449 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z329,Z5173,Z329,Z329⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6034 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2306,(R (R Z6988 u89 89) u119 119),Z2306,Z2306⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩,⟨⟨(R Z617 u74 74),Z5427,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1657 96),(R Z6224 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2674 116),(R Z7192 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3821⟩,⟨⟨(R u82 Z926 82),Z5579,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1928,(R Z6488 u85 85),Z1928,Z1928⟩,⟨Z2988,(R Z7277 u74 74),Z2988,Z2988⟩,Z4524⟩⟩,⟨⟨⟨Z178,Z5056,Z178,Z178⟩,⟨(R u82 Z1351 82),Z5825,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2170,(R (R Z6752 u74 74) u85 85),Z2170,Z2170⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7586 u89 89),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z359,Z5214,Z359,Z359⟩,⟨(R u96 Z1547 96),Z6084,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7048 u74 74),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3566⟩,⟨⟨(R Z665 u73 73),Z5479,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1762 u114 114),(R Z6278 u119 119),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2750,(R (R Z7223 u74 74) u119 119),Z2750,Z2750⟩,Z3862⟩,⟨⟨Z989,Z5624,Z989,Z989⟩,⟨Z1962,(R (R Z6520 u89 89) u119 119),Z1962,Z1962⟩,⟨Z3031,Z7305,Z3031,Z3031⟩,Z4732⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5072,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1408 u89 89),Z5864,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2219,(R Z6832 u89 89),Z2219,Z2219⟩,⟨Z3339,(R Z7688 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5261,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1581 32),(R Z6124 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z7100,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3645⟩,⟨⟨(R Z721 u110 110),Z5521,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u116 Z1847 116),Z6344,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2795,(R (R Z7240 u74 74) u89 89),Z2795,Z2795⟩,Z3881⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5692,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2007,Z6570,Z2007,Z2007⟩,⟨(R u116 Z3086 116),Z7354,(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4803⟩⟩,⟨⟨⟨Z291,Z5137,Z291,Z291⟩,⟨(R u96 Z1446 96),Z5966,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R Z6909 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3434,(R Z7707 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z544,Z5298,Z544,Z544⟩,⟨(R u32 Z1640 32),(R Z6174 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2481 112),(R Z7173 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3710⟩,⟨⟨(R Z772 u111 111),Z5551,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6440,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2927 113),(R Z7258 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4116⟩,⟨⟨Z1161,Z5733,Z1161,Z1161⟩,⟨(R u48 Z2048 48),Z6624,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3141,Z7416,Z3141,Z3141⟩,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5001,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),Z5798,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2135 u73 73),Z6704,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z3208 u110 110),Z7481,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z340,Z5183,Z340,Z340⟩,⟨(R (R Z1517 u85 85) u89 89),Z6050,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2311,(R Z6997 u119 119),Z2311,Z2311⟩,⟨Z3514,Z7798,Z3514,Z3514⟩⟩,⟨⟨Z622,Z5453,Z622,Z622⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6242,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7197 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3826⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z5583,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨Z1933,(R Z6495 u89 89),Z1933,Z1933⟩,⟨(R Z2996 u114 114),(R Z7286 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4568⟩⟩,⟨⟨⟨Z184,Z5060,Z184,Z184⟩,⟨Z1375,Z5832,Z1375,Z1375⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6756 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7609,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z379,Z5224,Z379,Z379⟩,⟨(R u96 Z1558 96),Z6092,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z7053,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3613⟩,⟨⟨(R Z670 u73 73),Z5493,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6288,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2754,(R (R (R Z7227 u74 74) u85 85) u89 89),Z2754,Z2754⟩,Z3868⟩,⟨⟨(R u82 Z1017 82),Z5661,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z1974 u110 110),(R Z6532 u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3041,(R (R Z7332 u85 85) u89 89),Z3041,Z3041⟩,Z4757⟩⟩,⟨⟨⟨Z247,Z5092,Z247,Z247⟩,⟨(R Z1412 u89 89),Z5870,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2231,(R Z6837 u89 89),Z2231,Z2231⟩,⟨Z3372,(R (R Z7693 u89 89) u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u9 Z460 9),Z5265,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1601 96),Z6134,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R Z7120 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3660⟩,⟨⟨Z736,Z5528,Z736,Z736⟩,⟨(R u116 Z1852 116),(R Z6406 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7245 u74 74) u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3886⟩,⟨⟨Z1119,Z5704,Z1119,Z1119⟩,⟨(R Z2025 u111 111),(R Z6588 u119 119),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3105,Z7360,Z3105,Z3105⟩,Z4814⟩⟩,⟨⟨⟨Z295,Z5144,Z295,Z295⟩,⟨(R u96 Z1456 96),(R Z5986 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R Z6915 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3452,(R Z7711 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5306,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),(R (R Z6186 u74 74) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),(R Z7178 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3733⟩,⟨⟨Z777,Z5560,Z777,Z777⟩,⟨Z1905,(R (R Z6452 u85 85) u89 89),Z1905,Z1905⟩,⟨(R Z2942 u89 89),(R Z7263 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4168⟩,⟨⟨Z1191,Z5745,Z1191,Z1191⟩,⟨(R u112 Z2064 112),(R Z6640 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3152,(R (R Z7423 u85 85) u89 89),Z3152,Z3152⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5025,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1242 96),Z5809,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2146,Z6712,Z2146,Z2146⟩,⟨Z3225,(R (R Z7567 u85 85) u89 89),Z3225,Z3225⟩⟩,⟨⟨(R Z347 u67 67),Z5187,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1522 32),(R Z6058 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R Z7038 u74 74),Z2315,Z2315⟩,Z3524⟩,⟨⟨Z634,Z5462,Z634,Z634⟩,⟨(R u50 Z1726 50),(R Z6250 u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u113 Z2724 113),(R Z7201 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3830⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5589,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1946,(R Z6502 u89 89),Z1946,Z1946⟩,⟨Z3005,(R Z7290 u74 74),Z3005,Z3005⟩,Z4620⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5064,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1383,Z5837,Z1383,Z1383⟩,⟨Z2203,(R Z6763 u74 74),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7636 u85 85) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z404,Z5231,Z404,Z404⟩,⟨Z1572,(R Z6104 u74 74),Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z7060,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3617⟩,⟨⟨Z678,Z5502,Z678,Z678⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6306 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2775,(R (R Z7231 u74 74) u85 85),Z2775,Z2775⟩,Z3873⟩,⟨⟨(R u116 Z1024 116),Z5674,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1988,Z6544,Z1988,Z1988⟩,⟨(R Z3050 u115 115),(R Z7345 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4767⟩⟩,⟨⟨⟨Z267,Z5101,Z267,Z267⟩,⟨(R u32 Z1425 32),Z5934,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u111 111),(R Z6890 u89 89),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3385,(R Z7697 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z478,Z5269,Z478,Z478⟩,⟨(R u96 Z1605 96),Z6142,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R Z7125 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3666⟩,⟨⟨Z740,Z5534,Z740,Z740⟩,⟨(R u116 Z1858 116),Z6416,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2865 u52 52),(R Z7249 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3988⟩,⟨⟨Z1137,Z5720,Z1137,Z1137⟩,⟨Z2030,Z6600,Z2030,Z2030⟩,⟨Z3121,Z7375,Z3121,Z3121⟩,Z4819⟩⟩,⟨⟨⟨Z299,Z5152,Z299,Z299⟩,⟨Z1475,(R Z6014 u119 119),Z1475,Z1475⟩,⟨(R u112 Z2279 112),Z6945,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3460,(R Z7716 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5362,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1649 96),(R Z6196 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7183 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5565,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1913,(R Z6462 u85 85),Z1913,Z1913⟩,⟨Z2959,(R (R Z7268 u74 74) u119 119),Z2959,Z2959⟩,Z4232⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5750,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2071 112),(R Z6676 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3156,(R Z7435 u89 89),Z3156,Z3156⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨Z159,Z5051,Z159,Z159⟩,⟨(R Z1329 u18 18),Z5814,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2159,(R Z6737 u89 89),Z2159,Z2159⟩,⟨Z3235,(R Z7581 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R Z352 u67 67),Z5197,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1533 32),Z6068,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2339,(R Z7043 u74 74),Z2339,Z2339⟩,Z3531⟩,⟨⟨Z652,Z5474,Z652,Z652⟩,⟨Z1751,Z6262,Z1751,Z1751⟩,⟨(R u50 Z2746 50),(R Z7218 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3855⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5601,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1953,(R Z6514 u89 89),Z1953,Z1953⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7296 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4668⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5068,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1403,Z5857,Z1403,Z1403⟩,⟨Z2212,(R (R Z6818 u85 85) u89 89),Z2212,Z2212⟩,⟨Z3331,(R (R Z7641 u85 85) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5257,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1576 32),Z6112,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),Z7066,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3632⟩,⟨⟨Z694,Z5507,Z694,Z694⟩,⟨Z1822,Z6332,Z1822,Z1822⟩,⟨(R Z2782 u114 114),(R (R Z7236 u74 74) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3877⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),Z5681,(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z1996,Z6560,Z1996,Z1996⟩,⟨(R Z3077 u52 52),(R Z7350 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4775⟩⟩,⟨⟨⟨Z283,Z5116,Z283,Z283⟩,⟨(R u32 Z1432 32),Z5954,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R (R Z6905 u74 74) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3395,(R Z7702 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z519,Z5281,Z519,Z519⟩,⟨(R u32 Z1628 32),(R Z6156 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),Z7140,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3675⟩,⟨⟨Z748,Z5539,Z748,Z748⟩,⟨Z1871,Z6424,Z1871,Z1871⟩,⟨(R u116 Z2885 116),(R Z7254 u74 74),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z4028⟩,⟨⟨Z1141,Z5727,Z1141,Z1141⟩,⟨(R u48 Z2039 48),(R Z6614 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3137,Z7395,Z3137,Z3137⟩,Z4854⟩⟩,⟨⟨⟨Z310,Z5161,Z310,Z310⟩,⟨Z1484,Z6026,Z1484,Z1484⟩,⟨(R u112 Z2286 112),(R Z6983 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3498,(R Z7725 u89 89),Z3498,Z3498⟩⟩,⟨⟨Z590,Z5414,Z590,Z590⟩,⟨(R u96 Z1653 96),(R Z6208 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u50 (R Z2548 u18 18) 50) u52 52),(R Z7187 u74 74),(R (R u50 (R Z2548 u18 18) 50) u52 52),(R (R u50 (R Z2548 u18 18) 50) u52 52)⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5574,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1922,(R (R Z6478 u85 85) u119 119),Z1922,Z1922⟩,⟨Z2965,(R Z7273 u74 74),Z2965,Z2965⟩,Z4508⟩,⟨⟨(R u32 Z1210 32),Z5757,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,Z6688,Z2083,Z2083⟩,⟨Z3179,(R (R Z7440 u89 89) u119 119),Z3179,Z3179⟩,Z4920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4967,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1221 32),Z5792,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2131 u73 73),(R Z6698 u119 119),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3189,Z7451,Z3189,Z3189⟩⟩,⟨⟨Z330,Z5176,Z330,Z330⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6036 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2308,(R Z6989 u89 89),Z2308,Z2308⟩,⟨Z3506,Z7773,Z3506,Z3506⟩⟩,⟨⟨Z618,Z5429,Z618,Z618⟩,⟨(R u96 Z1658 96),(R Z6230 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7193 u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3823⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5580,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1930,(R Z6492 u85 85),Z1930,Z1930⟩,⟨Z2991,(R (R Z7283 u74 74) u119 119),Z2991,Z2991⟩,Z4532⟩⟩,⟨⟨⟨Z180,Z5057,Z180,Z180⟩,⟨(R (R Z1356 u74 74) u89 89),Z5827,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2183 u110 110),(R (R Z6753 u74 74) u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3264,(R Z7587 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z366,Z5217,Z366,Z366⟩,⟨(R u96 Z1548 96),(R Z6086 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7049 u74 74) u119 119),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3572⟩,⟨⟨(R Z666 u73 73),Z5480,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1763 u114 114),(R Z6280 u119 119),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u50 Z2751 50),(R Z7224 u74 74),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3863⟩,⟨⟨(R Z1014 u52 52),Z5649,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1969,(R Z6522 u89 89),Z1969,Z1969⟩,⟨Z3032,Z7306,Z3032,Z3032⟩,Z4750⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5077,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1409 u89 89),Z5865,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2224,(R Z6834 u89 89),Z2224,Z2224⟩,⟨Z3341,(R Z7689 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5262,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1582 32),(R Z6126 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3647⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5524,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1848,Z6348,Z1848,Z1848⟩,⟨Z2796,(R (R Z7241 u74 74) u89 89),Z2796,Z2796⟩,Z3882⟩,⟨⟨Z1095,Z5697,Z1095,Z1095⟩,⟨Z2010,Z6572,Z2010,Z2010⟩,⟨(R u116 Z3092 116),Z7355,(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4804⟩⟩,⟨⟨⟨Z292,Z5139,Z292,Z292⟩,⟨(R u96 Z1450 96),Z5980,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R Z6910 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3436,(R (R Z7708 u89 89) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z545,Z5303,Z545,Z545⟩,⟨(R u32 Z1642 32),(R Z6176 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),(R Z7175 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3715⟩,⟨⟨(R Z773 u111 111),Z5555,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1899,Z6444,Z1899,Z1899⟩,⟨(R u113 Z2930 113),(R Z7260 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4124⟩,⟨⟨Z1164,Z5742,Z1164,Z1164⟩,⟨(R u48 Z2050 48),Z6628,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3145,(R Z7419 u119 119),Z3145,Z3145⟩,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5007,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u96 Z1236 96),Z5800,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z6706,Z2136,Z2136⟩,⟨(R Z3210 u110 110),Z7482,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z341,Z5184,Z341,Z341⟩,⟨(R (R Z1518 u85 85) u89 89),Z6052,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2312,Z7004,Z2312,Z2312⟩,⟨Z3519,Z7800,Z3519,Z3519⟩⟩,⟨⟨Z628,Z5455,Z628,Z628⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6244,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7198 u74 74) u119 119),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3827⟩,⟨⟨Z936,Z5584,Z936,Z936⟩,⟨Z1934,(R Z6496 u89 89),Z1934,Z1934⟩,⟨(R Z2997 u114 114),(R (R Z7287 u74 74) u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4584⟩⟩,⟨⟨⟨Z185,Z5061,Z185,Z185⟩,⟨Z1376,Z5833,Z1376,Z1376⟩,⟨Z2189,(R Z6757 u74 74),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7633 u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z380,Z5225,Z380,Z380⟩,⟨(R u96 Z1559 96),Z6098,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R Z7056 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3614⟩,⟨⟨Z671,Z5498,Z671,Z671⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6292,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2763,(R (R Z7228 u74 74) u85 85),Z2763,Z2763⟩,Z3870⟩,⟨⟨(R u82 Z1018 82),Z5662,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1976 u110 110),Z6534,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3046 u115 115),(R Z7335 u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4758⟩⟩,⟨⟨⟨Z261,Z5093,Z261,Z261⟩,⟨(R u32 Z1418 32),Z5871,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2235,(R Z6838 u89 89),Z2235,Z2235⟩,⟨Z3378,(R Z7694 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z471,Z5266,Z471,Z471⟩,⟨(R u96 Z1602 96),Z6136,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),(R Z7121 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3661⟩,⟨⟨Z737,Z5529,Z737,Z737⟩,⟨(R u116 Z1854 116),(R Z6408 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7246 u74 74) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3976⟩,⟨⟨(R Z1121 u18 18),Z5706,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R (R Z2027 u111 111) u119 119),Z6590,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3108,Z7367,Z3108,Z3108⟩,Z4816⟩⟩,⟨⟨⟨Z296,Z5145,Z296,Z296⟩,⟨(R u96 Z1457 96),Z5992,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R Z6916 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3454,(R Z7713 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5307,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1646 96),(R (R Z6188 u74 74) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z7179 u74 74),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3739⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5562,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1906,(R Z6456 u85 85),Z1906,Z1906⟩,⟨Z2946,(R Z7264 u74 74),Z2946,Z2946⟩,Z4184⟩,⟨⟨(R Z1195 u85 85),Z5746,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2065 112),Z6644,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3153,(R Z7424 u85 85),Z3153,Z3153⟩,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5027,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u96 Z1247 96),Z5810,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2151,(R Z6714 u74 74),Z2151,Z2151⟩,⟨Z3226,(R Z7578 u89 89),Z3226,Z3226⟩⟩,⟨⟨(R Z348 u67 67),Z5189,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1523 32),Z6062,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2318,(R Z7040 u74 74),Z2318,Z2318⟩,Z3525⟩,⟨⟨(R u9 Z637 9),Z5463,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u50 Z1729 50),(R Z6252 u89 89),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7215 u74 74) u85 85),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3831⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5594,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1948,(R Z6504 u89 89),Z1948,Z1948⟩,⟨Z3006,(R Z7291 u74 74),Z3006,Z3006⟩,Z4628⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5065,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1385,Z5849,Z1385,Z1385⟩,⟨Z2204,(R Z6768 u89 89),Z2204,Z2204⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7638 u85 85) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z405,Z5236,Z405,Z405⟩,⟨(R u32 Z1573 32),Z6106,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),Z7063,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3618⟩,⟨⟨Z679,Z5503,Z679,Z679⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6308 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2776,(R (R Z7233 u74 74) u85 85),Z2776,Z2776⟩,Z3874⟩,⟨⟨(R u116 Z1025 116),Z5676,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1989,Z6552,Z1989,Z1989⟩,⟨(R Z3051 u115 115),(R Z7346 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4769⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5107,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),Z5946,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2240 u111 111),(R Z6901 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3388,(R Z7698 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z512,Z5272,Z512,Z512⟩,⟨(R u96 Z1606 96),Z6150,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),Z7129,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3668⟩,⟨⟨Z741,Z5536,Z741,Z741⟩,⟨(R u116 Z1860 116),Z6418,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2866 u52 52),(R Z7250 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4004⟩,⟨⟨(R u82 Z1138 82),Z5721,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2032 48),Z6602,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7376,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4822⟩⟩,⟨⟨⟨Z300,Z5158,Z300,Z300⟩,⟨Z1476,(R Z6016 u119 119),Z1476,Z1476⟩,⟨(R u112 Z2280 112),(R Z6960 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3462,(R Z7717 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z567,Z5368,Z567,Z567⟩,⟨(R u96 Z1650 96),(R Z6198 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7184 u74 74) u119 119),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5567,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1918,(R Z6464 u85 85),Z1918,Z1918⟩,⟨(R u50 Z2961 50),(R Z7269 u74 74),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4276⟩,⟨⟨(R Z1199 u119 119),Z5751,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2073 112),Z6680,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3157,(R Z7436 u89 89),Z3157,Z3157⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨Z161,Z5053,Z161,Z161⟩,⟨Z1330,Z5815,Z1330,Z1330⟩,⟨Z2162,(R Z6748 u74 74),Z2162,Z2162⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7583 u89 89),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z353,Z5203,Z353,Z353⟩,⟨(R u32 Z1534 32),Z6072,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2340,(R Z7044 u74 74),Z2340,Z2340⟩,Z3533⟩,⟨⟨Z653,Z5476,Z653,Z653⟩,⟨Z1753,Z6264,Z1753,Z1753⟩,⟨(R u50 Z2747 50),(R Z7219 u74 74),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3859⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5603,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1956,(R Z6516 u89 89),Z1956,Z1956⟩,⟨(R (R Z3023 u51 51) u57 57),Z7297,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5069,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1404,Z5859,Z1404,Z1404⟩,⟨Z2215,(R Z6829 u89 89),Z2215,Z2215⟩,⟨Z3333,(R (R Z7642 u85 85) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5258,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1577 32),Z6118,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2402 48),Z7067,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3639⟩,⟨⟨Z695,Z5508,Z695,Z695⟩,⟨(R Z1844 u52 52),(R Z6334 u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2783 u114 114),(R (R Z7237 u74 74) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3878⟩,⟨⟨Z1044,Z5684,Z1044,Z1044⟩,⟨Z1999,Z6564,Z1999,Z1999⟩,⟨(R Z3078 u52 52),(R Z7351 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4779⟩⟩,⟨⟨⟨Z287,Z5122,Z287,Z287⟩,⟨(R u96 Z1440 96),Z5956,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3397,(R Z7703 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z522,Z5283,Z522,Z522⟩,⟨(R u32 Z1629 32),Z6160,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),Z7142,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3677⟩,⟨⟨Z749,Z5540,Z749,Z749⟩,⟨Z1873,Z6432,Z1873,Z1873⟩,⟨(R Z2890 u119 119),(R Z7255 u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z4044⟩,⟨⟨(R Z1145 u85 85),Z5728,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2044 48),(R Z6616 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3138,(R Z7411 u85 85),Z3138,Z3138⟩,Z4858⟩⟩,⟨⟨⟨Z320,Z5163,Z320,Z320⟩,⟨Z1485,Z6028,Z1485,Z1485⟩,⟨(R u112 Z2287 112),(R Z6984 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3500,(R Z7726 u89 89),Z3500,Z3500⟩⟩,⟨⟨Z591,Z5417,Z591,Z591⟩,⟨(R u96 Z1654 96),(R Z6214 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2671 116),(R Z7189 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3764⟩,⟨⟨(R u82 Z920 82),Z5576,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1923,(R (R Z6480 u85 85) u119 119),Z1923,Z1923⟩,⟨Z2976,(R (R Z7274 u74 74) u119 119),Z2976,Z2976⟩,Z4512⟩,⟨⟨(R u32 Z1215 32),Z5759,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R Z6690 u119 119),Z2110,Z2110⟩,⟨Z3180,(R Z7441 u89 89),Z3180,Z3180⟩,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4971,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1229 96),Z5794,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2133 u73 73),(R Z6700 u119 119),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3202,Z7452,Z3202,Z3202⟩⟩,⟨⟨Z335,Z5177,Z335,Z335⟩,⟨(R Z1515 u89 89),Z6040,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2309,(R Z6990 u89 89),Z2309,Z2309⟩,⟨Z3510,(R Z7787 u119 119),Z3510,Z3510⟩⟩,⟨⟨(R u9 Z619 9),Z5430,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6232 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7194 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3824⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z5581,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨Z1931,(R Z6493 u89 89),Z1931,Z1931⟩,⟨(R Z2993 u114 114),(R Z7284 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4536⟩⟩,⟨⟨⟨Z181,Z5058,Z181,Z181⟩,⟨Z1360,Z5830,Z1360,Z1360⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6754 u74 74),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7589,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z377,Z5221,Z377,Z377⟩,⟨(R u96 Z1556 96),(R Z6088 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7050 u74 74),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3578⟩,⟨⟨(R Z667 u73 73),Z5484,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1765,Z6284,Z1765,Z1765⟩,⟨(R u50 Z2752 50),(R Z7225 u74 74),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3864⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5652,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R Z1971 u110 110),(R Z6524 u89 89),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3035,(R Z7321 u89 89),Z3035,Z3035⟩,Z4751⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5083,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1410 u89 89),Z5868,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2229,(R (R Z6835 u89 89) u119 119),Z2229,Z2229⟩,⟨Z3351,(R Z7690 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5263,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1599 96),Z6130,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R Z7118 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3649⟩,⟨⟨Z724,Z5525,Z724,Z724⟩,⟨(R u116 Z1850 116),(R Z6402 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2797,(R (R Z7243 u74 74) u89 89),Z2797,Z2797⟩,Z3884⟩,⟨⟨Z1099,Z5700,Z1099,Z1099⟩,⟨Z2016,Z6584,Z2016,Z2016⟩,⟨(R u116 Z3093 116),Z7357,(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4805⟩⟩,⟨⟨⟨Z293,Z5141,Z293,Z293⟩,⟨(R u96 Z1451 96),(R Z5982 u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),(R Z6912 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3437,(R Z7709 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z548,Z5304,Z548,Z548⟩,⟨(R u96 Z1643 96),(R Z6182 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),(R (R Z7176 u74 74) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3719⟩,⟨⟨(R Z774 u111 111),Z5558,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1900,Z6448,Z1900,Z1900⟩,⟨(R u113 Z2933 113),(R (R Z7261 u74 74) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4148⟩,⟨⟨Z1167,Z5743,Z1167,Z1167⟩,⟨(R u112 Z2058 112),Z6634,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3150,Z7421,Z3150,Z3150⟩,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5011,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1238 96),Z5801,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2144,Z6708,Z2144,Z2144⟩,⟨Z3211,(R Z7483 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z342,Z5185,Z342,Z342⟩,⟨(R u32 Z1520 32),(R Z6054 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,(R Z7031 u119 119),Z2313,Z2313⟩,Z3521⟩,⟨⟨(R u9 Z630 9),Z5459,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1712,(R Z6246 u85 85),Z1712,Z1712⟩,⟨(R u113 Z2712 113),(R Z7199 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3828⟩,⟨⟨Z941,Z5585,Z941,Z941⟩,⟨Z1937,(R Z6498 u89 89),Z1937,Z1937⟩,⟨(R Z2998 u114 114),(R (R Z7288 u74 74) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4600⟩⟩,⟨⟨⟨Z186,Z5062,Z186,Z186⟩,⟨Z1378,Z5834,Z1378,Z1378⟩,⟨Z2193,(R (R Z6760 u74 74) u119 119),Z2193,Z2193⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7634 u85 85) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z401,Z5227,Z401,Z401⟩,⟨(R u96 Z1560 96),Z6100,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),(R Z7057 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3615⟩,⟨⟨Z676,Z5499,Z676,Z676⟩,⟨Z1796,Z6300,Z1796,Z1796⟩,⟨Z2764,(R (R Z7229 u74 74) u85 85),Z2764,Z2764⟩,Z3871⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),Z5671,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1977,Z6538,Z1977,Z1977⟩,⟨(R Z3047 u115 115),(R Z7343 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4760⟩⟩,⟨⟨⟨Z262,Z5097,Z262,Z262⟩,⟨(R u32 Z1419 32),Z5872,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2236 u111 111),Z6851,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3380,(R Z7695 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z472,Z5267,Z472,Z472⟩,⟨(R u96 Z1603 96),Z6138,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R Z7123 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3663⟩,⟨⟨Z738,Z5530,Z738,Z738⟩,⟨(R u116 Z1856 116),Z6412,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7247 u74 74) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3980⟩,⟨⟨(R u82 Z1133 82),Z5707,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z2028 u111 111) u119 119),Z6592,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3109,Z7372,Z3109,Z3109⟩,Z4817⟩⟩,⟨⟨⟨Z297,Z5146,Z297,Z297⟩,⟨(R u96 Z1458 96),Z5996,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),(R Z6921 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3456,(R (R Z7714 u89 89) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R Z561 u73 73),Z5309,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1647 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2515 113),(R Z7180 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5563,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1907,(R Z6458 u85 85),Z1907,Z1907⟩,⟨(R u50 Z2957 50),(R Z7265 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4212⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5748,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2067 112),Z6648,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3154,(R Z7429 u85 85),Z3154,Z3154⟩,Z4902⟩⟩⟩,⟨⟨⟨⟨Z141,Z5028,Z141,Z141⟩,⟨(R (R Z1276 u17 17) u57 57),Z5811,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2154,(R Z6720 u89 89),Z2154,Z2154⟩,⟨Z3228,(R Z7579 u89 89),Z3228,Z3228⟩⟩,⟨⟨(R Z349 u67 67),Z5191,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1531 32),Z6064,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,(R (R Z7041 u74 74) u85 85),Z2319,Z2319⟩,Z3527⟩,⟨⟨Z647,Z5464,Z647,Z647⟩,⟨(R (R Z1734 u2 2) u33 33),Z6256,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2734,(R (R Z7216 u74 74) u89 89),Z2734,Z2734⟩,Z3832⟩,⟨⟨Z967,Z5596,Z967,Z967⟩,⟨Z1950,(R Z6506 u89 89),Z1950,Z1950⟩,⟨Z3009,Z7294,Z3009,Z3009⟩,Z4632⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5066,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1394,Z5851,Z1394,Z1394⟩,⟨Z2206,(R Z6782 u89 89),Z2206,Z2206⟩,⟨Z3320,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5242,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1574 32),Z6108,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),(R Z7064 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3619⟩,⟨⟨Z680,Z5505,Z680,Z680⟩,⟨(R (R Z1817 u67 67) u115 115),Z6320,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2780,(R (R (R Z7234 u74 74) u85 85) u119 119),Z2780,Z2780⟩,Z3875⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),Z5678,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z1990,(R Z6554 u119 119),Z1990,Z1990⟩,⟨Z3052,(R Z7348 u89 89),Z3052,Z3052⟩,Z4773⟩⟩,⟨⟨⟨Z276,Z5108,Z276,Z276⟩,⟨(R u32 Z1430 32),Z5950,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2241 u111 111),(R Z6902 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3393,(R Z7700 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u9 Z515 9),Z5278,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1607 96),Z6152,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),Z7130,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3670⟩,⟨⟨Z746,Z5537,Z746,Z746⟩,⟨(R u116 Z1863 116),Z6420,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2878 116),(R Z7252 u74 74),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z4012⟩,⟨⟨(R u82 Z1139 82),Z5723,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u48 Z2035 48),Z6604,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7380,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4825⟩⟩,⟨⟨⟨Z308,Z5159,Z308,Z308⟩,⟨Z1479,Z6020,Z1479,Z1479⟩,⟨(R u112 Z2281 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3465,(R (R Z7723 u89 89) u119 119),Z3465,Z3465⟩⟩,⟨⟨Z574,Z5372,Z574,Z574⟩,⟨(R u96 Z1651 96),(R Z6202 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7185 u74 74),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5568,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1919,(R Z6468 u85 85),Z1919,Z1919⟩,⟨Z2962,(R Z7270 u74 74),Z2962,Z2962⟩,Z4308⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5752,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2074 112),Z6684,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3158,(R Z7437 u89 89),Z3158,Z3158⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5054,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1333 u18 18),Z5816,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2164,(R Z6749 u74 74),Z2164,Z2164⟩,⟨(R Z3259 u119 119),(R (R Z7584 u89 89) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z354,Z5211,Z354,Z354⟩,⟨(R u32 Z1535 32),Z6074,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2341,(R Z7045 u74 74),Z2341,Z2341⟩,Z3559⟩,⟨⟨Z658,Z5477,Z658,Z658⟩,⟨(R Z1759 u114 114),Z6268,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2748,(R Z7220 u74 74),Z2748,Z2748⟩,Z3860⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5618,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1957,(R (R Z6518 u89 89) u119 119),Z1957,Z1957⟩,⟨(R (R Z3025 u51 51) u57 57),Z7302,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4692⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5070,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1406,Z5861,Z1406,Z1406⟩,⟨Z2217,(R Z6830 u89 89),Z2217,Z2217⟩,⟨Z3335,(R Z7664 u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5259,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1578 32),Z6120,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R Z7071 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3642⟩,⟨⟨Z697,Z5517,Z697,Z697⟩,⟨Z1845,(R Z6336 u119 119),Z1845,Z1845⟩,⟨(R Z2785 u114 114),(R (R Z7238 u74 74) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3879⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5686,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2001,Z6566,Z2001,Z2001⟩,⟨(R u116 Z3080 116),(R Z7352 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4798⟩⟩,⟨⟨⟨Z289,Z5129,Z289,Z289⟩,⟨(R u96 Z1444 96),(R Z5962 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),(R Z6907 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3399,(R Z7704 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u9 Z524 9),Z5284,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1633 32),Z6168,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2467 48),Z7149,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3680⟩,⟨⟨Z761,Z5541,Z761,Z761⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6434 u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2921 113),(R Z7256 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4080⟩,⟨⟨Z1148,Z5730,Z1148,Z1148⟩,⟨(R u48 Z2045 48),Z6618,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3139,(R Z7412 u89 89),Z3139,Z3139⟩,Z4860⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5164,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1486,Z6030,Z1486,Z1486⟩,⟨Z2295,(R Z6985 u89 89),Z2295,Z2295⟩,⟨Z3501,(R (R Z7727 u89 89) u119 119),Z3501,Z3501⟩⟩,⟨⟨(R Z614 u74 74),Z5422,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1655 96),(R Z6216 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2672 116),(R (R Z7190 u74 74) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3782⟩,⟨⟨(R u82 Z921 82),Z5577,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1924,(R Z6482 u85 85),Z1924,Z1924⟩,⟨Z2984,(R Z7275 u74 74),Z2984,Z2984⟩,Z4516⟩,⟨⟨(R u32 Z1216 32),Z5760,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2112,(R Z6692 u119 119),Z2112,Z2112⟩,⟨Z3181,(R Z7442 u89 89),Z3181,Z3181⟩,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4982,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1232 96),Z5796,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2134 u73 73),Z6702,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3207 u110 110),Z7454,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z336,Z5182,Z336,Z336⟩,⟨(R Z1516 u85 85),Z6044,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2310,(R Z6991 u89 89),Z2310,Z2310⟩,⟨Z3512,(R Z7791 u119 119),Z3512,Z3512⟩⟩,⟨⟨Z621,Z5445,Z621,Z621⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6236,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7195 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3825⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z5582,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨Z1932,(R Z6494 u89 89),Z1932,Z1932⟩,⟨(R Z2994 u114 114),(R Z7285 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4548⟩⟩,⟨⟨⟨Z182,Z5059,Z182,Z182⟩,⟨Z1374,Z5831,Z1374,Z1374⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6755 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7598,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z378,Z5223,Z378,Z378⟩,⟨(R u96 Z1557 96),Z6090,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R Z7051 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3579⟩,⟨⟨(R Z669 u73 73),Z5487,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6286,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2753 50),(R Z7226 u74 74),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3866⟩,⟨⟨(R u82 Z1016 82),Z5658,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1972 u110 110),(R Z6528 u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3037,Z7324,Z3037,Z3037⟩,Z4754⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5091,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1411,Z5869,Z1411,Z1411⟩,⟨Z2230,(R Z6836 u89 89),Z2230,Z2230⟩,⟨Z3357,(R Z7692 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5264,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1600 96),Z6132,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R Z7119 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3651⟩,⟨⟨Z735,Z5526,Z735,Z735⟩,⟨Z1851,(R Z6404 u85 85),Z1851,Z1851⟩,⟨Z2807,(R (R (R Z7244 u74 74) u89 89) u119 119),Z2807,Z2807⟩,Z3885⟩,⟨⟨Z1105,Z5702,Z1105,Z1105⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6586 u119 119),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3101,Z7359,Z3101,Z3101⟩,Z4812⟩⟩,⟨⟨⟨Z294,Z5143,Z294,Z294⟩,⟨(R u96 Z1452 96),(R Z5984 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),(R (R Z6913 u74 74) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3439,(R Z7710 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z557,Z5305,Z557,Z557⟩,⟨(R u96 Z1644 96),(R Z6184 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),(R (R Z7177 u74 74) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3724⟩,⟨⟨(R Z775 u111 111),Z5559,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1901,(R (R Z6450 u85 85) u89 89),Z1901,Z1901⟩,⟨(R u113 Z2936 113),(R Z7262 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4160⟩,⟨⟨Z1180,Z5744,Z1180,Z1180⟩,⟨(R u112 Z2061 112),Z6636,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3151,Z7422,Z3151,Z3151⟩,Z4898⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5022,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u96 Z1241 96),Z5807,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2145,Z6710,Z2145,Z2145⟩,⟨Z3222,Z7486,Z3222,Z3222⟩⟩,⟨⟨Z346,Z5186,Z346,Z346⟩,⟨(R u32 Z1521 32),(R Z6056 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,(R Z7037 u74 74),Z2314,Z2314⟩,Z3522⟩,⟨⟨(R u9 Z631 9),Z5460,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u50 Z1724 50),(R Z6248 u85 85),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u113 Z2713 113),(R Z7200 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5586,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1945,(R Z6501 u89 89),Z1945,Z1945⟩,⟨Z2999,(R (R Z7289 u74 74) u119 119),Z2999,Z2999⟩,Z4616⟩⟩,⟨⟨⟨Z187,Z5063,Z187,Z187⟩,⟨Z1380,Z5836,Z1380,Z1380⟩,⟨Z2197,(R Z6762 u74 74),Z2197,Z2197⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7635 u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z403,Z5230,Z403,Z403⟩,⟨(R u96 Z1561 96),(R Z6102 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z7058,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3616⟩,⟨⟨Z677,Z5501,Z677,Z677⟩,⟨(R Z1812 u115 115),(R Z6304 u85 85),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2774,(R (R Z7230 u74 74) u85 85),Z2774,Z2774⟩,Z3872⟩,⟨⟨(R u116 Z1022 116),Z5673,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1978,Z6540,Z1978,Z1978⟩,⟨(R Z3049 u115 115),(R Z7344 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4763⟩⟩,⟨⟨⟨Z263,Z5100,Z263,Z263⟩,⟨(R u32 Z1420 32),(R Z5887 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2237 u111 111),(R Z6884 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3384,(R Z7696 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z475,Z5268,Z475,Z475⟩,⟨(R u96 Z1604 96),Z6140,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R (R Z7124 u89 89) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3665⟩,⟨⟨Z739,Z5531,Z739,Z739⟩,⟨Z1857,Z6414,Z1857,Z1857⟩,⟨Z2840,(R Z7248 u74 74),Z2840,Z2840⟩,Z3984⟩,⟨⟨(R u82 Z1134 82),Z5712,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6596,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3115,Z7374,Z3115,Z3115⟩,Z4818⟩⟩,⟨⟨⟨Z298,Z5147,Z298,Z298⟩,⟨Z1466,Z6012,Z1466,Z1466⟩,⟨(R u112 Z2275 112),(R Z6935 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3458,(R Z7715 u89 89),Z3458,Z3458⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5310,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2516 113),(R Z7181 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5564,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1911,(R Z6460 u85 85),Z1911,Z1911⟩,⟨Z2958,(R Z7267 u74 74),Z2958,Z2958⟩,Z4224⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5749,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2070 112),Z6652,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3155,(R Z7434 u89 89),Z3155,Z3155⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨Z158,Z5046,Z158,Z158⟩,⟨Z1307,Z5813,Z1307,Z1307⟩,⟨Z2156,(R Z6731 u74 74),Z2156,Z2156⟩,⟨Z3234,(R Z7580 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z351 u67 67),Z5192,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1532 32),Z6066,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2338,(R (R Z7042 u74 74) u89 89),Z2338,Z2338⟩,Z3528⟩,⟨⟨Z648,Z5473,Z648,Z648⟩,⟨Z1749,Z6258,Z1749,Z1749⟩,⟨(R u50 Z2745 50),(R Z7217 u74 74),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3854⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5597,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1951,(R Z6508 u89 89),Z1951,Z1951⟩,⟨Z3018,(R Z7295 u85 85),Z3018,Z3018⟩,Z4652⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5067,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1395,Z5852,Z1395,Z1395⟩,⟨Z2209,(R Z6807 u89 89),Z2209,Z2209⟩,⟨Z3328,(R (R Z7640 u85 85) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5253,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1575 32),Z6110,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z7065,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3620⟩,⟨⟨Z681,Z5506,Z681,Z681⟩,⟨Z1818,Z6324,Z1818,Z1818⟩,⟨(R Z2781 u114 114),(R (R Z7235 u74 74) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3876⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),Z5679,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z1993,(R Z6556 u119 119),Z1993,Z1993⟩,⟨Z3075,(R (R Z7349 u89 89) u119 119),Z3075,Z3075⟩,Z4774⟩⟩,⟨⟨⟨Z282,Z5114,Z282,Z282⟩,⟨(R u32 Z1431 32),Z5951,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),(R Z6904 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3394,(R (R Z7701 u89 89) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z518,Z5280,Z518,Z518⟩,⟨(R u96 Z1608 96),(R Z6154 u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2462 48),Z7138,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3672⟩,⟨⟨Z747,Z5538,Z747,Z747⟩,⟨Z1866,Z6422,Z1866,Z1866⟩,⟨(R u116 Z2879 116),(R (R Z7253 u74 74) u119 119),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z4024⟩,⟨⟨(R u82 Z1140 82),Z5724,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u48 Z2038 48),Z6612,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3133,Z7389,Z3133,Z3133⟩,Z4848⟩⟩,⟨⟨⟨Z309,Z5160,Z309,Z309⟩,⟨Z1483,Z6022,Z1483,Z1483⟩,⟨(R u112 Z2285 112),(R Z6982 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3467,(R Z7724 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z588,Z5411,Z588,Z588⟩,⟨(R u96 Z1652 96),(R Z6206 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7186 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5571,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1920,(R Z6476 u85 85),Z1920,Z1920⟩,⟨(R u50 Z2964 50),(R Z7271 u74 74),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4416⟩,⟨⟨(R u32 Z1209 32),Z5754,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),Z6686,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3163,(R Z7439 u89 89),Z3163,Z3163⟩,Z4919⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5055,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u82 Z1348 82),Z5824,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2165,(R Z6751 u74 74),Z2165,Z2165⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7585 u89 89),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z356,Z5213,Z356,Z356⟩,⟨(R u96 Z1546 96),Z6076,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7046 u74 74),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3564⟩,⟨⟨Z659,Z5478,Z659,Z659⟩,⟨(R Z1761 u114 114),Z6276,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2749,(R Z7222 u74 74),Z2749,Z2749⟩,Z3861⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5623,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1960,(R (R Z6519 u89 89) u119 119),Z1960,Z1960⟩,⟨Z3028,(R Z7303 u119 119),Z3028,Z3028⟩,Z4720⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5071,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1407 u89 89),Z5862,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2218,(R Z6831 u89 89),Z2218,Z2218⟩,⟨Z3337,(R Z7681 u85 85),Z3337,Z3337⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5260,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1580 32),(R Z6122 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),(R Z7096 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3644⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5520,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1846,Z6340,Z1846,Z1846⟩,⟨(R Z2786 u114 114),(R (R Z7239 u74 74) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3880⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5689,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2004,Z6568,Z2004,Z2004⟩,⟨Z3081,Z7353,Z3081,Z3081⟩,Z4799⟩⟩,⟨⟨⟨Z290,Z5133,Z290,Z290⟩,⟨(R u96 Z1445 96),(R Z5964 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R Z6908 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3433,(R Z7705 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z531,Z5293,Z531,Z531⟩,⟨(R u32 Z1636 32),(R Z6170 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),(R Z7167 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3708⟩,⟨⟨Z771,Z5543,Z771,Z771⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6436 u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2924 113),(R Z7257 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4084⟩,⟨⟨Z1160,Z5731,Z1160,Z1160⟩,⟨(R u48 Z2047 48),Z6622,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3140,Z7413,Z3140,Z3140⟩,Z4863⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5171,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1508,Z6032,Z1508,Z1508⟩,⟨Z2305,(R Z6987 u89 89),Z2305,Z2305⟩,⟨Z3503,(R (R Z7728 u89 89) u119 119),Z3503,Z3503⟩⟩,⟨⟨Z616,Z5423,Z616,Z616⟩,⟨(R u96 Z1656 96),(R (R Z6220 u74 74) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2673 116),(R (R Z7191 u74 74) u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3820⟩,⟨⟨(R u82 Z923 82),Z5578,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1927,(R Z6484 u85 85),Z1927,Z1927⟩,⟨Z2985,(R Z7276 u74 74),Z2985,Z2985⟩,Z4520⟩,⟨⟨(R u32 Z1218 32),Z5785,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2121,(R Z6694 u119 119),Z2121,Z2121⟩,⟨Z3182,(R Z7443 u89 89),Z3182,Z3182⟩,Z4957⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25751 ok25751)
