import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s13168 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 765693303869227028) (lf 1122313) (lf 1122313)) (lf 119310502125765) (lf 2056315) (lf 7822239228152575868956)) (node (node (lf 7969822190145161560200) (lf 108856349081636) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 14363033811) (lf 3490077) (lf 7600959370658021179432)) (node (node (lf 1450033) (lf 1062977062656868402) (lf 1450033) (lf 1450033)) (lf 14832804045) (lf 3408225) (lf 9298122900026426048596)) (node (lf 12685058221) (lf 7315742763) (lf 7379454313390888255504) (lf 891789696731103244))) (node (node (node (lf 1663147) (lf 3355738134) (lf 1663147) (lf 1663147)) (lf 14698520779) (lf 114852675792886373586534460) (lf 8855392004271011168284)) (node (node (lf 270367) (lf 1062942977795899430) (lf 270367) (lf 270367)) (lf 9003002018649834291348) (lf 3522857) (lf 9298239969427482083368)) (node (node (lf 7717953587) (lf 135253487173706) (lf 7717953587) (lf 7717953587)) (lf 14967038159) (lf 3375473) (lf 17248239642)) (node (lf 17114325179) (lf 1135039063399416012) (lf 9371909838938003128336) (lf 945832893065084940))) (node (node (node (lf 82209907429036952849072136) (lf 11408850966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 130305886822541) (lf 1056895) (lf 7379517371482252951582)) (node (node (lf 1384489) (lf 16778215462) (lf 1384489) (lf 1384489)) (lf 14564384981) (lf 3440961) (lf 8855337970971087274030)) (node (lf 65425170161703) (lf 1810641) (lf 3391869) (lf 666607513118081032)) (node (lf 1450145) (lf 8255332435) (lf 7822320290746845429784) (lf 7305577264003856629774))) (node (node (node (lf 46731190542357) (lf 1044946171204288534) (lf 46731190542357) (lf 46731190542357)) (lf 7583965263) (lf 3178765) (lf 9298122870339612098590)) (node (node (lf 33538124898341) (lf 9076843012845057409066) (lf 33538124898341) (lf 33538124898341)) (lf 138003407855819) (lf 3244363) (lf 9371900852629469298742)) (node (lf 94905178124558541550665754) (lf 15638257863) (lf 7379382255796850196496) (lf 134149546344456)) (node (lf 118211393167559) (lf 113039213253971786519593046) (lf 7822131141761518780444) (lf 107761669537806)))) (node (node (node (node (lf 1188989886728962057) (lf 882786895388885012) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 128106595147913) (lf 140204578791643) (lf 9371765730346996776988)) (node (node (lf 6107389979) (lf 129749620244516) (lf 6107389979) (lf 6107389979)) (lf 102762974726248130400632852) (lf 3440927) (lf 7822347321140702724136)) (node (node (lf 3288670225) (lf 16375513138) (lf 3288670225) (lf 3288670225)) (lf 6376087631) (lf 3514795) (lf 9372081013107238862932)) (node (lf 1564735) (lf 16846266603) (lf 7379481334988652527632) (lf 1062926485121318924))) (node (node (node (lf 1207006484530167821) (lf 294934) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 59929625469003) (lf 9445872513900345131196) (lf 9371909845535072895004)) (node (node (lf 1319071) (lf 891820483057057830) (lf 1319071) (lf 1319071)) (lf 119311441748167) (lf 3309867) (lf 9297942734051098345516)) (node (node (lf 1482805) (lf 137454523727976) (lf 1482805) (lf 1482805)) (lf 778329) (lf 3506545) (lf 2105380)) (node (lf 516129) (lf 13577380161132188794928) (lf 6715317487938654404632) (lf 1107962482066341900))) (node (node (node (lf 188437) (lf 107756703334422) (lf 188437) (lf 188437)) (lf 44535523139655) (lf 2105597) (lf 7600959365160463040542)) (node (node (lf 57727112241189) (lf 909820588183666730) (lf 57727112241189) (lf 57727112241189)) (lf 16711885013) (lf 3178821) (lf 9298086850338686091310)) (node (lf 135252682408119) (lf 942187) (lf 3506557) (lf 9126985736)) (node (lf 178126521434181) (lf 66528306159669) (lf 7822347312344609701912) (lf 78068681195534))) (node (node (node (lf 116560313385109) (lf 1062964968028782614) (lf 116560313385109) (lf 116560313385109)) (lf 7583965201) (lf 3211535) (lf 9372080983420424912926)) (node (node (lf 59926403964941) (lf 13153894450) (lf 59926403964941) (lf 59926403964941)) (lf 8191345281055680184474) (lf 3457359) (lf 7822347338732888768584)) (node (lf 138001260044443) (lf 62129453998121) (lf 9297843639466133225488) (lf 639588116256112652)) (node (lf 117661570236615) (lf 136905775440087) (lf 6715371533333206204444) (lf 81366410772500)))) (node (node (node (node (lf 1171597) (lf 108861583835156) (lf 1171597) (lf 1171597)) (lf 128107132035209) (lf 1144052860663316666) (lf 8855337961075482624028)) (node (node (lf 85837127663781805736280084) (lf 13556596772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 119311307530437) (lf 3227941) (lf 9371873823335123632168)) (node (node (lf 16174686383) (lf 1126034055449444402) (lf 16174686383) (lf 16174686383)) (lf 6376054815) (lf 3228003) (lf 76969169657868)) (node (lf 4228309039) (lf 68726792478797) (lf 7822320286348798918672) (lf 765688905285812236))) (node (node (node (lf 112711552966797) (lf 311318) (lf 112711552966797) (lf 112711552966797)) (lf 130306155323595) (lf 14093889002893577273406) (lf 6715371534432717832222)) (node (node (lf 1315079681447624741) (lf 945864778902454310) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 135804116164807) (lf 3424565) (lf 9298086849239174463532)) (node (lf 64324987297813) (lf 1056861) (lf 3342709) (lf 127550328553505)) (node (lf 401441) (lf 132507057856689) (lf 6420178589958019465240) (lf 8707745985290935238668))) (node (node (node (lf 417815) (lf 129749620244502) (lf 417815) (lf 417815)) (lf 12322848423588720590862) (lf 3252619) (lf 9298059819944828796958)) (node (node (lf 101166882300040) (lf 11408916522) (lf 101166882300040) (lf 101166882300040)) (lf 67626072694859) (lf 3342661) (lf 9298122879135705120814)) (node (lf 16711622839) (lf 1892455) (lf 3408255) (lf 8560054936911655288840)) (node (lf 14228717765) (lf 13724936101522781667380) (lf 8855392002071987912728) (lf 9529638926))) (node (node (node (lf 47832447000599) (lf 1108013059601661974) (lf 47832447000599) (lf 47832447000599)) (lf 16174948557) (lf 3457297) (lf 7895990182247599030312)) (node (node (lf 130304007577741) (lf 945866977925742642) (lf 130304007577741) (lf 130304007577741)) (lf 6241869853) (lf 3490133) (lf 8855392028460266979400)) (node (lf 4094124061) (lf 136904835915977) (lf 7600761199080276983824) (lf 78074720927756)) (node (lf 1646665) (lf 1117028512710705334) (lf 7895963154052764991516) (lf 909808493555531796)))) (node (node (node (node (lf 1269903) (lf 137448886583316) (lf 1269903) (lf 1269903)) (lf 1486246156383649867) (lf 68727731888189) (lf 7896134290838605381660)) (node (node (lf 8117414157133615939724) (lf 16778215460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117112149942421) (lf 3211559) (lf 9371900844932887904296)) (node (node (lf 16174686377) (lf 115462009143366) (lf 16174686377) (lf 16174686377)) (lf 14967070935) (lf 3211625) (lf 3355713558)) (node (lf 8523341871) (lf 68726792233005) (lf 7822347307946563190800) (lf 765688905822715916))) (node (node (node (lf 43433863667727) (lf 909820588183601174) (lf 43433863667727) (lf 43433863667727)) (lf 114912724033677) (lf 140204578693311) (lf 9297915704756752678942)) (node (node (lf 30239724216359) (lf 14093533222) (lf 30239724216359) (lf 30239724216359)) (lf 5973401673) (lf 3391803) (lf 7822239238048180518958)) (node (lf 65424767508519) (lf 1827037) (lf 3187075) (lf 5460866824533992112136)) (node (lf 1564849) (lf 7852679251) (lf 7895963151853741735960) (lf 115458116829196))) (node (node (node (lf 679987) (lf 1044942872669356054) (lf 679987) (lf 679987)) (lf 936862535504150670) (lf 3514795) (lf 7896161313535881281566)) (node (node (lf 1342130966965370923) (lf 7748524317148222898218) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 138003676356819) (lf 3490121) (lf 9298086854736732602422)) (node (lf 16711622809) (lf 7986798663) (lf 3539327) (lf 9127215112)) (node (lf 1468220762757857351) (lf 136355885252788) (lf 9298239960631389061144) (lf 93468018163726))) (node (node (node (lf 13745439023113) (lf 10335076378) (lf 13745439023113) (lf 13745439023113)) (lf 7718215763) (lf 3522841) (lf 7822239234749645635624)) (node (node (lf 34637770743847) (lf 1107996566926999602) (lf 34637770743847) (lf 34637770743847)) (lf 14832853205) (lf 3359067) (lf 9298239987019668127816)) (node (lf 8389107757) (lf 1080992019110232232) (lf 7379409277394614468624) (lf 666609714020384780)) (node (lf 40136939708425) (lf 136905641238745) (lf 7822203199355556839452) (lf 9932406804))))) (node (node (node (node (node (lf 22541666230281) (lf 7305676346494193844244) (lf 22541666230281) (lf 22541666230281)) (lf 128106595147973) (lf 67627683373115) (lf 7896026204447548293148)) (node (node (lf 1269787) (lf 311332) (lf 1269787) (lf 1269787)) (lf 14631469267) (lf 3522845) (lf 7896107275837910876200)) (node (node (lf 3288719401) (lf 15570108466) (lf 3288719401) (lf 3288719401)) (lf 16980353237) (lf 3440993) (lf 9371909876321398472788)) (node (lf 12685058205) (lf 8255266891) (lf 7600815242275805528080) (lf 909804095509020684))) (node (node (node (lf 1155085) (lf 108856349065238) (lf 1155085) (lf 1155085)) (lf 1679437) (lf 139105067245805) (lf 9371900838335818137628)) (node (node (lf 270365) (lf 11408850982) (lf 270365) (lf 270365)) (lf 1761367) (lf 3162411) (lf 9372026945722454507560)) (node (node (lf 3959873587) (lf 9224480033421971603530) (lf 3959873587) (lf 3959873587)) (lf 17114587351) (lf 3408241) (lf 3355738145)) (node (lf 17114325175) (lf 1135039063399415980) (lf 9298239956233342550032) (lf 1044912086343630860))) (node (node (node (lf 82209907429036952849055752) (lf 1098971775351734294) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130306960629901) (lf 1056893) (lf 7600878300367170224158)) (node (node (lf 26940786663461) (lf 1108019656671526950) (lf 26940786663461) (lf 26940786663461)) (lf 14564384969) (lf 3473729) (lf 9298059828740921819182)) (node (lf 65424633159703) (lf 1777873) (lf 3416479) (lf 666607514997129224)) (node (lf 9445588753034933305504) (lf 8255332403) (lf 7896107267041817853976) (lf 7748299121773691174926))) (node (node (node (lf 46732801155093) (lf 13556596758) (lf 46732801155093) (lf 46732801155093)) (lf 5436465169) (lf 3244301) (lf 9371909846634584522782)) (node (node (lf 24741897609229) (lf 135251339690026) (lf 24741897609229) (lf 24741897609229)) (lf 120410684874907) (lf 3293515) (lf 9298239977124063477814)) (node (lf 138001394393243) (lf 16577781959) (lf 7600743184681767469072) (lf 135249057988616)) (node (lf 127007486189767) (lf 113038991888536552793096246) (lf 7895918118056491204636) (lf 115458251046926)))) (node (node (node (node (lf 110511187435657) (lf 909808493555761172) (lf 110511187435657) (lf 110511187435657)) (lf 128107132035269) (lf 140204578660539) (lf 7600959364060951412764)) (node (node (lf 120409073885339) (lf 409636) (lf 120409073885339) (lf 120409073885339)) (lf 102762974708232082422267924) (lf 3490079) (lf 7896134297435675148328)) (node (node (lf 7583703081) (lf 16509747250) (lf 7583703081) (lf 7583703081)) (lf 6376087583) (lf 3539297) (lf 9298239994716249522262)) (node (lf 4228341815) (lf 15906726091) (lf 9297942718657935556624) (lf 1098955282677153804))) (node (node (node (lf 13758734477) (lf 135247849357334) (lf 13758734477) (lf 13758734477)) (lf 51132458688525) (lf 9445872513899808129212) (lf 9298239962830412316700)) (node (node (lf 1319069) (lf 945863679390810150) (lf 1319069) (lf 1319069)) (lf 135804250415303) (lf 3326251) (lf 9297978762848117375020)) (node (node (lf 33538661834789) (lf 9224480049914646020200) (lf 33538661834789) (lf 33538661834789)) (lf 778273) (lf 3539313) (lf 111059332055090)) (node (lf 1056829) (lf 13577380161131920359472) (lf 7822122132363240767512) (lf 1125976880844259340))) (node (node (node (lf 417813) (lf 108856349179926) (lf 417813) (lf 417813)) (lf 44535523106831) (lf 2105593) (lf 7822320294045380313118)) (node (node (lf 57727112241161) (lf 945849385739501610) (lf 57727112241161) (lf 57727112241161)) (lf 16711885001) (lf 3227973) (lf 9371873826633658515502)) (node (lf 3825655849) (lf 194621209395302) (lf 3539325) (lf 8559982879317617229832)) (node (lf 178126521466949) (lf 64329148440629) (lf 7896134288639582126104) (lf 882783596853772302))) (node (node (node (lf 116560313417877) (lf 14093533206) (lf 116560313417877) (lf 116560313417877)) (lf 14027448525) (lf 3244303) (lf 6715398561528040243240)) (node (node (lf 59926403915789) (lf 1062958370958917682) (lf 59926403915789) (lf 59926403915789)) (lf 9224371956933029609626) (lf 3293523) (lf 8855365006862502707272)) (node (lf 855787295844155546) (lf 66527500509225) (lf 5829873768000938803216) (lf 7748272099076415275020)) (node (lf 126457663258823) (lf 136905775440055) (lf 7379454319987958022172) (lf 765693303332192276)))) (node (node (node (node (lf 1269901) (lf 115458653700116) (lf 1269901) (lf 1269901)) (lf 8560262142083443769540) (lf 1135045110511911098) (lf 9298059818845317169180)) (node (node (lf 85837127663781805736230924) (lf 1044950569250865188) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 121510330785989) (lf 3309861) (lf 7896161319033439420456)) (node (node (lf 11879686313) (lf 1126035154961088562) (lf 11879686313) (lf 11879686313)) (lf 8523604047) (lf 3260771) (lf 76974471397388)) (node (lf 4228309023) (lf 68726792478765) (lf 7896107262643771342864) (lf 891789696731234316))) (node (node (node (lf 25840603766799) (lf 93461844148246) (lf 25840603766799) (lf 25840603766799)) (lf 130306960629963) (lf 14093889002893308837950) (lf 7600815249972386922526)) (node (node (lf 160531650773029) (lf 1044943972181000230) (lf 160531650773029) (lf 160531650773029)) (lf 1108007568621101254) (lf 3359031) (lf 7896161321232462676012)) (node (lf 93091568025198314593337364) (lf 729169) (lf 3211639) (lf 127552006717490)) (node (lf 1056817) (lf 1153054011328954544) (lf 7600770210677578252312) (lf 107761535320076))) (node (node (node (lf 679959) (lf 409622) (lf 679959) (lf 679959)) (lf 114912858267791) (lf 3318163) (lf 7896134291938117009438)) (node (node (lf 127555698294953) (lf 1098971775351799850) (lf 127555698294953) (lf 127555698294953)) (lf 104576584825608357357961242) (lf 3162439) (lf 9298239972726016966702)) (node (lf 12416622761) (lf 7986815079) (lf 3441023) (lf 882780298319118344)) (node (lf 14228750533) (lf 139104933028053) (lf 9298113859841822457880) (lf 1125977980355657742))) (node (node (node (lf 5838921751) (lf 16509747222) (lf 5838921751) (lf 5838921751)) (lf 14027432081) (lf 3490065) (lf 9297942731852075089960)) (node (node (lf 130304812884109) (lf 1044946171204288562) (lf 130304812884109) (lf 130304812884109)) (lf 8389369941) (lf 3539285) (lf 9298113886230101524552)) (node (lf 4094074909) (lf 136904835915945) (lf 7895909104260166680592) (lf 9002650696090946486284)) (node (lf 44535120453701) (lf 66528440393833) (lf 9297915703657241051164) (lf 1044916484389912596)))) (node (node (node (node (lf 1663119) (lf 84665750994966) (lf 1663119) (lf 1663119)) (lf 1486246157188956235) (lf 114852675792889672658419804) (lf 8855364982673246896156)) (node (node (lf 86441664369572614550798358) (lf 1126035154961088548) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 134704470319253) (lf 3227943) (lf 8855401018067335692328)) (node (node (lf 16174686353) (lf 134153707094086) (lf 16174686353) (lf 16174686353)) (lf 14967070927) (lf 3178861) (lf 115454224113686)) (node (lf 8523341855) (lf 13429734148749316948012) (lf 9298086833846011674640) (lf 882782497342373900))) (node (node (node (lf 1216014783430770703) (lf 945849385739436054) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 130306155323533) (lf 9445881521099733975230) (lf 9297933719155262193694)) (node (node (lf 1324114368627277863) (lf 15570108454) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 5973401625) (lf 3350935) (lf 9297978763947629002798)) (node (lf 34638307680295) (lf 1827033) (lf 3219847) (lf 9002641686692668473352)) (node (lf 1548465) (lf 7852679219) (lf 7895981166252251250712) (lf 135249326424076))) (node (node (node (lf 1220629) (lf 1107993268392067094) (lf 1220629) (lf 1220629)) (lf 999912930287337614) (lf 3547567) (lf 8855392005370522796062)) (node (node (lf 1417261) (lf 108863060230186) (lf 1417261) (lf 1417261)) (lf 122610245066907) (lf 3539273) (lf 9371873831031705026614)) (node (lf 1531963) (lf 7986798631) (lf 5756068777307456864272) (lf 107761266884616)) (node (lf 1468229558850879559) (lf 138554908508340) (lf 6715326497336932417564) (lf 909805195020877838))) (node (node (node (lf 84628054252200188107194376) (lf 10335174682) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7718232147) (lf 3375389) (lf 7896026211044618059816)) (node (node (lf 25841409253391) (lf 1126010965704917042) (lf 25841409253391) (lf 25841409253391)) (lf 14832853197) (lf 3539291) (lf 8855392031758801862734)) (node (lf 8389107741) (lf 1117020816129196200) (lf 7822131135164449013776) (lf 76968364261388)) (node (lf 57729259970569) (lf 9445854497302812229816) (lf 7895990175650529263644) (lf 882786895388786708))))) (node (node (node (node (node (lf 40134926016521) (lf 7453250299084138692628) (lf 40134926016521) (lf 40134926016521)) (lf 110514274869385) (lf 114248139091603013227069530) (lf 8855256896282189807644)) (node (node (lf 3959660571) (lf 11408850980) (lf 3959660571) (lf 3959660571)) (lf 14631485651) (lf 3359007) (lf 8855337967672552390696)) (node (node (lf 7583703087) (lf 1099005860212703282) (lf 7583703087) (lf 7583703087)) (lf 14832738461) (lf 3473761) (lf 9298239993616737894484)) (node (lf 16980091061) (lf 8255266859) (lf 7895963147455695224848) (lf 945832893064855564))) (node (node (node (lf 24740957921293) (lf 111055640756246) (lf 24740957921293) (lf 24740957921293)) (lf 59928551710789) (lf 139105067245789) (lf 8855401011470265925660)) (node (node (lf 270361) (lf 108856349179942) (lf 270361) (lf 270361)) (lf 65426780905495) (lf 3195179) (lf 9372080988917983051816)) (node (node (lf 7717969971) (lf 8707908153360427843666) (lf 7717969971) (lf 7717969971)) (lf 17114587343) (lf 3457393) (lf 8657453092)) (node (lf 17114325167) (lf 1135037413930401964) (lf 9372080975723843518480) (lf 1062926485121548300))) (node (node (node (lf 7674638256168252850316) (lf 1107978974740693014) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8117504253868195217548) (lf 1056881) (lf 7822239229252087496734)) (node (node (lf 31338833174565) (lf 882798990016790570) (lf 31338833174565) (lf 31338833174565)) (lf 16711885015) (lf 3522881) (lf 7822347324439237607470)) (node (lf 93696104730989123407757334) (lf 9445732885817342951584) (lf 3441021) (lf 81372987424776)) (node (lf 1613893) (lf 7718199347) (lf 8855337958876459368472) (lf 9076464695083194810382))) (node (node (node (lf 99516339658901) (lf 1126010965704917014) (lf 99516339658901) (lf 99516339658901)) (lf 7583965257) (lf 3293453) (lf 9298239963929923944478)) (node (node (lf 59926403964965) (lf 9224471008630530801706) (lf 59926403964965) (lf 59926403964965)) (lf 138003407855771) (lf 3342667) (lf 9372026953419035902006)) (node (lf 138001528610987) (lf 1908841) (lf 7822104113566684741648) (lf 5460875833932270125068)) (node (lf 127008023060679) (lf 113039213249465437307715638) (lf 9297870667660967264284) (lf 135249460641806)))) (node (node (node (node (lf 92369178460297) (lf 1044916484390141972) (lf 92369178460297) (lf 92369178460297)) (lf 114912455598217) (lf 1144052860663447770) (lf 7822320292945868685340)) (node (node (lf 120409073901723) (lf 13153894436) (lf 120409073901723) (lf 120409073901723)) (lf 102762974726246480931749908) (lf 3522847) (lf 8855364989270316662824)) (node (node (lf 7583703057) (lf 16778215474) (lf 7583703057) (lf 7583703057)) (lf 6376054863) (lf 3162467) (lf 9372081014206750490710)) (node (lf 4228341807) (lf 16846250155) (lf 9297978747454954586128) (lf 693631311784656908))) (node (node (node (lf 112710479126669) (lf 93461307244566) (lf 112710479126669) (lf 112710479126669)) (lf 59928551710733) (lf 2089087) (lf 9372026939125384740892)) (node (node (lf 1319065) (lf 1044942872669356070) (lf 1319065) (lf 1319065)) (lf 122609976631495) (lf 3375413) (lf 7822347323339725979692)) (node (node (lf 29140480991253) (lf 137455463252086) (lf 29140480991253) (lf 29140480991253)) (lf 761945) (lf 3178869) (lf 115454224252961)) (node (lf 466993) (lf 111225898279994892218925104) (lf 7895909108658213191704) (lf 7305793435686459179020))) (node (node (node (lf 679957) (lf 111055640870934) (lf 679957) (lf 679957)) (lf 43435743043599) (lf 2105585) (lf 7896107270340352737310)) (node (node (lf 57727112224777) (lf 1044928579018047530) (lf 57727112224777) (lf 57727112224777)) (lf 16711884953) (lf 3260741) (lf 9298113871936450363438)) (node (lf 3825541145) (lf 1925351) (lf 3359103) (lf 9127100424)) (node (lf 117111747322053) (lf 68727329169461) (lf 8855364980474223640600) (lf 909805195020648462))) (node (node (node (lf 30238650343447) (lf 1098993765584617494) (lf 30238650343447) (lf 30238650343447)) (lf 14027448521) (lf 3293455) (lf 7600842277067709333544)) (node (node (lf 130304007577771) (lf 13288128562) (lf 130304007577771) (lf 130304007577771)) (lf 6241869909) (lf 3375445) (lf 9298086864632337252424)) (node (lf 4094124085) (lf 13282196226605860044872) (lf 6198808649475800924176) (lf 8559928838321111941132)) (node (lf 126458200129735) (lf 1144050661371723990) (lf 7600815248872875294748) (lf 882786895388655636)))) (node (node (node (node (lf 1400973) (lf 127553281785876) (lf 1400973) (lf 1400973)) (lf 8560262142083443769480) (lf 2072701) (lf 9371846795140289593372)) (node (node (lf 8117288054694580748428) (lf 14093533220) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 134705007206611) (lf 3326245) (lf 8855392010868080934952)) (node (node (lf 11879686289) (lf 115461874925636) (lf 11879686289) (lf 11879686289)) (lf 6375989279) (lf 3309923) (lf 81367216168980)) (node (lf 8523341879) (lf 59930564993069) (lf 8855337954478412857360) (lf 1062926485121449996))) (node (node (node (lf 43432789811215) (lf 882798990016725014) (lf 43432789811215) (lf 43432789811215)) (lf 130305886871693) (lf 140204578889951) (lf 7822176178857304195102)) (node (node (lf 160532187643941) (lf 13288128550) (lf 160532187643941) (lf 160532187643941)) (lf 1777753) (lf 3424567) (lf 9298122878036193493036)) (node (lf 134702859460757) (lf 663585) (lf 3252619) (lf 1318962)) (node (lf 96718788214909369626001440) (lf 7986913395) (lf 7895918115857467949080) (lf 9002893890470824935436))) (node (node (node (lf 417819) (lf 891820483057057814) (lf 417819) (lf 417819)) (lf 122609439662223) (lf 3350935) (lf 9298086841542593069086)) (node (node (lf 1342130966160048171) (lf 1107978974740758570) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 138003542139091) (lf 3211591) (lf 9298059833138968330294)) (node (lf 16711622837) (lf 7047274567) (lf 3473791) (lf 945830694041829384)) (node (lf 1630279) (lf 138555110105300) (lf 8855401009271242670104) (lf 9529753614))) (node (node (node (lf 47832447049751) (lf 16778215446) (lf 47832447049751) (lf 47832447049751)) (lf 16174948553) (lf 3522833) (lf 9371729708147047514152)) (node (node (lf 846773498580123788) (lf 13556596786) (lf 846773498580123788) (lf 846773498580123788)) (lf 6241820701) (lf 3359063) (lf 8855401035659521736776)) (node (lf 8389107765) (lf 136905372803273) (lf 8855139796094808195088) (lf 9076437672385918910476)) (node (lf 48933166964805) (lf 136905775554793) (lf 9371702679952213475356) (lf 1107966880112623636)))) (node (node (node (node (lf 1400987) (lf 10334978070) (lf 1400987) (lf 1400987)) (lf 1486246157188972619) (lf 114852675792889672658288700) (lf 9298086840443081441308)) (node (node (lf 86441664369572614550765582) (lf 882798990016725030) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 134704470204565) (lf 3309863) (lf 9298122875837170237480)) (node (node (lf 3691421747) (lf 135253218738246) (lf 3691421747) (lf 3691421747)) (lf 17114587355) (lf 3244397) (lf 1318934)) (node (lf 12819325111) (lf 13429788191944845393964) (lf 8855391997673941401616) (lf 891789696731332620))) (node (node (node (lf 927837191354318991) (lf 1044928579017981974) (lf 927837191354318991) (lf 927837191354318991)) (lf 130306960629957) (lf 1153061709118423230) (lf 7379481342685233922078)) (node (node (lf 1324114369164148775) (lf 16375513126) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 5973385289) (lf 3375425) (lf 7600959373956556062766)) (node (lf 30239992635415) (lf 1827025) (lf 3244411) (lf 5460875831733246869512)) (node (lf 1515697) (lf 8255365235) (lf 7600842268271616311320) (lf 666610811652964366))) (node (node (node (lf 3557007381) (lf 909835981346619414) (lf 3557007381) (lf 3557007381)) (lf 1712209) (lf 3178761) (lf 9298113863140357341214)) (node (node (lf 26941055131685) (lf 8560235099588448108586) (lf 26941055131685) (lf 26941055131685)) (lf 138003676356811) (lf 3162443) (lf 7896161326730020814902)) (node (lf 67623924949035) (lf 6912794663) (lf 5829855753602429288464) (lf 8560235080896750436360)) (node (lf 1468229559387750471) (lf 2023543) (lf 7379409283991684235292) (lf 945833992576712718))) (node (node (node (lf 972878685320454292) (lf 111061009776666) (lf 972878685320454292) (lf 972878685320454292)) (lf 7718264915) (lf 3391773) (lf 9297978760649094119464)) (node (node (lf 96768768688270) (lf 1044950569250865202) (lf 96768768688270) (lf 96768768688270)) (lf 16980353243) (lf 3318163) (lf 9298239990318203011150)) (node (lf 12685107381) (lf 1925227) (lf 7895918111459421437968) (lf 765688905285681164)) (node (lf 99135754527527676485877768) (lf 9445854497302006923448) (lf 9297942725255005323292) (lf 891794094777745428))))) (node (node (node (node (node (lf 40134926082057) (lf 93468420816916) (lf 40134926082057) (lf 40134926082057)) (lf 119310502125705) (lf 140204713140459) (lf 9297978754052024352796)) (node (node (lf 50031738740763) (lf 115454224252964) (lf 50031738740763) (lf 50031738740763)) (lf 1744981) (lf 3408159) (lf 9298059825442386935848)) (node (node (lf 3288702993) (lf 15838576690) (lf 3288702993) (lf 3288702993)) (lf 1826911) (lf 3490145) (lf 9372026969911710318676)) (node (lf 12684992669) (lf 7181262891) (lf 9297915697060171284496) (lf 1044912086343401484))) (node (node (node (lf 1207006484530069517) (lf 115454224138262) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 42336231399437) (lf 139105067180253) (lf 9298122869240100470812)) (node (node (lf 270353) (lf 409638) (lf 270353) (lf 270353)) (lf 103367511432038939215052822) (lf 3244331) (lf 7895990184446622285868)) (node (node (lf 7718002739) (lf 134155988795496) (lf 7718002739) (lf 7718002739)) (lf 17114587295) (lf 3482023) (lf 1318948)) (node (lf 17114325151) (lf 1974385) (lf 5829873772398985314328) (lf 9395650572))) (node (node (node (lf 7674638256168252833928) (lf 1125993373518610454) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1695823) (lf 2105599) (lf 9297978755151535980574)) (node (node (lf 22542605918217) (lf 891806189405749290) (lf 22542605918217) (lf 22542605918217)) (lf 14564368585) (lf 3547567) (lf 9150512897748741242926)) (node (lf 12752191671) (lf 942183) (lf 3473789) (lf 74770146312200)) (node (lf 178125984563269) (lf 2007157) (lf 9298059816646293913624) (lf 765690004797308942))) (node (node (node (lf 116558702772373) (lf 1044950569250865174) (lf 116558702772373) (lf 116558702772373)) (lf 5436416017) (lf 3326221) (lf 9372026940224896368670)) (node (node (lf 59927477723179) (lf 1044942872669356082) (lf 59927477723179) (lf 59927477723179)) (lf 138003407790235) (lf 3359055) (lf 9372080996614564446262)) (node (lf 138001528610971) (lf 66528037642313) (lf 7895891089861657165840) (lf 639588114377064460)) (node (lf 1035945575865450695) (lf 140204444672231) (lf 9371657643955939688476) (lf 81366276554772)))) (node (node (node (node (lf 900812294652559497) (lf 9932521492) (lf 900812294652559497) (lf 900812294652559497)) (lf 128106595131529) (lf 1144052860663447738) (lf 7896107269240841109532)) (node (node (lf 1286173) (lf 13288128548) (lf 1286173) (lf 1286173)) (lf 102762974726248130400518164) (lf 3178789) (lf 9298086847040151207976)) (node (node (lf 11879702701) (lf 1108019656671526962) (lf 11879702701) (lf 11879702701)) (lf 8523604055) (lf 3195235) (lf 9372081028500401651824)) (node (lf 4228341791) (lf 1941613) (lf 7600959357463881646096) (lf 9395535884))) (node (node (node (lf 112711552868493) (lf 111055640772630) (lf 112711552868493) (lf 112711552868493)) (lf 59928551661581) (lf 115457138711704186634616894) (lf 9372080982320913285148)) (node (node (lf 1319057) (lf 13153894438) (lf 1319057) (lf 1319057)) (lf 135804653068499) (lf 3391797) (lf 7896134299634698403884)) (node (node (lf 64324987412517) (lf 9224480056511715786868) (lf 64324987412517) (lf 64324987412517)) (lf 761937) (lf 3277173) (lf 115457378631730)) (node (lf 1056825) (lf 132507057856721) (lf 6198817661073102192664) (lf 7748515293456293724172))) (node (node (node (lf 221207) (lf 127550328553494) (lf 221207) (lf 221207)) (lf 12322848423588720623630) (lf 3187075) (lf 8855337962174994251806)) (node (node (lf 89464347826477860678582280) (lf 1062942977795964970) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1794139) (lf 3293509) (lf 9371900848231422787630)) (node (lf 12416639145) (lf 1917158) (lf 3383707) (lf 9127116808)) (node (lf 13691846853) (lf 13724936103172250681428) (lf 7896161310237346398232) (lf 945833992576483342))) (node (node (node (lf 47830836387863) (lf 1108000964973576214) (lf 47830836387863) (lf 47830836387863)) (lf 14027432137) (lf 3440913) (lf 7822203205952626606120)) (node (node (lf 130303739125901) (lf 1107994367903711282) (lf 130303739125901) (lf 130303739125901)) (lf 6241869901) (lf 3424597) (lf 7896161336625625464904)) (node (lf 4094124077) (lf 136905372803303) (lf 7379400270195359711248) (lf 8707502790911056789516)) (node (lf 126458200178887) (lf 1144050661371723958) (lf 7822176177757792567324) (lf 891794094777614356)))) (node (node (node (node (lf 1663117) (lf 9003056024455457079316) (lf 1663117) (lf 1663117)) (lf 1663051) (lf 68727732084845) (lf 7822347314543632957468)) (node (node (lf 8117414157133615939732) (lf 15570108452) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 134704470319301) (lf 3162407) (lf 9298113868637915480104)) (node (node (lf 16174686381) (lf 127556503011396) (lf 16174686381) (lf 16174686381)) (lf 8523603999) (lf 3342691) (lf 81372517908500)) (node (lf 4228243487) (lf 68727060930637) (lf 9298059812248247402512) (lf 9395552268))) (node (node (node (lf 43433863553039) (lf 891806189405683734) (lf 43433863553039) (lf 43433863553039)) (lf 130306155323589) (lf 140204578889919) (lf 7895963155152276619294)) (node (node (lf 160532187676709) (lf 13556596774) (lf 160532187676709) (lf 160532187676709)) (lf 5973401685) (lf 3359035) (lf 9372080991117006307372)) (node (lf 103366442524820) (lf 106390194915959185433296928) (lf 3449251) (lf 2105394)) (node (lf 1564857) (lf 8255348851) (lf 6715371531134182948888) (lf 9076680866765797359628))) (node (node (node (lf 679963) (lf 945863679390810134) (lf 679963) (lf 679963)) (lf 8191291231262545068174) (lf 3482023) (lf 9371873817837565493278)) (node (node (lf 1342130966965354539) (lf 1125993373518676010) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 138003542139035) (lf 3293511) (lf 7822347328837284118582)) (node (lf 16711622825) (lf 7047274535) (lf 3506559) (lf 1044909887320375304)) (node (lf 47834058006599) (lf 138555110105268) (lf 9298122867041077215256) (lf 9529769998))) (node (node (node (lf 1253401) (lf 1126034055449444374) (lf 1253401) (lf 1253401)) (lf 1728595) (lf 3424537) (lf 7379517376979811090472)) (node (node (lf 26941189349415) (lf 1098989367538040882) (lf 26941189349415) (lf 26941189349415)) (lf 8389369885) (lf 3424599) (lf 9298122893429356281928)) (node (lf 4094009373) (lf 1117024664621465800) (lf 6198817656675055681552) (lf 666609712141336588)) (node (lf 57729259987013) (lf 136905775554777) (lf 7600842270470639566876) (lf 1125981278890541076)))) (node (node (node (node (lf 1663131) (lf 2550431766) (lf 1663131) (lf 1663131)) (lf 120410416455883) (lf 114852675792889672121417788) (lf 7896161312436369653788)) (node (node (lf 999903581619609754) (lf 891806189405683750) (lf 999903581619609754) (lf 999903581619609754)) (lf 8117540287063797563540) (lf 3326247) (lf 9371909852132142661672)) (node (node (lf 3959857203) (lf 115462277578826) (lf 3959857203) (lf 3959857203)) (lf 14967070879) (lf 3285391) (lf 2105366)) (node (lf 12819325103) (lf 139104396091627) (lf 9298122862643030704144) (lf 909804095509250060))) (node (node (node (lf 82209907429036952849072140) (lf 1062942977795899414) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 121509793800333) (lf 1153061708849987774) (lf 9297942726354516951070)) (node (node (lf 1324114369164197927) (lf 16509747238) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 5973385241) (lf 3408193) (lf 7822320302841473335342)) (node (lf 65424633258023) (lf 1810649) (lf 3375485) (lf 9002650693891923230728)) (node (lf 1515681) (lf 7986896947) (lf 7600959361861928157208) (lf 666610813532012558))) (node (node (node (lf 5704687637) (lf 945866977925742614) (lf 5704687637) (lf 5704687637)) (lf 5436465225) (lf 3326217) (lf 8855401012569777553438)) (node (node (lf 59926672416811) (lf 115460130095146) (lf 59926672416811) (lf 59926672416811)) (lf 138003676356763) (lf 3195211) (lf 9298113876334496874550)) (node (lf 67623924883483) (lf 16577798375) (lf 6420151563962208682000) (lf 127552476479496)) (node (lf 1468229559387799623) (lf 69826975031351) (lf 7600770212876601507868) (lf 9529868302))) (node (node (node (lf 972878685320454280) (lf 115459056353306) (lf 972878685320454280) (lf 972878685320454280)) (lf 12470512453668972429395) (lf 3473693) (lf 9371765736944066543656)) (node (node (lf 104465350082702) (lf 14093533234) (lf 104465350082702) (lf 104465350082702)) (lf 14832853149) (lf 3375457) (lf 8855401042256591503444)) (node (lf 12685107373) (lf 7315742795) (lf 9297870661063897497616) (lf 76969169567756)) (node (lf 114912455614661) (lf 9445854496202495295672) (lf 7379517370382741323804) (lf 9932423188))))))
set_option maxRecDepth 524288 in
private def p13168 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2fa28cc35b017d145607d80be8a2301343bc450f840607b2286c225126d1076215841d0a82148a285c12f016d0f8e49e80fb127e03521b5c3e306d602f21b6c0e9045a04e609c82cf043504e606b839d02b604e20b3c35306d9058e0b181670385033607280cc8a1301343fc45058a0a07aa066c0cd0165109608284c087e7109420943cf899612641ce439781d208b41ce436d87e60f3c1cb836c8a0b091c10c45038446073a280c059114d077e12681de82ef02840bb44ff86ae26ba27dc0a31311111e22384fa89fb028c4c544f98b6216ca23ec0a308f913de15f899a89b311144c9441f8886107a263c0a3130d02460518090885f11042174431888210c2021c0a7008500fe053803e875b11141d6407b814a01ea20ec4430839108622184208837110c20d43a9888a0ea2241c4c7090512ee28484d88917142424544678976119a22fc4bb08bd119627e846489d3149c27444ef8a6e13da262c53709dd12d629b84b48973150c25c44bd8a9e13e2253c51f0a5d126629a851c88c714d4231448f8a761462226c5390a590d2e28a834a866f141419b444b8a060cda224c501066d10fe27f83368137028404d4041814e010204ec0a1013909961328998887b0d7405f40ab888e265a054c44b12e1011e0578046812f02ac04b4045815e011204ac0ab012902660558098813f02a404f43b3889a0eca21dc387043510ae2228930810302b4040407d815a01f21ffc44b07fd10a6223843e87fb112c1fe43fb88960fea12dc44708790966223843a836b11242154187889210a20a0c18712ed04e620a841281cf06d419b850b0989037e12c80df12022224064835b0696143c29d8499017a050c42840df86b6037c47e8887019203944d640df86b6096c06f80e50c91037e1ad87230e4a0d2c2888535094e035406c80df01ce123c0a081390979123e1ad89a084b70d6c12d80e50696143c288850d0a7614d429c8499094e123c06b8731017202ca398c0e501f203dc4d780bd0e621ccc06280b702da12f602b81b502c212dc25e425b80a6208212cc35b027e096c02c82591249224e0da84c70989096e449805904b5224e1ad89b100b2224a4d8c0e50696144428685350a72129c24780d7023e02da4d7c0c90179096e09f835b04b30d2c28780510a76126405e80c9104d03fe12d833d04b103f607e81b901fd26b64ba80b2928b14341a5445388a60874167828505462512269c4df043913262698539099111ae23580be88db13f423649ab819602f24d4c037007215f24d3c1df09aa12924d2c0b712eb0d2c4ba848e92f325e40e549a3819202ca39bc4d703bd144e289834a8e3f1c7c02887369343256c05f45178a2e0d2a4cfc50f069526760fb81c69337028c030814d00f52666222810b06d20eb24cbc31d087d265613782fb06890eae22283aa932704141d4441f82f6107a27dc327034e10fc21e848d86be25aa238c33708e202720bbc09b05a613ec2464093814605dc012809293230a6c14144db84060dda23ac475098e136a239c5290a1211ca4c7c35f069d262617b8987131210824c6c205039d262e17b817b084202444c4c54909031424240445b88b61232278c15f01ad132626481ca88ef14dc23b44c1898206d2237c4770a6e11ba22cc45909e112ce2a784b2930f05ec0494471890a13fa22bc45708e113ee22d84fa92fb1484242c54f090911864be84ee889f13742278461005114ce29d8532930b083c0e74937869624dc10c452588ae1492250c45b094115062a18540927724ec06b4983839613444c0c495016d25fe25580bc899f13f4267497d8a6e151223cc45b08f125ee19b850508ae14941d44979869613244bac5390a19252e113894a88bb14e422e4939826202da192c447064a0d1235ec337085e153427f45bd85020ba22d8c037006a16c212bc26d063616f412b8345043e0b1c0e945bd85f20bec0e945b38b6600cc2de44bf897e06d2324c34b1272035212bc26d04ae0d1231ec649006e00d431e46498c9200cc35e467f92ea06d212bc20104ad142e22d850a8cd719fc0cc866a92ef02ac18280310131141e22c8507066d25d625e854d8a9e1532257c543095d25ce0da84af0a8612fa4b8c2cb07f925be1c483a492db044c0c080f4896314dc258438d871a0d3a4b5c389069d253e4a780d680ff02b403f49598696256405d447d82f611f2235c03b093614d423544b78a9e12da4b4c361112d10ce220843288fb110c17b81b5012612fc2a1847c898711141d581b50a4a149c261496785320a0a29ec5350a7913d62a784f492871484273c54f09cd146e29c851a89af13f426b445188a2250a4b2c0fb01b1258e05a84ab92ae125a22ac455095525861c3821d129e036224fc455093d11a629d846892bf09341bf895392a60d2a270c53509c1125622a849492bb039405b8957094513ae27e84ea92b70d2c4acc4990a76143a4abc539091d255629c8460926f24dc27049538a2a2546271821c9297086c4a581c6929f12a4271c4fd09c5114e271834b08a6145226fc4d509bd253610d81cb129713744a4c5390991251e11281ca8e431c7c0278720928b0d2c0ef850f09ab14ec26a4943894e035a4a0c34b1272036249fc535094d24f6288834a92770d2c49cc4a7126f14d42884935894a24ce29d84989263099408583690755) (ReplayFast.packedGroup 6 0xfca247c0e3016511fe23f805900a61c6223fc71b00a21cb223dc0a3014e02842b5800b0bb90bfe17f8098808f0454023426d83da09b40f743e586920f921c9c39307a111de0c0813688df0e242118412840b08140f6406b850e01aa231c36104060de222fc4ab01650f5e1fa83d688a310ec1c3894e889b024404d848508f5112e1fa837a80c725244ab81c900c602d20f5c20903d510b60868269075510ae2378040858f0b1c16081ec883b1f7c47a824d11d90bf617e81b484b30c74205825885870c64161441988be134203cc07900110b86170828485870b0c1fd43a5869a0e941d182710765104616283fc81030b340ac808080fb0b3403e42a58e3e0a920c6c71f0319059e38f816682c71c7c0b143fb8e3e265212bc71f04ad0d1638f834483871c7c0e143e5819a02da1f0c3d1130214c21e6c31703361af21d3c5e300da16b21cdc5db00de16a21cbc45708fd057e0af80d886db18dc34580350b0902ee1ae80ba86d705744a040e981d207921b3c227126d0d4e06480ba86a3038c49c41e5870e079410c43378a821122184c95109510bae08284d90a4214a4295854d1126141c20c8430835b14942aa418381c626b204ac0a7066e112c22b8477008206b403d4069812a02640c1806885b30be417542d58a8212fa169c05110610aa61728284839b08940e642a58302043c0e1429584a2250c1d5423f80a221aa11cc87f00aa23fa106c24d0431080633f843083d3140445c41e58a5e13920eec1430a31063614182810552059a0bac413081e068c0554139852a0a0a066c4510921022609c80cd06b624f42708089044a086c167835b0696133c0c64089811204e444680cd06b60d2c26b81750112223c41482a5009207743fc81f1053207420f1c2cf044610ea09cc0890271078649e834b09c2133c0e6c21b037f0b3c0c64175811203341ad8175044a14341a5899f048e133c4998533038e07c40f581e912d20a8c414814306d506361418287039505d604480cd02720d6c49e899f127e138424c8933111a1c9c3948175069a0db43c7818d037e073c0e881e9047e08e414882ad068906fe3948727040207fc0f281670509063612381e30a5905d61ad818d03d6080c1028829112e05d43a6418d848e086410e82cf0a0607841424177861605da0bac143135504e629c889481ef080c0e740cd8112220a056c2e50505022629c840101ca02b4066835b06a61004072822501ee124c24884cf09c624fc24c81c70396086410d80d701aa0e6c12f830905da04141d58521097a022416940f781ca089405b80b301ee12a425184cf09c6146c0e381cb04360e741cd82bd00be0bb41e6842b0512116429440f781ca035c05b811f114d037e0f88504819b089449e834b128a138424c84cf12ae086c1ce839b038e072c05b80b305da05d41e6841c816320c402487fe815b02c40568957128a02be1ad851e815b14e405880ad015e03941ee80cd06b624f4231893f09c2126406b80d5031a03ec07b81bf09fe039429380df0446086c1cd8139059e0e9c1a68283039a0a4414b837906ee07060ab83fa81bf26140e98299052e1d1449c8760819b14e405880af115e039428f82d5127a138414182cf0876088c0e940af81ca02bc49e893f01ae03540c6894512ae12642708463117203ec07b87e3037e00443dc40af86b20d6c45840ad8162039406f80cd06b624f44a28463127e138424c895701ae0354293818d01f603dc32481bf015e0b3c172843b0e42088c05641bf81ca08b40148027072e02cc10c839b014605ec13180c9018a130a057c0e506b624f449f80d702b625144ab899f0a660d2c26b8499037e088c1ce839b082a10441418299052e02bc142842d06b60a8c1f083e503ba04fc1b38902837f135c1ad828305320a5c0578285054607740f881ce815f204449c891a815b073c0e982c705320a5c16c820d02ce02b40e080af037e034c00642d985b2004439c89390e750b6639f89390e79033606f80b101ca033449e894509c2255c45a864905aa0a0c167843b12be08b43eb80110f2d0b5614c82970899059e16a82d9068903361ac8353116502c60b380b1069a0d441b081e5127a251449f84e10932255c09c85030c9102c60b380e50a72033424782a9016222bc2a7835b041224f40f5893f09c2091c06a821901f608b427fc7e100221eca058c3dd040607ac1238503043213744ab851b073a0e6c20a83a706f20ddc060815701620fec094829707b5123e48a88b904060d6c0f5893d048e138429640cd8a8625144ab899f126624f42708649019a123c07285270e921d7c0a184fe819b22ec066874f091f08140f582470a59113645e89390ffd059e072850f069a0d441b0893d133e251449f84e10932123c4ab844d02ce04e2287c0e503da1c8c28785b08e4707bc1238543127a138410e82cf050a037a2d8c2090a9f22bc3ad835b12ea149a0b3c0df0b6207a40f88649040a16cc2a7893905020a1c14c81668c93039445789a3122d16ce14b82808b63091c10e82cf0509059e0b388148a9f1d84066892681bf14e41c7840101be22e22a1c35b06a622ea29dc34b049a1cda29cc0590a6f014c429420f841e074229ac46709a114be22a80d48a5b140c10c4527818e02ca291c26b039d143e1b0850e8a3f0d6445a413981ca04e228ec0fb0286)) (q (ReplayFast.packedGroup 6 0x7c16787690f321e7c126821d09be07620f6c56b011f023c3bc413987561e6c0f881390f4607dc3ce836303d904e6255898f011e1de414d851b01960e7c09c408f80921dfa035c955129200a40e5808f00d510ae072830487db099c224434d8c02187c1ef8622837b10d40de83fc8233065c0e440d38232034a0ccc44103321302100c44104010c86186830f0d210566166815907f906463358195032219d20dac321036a1642190c0050006170218dc0c701921d4217cc53711fd066e0cd842e81a30fd41a684ab01a20dea0c2c3890a5d04e60c2813885070a1414182ad855a0a4c1a24043820e010a10ac98f069e0d8c10a42c78a6a072a136c0590ead07be1b182b1050a0a040f7826d06360be41638344860312e40b042c183a20912104c31b04d60d120e7c209041e26340f582c106020c840e7834484a7080c1b082b103ce08b4129828483b70d7c1f64089876a02220d3c3b5034d054612681da815305441f5837101510e760718304845f02f41a9812112c504760928121045d02f6064899f128a24cc4ab811d01790dae1e1836a823b047405a422f92fe02d2075c22f01d60e721acc05110510d261268452862f0f0c1dd892e847f016411f4295853602b2034c06900cd069e1ac834a812f069c04b427f861e152a021c093004a010a0a2c14b01720512067c265000a0da406741c9862e00e40e44105820a00e40cb850a84af098414a425184c204144a182508437064c18a809c836713ac271827f0692086a0d7c42d08e6095a04ac095035e06cc03dc42b00f515ae14d8280884305ec210433781460bdc19b841e87ff0dd405443d387a60ffa2b2c3f9068906ee0dd83b28ab31abc4d486a684c702841318035062a11c203fc159059a01fa2a7c273008d152e1ef842e80db152c03685b900ea16da036c06d00de19ea2a5c6370b5e01c43184149861a0522212c4450849113618880750899095e13482568a8706542174523817e24d418241bd837a0eca285c97d01391176063874083cb03940f2413188ba04b4098890488bb205c097880c8877038c3ca44318946255c2854257821a01020e9c29903a5094e18d82f90522094c1a282570a451016071850a87f7038c05b420b86460aca0e7c26b0416073a16cc28105b20a121d5c29703a506b60be81c2835306b40d441d3835a074a11dc1ad0475094e0d6825281e706b407942a5835a0a920c6c1ad0319059e0d6816682c706b40b143a7835a0fea12bc1ad04ad0c960d68324868b06b41a241c3835a070a023c02f008d0a7e0d6836305f20a7c158826d0a8607ba19ac2b105510cae1d38602819b038c066848e864f089c21d43098ce61a3c01c863886070c0c4b2422d84060742074c22d01f603a2182c38701a90c0e49a851485fb0c2406a41fd81f6117a0dac0070ac906c600f816a817703ec05d41ad8e3a014439a4187844e253209cc18705fa04e40da41a985820c0c1a2419d83ae07f20a4c1d704a1027e19a81b103520cac1d581ad086101960ce8148805b00b4032409986c20d3a04bc327013d0196182809880c7019404b400988ba031c031800883a7074c14043db87b60f54165815507f9074e0e981d085a3089c10d427584ea0e82068c11901a10b0e16883830809074e0e982c30505150e18d83448a6703ec468453186c20d8c47044bd888a12f21e6c441079914ae1ad852a8a3b0d6c28e42438a0e090a27dc44309f514661ae851889e30e14278420786c6081a0afc38502bd0416130810484130d8410442eb88860baa0bfc17f02d514be211840c8a5b108c4b7452b827e145228fc4230745146e1fa83d48a330d6c48e451387062432287c38510e90e96211846f081e0e94286c1b90155134e1c388d089330e1c46f445b8846134c237445188460f6a219c22701c6114220cc8750706218a1ecc8a306b6238a0fdc12909310726219809d08b61562065c3f507b101e60fd80cb0392106403c43ed87ea0fb2283c3bf078624b2269c40d094f0684214441182aa1042121c90b077a24320f6c2b103d908ee11d82428557039406a40df844a0dfc06f4255890613ca129c25504a60d1209ec3570279037e26784e301be071a103c2ab040e07b2250c24d09a6077a1aac355094104f609e80c9092e255c25344cd8192123a22fc0c908be0d4a250c4cd128911e623c854a819f033c250852a8a0b22840758790899b25244ce44a7825a02d224cc415073912461ae8355115904f609e89ae87c30efc1e1889a8487090c1a242d986360b621e8c0510fa10a8616082a0873b02dc1ce8499092103ce07980f1038508761c3821c87330c641594209841207b21cac0510f990e4e064812f016907361bf81cc872304bc1cc8391039613442668495094e0e4c05b4391872a0e441f043998a26145c4bc84a7092a0f441cc80b68a07014c3e444bd814e12f21e6c0a1079902261bf808889f705ec27d4501821a14021a9c35706a513f622184fc875309a41d444ab86be12aa14ec29d03a108661c38218883f0bdc20f44c785ee131a0f5c36103d501f60ac807c84b3068412c41c983f607220a3c1b9037a051a280c269007e11cc1d44105820a0eaa27fc1bd037604da270c31d04b513661b1821288430bdc21044c385620a121d4c10d075112f6086826912f5010e1cb804289570fd41bb43f385f6) (q (ReplayFast.packedGroup 6 0xb7c0bf40338bbe15c401985f6805b108c1ea8389005a0e7c2074063856e0442016c389069e023403180010226043c078842307aa0fdc1ee8389074211440c08155071e0f1c20083e706c60fac1f48185005a05f416b808b0412020c122813704ba016c0a387010dee1c3421682bd0799051e05084fd0be2183c30c86030c3e18942fd862902960af418a819305d50236031800101e2108c1ea83f707120e841c7840112d60f9c1b183e9030a00b40be82d7011a022c10482450cbe194c2f186630c9a198432c825d088a0c4c09cc2bd066d018e21183d5071205f41cf84510002060421183d502aa04dc02d80ad01060454089810f02020fdc1c483dd07420e3c1e38401030a01a416b82df01160d1410483a704ba051c0cd82b7027206b40d28063032a09fc2a885550a8213a40d586510c7e19542bf8037029106b615b80a1062201d408886d50cfa1b6435d86e30b1a075c019836904ad04e615b813900c6028418881110db21aec08c86e680c7018c2ed4139827206940ca827f061e0adc2a885530a8213bc15381ab0ca2075c32a41ab85e6106a0d2c66909fa179a09cc2b701420c440c98111013604e424282f5089a06ac21f419b83360c440d280750326026c244848b096a155c13f8699028a1b3a0d2c60109fa1b7a0cdc5e109fa1972088c44305e604420bec00102f303b40dc817e826b0cfc1a18244805b00b413782748237055423b41118892150420d4107814e0ae41f640cf86720bec22d40a980ea0412049c1a5054901de0a580b9019d01c61c48423022e058c0e18413081e10e421b82d700e20d0c1d783fc80e315941d940698712108c207818505f60c7c04682e8805b0b2c10940259062013c43c4015830a11bc21c81ac80030e2421183a307aa00041b7896a801b13e42b1855d0072157a005c32b073601d403885a6800314b4054818505f601a4104838908460e8c1388345063e25ac1ea845102aa0ff41d98111023600f408081b905ba0b7c18383e907d60d8c1ee840f02fa00341c783c7080205ac09b801500b600b417f824500ee01fc0e2829d000207c4012800b020e066c09c82f5051e13b4279854d090605e404986ab0d6e18ec35881350d51066e179828f08c2106a09cc61d0c5e17942fe8607026b06540e4400b868a0c1c200832d06660adc005841b0a7e151c2a4854d08ae120409c81350c52150c30141398afa066c2d0413581261564020402580b2107409c86170b3200943564107820e10b417a82f30bca01d43034107851e13b427984590a9a120c2a4841b020e04d40bc80930c5e150c30341798b4a150c2c641358d5601d431d41078d6a167c049862680d3108c1ea852d015206142288389081e01a400640d3853a04da034c17d04ee0e241d1827102aa04dc166833b05f6034c174823500d102a6296838908460e8c13883d508a2041c17d80a8820f14b41c48423074609c40aa846f02fa06840e183b1020e0eaa006c389001a0d3a083c33b0379034e16f808b068a0b3403340a9863a0d141fc83f7008714341d9400d8712108c1d183d506de0034209840f07ce0962006c42307aa0e241d1836f001a0a8c29682710502010c166815907ce061417d834505be08e2021c04308460f541c483a306de14b4138802d03720eca016c45102fa108c1ea838907460dbc2968155015200b40c240a985f60e940b5801500d1010e228842307aa05f402140638c8619043238035861a097c2218336801b14b41c48423074609c41ea845102aa003401a82fb00c60d1418e840f02fa04da031c52d0712108c1d1827107aa0fe40dd845108460f54006804382aa04da01ac155030a11bc0d0817d09fe070a016c3e707fa0cec22d400d8712108c1d183d508a2055409a800d056a00b40c2846f0342070c1d8839f07f900b6006832d06520ad4228813500b614b41c48423074609c41ea8155071e0f1c20082fb068a0c7418f8319005a1c0432c870308360d3c29f836f0a9a0ff41ee819a805b09c415a82fb068a0b7418c831f05be0824199832d02aa0f1c20082bd057e002c20d85450a8e1524262845709020a340e282450046131c0218063005a16ec2da85cb0ace00d4083803e8087183c1a783ff06ea1362005c1550dee1ad42eb83ff042a018c00580010c4e010c2cf400d88a204d402d852d0712108c1d1827107aa05541c783c708020884183833b05b6071414e824103e20ffc1ba83dd086a061406982df063e0c6417f834f042a0ecc05481010236003423d82c502f20a2c27684590a9a152420d866103361c320bcc6dd0e021c0c34986b3032a05e40a58200858b0cc4197842d0e020cdc30f42218a5a0e2421183a304e20f5420382fb068a0fe416682c507ee0a041a78259081e0e9411082e8885b0bd41798626874b022c0334259871209641d244078712108c1ea8185075711bc0d08429073f0f9c1a742db8a5a0e2421183a304e20f54228815506760b6c0c28439037a0ec40e142db867214b41c48423074609c41ea82df063a0b742078245069e0dbc1d981b9002a05aa141c28305b60d121bbc407069d07de0fb822d80aa014440e41f790a6013c43d41ed86c2080c1bb82c9045904e609c81d98f42014c3bf413983b204e43bf8049009e1de414a878c83b307b415182b10efe1e74024804f0ef21e344c88019003a) (ReplayFast.packedGroup 6 0x19401584510002018c010834f06e205540168039006a02641b2825d067a08c422d8061081600f401b870b0da61b8c332870f00ea0f7c08c40378216019c1d68529097601b401b81af0fae031c3ea40358dda1b64364859b00ee1bf2002c00308460f541c4834f06e20e841fc851b00ca00ac031802106ca00d437c85a30e161c1436982bd04be00140848037033a11d40204035884611441c483d502aa000c28d834f005a0dc404c83a107f20194015806300420d941c7806703a200d2033c5970b3e16342c581d7017222d201ac10b00ce14a425d852109ce098401a806d8d9a1b4436182b7000a067201ac261006e093c2808217006901a6209831d081d019e13083ac80c70e241b9834e805709ac10483250309008621183d500060fe428d838900420264105839903090086001842307aa0e240108371069d0086010842308a20e241ea81550006146c0168365074200041c783c708020184015825d04e6019c049806900c61a2c31b86830d261a7418a806c80c7018c18683110c65018e03780630d1e1a8434386730612075c128406f8cf218d4337868901521a52034c0a1014e15da033c02b04ba019c0018061084611441c483d502aa146c0168365074200041c783c70802103c01c808b032201bc190810f00d2110c03d83df0bd219dc09c867880f7051c34c406f8d161a7c34186930d3a1a6c04f831300db0af4088402b80060de4030802b00ce108c1c483a10a36019422883d502aa00b41b083f906ca00041c783c708020d14183831d05be103c0a080390322043c1228023005e11dc01e805b00da1a2c31b86710d361074028810480db01a427d85f507be17a2034c6a507be19f2015c42308a20e241ea81550006146c01683a10002083c14e854f0055019e001806108460e241d0851b00ca11441ea8155005a00040c2846f08b6068419e801501e60454122820f053a00ae040806d005501961c480ce80c3000c21183890742111c1408068805b01940ba402b88460e241d0800107aa11440aa838f080200b42078185011600e4015803d0fa100e60cf82a480570f1c015403580460912016c28108a2108c1ea81550002008400183f907120e840c0802d0386068421c841307e608ec018c2e9003a03d2016c4230006146c000802107120e840dc80f108520ce419e82c08043000c21183d507f20e241d08451000206041188233003e0d1416e818508de008421c816a805700341b682bb0069000e21183890742114400083d502aa0e3c1e3840100560ff40ac841107b60d0c15a802d0126019c018823505c2007c0a08039000600d4010896c80070504060800f000601bc0528007011a01ec0698095061a097c08880610b45025630d80970df90186052830d022218ac36982f500c200dc04a40d38c4a1c2c04bc4f708f2107a03dc59d0c421c1437f86fb04ce110c03d408d800e0da4136875c80df0304007808d04ce01bc2d585d10ba6173c2e4844500f70c3419b406f84ce029c03785d90baa034c2e6406f800a0da43ae80570e95000e0a08003011a17042e385c30b8a16fc05381028073045400d8044800702940a0810d012e000c37885910dde1ba437986bf0c96111417b803880070bd403080030b2a1bd437c86eb0d82193c2218039832e01bc1314003888a000c2c4858f0af209840cb80390b260294186806f08e1000e085814d000618f4134807a821b15bc308860b0c1e184c306810384d2034e1868062806b043401a85810d0e1a0c342868105ee034a01ac0350206099c2218421066e151c29283a90d360c3434640358b0a160c01a8586821b17b42f5856d0bde17c42f9830d04be029c08841038d2e1a7434786a105ea034e18684bc811b159c2ad85630ac200d42b44067884600ac1ed845107aa05640aa83fd07120e840468413043e00c622880010302108c1ea815501a604d40188067026d0236016842307aa11440aa802b07fa0cec253402d88a2108c1ea815500020e241d0802b07fa103c1ed808d02f200b2051c5ff07be1852016c45108460f540aa800107120e84015841107fa0cfc19d840f030a0f6c046802d0302070c0b280f4811b06142118389081e1144000818107aa0554173816301a603c409a408b81160502016c2350b7900ae228842307aa0554000838907420fdc046802d0302070c21b840f02ca00aa04ec2b7035614fc2a68485096613d421780a30206028403a809d02220a9c0a2824b0d95040e22185e70cce044c32b40a388861b6c30481130dc900ae0c0802b01e901de0868076807f06ac27d85470c3217ec2b985e30c1e115c01c810304ce00fa03ec18102aa070c0c483c7014601f432c87010dfe1b7430f80a108861084085814b02f60b52051c149029605f421786230d9e1c24383817b028a12d4051842482fb15442a98541096a05142fc841f0d99052637086450d72046436b407d830205540e18189078e01f402d80f5004600bc0a4860109f61b7a0a4c075029615ec2f0865d0cb6043423e410f82921a4c33c863500ea043a0a4c147085e15442ab8541091606ac34e867d0c720c2434780750435051e34f86a50d221a8c2fa82b70886044e1308336821f1a6431a866f02321a22046c23104660d1416e8435030900b600080ed0372108c1ea83f707120e84016823d046e0d1421a840f030a)))) (q (q (ReplayFast.packedGroup 6 0x1fc41ce84a90946119426784e312ae1fb4031c0e3044e0c9c05b80290396071c176812f0256024415e82550511010e00681f700a200743f54015803a07da006c7df002a07dc021800c80a720040248832808700ac0fe801300e100ae00e88d0801b003400a80a303ee23cc02988fd015a00ac00e88cc80570a1c48080fb013e02f4267894711ce0a5c14c8130802b1f7c015800d014607dc031801d12060d5c064838901fa134c299835308be256424e84970936036c2718957127e02d402188d101b2056c039890907960f2403e8413002a0cd40098096802b107407f866d0d8a1b1c0ab801480fb0b9447f407388de078c29640438a660d4c24d893f06ae134c064895900e6025406c815b008624241da80130f51010e1c4842308de14b428f840f04e2010a039c8cb11aa0b9415483b5019e234a031c02b03ee014c00e83570192134c299895906a6117c1dc849d01b609e413d827d0366088c296890880a70034029884e8057003405181f70fb623cc00e802a80730124405402b91920254009879e801b026405c80a3013a07dc01c81d5083a00743ef835d080214cc01588d1120e026c07281e5094a148c006822909aa11a40ef803b00e6018a015c8d10056241a01cc1f7003a1f7c05c8099014607dc29b803911da0cd447f40398a6601f403f8039000623fa01cc90701360394251845512ae149c069875500721d4a069c09b09520d840f58013048e037c074879a80ff232c46788d50006231403f883280fb23ac46388ef00fa212a04cc0b9013207da068c5030fb902663ef80990a6e12341ae88ff12160b94154801d0546033c26981df1212135c0d340cf88de001c0c240998712026447640bd92ba10aa05cc0a311e901f605c851c805703ec1ae807d005609ec4d340b9926a026a026c04d1015022e02587c080df1db409e876680070d84129820300de0a5c148808b000609c407b40ab81560ac41b182048157130c1588207053e0a02054c0510f05029e1af844a813f03ec24e84a9013d02961b1896a8147007c0fb40a180a220ea04fc3530056240203ec0e500f9027604181f6813703ec015409791fa1e843ee88cb012b038c0fe409385360002046c3bf027e00da031c19302ed003e0e78203001d00260fc800880670ac401984c2808b0394112837f00c60a1c0228983082a04a41eb408b88c6136c0f681c080df01bc0c64081844e078203fc1dd093e00e2007c35f07ea263c068837b036e053c0a9800f07de0f5c1bb825a807f00fc4c7840903b501f61c083e280f701444204077849a2582038c0e501c61e92001c293055a000c14182d903cd01be0ff81d080db0d844b5406984aa0242033c0510ef500e6272803880cb0e1c07d85230a2a0c0c235816f093a063c271821d04320c2c177809b02ee121c02c830080c7032c0fd851a80c31e5c1ad87ba80af256c21e404781920d5c07d8958808b0dfc4a38225079d00fe142835f006500f61c18928807313440e6403786b6256c28a403585620812019c3f503b60fc40d184e080630e141b5402f86ae02f2016c3bb072100ae1c082aa80470f041614021877e0c5a00ac2c907a5003e1f8832307dd00361c382fc8017142444a4005827e21ca001c16705090006000800308a2060421183d502aa045c0e1807107120d3c1b783b306820cf41a183fd086e0fa4207818502ca060414080f5002e0ba2001c42307aa0e24001851b07f2026400280690566108c228838907aa000c28d83a100ca0fe40028069068a08c4209840f015606e4000818104760a04018400588a2108c1ea8001000a016c08d40078646129a002c0030846146c1c48005000e0614191845a800f001421183d50712000c1fc851b01320e62002c42307aa11440aa800107120e84001851b00ca00e4017802d06ca0e3c1e38401000a001c12e833d0462116c205808b001600341a681ab0a8e14942de816302020eb4316860507be1892006c42307120e84001851b00ca0004017800704620cf422d8005071e0f1c006400b88460e241d083d500060fe428d806500560004017806108b602641c783c70016003627e80830b79002e48e803d12421f941268032800f108c1ea845102aa00041c483a100060fe428d8065005600e40178005069e00b41b8806300420e3c1e38401068a0c1c01a8015063a0b740458007041e003c122802301de03cc0788189001601f404e803e801713ec221800a800f000421183890742005404580030a3601941ea83f9068a0b7418e8035060e11440aa802b007200bc0028443069e00b41b8806300420e3c1e38401006e0a74122802301e613ec0c480070ec6002e1a681ab05e600fc2a385410146149413281070ae9001e1e384fb007a01fc00581b50fa200fc04e800d000e028a01bc00108460e241d080150116000c28d806507aa0fe41a28167005611440aa802f006a0014016806300420e3c1e38081006e002c409805709f90056211838907420f5400183f90a360194228815500020d141a78371030a005421c80f101da0b042288001030206c201bc7e908ba1f9a01ac447063e0612017c273022a011c0178045041e006c122400588a2108c1ea8155000200e41c480030a360d3c016837107420fe4032802b00c600841c78035006e0d141838004806f0e3c211838907420f5400183f90a36) (ReplayFast.packedGroup 6 0x3ec4b280750a2900361ae894512ae0034020803b86ba267c499893d127e0d2c271846d09ae03ec1f1824d0136054410689650a2a02ec1ce80e101ba00ec177830b03ea07cc0c5814b0e261c44073404186ba25144ab834b08ca1e9c014c05d004f0d744a28957127a24fc1a584e308ca038c0c18367044e009c01482d100d6149c05b80c30492010404282f102e60e5c048405d81c6089c014805d016d025e03d8003012d021e474809f008501d61c3899f08d2026c29d824d0076021c03a8013103502ae3d58769009e1e32023c051008d02a61c38227089e0b42052c227037e0c9a051c00301462242050c3871109022604483c30776239204fc1d300e1026e12689528133209c0028822812b001441b408b8a221e8203cc07911fd014e029874280fb038c3cf4031809600c402887f6807b00f447c803d0786248a038c53900e101e61e283c1121901ce486804b103101c6435805111fd01b6486838511a1011e2878840800f011c003406b81c6035a027c0fb02bd001e15482e5015a0e241508427000d00160168004808f0aa417280ce807b0ef41df88fa801b00344054033825e105c0754005800a00cc429804f003e21ea019c033000900de1c280948067007c1164005806600144314033800a014447a402b904a000c417400580e20014010c021000620a2010c00300e500160388021000a00ac01982b10ad600dc15885b30ad6011c14080ab050e1d644298079101d00de035884e80570014010807100660ac42b58359006e01b2002c0050fbe0014038851310a6090c015400587a201c40028357006e02641f0807c806f0d5c064811d00a2085c20c802e800b01c4002836112d200f40458036800b141c04d807100a2001204dc37d069d02661c1889880fb01440fb809b027e20aa01bc05103ee00bc438813f006e01f2010c1ef013e214c10b809f0832008404c409f8042014428987df00e200ae0fb890b028600dc015409d87860eec43b40998fa201c4002c09903ee001404dc99f1266145400e884081330d6c439409792120edc486408991a60edc46b402180420222023c047101102560ae80e312750236040876881170efc1e1892a811302241db83b51225022648783bd122101fe1df83bb118500ce1af8032807f00fc142407d803a20f203dc82900e70144445407185a6229a037c7c900921efa036c05100961fca035c0491019019609987170e2a25ca026c04d11e10186025806080c7038c113898280c301443f7405380921d1a021c043101d011e02488488087012442940398072213201ac05300a2012c3f54003800600b600c81f6801f0d744cf89411266048c05f400d8f3e0d4447b4007881a001c2094003800600b4006805900a2012c3e781d30f79000e016800d014602742008003006a010c02c80510096003a022c1f7003a01ea01ac02d001a07dc02c8051009600d40e9801d100d00d600e883a800700b400680a303ee00d4001806100b20114028804b047e0cd40e987f4808b0efc028804b001e0e1c023886703a61fca007c85f03a61fc2001c0fb014601640308003008a018c028886f014a003c434886d025e02f2031c003123d0116028804510bd018602c804b1232074c4084045870e023201ac02d001a07dc022806100ca0074031806d00d60d1c08e80c9063623744708531006901b61df806b80a2012c3f581d311ba1264017406391b2012c172896710050186016800d014607dc02c806100060d841c680a080c3007446c81d30096200a022c02d001a028c0fb805900a2012c03981d310bd00b6006802d00e201ac03680a3001a00b41ca809d03ee018402c8063077e0eec03e876b0eea1dcc14a876500de0d7c022896b0edd01f6071812702420f92031c05906ba012c031877080d700b4035800d00e301443e5406b83ee004c032806d014607dc006802d072a01c4028876700a20e1c071822700fa04a408f80d700d6128a03ec983050e02b43e74063870e145c1a58467092a133c271806280e3019403680a303ee00340168395011601c41df804b0f860cd43e24071870e012c3e18765066a02041ad87c480db00b40fb801d0fb1019602c800c805b00b4030c01303ed00b6006804b001a028c04e8071005a0184032838701f601443c380c906ae08ba032c0fb012a0e7402c80510952128c23284cf09c6255c031885880c302a404a805110c100b6038800d01460274200807d015200b4021c35d049a0144032838701f604940918940805b028c0fb800d008601c403e80a900b200b43d787ad05520a54158806d0f6a1edc04487b0805b00340fb80510f021e1415480ad052a0ac403682870f161e24030802c80fb01c407d800d013a07dc20080e300b2014403e8387060a129425484a308d224cc23284cf09c6255c295806300fe0934106843d043a00ec115813b02ed01fe42b82a910aa0ac442d407d801a0144051886280e300340fb8071003a01443be40718086003405181f700b201440388015001a07dc03e8835044e20ec0568295050e072c2688495107a0e4c421407d906a00340fb822700fa0d7441d82a9015a0a8c14384c903bd01f60fb88db10760aa40568295056201b4143884307b200b441f407180a2007441c4043801a010c028877680870034051809d00e2010a039c01d100901c607d805900a2)) (q (ReplayFast.packedGroup 5 0x22dc01188bd08620c12003c01300a223040ae80250946255c00788b705c61dec4c88006801f23040ae80250946255c00c87d700a201dc1678991117a10140074011916e0024028882500562174432835d002600343c1400f80261dea006c3c3006d002e0078008800f101445e40018042001c00f8000800f008445340018026019c45b804b00b2014440f8001117200440ea800b0712263c003807f001a00e445740018016005c45e80010ff60a5445540178022002c1dd812f002e089c01488ba800f002c1c48093131e001a000c001050e089c0e5803b09960b3c49f846f02b605a401e88a2802f124401380e3003a2272008c0171102002c45480591162007c056801d116e0a1c44f801100c6004c3c94011825e004404988bc8017010c04f80030082002a021c1e90083074c01080b080231ff409688a4801b1464006400980220022019c011006500fe0088348807b0044035403b8022061a007c011001d00e60088080805f0044017402d80221282014c01106a9009e00889a4804b004406c40238a0a039421d401b80220d7402b4011802a004400d800301420044051801b808e01b200bc00500e100464518387116e007c012400d815e22fa004c009000a0be2004c8ed010e01ec00683c7001200b4008801b002e0d7403a401b878e006c008c01103ee004c1ae802300b6009c1f1803b00f9009e3ed80270ed1008e1ae894512ae0d2c232804d011600ec0144011802207dc1ae802301c60762011c083128a255c49e853d127e0d2c23280b3016e035449d80c5018603e40b6803900b604cc23f84ad095e12c425b84bf03320584221872f00461caa01cc04d01160174032402d80f600240168039002e0d7449e893f0006007c02780aa8073006c016c35d010e01ec0048003005a00e43ef8349008223ea01cc35d00720f8c1a4807c807302343ed400983ee004c03d800300f2021c03d800d0012010c4c882e303ed00261e380390012016c4c882cf0f4e23d40718277129602a4219818703ea0bd40b8808500d20a22004c0090073000c03c4009901e000c01e8053018e002404780cd09ba00e40398403064d00f6047803d0926133c2718049014a213201ec0e30006123c26680b7018204a401e822700ba017c163403d807a23cc053803f07ae032c10882af0351003603d800d012e005c00d806e80eb076407183e301a101be1ae87a7009f038c1f187de80830d7449e893f009e004c43e400d83ee021c03d800d012e004c1ae893d127e000c02088fb0f3e038c1f184f10fb6006443e404180b600ec01387a6801b23d4043809700f600341ae899f126624f449f801100de) (q (ReplayFast.packedGroup 3 0x40098051000a1e0442a800309ca1344052801f10b9001e0008051002a0252000c04500a200044184003892a11541fd811f0079000600080fb06ba014400c807b00421f4c009800d0ecd0006000835d002a001c028804b0fce00d40018030800f00041ae80510042001c0078051013a002a007c019000a26442b582cf05c60a8c008802d0fa1001e00c800106ba014400a8007132215ac16782e305461f1c0168838800f000400c802100f6027c009835d00a20054044802f003604fc42387c7106a1df4421883d108a00cc4c7883f007e0e2c41c400180a2005403d882d00a2012c3f480150026001c00f8001052a) (ReplayFast.packedGroup 1 0xe20054001800100122342001c8a700030154028881d000a0004030800100a209dc04c81d3000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13168 : (runProg 6 (evenMask 217) (s13168,get4 s13168 0) p13168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h69 h75 h82 h83 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13168 := ⟨⟨⟨⟨⟨⟨Z141,(R Z7227 u89 89),Z141,Z141⟩,Z1846,Z3105,Z5131⟩,⟨⟨Z617,(R (R Z7492 u82 82) u83 83),Z617,Z617⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3456,Z5374⟩,⟨⟨Z1201,(R Z7718 u89 89),Z1201,Z1201⟩,(R u112 Z2385 112),Z3759,Z5841⟩,⟨(R u96 Z1556 96),(R u49 Z2688 49),Z4789,(R Z6923 u75 75)⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R (R Z7309 u75 75) u82 82) u89 89),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u69 Z1906 69),Z3184,Z5174⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7573 u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2188,Z3515,Z5413⟩,⟨⟨(R u9 Z1264 9),(R (R Z7813 u55 55) u119 119),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u112 Z2432 112),Z3826,(R (R Z6336 u55 55) u119 119)⟩,⟨(R u96 Z1602 96),(R Z2781 u114 114),Z4893,(R Z6985 u89 89)⟩⟩,⟨⟨⟨Z378,(R (R (R Z7339 u55 55) u75 75) u119 119),Z378,Z378⟩,Z1969,(R u48 (R u32 Z3274 32) 48),Z5248⟩,⟨⟨Z989,(R (R (R Z7629 u55 55) u83 83) u119 119),Z989,Z989⟩,(R u112 Z2269 112),Z3616,Z5547⟩,⟨Z1378,(R u112 Z2478 112),Z3874,(R Z6748 u75 75)⟩,⟨(R u96 Z1655 96),(R u49 Z2910 49),Z5014,Z7044⟩⟩,⟨⟨⟨Z472,(R Z7371 u75 75),Z472,Z472⟩,(R u48 Z2038 48),Z3372,Z5301⟩,⟨⟨Z1100,Z7676,Z1100,Z1100⟩,Z2338,Z3665,Z5692⟩,⟨Z1489,(R u113 Z2604 113),Z4741,(R (R Z6878 u55 55) u119 119)⟩,⟨Z1796,Z3020,Z5066,(R (R Z7133 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7238 u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1854,Z3145,Z5137⟩,⟨⟨(R u9 Z637 9),(R (R Z7517 u82 82) u89 89),(R u9 Z637 9),(R u9 Z637 9)⟩,Z2159,Z3463,Z5390⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2403 48),Z3763,Z5852⟩,⟨Z1572,(R u113 Z2712 113),Z4816,(R Z6927 u75 75)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R (R Z7316 u55 55) u75 75) u82 82) u119 119),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1932,Z3206,Z5182⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7588 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2217,Z3524,Z5429⟩,⟨⟨Z1307,(R (R Z7839 u55 55) u119 119),Z1307,Z1307⟩,(R u48 Z2457 48),Z3831,(R (R (R Z6388 u55 55) u82 82) u119 119)⟩,⟨(R u32 Z1630 32),(R Z2864 u55 55),Z4909,(R Z6990 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),(R (R Z7343 u75 75) u89 89),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,Z1978,(R u112 (R u96 Z3306 96) 112),Z5269⟩,⟨⟨Z993,(R Z7635 u89 89),Z993,Z993⟩,(R u112 Z2280 112),Z3632,Z5564⟩,⟨(R (R Z1411 u75 75) u83 83),(R u49 Z2499 49),Z3878,(R (R (R Z6775 u55 55) u75 75) u119 119)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z2950,Z5029,(R (R Z7057 u75 75) u89 89)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R Z7378 u75 75),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u48 Z2050 48),Z3384,Z5312⟩,⟨⟨Z1105,(R (R (R Z7693 u55 55) u89 89) u119 119),Z1105,Z1105⟩,Z2343,Z3684,Z5761⟩,⟨Z1512,Z2647,Z4749,(R Z6890 u89 89)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3033,Z5076,(R (R Z7175 u75 75) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z7261 u55 55) u119 119),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1863,(R Z3154 u121 121),Z5153⟩,⟨⟨Z694,(R (R (R Z7542 u55 55) u82 82) u119 119),Z694,Z694⟩,Z2164,Z3491,Z5396⟩,⟨⟨(R u96 Z1236 96),(R Z7731 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2408 48),Z3769,(R Z6057 u89 89)⟩,⟨(R u32 Z1577 32),Z2742,Z4861,(R Z6959 u83 83)⟩⟩,⟨⟨⟨Z293,(R (R (R (R Z7328 u55 55) u75 75) u83 83) u119 119),Z293,Z293⟩,Z1953,(R Z3235 u55 55),Z5196⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7598 u83 83),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2229,Z3566,Z5486⟩,⟨Z1327,(R u48 Z2463 48),Z3849,(R Z6509 u89 89)⟩,⟨(R u32 Z1639 32),Z2879,Z4923,Z6996⟩⟩,⟨⟨⟨(R u9 (R u1 Z420 1) 9),(R (R Z7348 u75 75) u89 89),(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,(R Z2002 u55 55),Z3322,Z5275⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R (R Z7639 u55 55) u89 89) u119 119),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2312,Z3641,Z5575⟩,⟨(R u96 Z1446 96),Z2575,Z3882,Z6823⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z2971 u50 50),Z5038,(R (R (R Z7064 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z522,(R Z7386 u75 75),Z522,Z522⟩,(R u112 Z2070 112),Z3395,Z5334⟩,⟨⟨Z1137,(R Z7705 u89 89),Z1137,Z1137⟩,(R u48 Z2352 48),Z3713,Z5770⟩,⟨(R u32 Z1522 32),Z2662,Z4760,(R (R Z6897 u55 55) u119 119)⟩,⟨Z1818,(R Z3049 u121 121),Z5082,(R Z7180 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z7289 u55 55) u119 119),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R (R Z1894 u5 5) u33 33),Z3168,Z5166⟩,⟨⟨Z721,(R (R (R Z7563 u55 55) u82 82) u119 119),Z721,Z721⟩,Z2171,Z3500,Z5402⟩,⟨⟨(R u96 Z1245 96),(R (R Z7778 u55 55) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2428 112),Z3794,(R (R Z6249 u75 75) u89 89)⟩,⟨(R u32 Z1581 32),Z2754,Z4876,(R Z6971 u89 89)⟩⟩,⟨⟨⟨Z320,(R Z7335 u75 75),Z320,Z320⟩,Z1963,Z3253,Z5206⟩,⟨⟨Z941,(R (R (R Z7614 u55 55) u83 83) u119 119),Z941,Z941⟩,(R u48 Z2247 48),Z3591,Z5525⟩,⟨Z1369,(R u112 Z2472 112),Z3866,Z6714⟩,⟨(R u96 Z1645 96),(R u49 Z2901 49),Z4946,(R (R Z7018 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),(R Z7356 u75 75),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,(R Z2026 u119 119),Z3337,Z5292⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z7653,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2333,Z3658,Z5685⟩,⟨(R u96 Z1458 96),(R u49 Z2589 49),Z3886,(R (R (R Z6835 u55 55) u89 89) u119 119)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z2996 u114 114) u121 121),Z5052,(R (R Z7114 u55 55) u119 119)⟩⟩,⟨⟨⟨Z567,(R (R (R Z7419 u55 55) u83 83) u119 119),Z567,Z567⟩,(R u9 Z2093 9),Z3439,Z5356⟩,⟨⟨Z1159,(R Z7710 u89 89),Z1159,Z1159⟩,(R u112 Z2375 112),Z3733,Z5784⟩,⟨(R u32 Z1534 32),(R Z2677 u114 114),Z4774,(R Z6906 u89 89)⟩,⟨Z1822,Z3092,Z5108,(R (R (R Z7211 u55 55) u82 82) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z7229,Z158,Z158⟩,Z1847,Z3124,Z5132⟩,⟨⟨Z618,(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),Z618,Z618⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3458,Z5376⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2386 112),Z3760,Z5842⟩,⟨(R u96 Z1557 96),(R u49 Z2698 49),Z4791,(R Z6924 u75 75)⟩⟩,⟨⟨⟨Z247,(R (R Z7311 u75 75) u82 82),Z247,Z247⟩,Z1924,Z3189,Z5177⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7574 u55 55) u83 83) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2189,Z3517,Z5414⟩,⟨⟨(R u9 Z1266 9),Z7817,(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u112 Z2433 112),Z3827,(R (R Z6357 u82 82) u89 89)⟩,⟨(R u96 Z1605 96),(R Z2782 u114 114),Z4899,(R Z6986 u89 89)⟩⟩,⟨⟨⟨Z379,(R Z7340 u75 75),Z379,Z379⟩,Z1970,(R u48 (R u32 Z3280 32) 48),Z5250⟩,⟨⟨Z990,(R Z7630 u83 83),Z990,Z990⟩,(R u112 Z2273 112),Z3617,Z5549⟩,⟨Z1380,(R u112 Z2481 112),Z3875,(R Z6753 u89 89)⟩,⟨(R u96 Z1658 96),(R u49 Z2911 49),Z5015,Z7046⟩⟩,⟨⟨⟨Z475,(R (R (R Z7373 u55 55) u75 75) u119 119),Z475,Z475⟩,(R u48 Z2039 48),Z3375,Z5302⟩,⟨⟨Z1101,(R (R Z7683 u55 55) u119 119),Z1101,Z1101⟩,Z2339,Z3668,Z5703⟩,⟨Z1502,(R u113 Z2615 113),Z4743,(R (R Z6879 u55 55) u119 119)⟩,⟨Z1797,Z3023,Z5067,(R (R Z7154 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z7240 u89 89),Z185,Z185⟩,Z1856,Z3147,Z5149⟩,⟨⟨Z654,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),Z654,Z654⟩,Z2160,Z3465,Z5391⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7728 u55 55) u89 89) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2405 48),Z3764,Z5858⟩,⟨(R u32 Z1573 32),(R u113 Z2713 113),Z4824,(R Z6929 u75 75)⟩⟩,⟨⟨⟨(R u69 Z283 69),(R (R Z7318 u75 75) u82 82),(R u69 Z283 69),(R u69 Z283 69)⟩,Z1933,Z3208,Z5188⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7590 u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2223,Z3525,Z5452⟩,⟨⟨Z1312,Z7842,Z1312,Z1312⟩,(R u48 Z2460 48),Z3832,(R Z6503 u89 89)⟩,⟨(R u32 Z1635 32),(R Z2865 u55 55),Z4914,(R Z6991 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z7344 u75 75) u89 89),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z1984,(R u112 (R u96 Z3309 96) 112),Z5270⟩,⟨⟨Z999,(R Z7636 u89 89),Z999,Z999⟩,(R u112 Z2285 112),Z3635,Z5565⟩,⟨(R u32 Z1418 32),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3879,Z6787⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z2956,Z5030,(R Z7058 u75 75)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R (R (R Z7379 u55 55) u75 75) u119 119),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u112 Z2058 112),Z3385,Z5328⟩,⟨⟨Z1114,(R Z7700 u89 89),Z1114,Z1114⟩,Z2345,Z3704,Z5764⟩,⟨(R Z1513 u89 89),Z2648,Z4751,Z6894⟩,⟨(R (R Z1814 u67 67) u97 97),Z3034,Z5078,(R Z7176 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z7274 u55 55) u119 119),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1865,(R Z3156 u121 121),Z5155⟩,⟨⟨Z697,(R Z7546 u82 82),Z697,Z697⟩,Z2167,Z3495,Z5397⟩,⟨⟨(R u96 Z1238 96),(R Z7732 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2409 48),Z3771,(R Z6059 u89 89)⟩,⟨(R u32 Z1578 32),Z2743,Z4862,(R Z6962 u83 83)⟩⟩,⟨⟨⟨Z308,(R (R Z7332 u75 75) u89 89),Z308,Z308⟩,Z1958,(R Z3236 u55 55),Z5200⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7599 u83 83),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R Z2240 u75 75),Z3572,Z5488⟩,⟨Z1330,(R u48 Z2465 48),Z3852,(R Z6511 u89 89)⟩,⟨(R u32 Z1640 32),(R Z2891 u119 119),Z4929,(R (R Z6997 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,Z2010,Z3326,Z5286⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z7640 u89 89),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,Z2318,Z3642,Z5582⟩,⟨(R u96 Z1450 96),(R u49 Z2577 49),Z3883,(R Z6829 u89 89)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z2984,Z5040,(R Z7067 u75 75)⟩⟩,⟨⟨⟨(R u9 Z528 9),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u9 Z528 9),(R u9 Z528 9)⟩,(R u112 Z2071 112),Z3397,Z5338⟩,⟨⟨Z1141,(R Z7706 u89 89),Z1141,Z1141⟩,(R u48 Z2360 48),Z3715,Z5772⟩,⟨(R u32 Z1531 32),Z2663,Z4762,Z6898⟩,⟨Z1819,Z3054,Z5086,(R Z7182 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z7296 u75 75) u89 89),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R (R Z1896 u5 5) u33 33),Z3179,Z5168⟩,⟨⟨Z747,(R Z7566 u82 82),Z747,Z747⟩,Z2172,Z3501,Z5404⟩,⟨⟨(R u96 Z1247 96),(R (R Z7791 u55 55) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2429 112),Z3810,(R Z6265 u75 75)⟩,⟨(R u32 Z1582 32),(R Z2757 u50 50),Z4881,(R Z6982 u89 89)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7336 u75 75),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1966,Z3260,Z5220⟩,⟨⟨(R (R Z959 u3 3) u17 17),(R (R (R Z7619 u55 55) u83 83) u119 119),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,(R u48 Z2249 48),Z3613,Z5530⟩,⟨Z1371,(R u112 Z2473 112),Z3868,Z6728⟩,⟨(R u96 Z1649 96),(R u49 Z2902 49),Z4960,(R (R Z7032 u55 55) u119 119)⟩⟩,⟨⟨⟨Z459,(R Z7360 u75 75),Z459,Z459⟩,(R Z2029 u119 119),Z3339,Z5294⟩,⟨⟨Z1095,(R (R Z7656 u55 55) u119 119),Z1095,Z1095⟩,Z2334,Z3660,Z5686⟩,⟨Z1466,(R u49 Z2590 49),Z4733,(R (R Z6844 u55 55) u119 119)⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z2997 u114 114) u121 121),Z5061,(R Z7120 u89 89)⟩⟩,⟨⟨⟨Z591,(R (R (R Z7440 u55 55) u89 89) u119 119),Z591,Z591⟩,(R u9 Z2099 9),Z3451,Z5357⟩,⟨⟨Z1160,(R Z7711 u89 89),Z1160,Z1160⟩,(R u112 Z2376 112),Z3741,Z5819⟩,⟨(R u32 Z1535 32),(R Z2678 u114 114),Z4777,(R (R Z6919 u75 75) u83 83)⟩,⟨Z1834,Z3101,Z5109,(R Z7217 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z7230,Z160,Z160⟩,Z1848,Z3126,Z5134⟩,⟨⟨(R u9 Z624 9),(R (R (R Z7508 u55 55) u82 82) u119 119),(R u9 Z624 9),(R u9 Z624 9)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3460,Z5378⟩,⟨⟨(R u32 Z1210 32),(R Z7720 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2389 112),Z3761,Z5848⟩,⟨(R u96 Z1558 96),(R u49 Z2699 49),Z4793,(R Z6925 u75 75)⟩⟩,⟨⟨⟨Z261,(R (R Z7312 u75 75) u82 82),Z261,Z261⟩,Z1930,Z3190,Z5179⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7579 u83 83) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2209,Z3519,Z5417⟩,⟨⟨(R u9 Z1270 9),Z7818,(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u112 Z2435 112),Z3829,(R (R Z6359 u82 82) u89 89)⟩,⟨(R u96 Z1607 96),(R Z2785 u114 114),Z4903,(R Z6987 u89 89)⟩⟩,⟨⟨⟨Z403,(R Z7341 u75 75),Z403,Z403⟩,Z1972,(R u48 (R u32 Z3284 32) 48),Z5251⟩,⟨⟨Z991,(R Z7633 u89 89),Z991,Z991⟩,(R u112 Z2274 112),Z3619,Z5559⟩,⟨Z1385,(R u112 Z2487 112),Z3876,(R (R Z6760 u55 55) u119 119)⟩,⟨Z1712,(R u49 Z2913 49),Z5017,Z7051⟩⟩,⟨⟨⟨Z497,(R Z7376 u75 75),Z497,Z497⟩,(R u48 Z2047 48),Z3378,Z5308⟩,⟨⟨Z1102,Z7686,Z1102,Z1102⟩,Z2340,Z3670,Z5704⟩,⟨Z1507,Z2628,Z4744,Z6884⟩,⟨Z1799,Z3025,Z5071,(R (R Z7168 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7242 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1857,(R Z3152 u121 121),Z5150⟩,⟨⟨Z660,(R (R (R Z7527 u55 55) u82 82) u119 119),Z660,Z660⟩,Z2161,Z3467,Z5393⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7729 u55 55) u89 89) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2406 48),Z3765,Z5862⟩,⟨(R u32 Z1574 32),(R u113 Z2725 113),Z4847,(R Z6935 u89 89)⟩⟩,⟨⟨⟨Z288,(R (R Z7320 u75 75) u83 83),Z288,Z288⟩,Z1934,Z3211,Z5189⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7591 u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2226,Z3563,Z5481⟩,⟨⟨Z1315,(R (R Z7851 u55 55) u119 119),Z1315,Z1315⟩,(R u48 Z2461 48),Z3842,(R Z6505 u89 89)⟩,⟨(R u32 Z1636 32),Z2866,Z4915,Z6992⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z7345 u75 75) u89 89),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z1990,(R u112 (R u96 Z3310 96) 112),Z5271⟩,⟨⟨Z1005,(R Z7637 u89 89),Z1005,Z1005⟩,(R u112 Z2287 112),Z3637,Z5570⟩,⟨(R u32 Z1430 32),(R u113 Z2511 113),Z3880,(R (R (R Z6802 u55 55) u82 82) u119 119)⟩,⟨Z1749,Z2965,Z5032,(R Z7060 u75 75)⟩⟩,⟨⟨⟨Z518,(R Z7380 u75 75),Z518,Z518⟩,(R u112 Z2061 112),Z3388,Z5332⟩,⟨⟨Z1125,(R (R (R Z7701 u55 55) u89 89) u119 119),Z1125,Z1125⟩,(R u48 Z2349 48),Z3707,Z5766⟩,⟨(R u32 Z1520 32),(R Z2649 u50 50),Z4752,Z6895⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z3046 u121 121),Z5080,(R Z7178 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z7279 u55 55) u119 119),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1869,Z3158,Z5156⟩,⟨⟨Z719,(R (R (R Z7548 u55 55) u82 82) u119 119),Z719,Z719⟩,Z2168,Z3496,Z5399⟩,⟨⟨(R u96 Z1241 96),(R (R Z7750 u55 55) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2410 48),Z3773,(R Z6189 u89 89)⟩,⟨(R u32 Z1579 32),Z2744,Z4864,(R Z6966 u83 83)⟩⟩,⟨⟨⟨Z309,(R Z7333 u75 75),Z309,Z309⟩,Z1960,Z3249,Z5201⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z7601 u55 55) u83 83) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2242,Z3575,Z5497⟩,⟨Z1352,(R u48 Z2469 48),Z3854,(R (R (R Z6518 u55 55) u89 89) u119 119)⟩,⟨(R u32 Z1642 32),(R u49 Z2895 49),Z4931,Z6998⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R Z7353 u75 75),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,Z2021,Z3328,Z5290⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7641 u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z2327,Z3644,Z5670⟩,⟨(R u96 Z1452 96),(R u49 Z2578 49),Z3884,(R Z6832 u89 89)⟩,⟨Z1765,(R (R Z2993 u114 114) u121 121),Z5043,(R (R (R Z7091 u55 55) u82 82) u119 119)⟩⟩,⟨⟨⟨Z531,(R (R (R Z7394 u55 55) u75 75) u119 119),Z531,Z531⟩,(R u112 Z2073 112),Z3399,Z5339⟩,⟨⟨(R Z1142 u82 82),(R (R (R Z7708 u55 55) u89 89) u119 119),(R Z1142 u82 82),(R Z1142 u82 82)⟩,(R u48 Z2361 48),Z3716,Z5775⟩,⟨(R u32 Z1532 32),Z2671,Z4764,Z6899⟩,⟨Z1820,Z3080,Z5087,(R Z7186 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R (R Z7303 u55 55) u75 75) u119 119),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R (R Z1897 u5 5) u33 33),Z3181,Z5170⟩,⟨⟨Z749,(R Z7568 u83 83),Z749,Z749⟩,Z2182,Z3505,Z5406⟩,⟨⟨(R u9 Z1257 9),(R (R Z7792 u55 55) u119 119),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u112 Z2430 112),Z3813,(R (R (R Z6278 u55 55) u75 75) u119 119)⟩,⟨(R u96 Z1599 96),(R Z2759 u50 50),Z4885,(R Z6983 u89 89)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z7337 u75 75),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1967,(R Z3261 u119 119),Z5225⟩,⟨⟨(R (R Z960 u3 3) u17 17),(R (R (R Z7627 u55 55) u83 83) u119 119),(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,(R u48 Z2253 48),Z3614,Z5543⟩,⟨Z1374,(R u112 Z2474 112),Z3869,Z6731⟩,⟨(R u96 Z1652 96),(R u49 Z2904 49),Z4971,(R Z7037 u75 75)⟩⟩,⟨⟨⟨(R u9 Z465 9),(R Z7362 u75 75),(R u9 Z465 9),(R u9 Z465 9)⟩,Z2030,Z3351,Z5296⟩,⟨⟨Z1096,Z7667,Z1096,Z1096⟩,Z2335,Z3661,Z5687⟩,⟨Z1484,(R u49 Z2591 49),Z4734,Z6863⟩,⟨(R (R Z1789 u3 3) u33 33),Z2999,Z5063,(R Z7121 u89 89)⟩⟩,⟨⟨⟨(R Z614 u75 75),(R (R Z7464 u55 55) u119 119),(R Z614 u75 75),(R Z614 u75 75)⟩,(R u9 Z2102 9),Z3452,Z5361⟩,⟨⟨(R (R Z1197 u83 83) u119 119),(R Z7712 u89 89),(R (R Z1197 u83 83) u119 119),(R (R Z1197 u83 83) u119 119)⟩,(R u112 Z2377 112),Z3756,Z5833⟩,⟨(R u96 Z1546 96),Z2681,Z4778,(R Z6920 u75 75)⟩,⟨Z1843,Z3103,Z5113,(R Z7218 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R (R Z7234 u55 55) u119 119),Z161,Z161⟩,Z1853,Z3133,Z5136⟩,⟨⟨Z634,(R (R Z7515 u82 82) u89 89),Z634,Z634⟩,Z2136,Z3462,Z5380⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2401,Z3762,Z5849⟩,⟨(R u96 Z1559 96),(R u49 Z2700 49),Z4797,(R Z6926 u75 75)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7313 u75 75) u82 82),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1931,Z3192,Z5181⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2214,Z3521,Z5425⟩,⟨⟨(R u9 Z1273 9),(R (R Z7837 u55 55) u119 119),(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u112 Z2437 112),Z3830,(R (R (R Z6386 u55 55) u82 82) u119 119)⟩,⟨(R u96 Z1608 96),Z2840,Z4904,(R (R (R Z6988 u55 55) u89 89) u119 119)⟩⟩,⟨⟨⟨Z405,(R Z7342 u75 75),Z405,Z405⟩,Z1977,(R u112 (R u96 Z3300 96) 112),Z5256⟩,⟨⟨Z992,(R Z7634 u89 89),Z992,Z992⟩,(R u112 Z2279 112),Z3620,Z5563⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R u49 Z2496 49),Z3877,(R (R Z6768 u75 75) u89 89)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z2946,Z5019,(R Z7056 u75 75)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R Z7377 u75 75),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u48 Z2048 48),Z3380,Z5309⟩,⟨⟨Z1104,(R Z7691 u89 89),Z1104,Z1104⟩,Z2341,Z3680,Z5707⟩,⟨Z1508,Z2645,Z4745,(R Z6885 u75 75)⟩,⟨(R Z1812 u97 97),Z3030,Z5072,(R (R Z7174 u75 75) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),(R (R (R Z7244 u55 55) u89 89) u119 119),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1860,(R Z3153 u121 121),Z5151⟩,⟨⟨Z671,(R (R (R Z7535 u55 55) u82 82) u119 119),Z671,Z671⟩,Z2162,Z3488,Z5395⟩,⟨⟨(R u96 Z1229 96),(R Z7730 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2407 48),Z3767,Z5871⟩,⟨(R u32 Z1575 32),Z2734,Z4860,(R (R (R Z6955 u55 55) u82 82) u119 119)⟩⟩,⟨⟨⟨Z289,(R (R Z7324 u75 75) u83 83),Z289,Z289⟩,Z1943,Z3234,Z5192⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7593 u55 55) u83 83) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2227,Z3564,Z5482⟩,⟨⟨Z1316,Z7852,Z1316,Z1316⟩,(R u48 Z2462 48),Z3847,(R Z6507 u89 89)⟩,⟨(R u32 Z1638 32),Z2878,Z4921,Z6994⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),(R (R Z7347 u75 75) u89 89),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R Z2001 u55 55),Z3318,Z5273⟩,⟨⟨Z1014,(R Z7638 u89 89),Z1014,Z1014⟩,Z2295,Z3639,Z5571⟩,⟨(R u96 Z1444 96),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z3881,(R (R (R Z6814 u55 55) u83 83) u119 119)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2967 u50 50),Z5036,(R Z7061 u75 75)⟩⟩,⟨⟨⟨Z519,(R Z7381 u75 75),Z519,Z519⟩,(R u112 Z2067 112),Z3394,Z5333⟩,⟨⟨Z1131,(R Z7703 u89 89),Z1131,Z1131⟩,(R u48 Z2350 48),Z3710,Z5768⟩,⟨(R u32 Z1521 32),Z2659,Z4758,Z6896⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z3047 u121 121),Z5081,(R Z7179 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z7280,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1871,Z3163,Z5165⟩,⟨⟨Z720,(R (R (R Z7553 u55 55) u82 82) u119 119),Z720,Z720⟩,Z2170,Z3498,Z5401⟩,⟨⟨(R u96 Z1242 96),(R (R Z7755 u55 55) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2411 48),Z3774,(R Z6191 u89 89)⟩,⟨(R u32 Z1580 32),Z2748,Z4866,(R (R (R Z6967 u55 55) u83 83) u119 119)⟩⟩,⟨⟨⟨Z310,(R Z7334 u75 75),Z310,Z310⟩,Z1962,Z3250,Z5202⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z7608 u55 55) u83 83) u119 119),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2243 48),Z3589,Z5508⟩,⟨(R (R Z1354 u82 82) u89 89),(R u48 Z2471 48),Z3861,(R (R (R Z6520 u55 55) u89 89) u119 119)⟩,⟨(R u96 Z1644 96),(R u49 Z2898 49),Z4940,Z6999⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z7355 u75 75),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,Z2025,Z3335,Z5291⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7642 u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2331,Z3649,Z5680⟩,⟨(R u96 Z1457 96),(R u49 Z2579 49),Z3885,(R Z6833 u89 89)⟩,⟨Z1770,(R (R Z2994 u114 114) u121 121),Z5045,(R (R (R Z7103 u55 55) u83 83) u119 119)⟩⟩,⟨⟨⟨Z565,(R Z7396 u75 75),Z565,Z565⟩,Z2083,Z3434,Z5353⟩,⟨⟨Z1149,(R Z7709 u89 89),Z1149,Z1149⟩,(R u48 Z2364 48),Z3719,Z5777⟩,⟨(R u32 Z1533 32),(R Z2675 u114 114),Z4768,(R Z6901 u75 75)⟩,⟨Z1821,Z3081,Z5107,(R Z7187 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R (R Z7307 u75 75) u82 82) u83 83),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1899,Z3182,Z5172⟩,⟨⟨(R Z773 u75 75),(R Z7569 u83 83),(R Z773 u75 75),(R Z773 u75 75)⟩,Z2184,Z3506,Z5407⟩,⟨⟨(R u9 Z1260 9),(R (R Z7799 u55 55) u119 119),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u112 Z2431 112),Z3823,(R (R (R Z6280 u55 55) u75 75) u119 119)⟩,⟨(R u96 Z1600 96),Z2762,Z4892,(R Z6984 u89 89)⟩⟩,⟨⟨⟨Z377,(R Z7338 u75 75),Z377,Z377⟩,Z1968,(R Z3262 u119 119),Z5233⟩,⟨⟨(R (R Z962 u3 3) u17 17),(R (R (R Z7628 u55 55) u83 83) u119 119),(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,(R u48 Z2255 48),Z3615,Z5544⟩,⟨Z1375,(R u112 Z2477 112),Z3873,Z6745⟩,⟨(R u96 Z1653 96),(R u49 Z2908 49),Z5013,(R Z7042 u89 89)⟩⟩,⟨⟨⟨(R u9 Z469 9),(R Z7370 u75 75),(R u9 Z469 9),(R u9 Z469 9)⟩,(R u48 Z2035 48),Z3359,Z5299⟩,⟨⟨Z1099,(R (R Z7669 u55 55) u119 119),Z1099,Z1099⟩,Z2337,Z3663,Z5691⟩,⟨Z1486,(R u113 Z2603 113),Z4737,(R (R Z6870 u55 55) u119 119)⟩,⟨(R (R Z1791 u3 3) u33 33),Z3018,Z5065,(R (R (R Z7124 u55 55) u89 89) u119 119)⟩⟩,⟨⟨⟨(R Z616 u75 75),(R (R Z7470 u55 55) u119 119),(R Z616 u75 75),(R Z616 u75 75)⟩,(R Z2104 u33 33),Z3455,Z5362⟩,⟨⟨(R (R Z1200 u83 83) u119 119),(R (R (R Z7714 u55 55) u89 89) u119 119),(R (R Z1200 u83 83) u119 119),(R (R Z1200 u83 83) u119 119)⟩,(R u112 Z2378 112),Z3758,Z5839⟩,⟨(R u96 Z1547 96),(R u49 Z2687 49),Z4782,(R (R Z6921 u75 75) u89 89)⟩,⟨Z1845,Z3104,Z5128,(R (R (R Z7223 u55 55) u83 83) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13168 ok13168)
