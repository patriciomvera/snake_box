import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s25602 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 6346391615862070296604) (lf 2113540) (lf 2113540)) (node (lf 103915460059301) (lf 891801246032773128) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948557) (lf 93468018163726) (lf 16174948557) (lf 16174948557)) (lf 69827377979451)) (node (node (lf 11745239183) (lf 8043564129339985739806) (lf 11745239183) (lf 11745239183)) (node (lf 65424633159703) (lf 1157533965952270358) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626341195803) (lf 1107975676206415908) (lf 67626341195803) (lf 67626341195803)) (lf 3244301)) (node (node (lf 119307280490633) (lf 8855220876281263800364) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325103) (lf 17248698450) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 16778215540) (lf 2105565) (lf 2105565)) (lf 3408193)) (node (node (lf 1319069) (lf 8043735281518988918842) (lf 1319069) (lf 1319069)) (node (lf 1044953874766045320) (lf 78074452492296) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 132507191861423) (lf 3473785))) (node (node (node (lf 1630351) (lf 8043537106642709839900) (lf 1630351) (lf 1630351)) (node (lf 1433647) (lf 1157507577001721868) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 115458653700116) (lf 1744981) (lf 1744981)) (lf 68727329366109)) (node (node (lf 79724190736521) (lf 9150422816960100646942) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 1157536165243994138) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 7453376409769309945894) (lf 138003407855771) (lf 138003407855771)) (lf 3473689)) (node (node (lf 119859250954395) (lf 9150404811357684154414) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564861) (lf 1157554859894734918) (lf 1564861) (lf 1564861)) (lf 136905372803241) (lf 3490121)) (node (node (lf 161631833489447) (lf 8855401035659521736776) (lf 161631833489447) (lf 161631833489447)) (node (lf 100344827939109294114947084) (lf 111059801817096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9445818464106941382832) (lf 3506559))) (node (node (node (lf 11342651529) (lf 7600896313666168111132) (lf 11342651529) (lf 11342651529)) (node (lf 8781505959783715651726) (lf 1157515273717448718) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151126) (lf 10067279894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204578889919)) (node (node (lf 117110136316053) (lf 9372080983420424912926) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911211163) (lf 1157540564095877158) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 115462009143366) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 8117414157133615939732) (lf 9371909855430677545006) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5704884297) (lf 1157552661676752978) (lf 5704884297) (lf 5704884297)) (lf 2056363) (lf 3539291)) (node (node (lf 128104447402149) (lf 9372081009808703979598) (lf 128104447402149) (lf 128104447402149)) (node (lf 43435743043599) (lf 8781559980984648679432) (lf 43435743043599) (lf 43435743043599)) (lf 2023543) (lf 8855220860888101011472))) (node (node (node (lf 112710479126669) (lf 9150566931048665137180) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 1071945231530573838) (lf 16174686381) (lf 16174686381)) (node (lf 8120901705) (lf 130852219371546) (lf 8120901705) (lf 8120901705)) (lf 3219847)) (node (node (lf 118208171548823) (lf 8043618178033072422952) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 1071950180607967274) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 130855977467986) (lf 17114587343) (lf 17114587343)) (lf 3326251)) (node (node (lf 87421577519247) (lf 9371864823832450269238) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570236615) (lf 1157560360137310318) (lf 117661570236615) (lf 117661570236615)) (lf 139104396091597) (lf 3285391)) (node (node (lf 163831125229611) (lf 141302814277665) (lf 163831125229611) (lf 163831125229611)) (node (lf 8781650092566125297806) (lf 115458116829196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139654554370230) (lf 8043483061248158040088)))) (node (node (node (node (lf 73733) (lf 6862900449926877265948) (lf 73733) (lf 73733)) (node (lf 130303739125901) (lf 1157540562082611208) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948497) (lf 127552879132686) (lf 16174948497) (lf 16174948497)) (lf 8523833403)) (node (node (lf 927837191354318991) (lf 6863008537417445982238) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 855785096552431766) (lf 1157552657650221078) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 104575551798932480008470554) (lf 7305676356389798494246) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3244303)) (node (node (lf 7969822190145161576584) (lf 8043618180232095678508) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292319) (lf 15973228654) (lf 12819292319) (lf 12819292319)) (lf 1777825) (lf 3522881)) (node (node (lf 29140078370853) (lf 9298140900131284402234) (lf 29140078370853) (lf 29140078370853)) (node (lf 181425459003467) (lf 82472499068936) (lf 181425459003467) (lf 181425459003467)) (lf 1144046262788145326) (lf 3219847))) (node (node (node (lf 891803995751956616) (lf 9297933718055750565916) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 34637770743823) (lf 765700456734605324) (lf 34637770743823) (lf 34637770743823)) (node (lf 7852499029) (lf 9933062164) (lf 7852499029) (lf 7852499029)) (lf 114852675792886373586534460)) (node (node (lf 6493974569610265067656) (lf 8043681222930297585694) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622761) (lf 1157562553523453978) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029609626) (lf 8781713119864653971494) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293467)) (node (node (lf 51129237069845) (lf 7600959373956556062766) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105535) (lf 1157560357452955718) (lf 2105535) (lf 2105535)) (lf 136355549880488) (lf 3293515)) (node (node (lf 12282306727) (lf 9372062992111659581512) (lf 12282306727) (lf 12282306727)) (node (lf 130306155323533) (lf 130851011411976) (lf 130306155323533) (lf 130306155323533)) (lf 958547) (lf 7600743184681767469072))) (node (node (node (lf 110511187435657) (lf 8855274910680699322396) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 1157518572252381198) (lf 3288719377) (lf 3288719377)) (node (lf 122609976631495) (lf 90170288537626) (lf 122609976631495) (lf 122609976631495)) (lf 9445881518900173848766)) (node (node (lf 116560313385109) (lf 7379481348182792060968) (lf 116560313385109) (lf 116560313385109)) (node (lf 1126004373065261226) (lf 1157555957258895398) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6376087631) (lf 13288505414) (lf 6376087631) (lf 6376087631)) (lf 3260711)) (node (node (lf 17044242358287) (lf 9372062977818008420398) (lf 17044242358287) (lf 17044242358287)) (node (lf 178126521434116) (lf 1157555961688080488) (lf 178126521434116) (lf 178126521434116)) (lf 68727060930637) (lf 3440993)) (node (node (lf 101716168319113) (lf 9372026971011221946454) (lf 101716168319113) (lf 101716168319113)) (node (lf 61029271330831) (lf 9076870015751124008968) (lf 61029271330831) (lf 61029271330831)) (lf 66528440148023) (lf 8043618164838932889616))) (node (node (node (lf 112160656195725) (lf 9372062967922403770396) (lf 112160656195725) (lf 112160656195725)) (node (lf 33538661720085) (lf 1107974028549603342) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885015) (lf 91270471270436) (lf 16711885015) (lf 16711885015)) (lf 3293443)) (node (node (lf 12282224791) (lf 9371846801737359360040) (lf 12282224791) (lf 12282224791)) (node (lf 12685058205) (lf 1157560355573907498) (lf 12685058205) (lf 12685058205)) (node (lf 778321) (lf 129757942218856) (lf 778321) (lf 778321)) (lf 3522861)) (node (node (lf 122606218076303) (lf 9371873831031705026614) (lf 122606218076303) (lf 122606218076303)) (node (lf 7047028807) (lf 141304022384756) (lf 7047028807) (lf 7047028807)) (lf 1135039063399170220) (lf 3408241)) (node (node (lf 102266259734699) (lf 725156514947497992) (lf 102266259734699) (lf 102266259734699)) (node (lf 5436465225) (lf 9396191244) (lf 5436465225) (lf 5436465225)) (lf 66528306077753) (lf 7600770210677578252312)))) (node (node (node (node (lf 172037) (lf 7822131141761518780444) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 1071945231127920648) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 135249460641806) (lf 6107619411) (lf 6107619411)) (lf 16846119099)) (node (node (lf 44531361898509) (lf 9371765731446508404766) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655833) (lf 88520753315862) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139091) (lf 111061815083046) (lf 138003542139091) (lf 138003542139091)) (lf 3440913)) (node (node (lf 50029859676187) (lf 8855364991469339918380) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 17248993398) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 3227973)) (node (node (lf 99517413531813) (lf 9372062984415078187066) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698520779) (lf 91268592222216) (lf 14698520779) (lf 14698520779)) (lf 111225898279995991999184944) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 8043564128240474112028) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221927) (lf 1157552656979132428) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311307530389) (lf 90170020102166) (lf 119311307530389) (lf 119311307530389)) (lf 2089087)) (node (node (lf 1220629) (lf 8043708244528061857822) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 90170758955044) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 127554758180906) (lf 6241869853) (lf 6241869853)) (lf 3473693)) (node (node (lf 85837127663781805736280076) (lf 7600977388355065577518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 1062960573539254346) (lf 2105533) (lf 2105533)) (lf 1958125) (lf 3359055)) (node (node (lf 22542605918217) (lf 9298276018015710412876) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697804) (lf 7453376393276635529224) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1666398940256174162) (lf 8043483056850111528976))) (node (node (node (lf 1155085) (lf 7600959364060951412764) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 891801246435426318) (lf 3288670225) (lf 3288670225)) (node (lf 135804116164759) (lf 93468823470106) (lf 135804116164759) (lf 135804116164759)) (lf 1056889)) (node (node (lf 30238650343447) (lf 9150368779262130241576) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004372998013082) (lf 11409825834) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376054815) (lf 127556905664586) (lf 6376054815) (lf 6376054815)) (lf 3457321)) (node (node (lf 52228882915343) (lf 7527172400960118521908) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757857351) (lf 1157562558757945448) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1639378441600868396) (lf 3539297)) (node (node (lf 8560118009301034123428) (lf 9372063002007264231514) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405666967751) (lf 666609718449569804) (lf 131405666967751) (lf 131405666967751)) (lf 140204444672215) (lf 9371846788543219826704))) (node (node (node (lf 1171471) (lf 7379454321087469649950) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 738678859507204116) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368537) (lf 111061680865316) (lf 14564368537) (lf 14564368537)) (lf 3416479)) (node (node (lf 13745439023113) (lf 8855401018067335692328) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341807) (lf 17248600134) (lf 4228341807) (lf 4228341807)) (node (lf 106390194915959185433296928) (lf 130857722298476) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424565)) (node (node (lf 8191210140627843104910) (lf 9371909859828724056118) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 7453115184498247565320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129856700463) (lf 3506545)) (node (node (lf 59926403964965) (lf 1157506477221642248) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448785) (lf 8707754992490189996044) (lf 5436448785) (lf 5436448785)) (lf 136905775456473) (lf 7600842268271616311320)))) (node (node (node (node (lf 1368201) (lf 9150296715071022415900) (lf 1368201) (lf 1368201)) (node (lf 6936768500368374268044) (lf 1107974028146950152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119861130461395) (lf 90169885884436) (lf 119861130461395) (lf 119861130461395)) (lf 68727732084829)) (node (node (lf 82208726765350394861289480) (lf 7822257243650597011486) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 1125988427595989014) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066907) (lf 130853024677926) (lf 122610245066907) (lf 122610245066907)) (lf 3277077)) (node (node (lf 1270064576834289691) (lf 9372080991117006307372) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1056831) (lf 909835987185123398) (lf 1056831) (lf 1056831)) (lf 66527500509225) (lf 3211591)) (node (node (lf 12080971941) (lf 8855365006862502707272) (lf 12080971941) (lf 12080971941)) (node (lf 5167996941) (lf 8560054936911655288840) (lf 5167996941) (lf 5167996941)) (lf 132507192107241) (lf 3359103))) (node (node (node (lf 9740205152083657170948) (lf 8043600157037493141532) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458746023) (lf 88520082227212) (lf 131404458746023) (lf 131404458746023)) (node (lf 1761367) (lf 111060741341206) (lf 1761367) (lf 1761367)) (lf 115457138711704186634747966)) (node (node (lf 46732801155093) (lf 9298140884738121613342) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450011) (lf 11141390374) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369885) (lf 135251339690026) (lf 8389369885) (lf 8389369885)) (lf 3408159)) (node (node (lf 103914386137229) (lf 9298086850338686091310) (lf 103914386137229) (lf 103914386137229)) (node (lf 1450145) (lf 111061479882826) (lf 1450145) (lf 1450145)) (lf 2056431) (lf 3359063)) (node (node (lf 89464347826477860678582280) (lf 9371909873022863589454) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 891787500795248648) (lf 1695823) (lf 1695823)) (lf 8389566517) (lf 6346436645261274316816))) (node (node (node (lf 42334217805837) (lf 8043708243428550230044) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 1044923633766301710) (lf 11879702697) (lf 11879702697)) (node (lf 5973401625) (lf 111061009776666) (lf 5973401625) (lf 5973401625)) (lf 2105593)) (node (node (lf 1252047979033067543) (lf 7896026211044618059816) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107765) (lf 909820594022334506) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 135253487173706) (lf 14967070927) (lf 14967070927)) (lf 3195179)) (node (node (lf 52231030431767) (lf 8043618185729653817398) (lf 52231030431767) (lf 52231030431767)) (node (lf 118211393167559) (lf 1157560360003092588) (lf 118211393167559) (lf 118211393167559)) (lf 16175177901) (lf 3309933)) (node (node (lf 8560118009301034107016) (lf 9372081032898448162936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131406606491847) (lf 8707610877302113878028) (lf 131406606491847) (lf 131406606491847)) (lf 139654621749462) (lf 9372080975723843518480))) (node (node (node (lf 43433863667727) (lf 8043555122140730982430) (lf 43433863667727) (lf 43433863667727)) (node (lf 101167217803412) (lf 141297177231380) (lf 101167217803412) (lf 101167217803412)) (node (lf 51133398212635) (lf 11006804004) (lf 51133398212635) (lf 51133398212635)) (lf 3547567)) (node (node (lf 84628054252200188107194376) (lf 9372062974519473537064) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 17248632906) (lf 4228243487) (lf 4228243487)) (node (lf 2105567) (lf 15972860014) (lf 2105567) (lf 2105567)) (lf 3473723)) (node (node (lf 270365) (lf 9372080996614564446262) (lf 270365) (lf 270365)) (node (lf 972891882211819656) (lf 630578722407284744) (lf 972891882211819656) (lf 972891882211819656)) (lf 16175194319) (lf 3375481)) (node (node (lf 90673421238059478307651596) (lf 765700456466169864) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448525) (lf 90169483231246) (lf 14027448525) (lf 14027448525)) (lf 1153058409375531192) (lf 9372026936926361485336))))) (node (node (node (node (node (lf 872488965) (lf 6420178592157042720796) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1157533965012746248) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432081) (lf 108861181181966) (lf 14027432081) (lf 14027432081)) (lf 8389615675)) (node (node (lf 13892722831) (lf 8855220868584682405918) (lf 13892722831) (lf 13892722831)) (node (lf 11437512784544570728470) (lf 909815645481811990) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 50033349713947) (lf 1125990074984333348) (lf 50033349713947) (lf 50033349713947)) (lf 3293453)) (node (node (lf 6789122479188201341064) (lf 9297942734051098345516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325087) (lf 15570575464) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 137455463252086) (lf 1810593) (lf 1810593)) (lf 3440961)) (node (node (lf 1319065) (lf 8043744288718243676218) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 7453124191697502322696) (lf 1663051) (lf 1663051)) (lf 17114718415) (lf 3506553))) (node (node (node (lf 1368215) (lf 6862963500321660567580) (lf 1368215) (lf 1368215)) (node (lf 26941189349391) (lf 725164211797442572) (lf 26941189349391) (lf 26941189349391)) (node (lf 7852433491) (lf 127553281785876) (lf 7852433491) (lf 7852433491)) (lf 68727329366077)) (node (node (lf 97316511015053) (lf 9297996769550045495326) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639145) (lf 1157552657918656538) (lf 12416639145) (lf 12416639145)) (node (lf 138003407790235) (lf 8781541983078813581350) (lf 138003407790235) (lf 138003407790235)) (lf 3490073)) (node (node (lf 119859250970779) (lf 9371765740242601426990) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564857) (lf 1071965573770756166) (lf 1564857) (lf 1564857)) (lf 132506789159081) (lf 3162443)) (node (node (lf 161631833538599) (lf 9150548940839411433544) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912724082829) (lf 115457848393736) (lf 114912724082829) (lf 114912724082829)) (lf 9445818463007429755056) (lf 3539327))) (node (node (node (lf 13490135177) (lf 7822257242551085383708) (lf 13490135177) (lf 13490135177)) (node (lf 8781505959783715618958) (lf 747686058359308302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038389123694614) (lf 135249997512726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140204310388927)) (node (node (lf 117110136348821) (lf 6420241649148895789096) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001528610971) (lf 1157552658723962918) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832803997) (lf 127556637229126) (lf 14832803997) (lf 14832803997)) (lf 3326245)) (node (node (lf 8117414157133615939724) (lf 9150666020136072118318) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5167980549) (lf 1157555960211685458) (lf 5167980549) (lf 5167980549)) (lf 1663147) (lf 3318163)) (node (node (lf 128105521160359) (lf 9372026969911710318676) (lf 128105521160359) (lf 128105521160359)) (node (lf 52232104534031) (lf 909801899304763400) (lf 52232104534031) (lf 52232104534031)) (lf 8523817079) (lf 7896026197850478526480))) (node (node (node (lf 112711552868493) (lf 9298140883638609985564) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 1157555955648282638) (lf 11879653521) (lf 11879653521)) (node (lf 5973286937) (lf 10335715354) (lf 5973286937) (lf 5973286937)) (lf 3227907)) (node (node (lf 12282175639) (lf 7527172394363048755240) (lf 12282175639) (lf 12282175639)) (node (lf 12685107373) (lf 1157555957527330858) (lf 12685107373) (lf 12685107373)) (node (lf 17114587295) (lf 14093811794) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 105014032031895) (lf 7896134305132256542774) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 1126030759531855982) (lf 1646665) (lf 1646665)) (lf 139104396091565) (lf 3309935)) (node (node (lf 102816082665643) (lf 141303082745889) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125265038) (lf 127552744914956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528440393833) (lf 6198817661073102192664)))) (node (node (node (node (lf 1409392645) (lf 7379409283991684235292) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1044923633363648520) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 129751902421006) (lf 1728595) (lf 1728595)) (lf 69827243499579)) (node (node (lf 1187857) (lf 7896026205547059920926) (lf 1187857) (lf 1187857)) (node (lf 1107989974287310998) (lf 1062938032812687382) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 104576584825608357357961242) (lf 7748398214159633039398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455)) (node (node (lf 7969822190145161560200) (lf 7527172396562072010796) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325175) (lf 17248927854) (lf 17114325175) (lf 17114325175)) (lf 2105553) (lf 3547567)) (node (node (lf 1315075283132653572) (lf 9371927876426256826426) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 181425459019851) (lf 84671522357256) (lf 181425459019851) (lf 181425459019851)) (lf 1974385) (lf 3375485))) (node (node (node (lf 1122313) (lf 6715398554930970476572) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 1157518572118163468) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327672045589) (lf 137448886583316) (lf 64327672045589) (lf 64327672045589)) (lf 1153060609606779068)) (node (node (lf 7674638256168252850316) (lf 9150485867354883948574) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 1157516374705487908) (lf 12416622745) (lf 12416622745)) (node (lf 6241869909) (lf 108863060230186) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 33537051025421) (lf 8855337970971087274030) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548473) (lf 945866983227408458) (lf 1548473) (lf 1548473)) (lf 131957033337000) (lf 3342667)) (node (node (lf 12282355879) (lf 9372081006510169096264) (lf 12282355879) (lf 12282355879)) (node (lf 130306960629901) (lf 9127755784) (lf 130306960629901) (lf 130306960629901)) (lf 1007735) (lf 5829873768000938803216))) (node (node (node (lf 110512261177481) (lf 9150422815860589019164) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 9529729038) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068499) (lf 738675009069023258) (lf 135804653068499) (lf 135804653068499)) (lf 2105473)) (node (node (lf 116560313417877) (lf 7600842277067709333544) (lf 116560313417877) (lf 116560313417877)) (node (lf 1126004373065261210) (lf 141298385190950) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604059) (lf 135253218738246) (lf 8523604059) (lf 8523604059)) (lf 3309863)) (node (node (lf 34636696870935) (lf 9372080992216517935150) (lf 34636696870935) (lf 34636696870935)) (node (lf 178126521466884) (lf 141302814376040) (lf 178126521466884) (lf 178126521466884)) (lf 68727060930605) (lf 3473761)) (node (node (lf 128105521160357) (lf 9372062999808240975958) (lf 128105521160357) (lf 128105521160357)) (node (lf 100948774286038799349235726) (lf 9224443968341068857352) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8523800663) (lf 7600959357463881646096))) (node (node (node (lf 112161729937549) (lf 6346436652957855711262) (lf 112161729937549) (lf 112161729937549)) (node (lf 64325524299813) (lf 1157560353694859278) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564384921) (lf 7748380198661611896868) (lf 14564384921) (lf 14564384921)) (lf 3318163)) (node (node (lf 14429708439) (lf 7896134297435675148328) (lf 14429708439) (lf 14429708439)) (node (lf 16980091061) (lf 13288128545) (lf 16980091061) (lf 16980091061)) (node (lf 761937) (lf 130857453863016) (lf 761937) (lf 761937)) (lf 3457327)) (node (node (lf 7010483411371519295630) (lf 9371900852629469298742) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4899528713) (lf 6272523563778688778248) (lf 4899528713) (lf 4899528713)) (lf 1957999) (lf 3441009)) (node (node (lf 1417261) (lf 1157502079175065608) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 135249326424076) (lf 7583965263) (lf 7583965263)) (lf 113643749955258445950812216) (lf 8043492068447412797464)))) (node (node (node (node (lf 303109) (lf 7895918118056491204636) (lf 303109) (lf 303109)) (node (lf 130304812884133) (lf 1157555955245629448) (lf 130304812884133) (lf 130304812884133)) (node (lf 1522266157846528083) (lf 137448483930126) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1144052860663316666)) (node (node (lf 26939175854089) (lf 7379535385880762466334) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639543) (lf 141297311449110) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439131) (lf 115459861659686) (lf 121510733439131) (lf 121510733439131)) (lf 3457297)) (node (node (lf 50031738724379) (lf 9371873825534146887724) (lf 50031738724379) (lf 50031738724379)) (node (lf 516157) (lf 16778215457) (lf 516157) (lf 516157)) (lf 66528037642313) (lf 3293509)) (node (node (lf 98967590600869) (lf 8855355999663247949896) (lf 98967590600869) (lf 98967590600869)) (node (lf 119860593524939) (lf 93467615510536) (lf 119860593524939) (lf 119860593524939)) (lf 111225898279995991998988336) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 6862999529118679597084) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015105904807) (lf 1157554856002420748) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510330785941) (lf 91269531746326) (lf 121510330785941) (lf 121510330785941)) (lf 69827243729007)) (node (node (lf 15944596496389) (lf 8043744273325080887326) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 1157560355171254308) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 129753781469226) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 85837127663781805736230924) (lf 7896125293534955274286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 1157554860163170378) (lf 1515697) (lf 1515697)) (lf 2056429) (lf 3457359)) (node (node (lf 57727112241189) (lf 9372062994310682837068) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 8560181037701221892104) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389599349) (lf 6862900443329807499280))) (node (node (node (lf 24740957921293) (lf 8043681221830785957916) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703081) (lf 1157533965415399438) (lf 7583703081) (lf 7583703081)) (node (lf 8191327264458147414166) (lf 765696606833295386) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056881)) (node (node (lf 47830836387863) (lf 9371729708147047514152) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 17248370730) (lf 4094124077) (lf 4094124077)) (node (lf 6375989279) (lf 129755928952906) (lf 6375989279) (lf 6375989279)) (lf 3506473)) (node (node (lf 52231030431771) (lf 9371846808334429126708) (lf 52231030431771) (lf 52231030431771)) (node (lf 179225630408775) (lf 1157555961956515948) (lf 179225630408775) (lf 179225630408775)) (lf 1639371844329504812) (lf 3309929)) (node (node (lf 8560081976655523119240) (lf 9298276037806919712880) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 122609439695047) (lf 9224038646573628030988) (lf 122609439695047) (lf 122609439695047)) (lf 140204444672183) (lf 7600977371862391160848))) (node (node (node (lf 25840603766799) (lf 7895963155152276619294) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996881045) (lf 10805739540) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885001) (lf 115459727441956) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 84626873552489231146975240) (lf 9150548923247225389096) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228341791) (lf 13556596769) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 15838642284) (lf 1827037) (lf 1827037)) (lf 3359031)) (node (node (lf 8191210140627843072142) (lf 9150666024534118629430) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035271) (lf 8559919828922833928200) (lf 128107132035271) (lf 128107132035271)) (lf 69826438094895) (lf 3539313)) (node (node (lf 59926403964941) (lf 1157507576733286408) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965257) (lf 8781541968785162420236) (lf 7583965257) (lf 7583965257)) (lf 136905775456441) (lf 9371765728147973521432)))) (node (node (node (node (lf 1630345) (lf 9297870667660967264284) (lf 1630345) (lf 1630345)) (node (lf 8707709976289488486564) (lf 1157560353292206088) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14363033811) (lf 93468420816916) (lf 14363033811) (lf 14363033811)) (lf 68727732084797)) (node (node (lf 82209907429036952849072140) (lf 7896044219945569435678) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 10805788698) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356763) (lf 11141021734) (lf 138003676356763) (lf 138003676356763)) (lf 3277079)) (node (node (lf 102265185861787) (lf 7600869301964008489006) (lf 102265185861787) (lf 102265185861787)) (node (lf 499761) (lf 1157536168196784198) (lf 499761) (lf 499761)) (lf 1621357445551554600) (lf 3227975)) (node (node (lf 12081004709) (lf 9150512912042392404040) (lf 12081004709) (lf 12081004709)) (node (lf 59928551710733) (lf 8707628889501600137224) (lf 59928551710733) (lf 59928551710733)) (lf 132506789224625) (lf 3383707))) (node (node (node (lf 10268844169) (lf 9371765730346996776988) (lf 10268844169) (lf 10268844169)) (node (lf 7010555477762724118670) (lf 141296640360460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426781003847) (lf 127553416003606) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186634616894)) (node (node (lf 10182981059645553156100) (lf 9371927861033094037534) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 67623924883483) (lf 17248337958) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832853205) (lf 137450362978346) (lf 14832853205) (lf 14832853205)) (lf 3490079)) (node (node (lf 121506572181645) (lf 9371873826633658515502) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105521) (lf 141300801110090) (lf 2105521) (lf 2105521)) (lf 1958091) (lf 3424599)) (node (node (lf 89464347826477860678565896) (lf 9150666037728258162766) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535523139655) (lf 9224263824355973709832) (lf 44535523139655) (lf 44535523139655)) (lf 68727597867093) (lf 7895963147455695224848))) (node (node (node (lf 9887797121270329483268) (lf 8043735265026314502172) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686383) (lf 1157552657113350158) (lf 16174686383) (lf 16174686383)) (node (lf 5973385289) (lf 115459056353306) (lf 5973385289) (lf 5973385289)) (lf 2105585)) (node (node (lf 1252047979033116695) (lf 8855256902879259574312) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094009373) (lf 1157536166317735978) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 137452510462026) (lf 17114587355) (lf 17114587355)) (lf 3244331)) (node (node (lf 86440483642843358226989070) (lf 8855337975369133785142) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 13893181639) (lf 1126029660020228204) (lf 13893181639) (lf 13893181639)) (lf 16980484301) (lf 3342701)) (node (node (lf 1400875) (lf 88519813898248) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 93467883945996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139654621749430) (lf 5829873772398985314328))) (node (node (node (lf 1216014783430656015) (lf 6862972508620426952734) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 103366241058964) (lf 1157516373765963798) (lf 103366241058964) (lf 103366241058964)) (node (lf 67626206978075) (lf 135250937036836) (lf 67626206978075) (lf 67626206978075)) (lf 3383707)) (node (node (lf 84122774184073) (lf 9372080988917983051816) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341871) (lf 14093533217) (lf 8523341871) (lf 8523341871)) (node (lf 1826977) (lf 135255903092846) (lf 1826977) (lf 1826977)) (lf 3506491)) (node (node (lf 270361) (lf 8043681238323460374586) (lf 270361) (lf 270361)) (node (lf 1044949476249747592) (lf 9076428662987640897544) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16175194287) (lf 3408249)) (node (node (lf 90673421238059478307602444) (lf 9127075848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948559) (lf 91268994875406) (lf 16174948559) (lf 16174948559)) (lf 2056315) (lf 9372062965723380514840))))) (node (node (node (node (node (lf 1409359877) (lf 6641539521041959993372) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 909815644542287880) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948553) (lf 111060204470286) (lf 16174948553) (lf 16174948553)) (lf 68727731871803)) (node (node (lf 13892837519) (lf 6862999530218191224862) (lf 13892837519) (lf 13892837519)) (node (lf 135802102669479) (lf 1157536164975558678) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694811) (lf 9224480012531250675748) (lf 67626072694811) (lf 67626072694811)) (lf 3326221)) (node (node (lf 7969714099905612644488) (lf 9371729710346070769708) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325179) (lf 17248878696) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 1071967769774112842) (lf 1777873) (lf 1777873)) (lf 3473729)) (node (node (lf 1319057) (lf 8855419042361449857082) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 9076437670186895654920) (lf 50033081294923) (lf 50033081294923)) (lf 17114718383) (lf 3539321))) (node (node (node (lf 1630359) (lf 7822194192156302082076) (lf 1630359) (lf 1630359)) (node (lf 25841409253391) (lf 747686058225090572) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933397) (lf 129752305074196) (lf 5704933397) (lf 5704933397)) (lf 114852675792889672658288700)) (node (node (lf 114908697059469) (lf 9371783745845017919518) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 88521021751322) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 8781559997477323096102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522841)) (node (node (lf 1286173) (lf 7896044228741662457902) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1157555959406379078) (lf 1564849) (lf 1564849)) (lf 136904835670185) (lf 3195211)) (node (node (lf 100617059377319) (lf 9298239987019668127816) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849485) (lf 127552476479496) (lf 121509793849485) (lf 121509793849485)) (lf 974965) (lf 5829855753602429288464))) (node (node (node (lf 13490266249) (lf 7896044218846057807900) (lf 13490266249) (lf 13490266249)) (node (lf 8781505959233624260750) (lf 1157516373229092878) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 137449020801046) (lf 119311441748167) (lf 119311441748167)) (lf 9445881521099733975230)) (node (node (lf 98966516727957) (lf 9150359772062875484200) (lf 98966516727957) (lf 98966516727957)) (node (lf 138001260044443) (lf 1157554857747251238) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832738461) (lf 129755660517446) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 8117414157133615890572) (lf 9298239972726016966702) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178126521466952) (lf 141301337981010) (lf 178126521466952) (lf 178126521466952)) (lf 1126030764565676202) (lf 3375457)) (node (node (lf 128104447402121) (lf 9372081013107238862932) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556239) (lf 9076842994153359736840) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511255) (lf 9150404794865009737744))) (node (node (node (lf 112711552966797) (lf 9371927859933582409756) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 88520216444942) (lf 16174686353) (lf 16174686353)) (node (lf 8120901657) (lf 135250265948186) (lf 8120901657) (lf 8120901657)) (lf 3260675)) (node (node (lf 14429659287) (lf 7600959370658021179432) (lf 14429659287) (lf 14429659287)) (node (lf 12685107357) (lf 93469293838378) (lf 12685107357) (lf 12685107357)) (node (lf 778333) (lf 135254024044626) (lf 778333) (lf 778333)) (lf 3457325)) (node (node (lf 122606218076311) (lf 8855364996966898057270) (lf 122606218076311) (lf 122606218076311)) (node (lf 5436416071) (lf 141303753916532) (lf 5436416071) (lf 5436416071)) (lf 132507057627309) (lf 3342703)) (node (node (lf 11745468587) (lf 17247928353) (lf 11745468587) (lf 11745468587)) (node (lf 8781650092016033906830) (lf 129751768203276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528440393817) (lf 6420178589958019465240)))) (node (node (node (node (lf 2483134469) (lf 7526983236581629083676) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 1157552656710696968) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 130851414065166) (lf 5839167571) (lf 5839167571)) (lf 8255135803)) (node (node (lf 9346855575561) (lf 8043600158137004769310) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 1157554856673509398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 8707628905994274553894) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375377)) (node (node (lf 1269787) (lf 9371846803936382615596) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 1319028) (lf 12819226783) (lf 12819226783)) (lf 1712289) (lf 3178821)) (node (node (lf 1315079681179164676) (lf 9298239979323086733370) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 120410416455883) (lf 90169080578056) (lf 120410416455883) (lf 120410416455883)) (lf 62129856946281) (lf 3391869))) (node (node (node (lf 13745036271621) (lf 6862972507520915324956) (lf 13745036271621) (lf 13745036271621)) (node (lf 61026049777679) (lf 10805673996) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433429) (lf 693636813771980822) (lf 7852433429) (lf 7852433429)) (lf 9445872513899808129212)) (node (node (lf 7674638256168252850312) (lf 9371846796239801221150) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 11007172644) (lf 16711622837) (lf 16711622837)) (node (lf 6241869901) (lf 111062083518506) (lf 6241869901) (lf 6241869901)) (lf 3391773)) (node (node (lf 51129237069837) (lf 9150485876150976970798) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548465) (lf 1044946175029739594) (lf 1548465) (lf 1548465)) (lf 136355079848104) (lf 3457357)) (node (node (lf 100067236446375) (lf 8855365009061525962828) (lf 100067236446375) (lf 100067236446375)) (node (lf 1062970472298815690) (lf 135249057988616) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 974931) (lf 6862891436130552741904))) (node (node (node (lf 110512261243017) (lf 9297996768450533867548) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 10805690382) (lf 3288702993) (lf 3288702993)) (node (lf 135804116164807) (lf 9224110711864247484442) (lf 135804116164807) (lf 135804116164807)) (lf 1056895)) (node (node (lf 954862087519273109) (lf 7895990182247599030312) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9224227824150619963546) (lf 1157560355305472038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087583) (lf 137452242026566) (lf 6376087583) (lf 6376087583)) (lf 3326247)) (node (node (lf 52228882915351) (lf 9371765743541136310324) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630279) (lf 1157560359734657128) (lf 1630279) (lf 1630279)) (lf 62129722466349) (lf 3490145)) (node (node (lf 128104447385737) (lf 9372081014206750490710) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 1125974681821544456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7986667575) (lf 8043681215233716191248))) (node (node (node (lf 112161730035853) (lf 6715371534432717832222) (lf 112161730035853) (lf 112161730035853)) (node (lf 64324987297813) (lf 1125988427059118094) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 93469494558756) (lf 14564368585) (lf 14564368585)) (lf 3326211)) (node (node (lf 963870386419859607) (lf 8855364989270316662824) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12684992669) (lf 13288874054) (lf 12684992669) (lf 12684992669)) (node (lf 1056857) (lf 15570206824) (lf 1056857) (lf 1056857)) (lf 3506479)) (node (node (lf 8191075032088930599054) (lf 8855401025763917086774) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259986953) (lf 76974940848136) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574799) (lf 3457393)) (node (node (lf 33538124898341) (lf 725157614459142152) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465169) (lf 137448349712396) (lf 5436465169) (lf 5436465169)) (lf 113643749955258445145505848) (lf 6715371531134182948888)))) (node (node (node (node (lf 1171593) (lf 8043492070646436053020) (lf 1171593) (lf 1171593)) (node (lf 130303739076749) (lf 88519813791752) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410953392339) (lf 945833994858676238) (lf 120410953392339) (lf 120410953392339)) (lf 2072701)) (node (node (lf 44531361898505) (lf 7527109338470707314718) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639465) (lf 1107974029086474262) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139035) (lf 127554489745446) (lf 138003542139035) (lf 138003542139035)) (lf 3490065)) (node (node (lf 50031738740763) (lf 9372026947921477763116) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 16778535034) (lf 516153) (lf 516153)) (lf 66528037642281) (lf 3342661)) (node (node (lf 98967590600869) (lf 9150503904843137646664) (lf 98967590600869) (lf 98967590600869)) (node (lf 1679437) (lf 7305676339897124077576) (lf 1679437) (lf 1679437)) (lf 111225898279995991730552880) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 8043591149838238384156) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218744414351) (lf 1071945231396356108) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960776315090) (lf 93468555034646) (lf 120960776315090) (lf 120960776315090)) (lf 69827243663423)) (node (node (lf 29139004497941) (lf 8855419026968287068190) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 765703206922960934) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369933) (lf 130853293113386) (lf 8389369933) (lf 8389369933)) (lf 3522845)) (node (node (lf 86322065875085) (lf 8855364992568851546158) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515681) (lf 1071967772794011722) (lf 1515681) (lf 1515681)) (lf 1941707) (lf 3342675)) (node (node (lf 57727112241161) (lf 9372081008709192351820) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 8707754990291166740488) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121131061) (lf 7379409277394614468624))) (node (node (node (lf 42333143965709) (lf 9371846795140289593372) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703057) (lf 909815644944941070) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061472918) (lf 9224137733462011756570) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105599)) (node (node (lf 47832447000599) (lf 7379517376979811090472) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 891806195512819754) (lf 4094124061) (lf 4094124061)) (node (lf 8523603999) (lf 130855440597066) (lf 8523603999) (lf 8523603999)) (lf 3522857)) (node (node (lf 34636696838159) (lf 9372026952319524274228) (lf 34636696838159) (lf 34636696838159)) (node (lf 179226167279687) (lf 129753177555052) (lf 179226167279687) (lf 179226167279687)) (lf 1639378441399271468) (lf 3178861)) (node (node (lf 8560118005452542083208) (lf 9372063014101892137072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 131405532717255) (lf 84671790792716) (lf 131405532717255) (lf 131405532717255)) (lf 136905775308983) (lf 9372026932528314974224))) (node (node (node (lf 43432789811215) (lf 8043537107742221467678) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524836) (lf 909815645347594260) (lf 103366442524836) (lf 103366442524836)) (node (lf 1794139) (lf 129753378816036) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 84628054252200188107210772) (lf 9298239969427482083368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341883) (lf 13557309514) (lf 8523341883) (lf 8523341883)) (node (lf 1827033) (lf 135255768875116) (lf 1827033) (lf 1827033)) (lf 3522871)) (node (node (lf 1318945) (lf 9372026953419035902006) (lf 1318945) (lf 1318945)) (node (lf 128106595147913) (lf 8707493781512778776584) (lf 128106595147913) (lf 128106595147913)) (lf 1648379043718479918) (lf 3473779)) (node (node (lf 59926403915789) (lf 1157515273314795528) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 82472901722126) (lf 5436416017) (lf 5436416017)) (lf 1153058410315055288) (lf 8043618169236979400728)))) (node (node (node (node (lf 1237135) (lf 9371657643955939688476) (lf 1237135) (lf 1237135)) (node (lf 8707709976289488486540) (lf 1125988426656464904) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14631469267) (lf 108861583835156) (lf 14631469267) (lf 14631469267)) (lf 68727732019293)) (node (node (lf 82209907429036952849072136) (lf 8043618172535514284062) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 17248239642) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855819) (lf 135251071254566) (lf 138003407855819) (lf 138003407855819)) (lf 3408153)) (node (node (lf 119857371906203) (lf 7600878309163263246382) (lf 119857371906203) (lf 119857371906203)) (node (lf 466993) (lf 1044943976006484038) (lf 466993) (lf 466993)) (lf 1621361843598065704) (lf 3293511)) (node (node (lf 1368103) (lf 9371873840927309676616) (lf 1368103) (lf 1368103)) (node (lf 7315529805) (lf 8781415865796572561416) (lf 7315529805) (lf 7315529805)) (lf 9445818464107210014896) (lf 3441023))) (node (node (node (lf 11342585993) (lf 7379535384781250838556) (lf 11342585993) (lf 11342585993)) (node (lf 8781505959783715651750) (lf 1157560353560641548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 129752439291926) (lf 47834326425623) (lf 47834326425623)) (lf 115457138711704186097745982)) (node (node (lf 99516339658901) (lf 9372026940224896368670) (lf 99516339658901) (lf 99516339658901)) (node (lf 11585104751533025091610) (lf 1157533967026012198) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853197) (lf 909820591002435626) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 121508719730829) (lf 8855401021365870575662) (lf 121508719730829) (lf 121508719730829)) (node (lf 2105505) (lf 1107996569813041226) (lf 2105505) (lf 2105505)) (lf 1958059) (lf 3539287)) (node (node (lf 97318121824421) (lf 9372026966613175435342) (lf 97318121824421) (lf 97318121824421)) (node (lf 52232104534087) (lf 8560199052099731406856) (lf 52232104534087) (lf 52232104534087)) (lf 68727597867061) (lf 7379481334988652527632))) (node (node (node (lf 9887797121271134789636) (lf 8043744272225569259548) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879686313) (lf 1062938032275816462) (lf 11879686313) (lf 11879686313)) (node (lf 8120901717) (lf 127553684439066) (lf 8120901717) (lf 8120901717)) (lf 3162371)) (node (node (lf 10671562903) (lf 9150404808059149271080) (lf 10671562903) (lf 10671562903)) (node (lf 8389107757) (lf 1157552658992398378) (lf 8389107757) (lf 8389107757)) (node (lf 14967070879) (lf 127557442535506) (lf 14967070879) (lf 14967070879)) (lf 3260715)) (node (node (lf 86441664234464075638292494) (lf 9150485880549023481910) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14430052551) (lf 1157562559026380908) (lf 14430052551) (lf 14430052551)) (lf 16980484269) (lf 3211631)) (node (node (lf 163830319906859) (lf 88520082333708) (lf 163830319906859) (lf 163830319906859)) (node (lf 8191291231262545068174) (lf 108861046964236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144050661371592886) (lf 6715317487938654404632))) (node (node (node (lf 1216014783430770703) (lf 7379481342685233922078) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 846777897163456660) (lf 765700457405693974) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232909905947) (lf 137449960325156) (lf 52232909905947) (lf 52232909905947)) (lf 3178761)) (node (node (lf 101715094462613) (lf 7527055302971760164908) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341855) (lf 14094180434) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 137454926381166) (lf 1810649) (lf 1810649)) (lf 3350935)) (node (node (lf 270353) (lf 8043699252721969889338) (lf 270353) (lf 270353)) (node (lf 1044953874296258696) (lf 9224002615577585745928) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 140203907735759) (lf 3424633)) (node (node (lf 97318390292645) (lf 10805641224) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448465) (lf 7748380186566983991310) (lf 14027448465) (lf 14027448465)) (lf 8523849851) (lf 9372080980121890029592))))) (node (node (node (node (node (lf 2483101701) (lf 6715326497336932417564) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 1157536164036034568) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399313) (lf 115458251046926) (lf 14027399313) (lf 14027399313)) (lf 8523833435)) (node (node (lf 13892968591) (lf 8043591150937750011934) (lf 13892968591) (lf 13892968591)) (node (lf 135802505322663) (lf 1044923634303172630) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626072629275) (lf 93469628776486) (lf 67626072629275) (lf 67626072629275)) (lf 3211535)) (node (node (lf 7969822190145161576596) (lf 9371765739143089799212) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292335) (lf 17248911468) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 8781713144053909782610) (lf 2105561) (lf 2105561)) (lf 3506497)) (node (node (lf 1351717) (lf 9150566947541339553850) (lf 1351717) (lf 1351717)) (node (lf 181424653697099) (lf 81372987424776) (lf 181424653697099) (lf 181424653697099)) (lf 140203773255855) (lf 3187075))) (node (node (node (lf 1630375) (lf 8043555121041219354652) (lf 1630375) (lf 1630375)) (node (lf 61026049810471) (lf 1157516373094875148) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852466261) (lf 130851816718356) (lf 7852466261) (lf 7852466261)) (lf 114852675792889672121417788)) (node (node (lf 114908697043081) (lf 7600959365160463040542) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622839) (lf 141297579884570) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 8781596026274342125606) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277083)) (node (node (lf 15944730714125) (lf 8043618181331607306286) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 141300532674630) (lf 1564833) (lf 1564833)) (lf 136355549880520) (lf 3244363)) (node (node (lf 11745435815) (lf 9372026963314640552008) (lf 11745435815) (lf 11745435815)) (node (lf 130305886871693) (lf 129751499767816) (lf 130305886871693) (lf 130305886871693)) (lf 1007733) (lf 6420151563962208682000))) (node (node (node (lf 92919001391241) (lf 8043618171436002656284) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719401) (lf 765700456868823054) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415315) (lf 1125982378402938902) (lf 135804250415315) (lf 135804250415315)) (lf 9445881521099197104318)) (node (node (lf 116558702772373) (lf 9297933724652820332584) (lf 116558702772373) (lf 116558702772373)) (node (lf 855787295844155546) (lf 1071947981584711718) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6376087639) (lf 130855172161606) (lf 6376087639) (lf 6376087639)) (lf 3211559)) (node (node (lf 1302559) (lf 9372026949020989390894) (lf 1302559) (lf 1302559)) (node (lf 178125984563204) (lf 1157554862176436328) (lf 178125984563204) (lf 178125984563204)) (lf 1941613) (lf 3408225)) (node (node (lf 97318121808009) (lf 9150666042126304673878) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197523471) (lf 9076861008551869251592) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511223) (lf 9371765723749927010320))) (node (node (node (lf 94568470151309) (lf 9372026939125384740892) (lf 94568470151309) (lf 94568470151309)) (node (lf 1482805) (lf 141296774578190) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 137449289236506) (lf 14564384981) (lf 14564384981)) (lf 3285391)) (node (node (lf 118209782161559) (lf 7896107275837910876200) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 141298653626410) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 137453047332946) (lf 778329) (lf 778329)) (lf 3506477)) (node (node (lf 105014032031887) (lf 9150512902146787754038) (lf 105014032031887) (lf 105014032031887)) (node (lf 5973286983) (lf 137449758998644) (lf 5973286983) (lf 5973286983)) (lf 139104127393965) (lf 3375473)) (node (node (lf 12550774955) (lf 10805583988) (lf 12550774955) (lf 12550774955)) (node (lf 5436465229) (lf 130851279847436) (lf 5436465229) (lf 5436465229)) (lf 66528440393785) (lf 6862900447727854010392)))) (node (node (node (node (lf 106501) (lf 7600770212876601507868) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 1157554855733985288) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 9530408974) (lf 6107603027) (lf 6107603027)) (lf 140204578660539)) (node (node (lf 26939175854093) (lf 9150404802561591132190) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655849) (lf 1157555956185153558) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439179) (lf 108862791794726) (lf 121510733439179) (lf 121510733439179)) (lf 3408145)) (node (node (lf 32437673631771) (lf 7600977387255553949740) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 2105460) (lf 17114325167) (lf 17114325167)) (lf 9445732885817342951584) (lf 3195205)) (node (node (lf 1315079681447600132) (lf 9372026955618059157562) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13893214411) (lf 6272640657369000624136) (lf 13893214411) (lf 13893214411)) (lf 111225898279995991999184976) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 7600842270470639566876) (lf 40133852209157) (lf 40133852209157)) (node (lf 91277957943850287122137102) (lf 891801246301208588) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400632852) (lf 9224065673668950442006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153060608667254972)) (node (node (lf 7674638256168252833928) (lf 8043699237328807100446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416524441) (lf 1157552658589745188) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 115460130095146) (lf 8389369947) (lf 8389369947)) (lf 3440925)) (node (node (lf 85837127663781805736280084) (lf 9371846805035894243374) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 1157552661139882058) (lf 1548449) (lf 1548449)) (lf 1117024664621220008) (lf 3490125)) (node (node (lf 1384489) (lf 9298086866831360507980) (lf 1384489) (lf 1384489)) (node (lf 990906280989769868) (lf 137448081276936) (lf 990906280989769868) (lf 990906280989769868)) (lf 1007699) (lf 7822122127965194256400))) (node (node (node (lf 900812294652559497) (lf 9371783744745506291740) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703085) (lf 9530515470) (lf 7583703085) (lf 7583703085)) (node (lf 118211661586583) (lf 91269800181786) (lf 118211661586583) (lf 118211661586583)) (lf 1056893)) (node (node (lf 1237015) (lf 8855220874082240544808) (lf 1237015) (lf 1237015)) (node (lf 1126003273486385306) (lf 1157562554328760358) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8523604055) (lf 115462277578826) (lf 8523604055) (lf 8523604055)) (lf 3424553)) (node (node (lf 34636696870927) (lf 8043618184630142189620) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834058006599) (lf 1126027460996972648) (lf 47834058006599) (lf 47834058006599)) (lf 68726792233005) (lf 3514795)) (node (node (lf 6789194545579406164104) (lf 9372026973210245202010) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858300615) (lf 81373255860236) (lf 114912858300615) (lf 114912858300615)) (lf 69826975031351) (lf 9150485859658302554128))) (node (node (node (lf 918828892453732493) (lf 6862945487022662680606) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93091568025198314593222676) (lf 1157562552718147598) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885013) (lf 108862657576996) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 1253401) (lf 9150512894450206359592) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 13288611910) (lf 4228341815) (lf 4228341815)) (node (lf 1056849) (lf 137454523727976) (lf 1056849) (lf 1056849)) (lf 3391797)) (node (node (lf 8191210140627843104918) (lf 9150548930943806783542) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047028745) (lf 7305541231908302716936) (lf 7047028745) (lf 7047028745)) (lf 69826572574767) (lf 3482023)) (node (node (lf 24741897609229) (lf 1157503178686709768) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 8560181039900245147660) (lf 7583965261) (lf 7583965261)) (lf 113643749955257345633878072) (lf 7379454317788934766616)))) (node (node (node (node (lf 1237129) (lf 8855148809891132719132) (lf 1237129) (lf 1237129)) (node (lf 130304812884109) (lf 141296371925000) (lf 130304812884109) (lf 130304812884109)) (node (lf 119861130461395) (lf 84672327663636) (lf 119861130461395) (lf 119861130461395)) (lf 68727732084845)) (node (node (lf 44533509398537) (lf 7600896314765679738910) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825639449) (lf 1157560354231730198) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 129753513033766) (lf 122610245066955) (lf 122610245066955)) (lf 3522833)) (node (node (lf 1270064576834273307) (lf 9372062976718496792620) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516145) (lf 17249026170) (lf 516145) (lf 516145)) (lf 62129453998121) (lf 3162439)) (node (node (lf 11544101029) (lf 9298077857433082495048) (lf 11544101029) (lf 11544101029)) (node (lf 7315497035) (lf 7453250292487068925960) (lf 7315497035) (lf 7315497035)) (lf 111225898279994892218925104) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 6863008536317934354460) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971407) (lf 1157555955514064908) (lf 131403384971407) (lf 131403384971407)) (node (lf 120960776315028) (lf 108861718052886) (lf 120960776315028) (lf 120960776315028)) (lf 115457138711704186634747998)) (node (node (lf 46731190542357) (lf 9150566932148176764958) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 1157518573862993958) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 11409457194) (lf 6241755165) (lf 6241755165)) (lf 3359007)) (node (node (lf 121506572230797) (lf 9150512897748741242926) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 1157555959674814538) (lf 2105529) (lf 2105529)) (lf 1941675) (lf 3424597)) (node (node (lf 57727112224777) (lf 9150548944137946316878) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472298815628) (lf 8781541966586139164680) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 8389566549) (lf 8043492064049366286352))) (node (node (node (lf 42334217707533) (lf 8043699236229295472668) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 1157536164438687758) (lf 11879702701) (lf 11879702701)) (node (lf 8120901719) (lf 108861986488346) (lf 8120901719) (lf 8120901719)) (lf 2105597)) (node (node (lf 47832447049751) (lf 7600878305864728363048) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 1157533967294447658) (lf 8389107771) (lf 8389107771)) (node (lf 14967070935) (lf 13556940874) (lf 14967070935) (lf 14967070935)) (lf 3162411)) (node (node (lf 52228882882575) (lf 9372062981116543303732) (lf 52228882882575) (lf 52228882882575)) (node (lf 179226167328839) (lf 141303082811500) (lf 179226167328839) (lf 179226167328839)) (lf 16175177933) (lf 3244397)) (node (node (lf 8560118009301034123400) (lf 9372081028500401651824) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113813078204559) (lf 90169349013516) (lf 113813078204559) (lf 113813078204559)) (lf 140204310192311) (lf 9372062961325334003728))) (node (node (node (lf 43433863553039) (lf 6862963501421172195358) (lf 43433863553039) (lf 43433863553039)) (node (lf 103366442524820) (lf 1157552657516003348) (lf 103366442524820) (lf 103366442524820)) (node (lf 51133398278219) (lf 130852890460196) (lf 51133398278219) (lf 51133398278219)) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 9372026945722454507560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 13557047370) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 137454792163436) (lf 1827025) (lf 1827025)) (lf 3359035)) (node (node (lf 270367) (lf 9372062982216054931510) (lf 270367) (lf 270367)) (node (lf 1044953874766045382) (lf 8781280757807751200776) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1648386740299874350) (lf 3252619)) (node (node (lf 90671650296583557193433100) (lf 1157516372826439688) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7583965201) (lf 84671925010446) (lf 7583965201) (lf 7583965201)) (lf 9445854497302006923448) (lf 9371846792941266337816)))) (node (node (node (node (lf 1368207) (lf 6862945485923151052828) (lf 1368207) (lf 1368207)) (node (lf 8707709976289488437388) (lf 725157614727577612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14631485651) (lf 111060607123476) (lf 14631485651) (lf 14631485651)) (lf 68727732019261)) (node (node (lf 82209907429036952849055752) (lf 8855274911780210950174) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 909815645750247450) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 137450094542886) (lf 120410684874907) (lf 120410684874907)) (lf 3424537)) (node (node (lf 981886983952629915) (lf 7896026214343152943150) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 1157552660871446598) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136905372803273) (lf 3342663)) (node (node (lf 161631296618535) (lf 9371900862525073948744) (lf 161631296618535) (lf 161631296618535)) (node (lf 7315496973) (lf 108860778528776) (lf 7315496973) (lf 7315496973)) (lf 9445818464107209818288) (lf 3473791))) (node (node (node (lf 13490069641) (lf 7527109337371195686940) (lf 13490069641) (lf 13490069641)) (node (lf 8781442908838841073806) (lf 1157507577135939598) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426780905495) (lf 130851950936086) (lf 65426780905495) (lf 65426780905495)) (lf 140204578889967)) (node (node (lf 117108525703317) (lf 9372062969021915398174) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001394393243) (lf 909818394999078950) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853149) (lf 111063962566726) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 6936696433977169445004) (lf 9150548926545760272430) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445588753034933305504) (lf 1157560357721391178) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2056395) (lf 3359067)) (node (node (lf 101716168335525) (lf 9372062995410194464846) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197556295) (lf 8707773004689676255240) (lf 61028197556295) (lf 61028197556295)) (lf 68727329169461) (lf 7600842263873569800208))) (node (node (node (lf 95118293082253) (lf 8855419025868775440412) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 1157554856136638478) (lf 11879686289) (lf 11879686289)) (node (lf 5973385241) (lf 129752707727386) (lf 5973385241) (lf 5973385241)) (lf 3195139)) (node (node (lf 100615985504407) (lf 9371765736944066543656) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 1157554858015686698) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 129756465823826) (lf 14967038111) (lf 14967038111)) (lf 3309867)) (node (node (lf 86441664369572614550765582) (lf 9371846809433940754486) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14430101703) (lf 141303217029230) (lf 14430101703) (lf 14430101703)) (lf 15906480301) (lf 3244399)) (node (node (lf 163831125213227) (lf 88520216551438) (lf 163831125213227) (lf 163831125213227)) (node (lf 8781587041621250719886) (lf 111060070252556) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136356019486902) (lf 6862891440528599253016))) (node (node (node (lf 10671497359) (lf 7600842271570151194654) (lf 10671497359) (lf 10671497359)) (node (lf 1499191) (lf 1157518572789252118) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 7453376408669798318116) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 101715094446217) (lf 7600842279266732589100) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325111) (lf 14093918290) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 16509747316) (lf 1810641) (lf 1810641)) (lf 3375425)) (node (node (lf 1319071) (lf 8043708259921224646714) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769480) (lf 6272532570977943535624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203907735727) (lf 3449251)) (node (node (lf 97318390292621) (lf 9127862280) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432137) (lf 8707610878401625505806) (lf 14027432137) (lf 14027432137)) (lf 69827377979483) (lf 6198817663272125448220))))))
set_option maxRecDepth 524288 in
private def p25602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d1c1ba865b12ea012c2c8876b0ce61b3c5908363084225a422b84650fe6013446f81bb002637261aa8dc786923716363871693c70a7414f88df009a1fca4b4cb05141e2d1c1ba86550cb625d402585910ed619cc3be869f13c619644bb865712f2192c28385010bde17b42de8dc5086e253407b80c10fe5164658286550cb625d4325850b0a0213e42cb859107de0fac1fb856b12c225a43e383b701420f8a025c25304aa237c02587c69b8b033c2e08b050caa141c27c8b4706ea2c8422a843f12e1370e28385011b8302c421b4dbf87ee027a6dec25507ee165a6ddc2d90c5136e616f84b90bde18a43bd8db78f1e1e326dac50b067a0cec03180ae9b67004c1a587150d86063a6d6c6c10e271d0c3894dab9ae625325b4c50b0a0e01141c046a58cf21a92582cb691b5a2c146d54daf86620cdc13b4dab96d2195432c89770cae25e44a685bd1b5e36aa5b4c5470caa19644bb865712f2192c0588b69030e2c144a6819b0b7a0b6414c855f04de258437884b50ce61e443144b0596d236bc29a86550cb225dc32d89750cae25e42858b0f0b7625ac6ca85690322237c294851516092da632a865916d136c619b833104e936be6d780b100a2151c32a865912ee196c4ba865712f2061c10a89070336093c16e81fb0dca19d43588b0f0b7625ac06080c30fe620ec0bd84b9026536be02885470caa19644bb865b12ea195c4bc864b0a0e14046d68187042a241c12782dd03f61b9421b867512d61e4c2dd84b30c5136b632a865912ee195c4bc8337066209f44a685bd161d2da629985db1b5a2d942d58b689b5b195432c89770cae25e419b83310b7a09d44a64dab8caa0cc4280833d028a20ec53c83371b521fcc05a8277129936a6283833d066e041c00b810a9a8b2b7c5a9822715891e1e32c86550bb119f63c3867c8d9b1b346a283549b4f0cec1948027004208ea6d2c33b0652008c00e823a9b4714842fc4da184ba06440e748299b420b5c16988289b43208c16e884c9b3f0ffc1bc4d819b0204ca6c4c4f91b11367619484f902e1366e278863b0f321d126ccc6ef04dd35ee32c8d7a8fcb01dc03a87e49b2f095c10e4d9589820eba2d1c65b0b45364e1c683dc8fd31fa403987f09b231c0418f4d8f8b1a15d2453c211033521f6453807700ea21f2453c8a700e624a26becd7d063d36360c881d89b171acc15e86770df536261ee8d878a760f8a6c2c6790ea1360e339877c9b0313c4356878f0e8d13163c786e282870604262806502851d3633b874d09e135fe1ad80288e5f1d3c3974d7d8dfe1e663cd87989af714942fc4d639ac61b926bcc25d05ce064410c4d778a7e0eb26bac1831ad6141c19f4d73832235c617382748207060c081416b82fe05aa55acab5156e0cfa6b7c271037e06626b6c0c51ada032a36ec6a70ec21b726b6c4711ad7060c08446878d0e1e243924d6980fa359c38d4d6185be35826b3c7770d11198638c86611acb1c941c346f78f361bda6b1c76f0d6115466ae85509ac3193c25c831f02661c046afc78f0d59357632985951ab70c7c3b6876f0e093566278873f0f361d126abc20300cd1ce63cd87388e631e6c3984d558dae1d563c3875495b72b6c1c44d539a561b640ee4d519a7e0d4a38ec7430e3934c6698838a8cc7198c0004d4f844a07824e3c19f031a1b1635e86c48dc3196c32c89c68cdf19bc3704d4d8dbe19ae00086698cd619a26a5c38b15b60782017c539005d281e50383529a9319bc3664d478d9a0d5c6a2c66f0e3d350e3c486869a83196c32c85270a520d8c0d78353033e34fe38e87430d9525ce32d86590a2e14644b949c78a2e14644e347278eee1c9a361c66f0d85348e0008d23031d34f611381dc9a7710e42ec4d39845a068a69bc36906a534d632c8655066e0ca42ec85db08a20a2205dc127001602ea35ec7870d7934ce1c48d3180021c9c697c7770cc534b601f80ac9a57344c0cf4d298b9e252268fc5c9137d346e009818a92071ca41c540d98cb6195c06c89028d931b241a34adb8dbe1ca63a1872881b70e5c1c4402f8cae1954299853f0a82347c3098b07005e140427c84a708ea196432a80db15c62b9c2d28ae90bb2199c21c8ad7077e0e2c550c357140f3474392470d87120d2c364c7230d8f1e1c38640db805e0674194833b047a036c585469b80220d2a333c6590caa11342ec40db88ea196432a822701b6198436387190eba199c2ed869b1a36196c32c83bf0346067c2bb857506ae06bc2c685cf0a522d3234dc0250caa19642ed8475044e036c33086c70cb619640d1819f035e14a469485a505022a4a333c22701b61984363827f0345036e36c872503ba0e2406cc65b0cae15342a78944805f140427c84a70cb219545508adb166e089c69585d90bb61144226843904fe2a1458d81a30d8e1b2436586610cce19ac32f869b0e3a000406c80db06aa05240178a57002a281a481c9030a92240268fc5411a3d34ae59f85a5167534a632d86590cae2d645b28b4d0b1a250c2d989449a37346c5934d2785020682692c0011a471af43c3865c9a430e5c1a54d1f86620ca41634d1d8f121c6236dc7770db5346e2d28b289a332c9c59d83bf16bd113e227841e9a2f068c68ac6d91a271e243634d11877e0d5a687ca8f044e29fa686cb010b522c3a685c22703c1342656e82271691) (q (ReplayFast.packedGroup 6 0x1043eb89a911f214bc03a851714b5255e27c833d065203740b740bd8cb2195405e89570b7e281e593850b0a0e281c0218378940f196c32c865513520dac1b48a171696010429749e58cb219540bc817b10d21fec05e89e50b7e255a35bc79b0d6d25d632a86590cb6275428584f907d60fdc4df87d701060f722a7ca07070d071632b865b0ad2224432c86550a6214dc29a81c50b7616fc4ab854f0cb6196419b8d730a51071628584f907b619542838b2716be2b9c59d8341077e26741bb8379038a2b2c1138d408a9f196432a850b0a0e0d041bb89a882b305641b789748a9b196c32b86550a9e15344eb4a0f8a3223da4dac397167d25de28a88e88fef142c28383810cb6196432a87f90ff625dc3fb49198cb2195c32a89d90b9227322a6c54d1231153e32d86550a9d26ce19d833706620ca400c80231ae925de289815912eb0dac58f496b8cb61964283850b06f214bc32a89a90ff623e401b815892d3196c32c852f0caa27543fc88f7134e146401b8a0c8a9f15242a7891492c3196c32c850b0a0e257e1bc8526929b36b40c641c58cb619640e28528920f005405546978cf21a5a46fc0311419224632a86591366195c4da85b3161d20ee32d8659038214a23f9c5b316951f1e1a3876b9b5a062a2c8c6ad0f1e1a722c7c6750ed9056650183691419028619d8337002a075a025c65b0cb2195c32a864b0a0e14044bc897512ee012c4af83f308c2144c44889690fe605ec14f80a1120e093c2a585970ed619cc34f8a8d02b2014432a89690fe6012c4af850b067a0cec0158033015e1f1a0acc6550cb625d4025895f07e619644bb85130cae25e405089070a96192c12785970eda19d43a587050ed619cc34f87690ce21b8c3568b0516ae16f44a682dd12d21fcc14f817b1122118419b833103f6061c13e80b1018603d40ac883a814319544b487f31122196c4ba865912ee012c4af8513160a195c4bc850b067a0cec19b833112d616f44a6859112c215245a3858f04fa087c06180a100d200ac01b80ad11be007c6d0458f8cb619640c8852e81432c1432a865b12ea195c4bc8549141e19644bb804b12be144c5a389690fe60a7c448846107e6192c19d83291b56165c2c7824b04a609542b5892311be1f1c0e280a1048536ae0bd85070a021dac339869f151b370407c45918caa19644bb89690fe60a7c0bd804b12be118432d897507e62a346d5805100ca018c41d87c704aa164434786910d2619c433986750d5a1a7c382874b02b203da6d5cb051b33142c28083b68dab19e436a496b8caa25a43f9865b12ea2c1432b89790a1614045ab854912c22a344b583b6951b19544b487f30096257c01580331b6a1f1a4b4c8910caa196c4ba865912ee012c4af851308c22c1432b89790c960cec1988a8d1b5636a405880c1017e253441d82d9053217bc4b4877b043e19c40c38d989b57224432a865912ee195c4bc8337066216f44a680c104ed2a3644886550cb625d432c8977160a195c4bc85070a02241c2a58b570b7a2534060843692e307340cb496b80a2195432d89750cb225dc025895f0a2611841f9864b053e17bc3be867312d205ec348883b00be1f1c12a809e92d3014432a865b12ea19644bb804b12be144c230865712f2192c6dc8dbf0a921f1c03189609123195c32a89790cb225dc4b585bb0cb625d4025895f0a262c142858501066e0d044b083b700a22d5c2a5890700c601943e3883b1b960a7414c8dab11bd012e025802b0a16141c1bc86550cb625d432b897912d225842a4804b00562c1427c833d06760cdc1988329004200941ae81731aea2a344b8889101a61fca4b4c04b005619542858507067a0cec19b8331065225a446f8d9f004200940568d750f8e00c43f94969960a25a45ab804b00562c1432a865912ee195c4bc850b0a0e140419e833b066e16ec2de896b129a367c21b80c3076e008401380ad1b42019a4b4c04b00562c1432a865912ee196c4ba865712f2142c2838501066e152c4b489071b6a1f1c1db838106f201440328511107637346df85bd129a009c6d04dcd8caa19644bb845706ba25c26dfc6570caa25e416f84b90cb625d41fb825502fa19644bb864b067a36fa6e5c6570caa25e416f84b90cb625d41fb825502fa19644bb864b067a16ec22e8dbf8bde1dec3be86710ce61ab434887490262026c278810d02a201c46ce889086eb009c0eb404b960a195432c89770cb625d432b897906760cdc02585110a2a237c1ba8a0f03b2152c4838191129a16f450b43758caa196c4ba865912ee012c28a804511bd056606786570caa25e432584f9067a0ca425c82df09e204c418f8159021a05bc448404b960a195432d89750cae25e4285850106ea152c2a4890712c225a402583b700a2018c03287c7107605f412a84b905be164434786710d5a278e6e1813292d3195432d89750cae25e42a589070cb225dc2838337053a0a7c14c89e311be1fcc4a68da1004635aa025c6550cb225dc4b5865712f216ec50b86550cb225dc4b5845d0cae25e42dd864b0bde1df433986910cb625d41ba854912c2152c4838b050a16140402583b70b23014403187c702fa36fa1bacb050caa19644bb865b12ea195c4bc864b141e2d1c1ba804b0b221dac339877d13c625a44b585bb08ba17ba4b4c6550cb225dc5828a0f13c6) (ReplayFast.packedGroup 6 0x195432d805f0cb2275432b89d70a0e140453c85bb00c310dc4e1405f8caa196432d89d5017e1fe414f846500a2195c4eb8337066202c4030831b05be0b6416e886712aa245409a814300be22443ea83f112a600ac0198031134e23dc5b48da1004e2582030c0b10caa196432d89d5017e1fe414f846500a2195c4eb864b067a02f427584b9096612d443389c3112204d4061806500c2255448a87d50b7a09341c28d9d117a05542f7851112a600cc01889a716d223da4a9c17b01f2027c42ac69f0efe1a420aac17b0efa1e0c33986770d221c0c351809b063e055407a43858cae195432d89d70cb2275406189550b7a1fe42838021002a367c4d38033142d02f632a86590cb6275405f87f9053e11943258953017a008400a801f070a144442a85ed0b8207144bb48558162195432c865b13aa02fc3fc829f08ca05ec028865713ae13e419e833706521dec3c186710cee1ab435183ef01ea219c09a816f117a0f9e068828900950e9e4e180c312a90e16285850706760cdc0eb837f12d1071632d86550a0e13e419b832908aa0a344e480d5009502f64a980b10caa196432d89d5017e1fe4232817b00a2192c28585070a0213e419e832902e622f44ab83a712ee034c4e4899f07ba114c22a89bd0b8202f40e28415139e0eb4448838507ce2ccc52b8d810a9a01d4433805f0fa9071605f86570caa196c4eb865913aa270c06385bb026a2a9c0a48a66817b02c432a86590cb6275405f87f9053e11940bd80510cae275c3258547038a02f4015885513850e9e32a865b09f2254c194833d02e622f405f87f9074e27240698976874f13e432a865b017e1fe4194833d02e622f44cf896b074e142c6c489ca90ab03e442a869d0b7a25d24e5c6570caa196c4eb833b065226f42a1853f0a7609044a3807914ce297c30b8a6e933f196c32a850b067a0cec1af801b06ba26f405689a70faa00cc03a89ee92d7195432d84f906520cf40b988bd017e1fe432c833b066e25dc06989c9133e0e4c4b5801b004e0d744b4852703ad267e28584f906be361a4bbc0b10caa196432d89d5017e1fe414f846502f6014432b89d7152603d42dd85bd0d3a270c4bac9550ce2030c35683ef10cd25ae32a865b09f20ca419e8173117a195c4eb865913aa141c2298415093e270c2dd8aa714ce052454949578caa196c27c8329067a05cc45e865713ae19644ea850b0a0e133426984d1139e26f44e4835f08a60f7420a849f138616ec553815114cd254e32a86590cb6142c2838017004a0de44d389178a4e0562474c6550cb6142c19d833d015a1f5428383f506f2269a05fc0510cae195432d89d70cb22754325850b067a0cec4748da90e82005c07180e5003a02fc05888bd009617744e480ad10ce05dc14982f708ae13442e487d509720b7c6b08d81012e286a37ac6570caa196c4eb865913aa16ec2de89c30182255233cc6790de91e6e1158ac88de71e6c379490d8b7a09dc4aa40bf8cae195432d89d70cb227546d480bf138616ec48648e986760cdc198832911d235d2486c6550cb2196c4ea80e301ca012c2ee89c90b922d92474c0510cb6195432b89d70cb22754283833d066e041c058804100861d0401d801511ee14bc35a88bd0faa0a744f08a8914b609440aa81491ac22a8c09a886691bf2c9c549865b0caa141c27c8b4508a622b621e89c890ab0a7c2f580f90f061fde3a786a28fa3094c1b48d091585094e55e8ad7044e2c920e2c65b0cb2142c28383790a4e141c2858379017a02c432d86590caa0cf419d8159134e26a44cf890d13c22d2c2de89530186030442a87f7053e237c4748253038a1f4405780ad00a2358403f8081115a0be449748df82b20cec19b88de921b141c32a850b06f2056432c89a906760cdc35a88df83b2195405e85070a160de44cf8659135213e4298853507b6267446f89530b7a346246fc1870caa196c4d380b10cae142c28080c3032221542b4890d02f212e416f83af049e01440fd8d6307dd22fe58f8b2f077e2d22434c01f04790fbe16f813287cf196c32a83ef07ce26f23fdc5bd1b7502f605e85bb161d1f5e29380450a511ad632d86550d6a144c50746b58cb619544bb89a68ceb0cec19b8d8c838b145446f40bd838a12cc210865b0cb21954285850713aa279405e87fb08be031c33a86b500a20e9c0328061026a245c3eb824f10d2005400f837912d6149c05048698cb21954325850b09f20cf46ce83dd117e26fc269807509e2026c22d874a8d6b142c2808535075d1a4e35b87448ceb195432c865b13aa142c19e833b07d60fdc4ba89bf0fae0e9c04180aa891313c41c6c69f0efe1d2205ec9e50cb219540e284b3016202f443482df071a281a22dc6750d250e3632c865510d2196c4ea864b0a16141c19d833706620ca43a088bf071a0de46ba89a901ca116c1f989cb09a2360402886b509110e3632a86590e8222fc434850b09f2005454689bf07ba0e341d3811d09111d0628384f9067a0cdc19480dd1ad600540b946b58a1614041d786590caa051c565811d071a26fa244c50b0a020ebc1c186590caa255c45f8acb137e0e344e88111099a04bc21186b5091219e43a04acb8cb219542858507067a0cec19b833106522a341bc80af1aea26a43eb80e5003a01d44e5834f14a52a3632a86590cb6275401d80150086))) (q (ReplayFast.packedGroup 6 0x11e32b86550cb6275c25c80470ce20124325865913aa1e34026805900be366202cc04900be196c32a833b06622244032821f122a153402c8a3280cb012402386710f1a195c32a865b13ae12e432c89d50c9601362a387fb1b622552024c0470ce21e3435686570caa196c4eb82df097219644ea864b066e0cc402485470ff6189c4aa85370a6a09dc2fd86570caa196c4eb82df097205e428084f906620ca4058812f059204344c784a900c9012602f850b0a020edc02680491122024c024805f002e2882049c65b0caa015401f87d4809b011c338878d0cae195432d89d705be12e402f865913aa192c2858501134e01344e185bb0c52151c1db8341112102461d9854d1121013632a865b009a02c40488955016a36a43fc4091809a023e0588dae809b01240c380470ce21bbc35686570caa196c4eb82df097205e402f865913aa142c19e833b07de01844aa804d120e1f52026c65b0caa022c029804d122901862de829904dd01360c8804f018236a2024c0470ce21ab432b86550cb6275c25c817900be19644ea850b067a0cec05787d5009a270c03085bd12aa023c1f78053122a064402489a712d2030404840498caa196c28580470ce201344e185070091023e32d8655009a370c4e140618cb619540238671009a270c285878d0d5a195c4eb82df0972192c28386290a8e023c030804980920e02030c6550cb60cf419b85070162042c3fc80b512aa142c19d805f015e1f544d3896900c206440298914811f195432d850b06760cf402f80af0faa195c4eb84b902f2140404740918caa196c285833b067a017c05787d50a0e0cdc08589f100661fe2026c6550cb6142c19d833d00be02bc3ea878d0d5a195c4eb82df097205e432c89d50c9614042dd86290a8e0134047c3ef00aa0edc448404d8cb61954283833d066e02c405b804c80c3195432d850b06760cf402f80af0faa195c4eb82df097205e42838337026627ac0588033009b042c3fc40498caa196c285833b067a017c05787d5008e19c43c686ad0cae275c16f84b90cb2275432585010a5201240298055122a22440c883b712aa151c3fd404982f2278a023c6550cb605e432c89d50a0e140434e80470ff2119414f80f5016202dc03040478a0e0cf419b8047020e1bd454940478ef6017c32a86590cb62754325850b067a0cec07289c908ae01343ea80af0d3e03ec023804911ee14bc14e8a3114ee17b4093815c809b195432c865b13aa03944e484570e8e1ae432b89d7097205e402f864b009a0c54149804b1b52037c07d88bd09a213c40af8095012227aa026c77b0caa196c02689550cb2275407289c908ae192c6d786f50bd61724071804a809b1c0435c869d0cae195432d89d705be05e402f865913aa192c285833d067616f414c868f0ff2056c273845708c227244d38a9301c2039c45e804b05ee0c7c0af807101561f54049865b0caa141c19b831704a2023c47b815f009a22f40708d6a8127195432d865913aa056c23089a708ae2724273869d0d1e1fe414c87010d72195c4eb82df02f2017c3258a2101c2039c45e804b05ee0c7c0af8251012623dc02689ea82b7195432d865913aa195c4eb85bd00be056c51d469f808e012435a415b867a0cdc32a865b0cb2275434e868f0ff2141c34f80b1020e0a6432b89d70b7a192c3bd85eb0e021ae416f817900be142c19d812702ba272407080e7117a012c17b815b063e01c404786d082bb1d1c35c86570caa196c4eb84b902f2017c32c89d50c96142c19e833b0b92012c06f88bd09a213c40ae807101221b4605587d48d3f195432c865b13aa0a6432b89d70b7a192c3bd85ef0d3a1a3c3fc8a790cae195432d89d70cb227542de8a930a22195432c865b13aa0cec19b80fb0d3e1ad401181d68d3f142c28383808d1f0a640bc8465016a03d21f3c17b097202d41f742cb8ede1b420fbc6590caa176a0a1c77f0d3d02fe381831e817b0b2c4c740658c0a273a02fc6550cb602fc3fc805f00ca008400e801f0102020c4a389bd0b1202f45408a7b151e343c1df8543150902f632a865b00be02fc3fc806500fe22f400f801d066e0ca41f340658caa196432d89d50a1613e419e833b066e0ca40568017003200fc01e81730d6a14bc45e83e71511017e02f86550cb602fc3fc85070a020cdc1988065028625840fb81cd017907de32d865512c2006419d8329002a1f540158143008a269c1fa833703a207dc11d8947003625dc3e841f7830e195432d80bf0ff205ec028865713ae076c101891505ba09340fb809f0dc61e3c34749778cb619542858d890b1125860a186550cb61f5405f87f9063625844d3815912eb196c32c852692d7367c44849618caa196c05f87f90faa050c18d89578a0e142c1bc48e986760ca40d3823b070b14f4121431b8cb6195432c84f9067a0cec19b8329004a0084013817303ae22f44cf852713920d6c06989bd00ea28fa0a1c6550cb61f5405f87f902f6014447b803104a2050c4b4831b0ce61a4404f809907da01c44de835b11d10c6e12880310caa196432d89d5053e11940bd864b0a16141c34f86cf0efa03dc067815506fe14440dc85ed033a17040e241558cb6195427c833d06520d6c01089bd13de05cc03a88bc828702fc00d804f0cb6196428585070a520dda05ec27d086e255405c89c280cb) (q (ReplayFast.packedGroup 6 0xe3603a807711010df6448865b0cae26b42b6890f0a9626ba1bdc929133a15bc4cc433d90fa1f2a18dc149059b01f40008d2f0d110a760bc80b7053603e2055c25f01550a4e2ba838704df1ca43b14265924234a449f41c588120994056416f86f614141be415d87f2364a0adc3ff097a143a0abc6530b2905561258592828b06040a2410b85be189a084c4f10d26057a083c17d00aa12dc09940e782f20b6c029813281c709b460e40df853e1194278838d01e9010602080150082195c32a865b0cb2142c283802106f2245c4d540cd9692089c56140958d9a0682049c04506fd01863b5834880870a740dd40418cae195432c89d9008e192c19e850b0a0e13e4194804313560fcc289846100c200ac00d801702e6230404a8b4b14b62c7c5448157019a1ff401d80410fb223ec12a8075053a27041f1856b0b2a1db43b78781012617b2066c1770cae195432c89d908c2011c28983f30c96141c28084f9053e034c4e684550b8217b43be87830efe1d3c3a486a309e203e421580b1086e2712049c5c1087e024a030c0470cae195432c89d9008626ac289833d0a16141c19d8337015a1f64030802502121ff40198975141901860308095808625d2030c6550cae010c0ac89aa808701841ad895700c203342b5835b008e195432b80df0fb20fdc12a817d0cb22764325833d0a0e13e4194802b002e0114021817311f61ff44608515053a11942ca876d0ede1e0435085ed01ee170404a40618caa195c06f87d906760ca44e0806101c6008c07382430a7a3692073c6570caa270432d894b0b1201dc53140e38cae19544e080e300c2037c3ec865b067a141c27c8337065204240b987fd118201d44f78a630062162447488fa81c7018402383eb0caa195c06f87d904aa05f432c89d90c960cf427c83290056005c022817311f6230428a80750b2a02743b880e18e9e1a5206fc33d0a160cec69640618cae195402386590a0e13e419d83290ad615c44a58243136606ac01180270ffa25e42ed8060819b142c27c835b07c500fe32d8659067a142c19d80ad007e00f429740bd84aa0fdc04d409581a6024e22a89cc80c3115403040918cb6196428584f907ba0d6c293408f83e22aba030c6570caa246403089cc80cb1d3c359406181aa2a5a026c04d10ca213c08a881c809b013445281111315017e54e8b1705762b4a02ccd5b0b2d0136089810f1175012615d81de808f2c3c198805f0a020cf432a865b008e219c0a2865713ae19644ea85bb0b7a0e9a023c05f0cae195432d89d70cb22754285833d06760cdc1988329008e033c02680af1aea1f543fc8049112201544f5803111ee28ec2de895500b215a42a68a3280b30cec19881911af214dc10f40498caa196432d89d50a16017c024865713ae01642dd8d9513850166285805f009214041d985470caa196432d89d506760ca41988337008e033c0268d750ff20a7c232833d015e1f54092865713ae192c50b8db9147603c4018851100a629e447b89151b2a19d4066404d8caa196c0158059138601843fc865713ae12e416f804d0cb22754232829f00ca02d4047895480cb05e40324061809a012402380cf0cae195432d89d705be12e40bc805f0cb22754325850b0a0e140419e833b066e0cc408386f5018202c44aa812f0d5e1acc33986770de21e540308629030e151c10f8090809b012402380cf00be196c32a850b0a0e140427c833d066e0ca4086816f117a04444e7804d0ff2041c37a8a3b16760ebc1cc889080b3012402380cf0cae195432d89d705be12e432c89d50c96141c28084f9067a0cdc19485bb08ba024c086816f117a04444e784a9094e17ec20586250f2219cc39b842f016202dc02c40938caa196432d89d50cae275c2dd8049008e033c16f84b902f2017c325850b0a0e140419e833701261fe408380b1025e1acc33b87950c520ebc448839f1475024e22e8179053e02dc032c0f90b2204ba024c0930092196c32a8065139e127c02380cf0cb6195428384f9067a0cdc1948015003605cc22988bd1392034c3fc81070dea237a049c6550cb60cec1948331066e011c0678d750ff2142c19e805f015e1f540248065139e127c28384f90126025401888f70636114c05e89c901a622f204ac6550cb6142c19d833d00be02bc3ea8047019e141c4f5815500aa25aa049c6550cb60cec1948331066e033c6ba87f90a160cf402f80af0faa141c27c89a712d200cc18d8a0908a622b450140658cb619540328047019e13e426489bd06520cf426680931179019632b86550cb6275c04a898f0c0a019204ac53f012902f627c80cf06520cf40b9865b0cb2195428387410042007c3fc84530bb2071204ac3310652150c1644093810a05ca032c049021a0e0c32b86550cb6275c16f84b902f219644ea864b066e0cc4246873f0cf61aac3c5812f0c4a02c44864059820e1fe2024c047019e196c32a84f9067a0ca40b788bd0092273c08880590a7e2aa202cc6570caa196c4eb8331065217ec30280bc8093011c06786550cb6141c19e8337009201643fc81070dea2a9a02cc6550cb619644ea80490cae275c02689c30b762a9a024c6550cb60ca427c8047019e0cf40b788bd021e01244c7404d8caa196c19484f9008e033c19e816f117a141c28080d31392105421a404986620ca42a1853f0599) (ReplayFast.packedGroup 6 0x17a450681b313ed17a60d881b7158505e612a83f705be12e40bc87950ee2189c31485930b2e17a431a831e927f12ec254493d85da0872496c46d08ce0d82494c4a108391a3e347835292430d8c295491f877e0e1a48cca89150e0cfa48bcdb71b2124561cb834b0712243e2108475083924366a681de920f1a043314901887223fe210841a882f108420b48fb8942107a3fec1eb0ff923e61738257067d23de6a681dc91eb00043638d2084c309842cf48f386d62e02245cd59091523c631184af0e1123be6be863891db1c9c1c440ab880602aa473c011085a348202dc1f300b522f645e872a91cb12ac1a542eb85d618ba46fc2a70be923760088c1891b7108446ac84f0695234e219841c91a311d4467c439083d233605180668ec304d43a8811d018e032c15f82c302fe1d82465c84f068d232608e8181026e143a460c68b0dbd22f633781dc915b0a7c384476f83621dba455c22b03b9223e003866a91171aec18f488388ea0e2a433c2250345219668b81dc909f1b1c000481d844a07723fec1af032d1fee1e08aa1070d1fe6002865e8fcb0afc3f247e9880602b23f2c2c3067d1f66139819a8ef71dec6db86248fab0c240b9477f872e00241a34777811a016a3bac1f10ee91a6e1cb84250d351dd60db876f800e062a3b6c22103b91d86155833e8cc30f0433083548eaf05dc68e83548ea304d4090474f87820d5a3a5c5930ae7163c3a2445382f236020bdc57308a5037e0bd80de8e93193c6dc47438ad61db239fc7e50fd11c860bc8d6088bf1e3c39f429d88be0a720aac65302a9042e327810a8e1719443fd42538f1e094a31ec6591b4517be32885ee8bdb19442f6413182f204c2097c179025d04ce0bc81328c77193431d46398c9a18f231bc64d0c6d05f63268638813305f404c45eb8ca217aa04fc17d013d026e0be809a8b2f194c2cb40f982f603e207ac17b01e903ce0bd80f281ef05ec07b46258c9e1892314c64f0c51189e32786268b27194c2c946e98e161ba237ec74f0e411aee3a786ba8cbf1bf432f46858dfa1a12354c7430d511a0e3a186828cff1d0c33f47338ede1cca396c76f0e591bae3b786ea8dcb1dbc372473b8efe1cea353c7610d4d1a663b086988e8f1ddc3ab46818eee1a022d8c7750b6113c63a884f08e8b1d2c27847078e9213c2382c74709e119b63a284f0863f1c1c18f465d8e0a0c7a000c65d0001197e336800082ef197c000409d82fa02720afc17702bd057626c815c8157061405540bd82fa02f23e8c6531b791f3e2368d9e8f8b0aa46d047c387fe36523e0c2a91ae502be0c280ae8153061405440ad830a02b20a0c181028104fe0c0813e82e705fc0b945a18cb616822cfc65b0b3d167632d859c820b060c082462f8cae18ba2fcc6590bf1192632a86488bef19642fb45f58cb217d20b6c17f02d905c60bf81708c8f195432346458caa1912316c6570c5918ae32b862a838b06140e2479b8f1e2b5a367c77f0d9d1c2618f84f11b0a1c2237fc31f057a1bdc37f43e58dfe0c7a1efc31f0e161c22122c3e509ee0f7a11fc23f064a09123c7c5410d651e3627c850b07c62d8453186a30b9d1e260a4887e8efb173c1d382648d7f347435f46b3962e169c58745cf8b9e196432a86b28edb1a8c1df8a568ccb1994000476b9b8e0d4a3afc01306911a2e3a1868a8ebb10fc1ab47018e0219d23a0c88b00ea1f0a39fcad706d22b722e7c6590caa173c68f804a8b9f17142e789668cef223c03a87c48a3322ac03a87ce8a2f196c33b85170a3214544cc45178cb619644dd851713351c06380864a8e6f004c1a547018b9e1a2237ac6590caa2b0c56687370e021bd239bc65b0cb2232c49b851512691c0632d86590b8a15b44a146f5808e252428a88d28d671acc4dc46ab8d562d8234fc6590d3d19de32d86590ced19ee32d86590cf510ee21d8acc8d471c0437a8b248d3f1a7c35188d10a26232238cc65b0cae24d42a589388de31bc4112822d15c51bc63cd8ab688772af421d8ac08c97196432586f08e1f0d5c381cd1d0db11c061e283c716351b863e1807311151aae592843b1685192e32c86ab0dc2192a37ac3c1166d1bc635589a30a2a239a377c6e30e350dee32d865506f51b8e3bb875e8da3344c38746cd8b5e2c0234fc65b0cb21a7a334c0010cd21b2a35ccb61087e2a3a35ac9bf126e15bc4dd46b392c6171c4db46ab8cb61aaa356c3b9044216222cac65b0cb2195c2ca46ab91e21b844d046758cb2195402386b50cea145c4d446958cb6196434a46a38a2a145c496469f9286233c28c892a8d3b127c20f4695927e233428a893c8d270d5c347c0010e321e2432f46898cb61964344897312b614544ae46898cb6196446d88dd0a26235233dc96d11b214544b7467791da23bc28988e48ceb196432a86b511f119ce319857684cb196432a82648b93196c32c8937126a144c494426584ca17242e385c5123d172632a865904ca012c2e489408ce31e243ae464b8a2623ca2cac9d311ea14644d245698b562c422a6c60b0c0a0102246c6090c060102230cb53077e2c8222ec5fd1311115e2d38b3a88a715b43e08075110510be480856d11fd10ae51381f31589102632a89130a160e0c28083b30cb6243c48888ff0ade0fba1f9ca3703e62d4a1f7ca3707362d4a1f5cadb03bd0e9e2b98571008d)))) (q (q (ReplayFast.packedGroup 6 0xbe0cb80d903b6028419d8329047606ac1bc850b09f20cdc1ba83dd12ee0fcc22f81d7005e2c8452986a30e3100be06c84390cb219542ec865b0cb2149c05081db06760ca411d897707e6036421c802f08761aac3a18d4088bf10e419d833706620ca400b81cd0f0e246458f843f1699036606c80a10356196c32c845f06ea1bc43eb808e808b0114293445f83b60cec194823b0cb61954012801b12921bc421583f30b120d7c6bf864a88571a7c1ae869487e7076c22f897481b3076c050833b065208ec0d58af906f2196c32c86550a16140419b819701b2006c05681d70a4e02441ae83ad0b1201ac4c783f30856089c49940d9832e076c050833b065208ec57c837906ea25dc3dc81cd14b62d1c58f80cd01b21fea017c50b0676028405681db065208ec4bb81ab06f2106c20f85450f9e1284035802f08551ee628585070cb619640cb833b066e257c0eb40a18356007c010801506ea0284378c65b0cb20cec19b808f039e14a22f4c37916b207cc51e40a18042142c00a85070cb6196405041ab8a1606ac00a80210a0e196c32c85e90143065c4af80a08d732b24547842f885e025413f828103ee2d82217c4390f0e1ae21f7c19f159106ae2f4819703b62be41bc865b0caa142c280833b066e06ac0138da7003602b40eb8091075a1624217806b14c61bc41f788fc8bd3076c32d86590bd21ee40d58a41004e369c00d8949155627d42948225155e06d446147b98cb6196419d8337003e008400a8375039e14a455745e98cb6196432b833b066e1ee400f8021002a0dd40e785290bd2231c3f988c48f73076c32d86590a1613e419d83290356009c0128da7003625240b980ad0a5217a443587b9118601cc52289ef13171dbc204c0071a4906ae57c81db0cb6196432a833b066e0cc41948375081225dc110823b034e36940d581dd0a5224642ed86d914b62c7c5a68d1d07821d72204c50b09f20f741ba8af906f20cec194898b0482298c5a486a3007e10242cac59500d526564c4810f10c5264e24382bb1a9526460f988bc931f0e5c1bc8399146526360f883970f8d262e28584f906760ca41f08241085d25e6009834692e7360c383492b92ae24aa4b7c01306c60d224b0c4230691255609a806c92930cec19b801b1291023e1bc808f168d25165ac81f115650106020865b0cae251449c4951826a032a485c7470aa5238e0a481e1118201f2452c89b111203543f348918bfe22921bec3790a16140419d8331043a0ecc204871906fa28dc1158a2a86fb0e6c0f9837d15c51ad631187088cc30f042a745cb8b1a0efc4cc437595f225cc023851106f2196428585070a020eb41bb85cb08720dd41cb8891132a17143c38b6486eb142c2808379075a141c28883770f1e196432a83750b4a17644da45cb808e25cc285850106f20eb4283851106ee2be43c78661072e0dd61bc865b0cb2195c19d83311326265c4ca85cb0b7a1454485837512a11986283850b0a220ddc32d8659164e0e5c4c989950cc2145453380a111c5172e32d86571326152c4cb4457872e264a1bac96d11c5011e22b853906ea13e43c7833b0652011c28583db1616258435a445788ae2c5a1bac45706ea2c5a1d3c203032d0dd668686671622150402383630a220cec19b895512de0e9c28b83750cea172c1af864a8a2f14442468516874f196c32a83b9074e1624010802712eb1bc4531496f8a22123434f49558a82369a2fec5c30c7517262e0863a8b2b142c1bc85010759011e28980470b8616542e48369165117262ca85111a1a34d400c81588b2b144c02385c306c625545b285110b661654246c33b066e0dd600d837488af115c02385fd08ae195c32d85fb0b9212344c645c98f1e172222bc4570f1e144c2fd86590caa12342fe85c91321115e22b851312de25ce1bc8b0692df196432b83790a1614041cb83ad1361252e4a586ad8cb619540ee86ad071525b60c8821a92d706cc0cf49698b5e2d424b1cb4b0b4a16a45a6866716811f1e00987c686f31e3c1bc833b065214c44b048bd917a0e1a4b0c86904812416482859292bb052403e495b835e346a4abc33b06520084013824292ab199c6864903845a067a1bcc3790a662c5a366cdb70e0915a648186de86f315a41bc86670d991ad61d3865b0cb2195435a49458ada25124a5c54d03bd252601381ce92231e3c351891092870efc2a7492f8006197a489c3c5077e294a488c6f11a81117e115822714890de622f86590cb614a4293850b0a0e01141bc442f8cb6195421749058b1e1e7a2e4c33106520b221d3c3a70cb6196432a89430ada252222fc50b0a6213e429a83db0a0e0ddc482837b08be2cbc1b48b1a88bf2414283850b06ee14c427c853507b60dec0ac86590cae24441df85c9002a117c49c87f3126d1726283850b06ee14c427c853507b624141bd81590b92005422f49118a0e142c1bb853109f214d41ed890506f6056458f89131222172222fc5070a160ddc29884f90a6a0f6c482837b08be08ac489836914b524461e289109227141c28583770a6213e429a83db120a0dec22f81590456244600a8a52920b14c4585442f922210bc4824911874e196c32a89110ade244a495c69f074e145a1bdc65b0caa0dec1d3892b0ada24ba050c01f0141251e1b48347128337141a9463594262d240da8ac88bd3) (q (ReplayFast.packedGroup 6 0x16f42f54375849e164a1afc5590af6167a1aec13901890d6e2c880f4867f12f4260841c867701b4034825f01590cde06580c7055635aa017c02f11f10cc60178760865300bc46442d1805e1f920adc02f02b50b3e017850e84f700bc19f4279859e0c84168426584f60cac13c4253909e0d22017c02f0a7e1aca0fbc70306a507464ca88b8839f044442641ab8d7a062a0acc94d0691033626a82fd1b35025617e86388123135417e8708810b184408d405f900e034c3ee404b90ae22bc087897c808f128408e4045900221e40898876808312e4099403f85760782017caf906f2196c32c833b066e0cc4194802f008201143c783750f362b7c55a8add003e14a441d8091007e29240d3821b078225dc2ca837c808b0104017865b0cb20cec19b83310652009c55a804b0f0e0d7c1ae85271586011c29e8044809701040138021148a142c19d801b015a13e4194802502e6196c32c8337051a2b34025835f06ba149c2468ac3008e145c33a86890b8e1462025c041004e2b3419b8329004a0a340108a45005e0cc419d8ab515f2196c32c804b0a52017c1ad85cf078a14f4564404b8082009c5668337065200941468021148a006c57c865b0caa0cec0eb80910b9e23a41e28589159101060178af906f2196c32c86550a16140402085290a4e0214012802106b60d7401f88e9075a1e1c2c4804b14d62d645b089b5045a0f14498404b866e0ca40ce8787051a196c32a858909f205cc2e782650efa2a3c531828100961b82042c65b0cb2010429383630a5206bc017878f0f36021400e8a7f01422ba43c381f7087209fc04a40a1887e0a0404a4085805e1e6c3c786590cb60104294819d11d229244bb8910808300bc020878f06ea2b72020c19d005e2be4285850709f20cec19b8329004a006c0108d6b02e602b40eb804106b60d743c3828d010a028451f89ef14d606d4140886d11b2034c3f640a1866e0ca40ce8787051a028433d80cd036a286c14089f2819b21cc47580750f75028619b8329033a0a342838d6b014203342e68a96819b0a0406b80d5143606d43f140a18cb61964025896511ae14544b3404b809619641e286770b8a2ba429e8b60810b0cdc194819d0f0e0a3427c81730cb20cec1988a5b12322d342e7828100961d042e28676808300bc0208667010a2b745a0854112d102160ce80410f0e0d7c19d80210cb619541948047008a162429e823a808b145c19d83370036075c01084f9065200940b9895712561a7c31a8a6300f221c2020c33b066e067400d81d70a1600840568025005e2be4194828d00820d7c4b180470a2e19d4344804515d229ac29e83c516c1011627c832902e6196414085c70a3228fa020c33b066e067400d81d7004213e4194802502e600bc285836107c2010429e8adc80830cdc194819d051a011c32587010d122a5c50d80d7036a21c2017c65b0caa0cec19b832903b6011402080251b4e006c010802f07e61624048835f1afe075c3c3828d00be089452d870114d5017e5618701159900be020801b03b6369c022802f03d62be432d865506760cdc0ee86df0e26017c4fb80851586075c215869f08720d6c3c385890dea2b22042c379158a196c32c852706c61dfa02fc0410036076c6d380450676142c283833700be075c4b183810d3d017e01781eb03ba1b64689865b0cb20282020c045005e0dd4020801d00be088404240a18a5206bc0cf408583d6077436c8d130cb2195419d833706620ca40428ac31232068c13f82810bb62d32042c1eb03ba1b64689865b0cb214a40d7819f1575017e020801d06ea011401781eb0cb619540ac80a10b1214e4042805f0e362bc432d8659019a149c06cc36306a5033632c865506760cdc198832912321d741ab8d3b1699017e0ed802f03d62be436d872703be1ab415984750246017a050c15915f20dd4050865b0cb2195c32a850b09f20f6c06c80cd04a614a429381af06c606ac1a9871b0db61c9c0ef838b056611d42a68613159d06ae0ed8d0f044e10ba06cc65b0cae036449c415986ea2be432d86590caa0ee42c488bf0a52149c0d7836302b22af41298d5282b30efc35c40a186f2196c32a8b47164202841dc858908c1028632d86590a4e0d8c1bc8ac503b635041a98d450e3614e436d872712962d72020c045005e07ac57c81db06f2196c32c850b09f20cec194823b07ba25dc1f981dd0db21b7c68e8d130e5202842948527035e0d8c1f78041122603641a98b2081b322f42a4893481430dd457c8379168e22fc047c397070d01160ed833106760de4017821b03d62be40138019003e20ec1ba8b1f14b62d1c1e0804504420e5c45e404586ea142c283837f09f20f744bb8b4902b20dea017c3790a1613e40d580a1005e009c1ba83dd008a065c41d81a714b62d1c4bb86a3169208ac38c4045805e009c1ba8023014206ac32d86590caa141c27c808f0a5206a40d380450bb61152022c9770a1613e41ee86590caa17740e7877d0f1900be05081ab03b6196c32c865506760cdc194823b01b210e401780450a52023c1ba80250f0e0a340e782650e020fcc1ad8588839f0de44a240458cb6196419d8337039e01140e8402f81b210e40ed80a106760ca411d81ab06f2196c32a850b0a020cdc0cb802f004a006c3c380ad03ae0a3404883ad0b1201ac1f982650bd1) (ReplayFast.packedGroup 6 0x192429d83ac82fb193c0c081850f6205fc40a809709f605d42868339064e2d6c0be8645009a135422e85110b46217c12a858d11dd11760bf8181102a135432781850f6205d422e885f04aa0fdc1ef87090f0a18842f7445d82fe060440a84d50c9e06143d881750a1a0ce42cf856b0c721e743d087a31b060f7c2f782490c4220c43a6858107da21620bec64f030206143d8809702fe05d428685c108ba14442f687790f0a1e641ef824d04920954413883110be09842bf856b02fa013222ec5c1012e2d6c3278181030a1ec40ba850d0672168c5a7885f04aa14542a583df1042209c3c282990f8220d215ac6150e86142419a82b50c2617e404b8181030a1ec40bf881508822874019803110a614944104441802a005c536814915310f96027803114390ad627d8327056a192429c8644856b0b5c327817f0302205417981850f621d0c04b81750a1a0ce40c185c10ba6174441c80ed01a20a4454c863f0b3e217c12a83e50de60a0a04bc4fb02fe06041978503064e060c2fd862d08ba191415a85d30ba203b404b84850e861104087899510ba11ec41c444182fe060c0768503065e17ec31688b9111a22cc06a8440890b05fc0c180ed0a060cbc2fd862d113a26244c1895908f7035c220ca8b0c2e2a4204bc5fb09f60c9c32285c10c8e140c197862d02fe05d40c1847b090a120418c84d1039e193c04b81110c3a229444d84590e0e1cec22040978c9e05fc0c180ed030a05d40c088090f5a20dc42280d105220bdc22c844115161cf439c861f0d4a0f94336809701ed0c660bf81810c350ad622e8503065e17ec316817f03020ad418c861b822a044c302881a863317ec27d83270c8a1704323818503021df418c861b0c3a04443d683f707da21242be88408c371344232829f0a060cbc2fd862d039e193c240847b030a05d40c0850d06721d043a685110f06168c2f5861b0e121d8408887ad04aa21223b0c18502fe1ecc12a889e8633140c19785fb0c5a073c26884fb064e191c2b586450b821d8418c477d82fe060445081111095073e0bf8181039d1d860c281810c3a044417c87ad105a0fdc2bf88488c3b06140bf87b307ee0fb444f857d112d13460bf818103061f7c08887e686330c5c18a8319090211ec0bf81750302143419c84650e821d3428887830ee2168c2f586170b26227c0888848856b17ec27d832708ba191c2b586450b82140c197862d030a05fc0ba850d0672060c26885a30ec20ad444e87c913121fd44c389850c9e0b7c14f846504aa0fdc30e86970d4a0f7c0a7814b0e3302f409380f4856b06140bf8175056a0ae43a1810f116e22e43db871911691d860c281750302060c423886310c21ec43f0885f056a0ae438cc64f053e119412a83f707be18763c287730bd6185c2c944d18bf613ec193845d0c8a17043238503065e18b40bf81810a221c6415a82b90c3a13442ebc861021e22da268c7430b8206140ba81810ca20a7c23285ed0ef21e043c286f30b1e0f7c3b087410efa043c26984d1029a1ec442c885d050609242c385d710551df62b5818502fe1edc31a8249116a15fc44047618ad606140bf8761021e1edc31a83ed116a15f445847618ad606140c087b10c6a0fb442f857d10b11876281832f0bf618b40bf81810eba218c30c861d16a91d7608784b911711d0e0bf818103061fac08787e08e83194414f846512e617b238cc56b030a05fc0ba8181030622743e48989108e1fd44c3864f09720a7c23285ed0f021e0c2c78635130a15f44bf84d307da1d32381c50d067214842d1445d82fe060422e804c8e03027422d865c88bb140c19785fb0c5a1bc425f845c8deb0344148888b02bd1bc60bf81810c1618040e844bf82fe06042ff81cf839e228a0a0c4bf02811b860f7818a8d8b08ac2ba40af84be02ba35cc47108691ace6a1807a887f0f14116843e868f00241a346ad838214aa355c50d0a060eb41fd46a3830a05fc19c832710d2022234fc5a916191a5638e83528d131b140c5468786d606c43e3467b8c06155233bc1850302019a1f9c04707e519d60a180be86b70c4c18a835b0265199e16f862481731b1c35e8349017206320acc185030606bc018804f13d102de05b80b502b1196e1b783691401051608d84bf0289196655f82811505195e1e086928cab0a840cc464b878e34da31ac25507ee055a308c29f08ca03dc42a809c8bd301cc17c815e8b9f0a8c12c81a503ad173614f85ea8427138c0b9420d8426083413d45958416084413d4293872e0a4a2bdc57b0b2316441e283c7197d164666a83c1198d05c618884e302e115ee6068c03077e30122a6c1c1055a06622a2c203040a0eda28cc6cd0c49145e26181448a1f066c15481968a171a143ad41c983920662283c203074e0aa40cd450186d6330a1aec27306b913e60cb82e703310ed60e0819687630ed427f83b089c308046ab82e9033512362ed85e108d217e2230c4e10c8d0d1e1b5834688bf127420f4455878a0e2a153c2a70bf110fe1c5868700f910ee12e82e304f510be21683488857070429643fb830a060403443f38592046a1f7c3fb0b02096c2d0437d86d2146c1a9871d0ea50dee26f816c85db18fc2ec4061802601820a0c2ed02810de62ea88de86eb152c1ba42b1856235ea098c4b91b6e357c262862702620aec0fc42998532))) (q (q (ReplayFast.packedGroup 6 0x13432680df030a02fc08887ad099a134404b850d0672060c2cf85a30ad6144439c8639039e184c3ce87a10f4612bc5ad8d8302fa1df4381851f07ca207a0bec18503021eb40ba829f08ca17bc3a6862307da0f7c42082490b0220b2084c0df030a060405f81110f5a133404b8509066a05fc0ba850d06720424424859f0c4215f439c882d1082022416581cf049201cc1f68a5d14da193c31f8a690bea29943be85e50bce1ad2084c0df030202fc08884d1012e142419a817f030604240be821f0efa174c2e8883701da034454c863f0be9087e2b58185030204443d6882d00e60fdc12a8653099a13440ba846505961d3433684f10dda1dc435b8697045e055c2f4809d0a2a03440d0802d0cd105f605f81110302037c27d832f0a060c9c0be410981be02fc08884fb03020cbc2818327021205f632486470b8205f43be821f017e1344232829f030a060408887ad07ee095432980df099a05d4197850306721d043848515103e18bc0e7882905b215044b6883282fb06140c081110f5a0fdc12a8653099a13440bf8175065e140c0c185d30ba220dc076884501a20a4454584590c5e2a4447881ce821306140c081110f5a0fdc32984cd09a205d42b58587108201d4165817d0efa174c2e88837108a034422c810882fb11940be42cb83020cbc281821f895e18bc426417d830a06043d683f704aa194c28481750a1a1d3433684f10ee21cc434b8157079a02742888513069a00ac1bf883c81bf06140c080bf02221eb4268817f062e0bf40a7814b05f20bdc026882d106e18842e988490efa0fdc30880310de6207a05fc17f030205f444e80df130a02fc17e82f9009a188449340bf830205f4423817f113a143419c80df130a167c39c899505be12e42b581830fea02fc4c38465053e087c0c287c9012e05d4165804d09aa18e43d087a30e9a0f7c1f6824912fe160449342cb8a1a0ce42cf81850f9205fc44e81750c4215f4493897f0492134c1f68708812b135404a41538ef617ba06fc18302fa1fd405f8987043e060442381850f9205fc44e8175065e140c3c080cd84aa119414f82df019a054c0a8814d063e03843fb8718819b0b7c25c83f704aa119414f870909e2053c0a58697017a049c06f40bf843e05f40c187f50302211c0c287c902fe227404b8509066a05d41978503017e0a6c14888e112b21c0c2e98985009a0fdc31785f5056226542e0897b0972118c066421f82fa05fc44e8181065e140c3278780817f05f43c687870596060c3fa8181108e06143e4817f113a025c284833502ea0cbc2818339063e364405f80e109da36dc367897b0ef22384018862f0bf22654288851f0972042c0dd8985030e0fdc2a5809f1212014410f477982fa1e343c382cb0ef11e360bf889d03020bf417b804d0ba625623c3c18102fa211c0bf889d065e140c16f87818c5e26523bcc1830fea060442381850f9214240ba831f09da0ac44bd44ed8fee03842318614859706143e4825104aa2384381898482fb025c0c2817f02ea06043a1817d021e0b543db82cb09ce13b422c846308ca22cc45488b7090a174402686a10e020f7c128825510ea186c45a47018a1205fc14d82b110e91a8628483350f46187e31d85c10be9174628483350ba217d2242c17f03020bbc17a888d08f7174c02642cb82fe05f408781850f6e0b543a18097066a05d40c0832f08f621d401882510536187c0268701116a194c1fb845d05de22342e988b70a2a0b2c4a9809f016202d434888870d9e010c0c3827c85970a6c128803102fe0604197833900a2014c093804501f2087c35081870596010a22ec29b04a200c418f845d01c21212380c18502fe1edc0ba850d0672167c2be86211162022444083ed071a0bc44ef87008c3f1d0c14d818502fe043c3db825100620b540ba850d0672193417a845d07be0c7c09387a301c2027c27483f70c7222d42b5859e88f705fc0be810f030a1edc3a1809702ea0604197850308f6187c18a8291053e223445b8703116a0fdc2e9804d0e7617042ea88b3099e18ec3d0874d0c5e1d7239dc50911bd174e28485d311bd187e0be810f02fe060430f82f105de0bd4440888d009a1bce0d2858509f60ce419386f28e730cbc281862e8de7191c33ac5410479188628683390afe167a30fc17d021e06140bf87b70302143419c861f049a092412a804511020d7c45a461f82fa043c23d818502fe1edc16a87430a1205d405f831f0286038430a88a90c3e0ac445b461f82fa043c0bf8743030a1edc0ba847b05aa02fc0a1831f01c21854454861b116a0f7c3cb832f0a0618bc0be82d5021e025c0bf81810eba22e408586250b7a152c44387c10089186e28683390a46168a30ac03307ea173607c8485824e027a23dc17f0ca6194445a8703116d05f60c0832f0a0605f4317886288bb00c4128867501f10ad6015837e82fb05fc0c0881505e606143d887430a1a185416b82b510c20a7c232817d0c261174288847b049a092412a88271062217c2bf826088f7119414f864f02ea0f7c3c285b30bdd117614f846502fa193c0c081850f6205d428683390b46217c12a83df0f2e060428686150c26025c0bf850308ba189c25a8d77009511760c083390a1a168c42f87970f0a05fc04b8549009611742d9862488bb119427d850d0a060c9c31085cd0b82) (ReplayFast.packedGroup 6 0x12bc2a58707008a360c2fc88190a2a0a643ff87c11009002e288818102fe060c3ed8509066a0cbc28185f710320a7c289880b0212002c049c4af0125002e06f856b030206140bf87ab07ee095432981830fb605d419785030e0e1d140a1845b0b1e03e404f85930016198c340809306ea152402e41098a1214342204087830202fc020811502fe044c0218817012e0cbc28685030c5e206c043804d0c262d6c5b185490ada2034407838f0759021e0c080bf008204540bf8113010e2014281832f0c5e206c16b84af00ca06143d58043102e0fdc12a865303061f6c04b84fb02ea143419c83270c8e037c38287450a7e15046db845b0c4e15242a5880d008a0ecc10d80510322027c01887fe810f01040bf80bf022a044c0c08503065e18bc40d82d7095e01940c287ab0086205c1fb82550ca6060c3ed84fb02ea0c9c14b80870c92170406f87070e12360c1778299100e174c40c40df830205fc0c187db08b2119440985d11031021e05f8041022a05fc0c081130a060cbc317881b012e184c2dc8b6680cb02fc0208115030205fc08984fb064e131c265847f08fa1324409804d101e01940c080bf0082044c08a817f065e140c04382d7012718bc40d4087808202fc08a811302fe0604265804d0992203c2c3880305e215ac0c187db098e204c2e88819053e06143d58043102e0fdc12a850902ea14346ae85110a26145440587ff06b2024a021c0bf0082044c08a817f0302143419c859f0086132c264804d0afa203a021c0bf0082045408980df010e05fc0c0850d0672167c39c881b05ae12bc32781850f56060c3ed80970a120cd40ba874d09e21e5436986a50c4a010c40580330212206438185f5009e287431f8612821305fc0c181810fb61424281829f0b7603e46e088108087037c0bf81810a1a0ce42d18739103614440c287ab03061f6c19a832f043e186c40c87ff053e16f401882510086201407c8187016209f206fc17f030606043ed846308ca202c10f8818810f01040bf80bf022a044c0c0850d0672167c39c881b05ae193c2b581850f56060c3ed809702ea13a41f683f5101e202c0be8581043e0134401881905ea092414f88ee808302fc04b818502fe05d40c0832f0a1a140c19c84d101be20243d98109010e1df414f804109d20fdc1f6889f112e167c0be85810c5e15ac026887b039e0bec12482df11dd010605f84d1010e1df4232829f021205fc0c080df101212c40c287b3012e05d4286833900820134265874d09e21e8434b86a502a6167c2b58639062e18541ea88930062186c4374153817e1344043877d08ca05d40bf818101be2024258810900820134265874d0f2a1e0c3d0829f012e0cbc281817902a615ac29c86390c6e18b418985e30c4a073a0bcc5c30bd9054e0bf818501be1ecc05f84d103022024043877d08ca0424258817500820134265889f0e9a025c19785030c5e05fc0c0804d039e184c0bc858d16c5010605f84d1010e1df4232829f021205fc0c080df101212c427d8175065e140c19381530e9a1e0c02086490b8217ac31785b3039d010608480bf09a2021c3be846502fe060406f8809096205d40a984f10d2e06143d9856f112e0104310887b049201dc1f2809a808305fc06f8109017e1344043877d08ca060440484b102ea054c27886a50d2e0a7c0c287b30a121434020456f821202fc26880870efa11940bf818101be2024258817502a613c43528697053e06143d985090a1a05f4020c7610082185444983d5088300ac1c043d58d4a1a5c2e64153817e05fc06f84c708fe11f4264889b112e160c0a942cb82fe0d641ea88930a262cb20a9c4fb064e019632486470a7e13ec28683db089a2caa020c51101be1d840bf889f017e1344043877d08ca0a7c0c08809096206143d980970ad61ce431a81cf0ee21da416f80e100ca36dc0a9810b0b7a15242a58885112a0104022417d8a1a0ce42be859e810f04240bf80df017e0604165808702fa131c265889b0ba20132084c17f01be0cbc281864f0211021e0bf80df030202fc2688509066a1164231889b1126174402683e50bf2087c3b0817f113e0b2c0c287b306720c9c288852510de00c414d809f0d22038436787710372055c0ce856b0ade15b443d8897010e090a1f2c17f030a1ecc0c088090a1a140c0288055076e225210fc50d0672087a165c17f030a1ecc286833907ee0fd444f8893043f147c2d1417d817e05fc0c080df101212c40c287b309a205d428683390e9a1c1427887951abe1a5c352817d113e168c381851f10de224c128829b0c2905f605f817f0302037c40484b1030a1ecc2688097065e143428182550c5e073c08585490a9622540228041110a0f9c02883b6808305fc0c0880905be06143d98335065e05f40288041013e02c4018827d032221ba0bec50d0a060eda084c62f1145037e19785030c5e087c0c28181017e04443d6817d10920fdc12a817f0212013432680df099a134404b8175039e184c2578b5b16c616345a782cb0efa0a7c23287090e9a188c3c185ee859706140c087ad088228740198031107a149440f421f830a060405f81110f5a05f442483f704aa05fc084804d0c9a037c26684d1012e142419a8175065e140c2b586390f3e1e842c781570a2214e431681cf095e1d3423285f90ef905f60bf81810212)) (q (ReplayFast.packedGroup 6 0x151c15c80e70eba0744085879509da22a43c9858f05e22204177888d005600c443a85cf0a22148c3e8821e81cf021c05a8743021e01040668037090a05e4232817f03020bd402682f111020bbc44682b7030a1edc16a800b0a8e13ec0ba850d01ce087c1fb80f5008a159c4578055096e04a43b880e10e5e1d3404d83a1078601c41c188b10b0e0f82094c18502fe1edc1fb84fb06720c9c2cb80bf0a2a15ac43a81078c8e069433a40f587ee014c0fc86e7098a03843b4809f0b2e00ac01885110b9e21d2073c17f030a1edc27d8181064e15842bf8563115e01bc32380550a8228a2066c18502fe021c05a810f0f6e002c0c086530c9e087c45c85610ac622bc037805513b901060c2817f010e02d408787b7001606041268255008a156410f403782fe021c05a810f05aa1d0c0ba8181065e140c01b84e708b2119423188b302f222a42e88701009a0f7c35085fb0c561bc201bc17f010e02d408787430016151c0c0804105220a7c44681790ba6013405b81d10eba184c378810b0f2a1e2c3cc8037099e22cc2ea873a806f06140bf8087016a043c3db81750e9a0fdc31d821f0b8200da05bc00b065e140c0954041830a05fc04380b5021e1edc16a87430016151c28481750302143432e83df1b220c7c372858f0f2e357c3fb84ed115203d422e80cd00821c243ae84b70252012c07c85610056087c1c0851100b1010604380b5021e05fc43a88a9030a1edc16a800b0a8e143419c84e5020e164c10f85230b4202dc0e88627008215f42bf838d116102de0c2817f010e02d408787b705aa1d0c00585470302158c022805303f6039c00980b6820f01c40bf8087016a043c00584fb0a1a15ac1e488b10a6a0f82066c175016a0b546c880f507be1e5c32e858f08b606140bf8087021e1edc005854709f6060419380cd013613940298055008a012c2b3856503a2087c31380bf0bf601042b5864681eb06140bf8087016a043c3db82d50016151c0c083f107ee012c10f85610aca074402280530261033632e870908b604b404d40b583061fd40a681790ca206143e4817f113a021c0058175065e140c05a8985019a04ca05ac17f113a021c00584fb03020c9c05a82fd05f20134493857f017b14cc32340b583061fd40a6817908ca194405e80f5053206143e4800b0a8e05d40c0850d06720c7428885a1016a0f7c08387971212014c51c806f0ac2074425c8628816b060c3fa814d02f2119432880f5053206143e4817f113a021c005854702ea060412682491212249c05a85650afe07444be804d097218a41f884d50d990c7632885470e9217bc4c487850ac60f7c1268908829b02f407a8299030a1f240c187f5010e002c2a38509066a05d43c689e70bf2144402c89850c7a147c470804f0062285205ec1830fea0a7c0bc829b11c20c740058509066a0cbc281863d0a66261431580bd03a103d6005832f0a0603d4099c989025714cc31540f5830a1f2407a890900a609340c187f502fe227404384b9025605e4232829f026602c4390814b06b504ce09581790b7626042848503086d04ae0c287c901ea242412680bd130a193c14c81830fea021c284833502ea17e43c6863d0a3e23844bd829b09da0c7a07ac299030a1f240c187f502fe2274043800b0a120cd419780b503a2193c25c8107063a094412a88e1130a18f42b2817912fa16f423283f100aa253c0c8827d016204cc22986af029a050c07a4107816a074425c81850f9205fc44e800b0a8e13ec28680bd130a15944be83f100aa041c22d872d01360e84038807300ea0e0c493897f0b020f82083c1850f92002c05a81d1017a26142b2897d00aa0a640c187f5066a0cbc358810707ce02c413b894e817b12e43278299030a1f240c187f502fe2274043800b0a8e142419a8175030203341fb81790bf21e3428887d10ee21dcc2c780e107be04ac14888e102a60ac42e9897b009a118c26a8744816b0a640c287c903061fd400585630ace26144be8055096e02f4358813301620dd405a894e86eb0cd41978276817b06143e483f704aa002c2a384fb0a1a116c396858f017a0e842c98071078a0e0c2b583e112fd0a6616d82df131224242ae800a80b309541fb8058852f0fdc2b987d0843f05fc0c0885f021e22d201bc17f0302021c27d83270c8a013428483350bee1d0c005818503061664290851f009e0a5c10f8031006e1f3214bc17f030220840878874825700c414d809f02560f7a10fca1d143218cc5084179810e05e44c341d1810e05fc0c081d082fb0bd431d417982fe06042eb4153810e05fc0c089591112044441b411f8a66002a084c44d083d02fe12a8592812f09541fb874a81271194456408782fe060408f8a9a801705fc0c0811f00162a6a032c6f70579010e1e2822b1179010602086050c0222ea020c8911139002e2848335030a05fc0ba8181065e140c0c18097017e010408a81130fb61eac02188170ca609541fb8065010e15ac005804d0a720bd4316863910361e7c3cc84af0b1e19b40ab84650a2217e440c400b810e15ac0328181017e010408a818502fe044c3d58043102e0fdc3298175065e140c06f800b0c6a1dc4049874c801702fc02081150226037c0438065030206140bf87ab0086205c1fb8653012e142419a8175065e140c288800b0b8218fc3168b5b1036) (ReplayFast.packedGroup 6 0x1d601b817f0302202425881850f66012c04384d1053e1194328800b0a8e05d403a809b0a22024c05ac297113d024e27d83270125026e0bf8181101206143d9850902ea143419c809b113e168404a856b0c3a15fc44b866d09e221ec39886970d4a0f5403b83cd0c2a00ac1a6837f1125026e2a384fb02ea0c9c04b80998ad602f203ac17f010e00dc268804b0016151c27d832709d211fc26484c7112e226c03a8095113e02f40bf8181101206143d9829f08ca1424286856b059602fc3b8877309da0f5415a8892812b143419c857d0b4101d60bf84e90a8e13ec193851100ea165c44f80938b3202f203ac17f0902060440484b10a8e0cbc28187691b6e01ce08580538256073a025c037010e002c2a38509066a06140bf81750302060c02581110962044c3d987e71142014c15885f90c7a224c2888073113e1d8423186530fa21dc4276874d0522132c23d815280a700dc043804b022205fc089886f010e00dc0258113030605fc08887e7030a1ecc01882511142002c2a38509066a06042fc807300ea027c0298055008a157c44a407582fe06143d983350a1217e4039851103061f9c01882510536140c34880e102861dc414e85971132227c28f889308c6370407c407387ee0fd444f851f1125012e01b80870016151c2848335030a060404a85f90096024c26887ad00e601d41fb83f51092147c41e4075830a06043d6881f0062094404c809c80e706140c087ad103e00c4128829b02fe202419a85090bf214442a38175065e01c40a4807300ea053c41688410136212432987d100b21dc43b987f70daa03cc0dd80b1030e09a413e8832813713ec2868339064e1664121802707c502660c281810f5a207c0188251053605fc40484cd066a14242fc851102ea140c0c1869101c21a5c0a187710b2e212428f804f107a276c23184f101f212ac05884371085024e19a8509006e17e428880930b82021c005818502fe06041978183022a1eac3ed80990ffe0a6c12880310136205c28f8599009e202c5088a1508c60fd405a86d3037606e40c380bb013a1a440a180f9016209b413e8804817706740bf818106720c9c038822d0486200a05ac181030a05fc3d583f503061f6c23184fb0a1a038437e809d06e201c41a683c707c6203a04dc17f030606040438037022a1f6c0c287ab0062094414d800b0a8e05d432983f70fa21d9c3b887730f32038436a809f0376003433286630d321a0404d80df009a182c0be409b801a1fdc14d874d01f212b425580bb03120172025c087006e025419a85090bf21444005854700960ac404d818502fe05d40c084d10f5a2024424883d099a194c12a83f70fa2118c019877101c21d3404f84ad095602ce00788d481370cd428480370bf21444043800b0a8e06140bf81750302060c08a87ab0fb6205c405865304aa0fdc3e8846300661dc42c780e1013e003c32f871501321d1425688e4813300dc043817f0302132c263804d0ba2204a04ac17f03021df408a88188127142419a85f48097142419a8181009618f4425404b806e021c284833502fe060408a863d103100de00580370096021c0c08847030a1ec412a821f049a156441340518292054424480f6809702dc04c8181006e211c043817f102a0bcc0c287b103a2024c27284b50166012c02680510136027434680950f32172204dc18303021f840c287b1006600b44654095830200dc42381d105ae193c0bf881505e6060c3f08509066a05d4070831f053e17d40bc40518096184c0bf8181010e024c0598037102a06143d884fb0a1a01c40a4807515322164028802507c5014601b818102fe20540c287b100ea21640398831010e012c026809301660264423800b0a8e15ac2c08095120a087a025c18102fe00dc40a81850f6213ec193805110b2012c03988310b0e047c323404b806e0604028885903a2024c259885b02fe021c25a804b09ca211c16b864f0132205417981830fc206143d881750dea20e42e98179053e197418f845b0d7602740af802b0066034c429885d06b21f3a028c181006e074404984b310b605fc04384b50096139442382d70c9e026440a82f303061f840c287b102ea01d437a88390ba605e414f865d08b61ccc04e809b005600cc02888530f861f3c1c1834d079502ce0e8817f030200dc40a81850f62211c04384fb064e17ec15d86010c3202d402688590c8e01d45328ae5046e0222049c181006e211c0e882d70c9e02640bf881505e6060c3f081850f62021c0ba80b30c02013405a885900ea134c37a80931072174c0bc40b58bf613ec193817f0302021c0e88037108e180402685830c8d02ce0c08037108e0b5c327817f102a0bcc0c187e1010e002c2a38509066a05d4313878b0f2e1e641ef8291053e20e40bc85d3009a135430f4099830200dc423817f102a0bcc0c187e1030a1ec4043800b0a8e14240ba84ef09d60fc41fb83ed0096087c42c85650ac2074441480990c4e1e5c1ef829b05220a7c410883902f214841534099810e13ec0bf8181064e17ec3008041809a15f43234037810e002c2a3818502fe02d43a1810f0f6e01040668037062a0ae4178848502f2119407381d10eba042c3c887930f2e050c22d80f501f20f5407b812701660fb418d809881eb021c05a810f02fe06143db87430082033401b83150016))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce17f827a81330e8c04c40e786d60d5206fc4dd02d903361868172817f060c0c080c4817b13dc25440bb842e083c13d40b9844e25aa05bc2bb1a1502d61b483548163120c699409b980a0e5c6054099874a0b3a04bc25b06bd025600980b881270034370409185461952043c0030eed01d625c866680e7075419981d280b307cc0ee40538622084a028c46906f10136004836f0691012e1b48978808b0c9419982888083095c11d4037842a065a018c24b02ad00ae00d815c801713ec0bf8181064e002c2a38087006e00ac089811500820134022803109ca13a4264880f016e206c16b86270f26163c05e8181030a05fc3d5856b0afa02fc40b4045865e140c2fd862b063100c60bf8181010e012c01b802b0226060c08a87db08ca06143d586510016151c0ba80510626014c018881b0c4e1e543a683f107ee20342ab88168063002c0258651010e00dc0158113022a05fc0c181810fb61194028831300820134177880705e2200c02980590dd20adc18b81850f56151c27d817506720c9c01887450b1e156c4068073008a158c40b8097012615ac08387fe80e7015c0fc405382fe06041978503095e04ac40d405182fe06040438041009a012c01b802b0226060c08a87db08ca06143d586510016151c27d832700a21dcc029804505a6093402c84eb095e12b440d880d0ac2205c04c859280b31e5c2a3817f02ea060427886270062206a029c181030a05fc3d5817500a613c41f883f7101a159440b405382fe060402c40518096021c01b802b022605fc0c18181022a1f6c14f81850f561944005817500a601140288059895e12b440d856710190146043818102fe00dc015811502ea012c3288113030a1eac0c187db053e014c022800b00a2157440d405385a609341ef40518096021c01b802b022605fc0c18181022a1f6c14f8465030a1eac328800b0a8e05d416b862707be1e5412a824d0e9a205c02283f10aca2032020c04b010e00dc015811302fe060c0c081150fb60a7c23281850f561944005854702ea182c26582f50082206c25782d70c4e1e543cb874d07be0fc41fb824d101a205c2b28044808300ac17a80370996182c0258087022605fc0c18181022a1f6c14f81850f56194400585470a1205d42868041095a20342b08567102e011412a82d300b20f7c28885130f46202c31c863b0ada17141bb880f06b2204a020c00b010e00dc0158113022a00c417a84cb0c16012c0bf818303021f6c232865102ea19b43cc85fc806306040c2817f0f560fc41fb880d0ac2205a015c04b010e00dc268829f08ca1944005818502ea060403984cd02221eb4020884904aa0fdc02988230056014425784ad039e159c41f402b830200dc04380730222014c411800b005615740e7402b806e021c0398111030213440c287ad0062207c01580531046010442483f704aa1334025829f08ca19440058547066a05d419c84af052e13c4048851107be076416c81911065014e0c08037010e01cc088800b00a612bc25681cf0ab620fa029c185030200dc043807302221eb4020884907ee0954266804b09a21194328800b0a8e05d41978503012e15ac03a80528123012c043803709a211940c2818100e604443d6804110920fdc32884cd02ea13c434b800b0a8e0a5c288829f0136207c12a814f05f20bdc04e882d02a600ac2e74075809611940ba8037099a19443a68795053e021c005854709f605fc0c0832705ba189c04885fb0c8e0132020c185030200dc043807302221eb4266804b09a20a7c2328651001613ec0bf8175064e02d4020881f00ea13c43a686970d4a1e540588823049a02ec41f8561012a073c41485fb0bfe1c2402682f90c8e15fc41640b1816a06140c087ad09a20a7c2328547066a0cbc19c8563039e1c2c419819104fa02c407c802b00660764291883c817706140c087ad0a1214341268057013e00ac019883d0a460e0204ac0b50a8e06042b285611052189c0e74075806e021c03981110302010440f81850f5a012c268829f0ca2002c0bf83f107da0fd441f8841107a15942918823012a093402682fd017601d2020c00b010e00dc08880b5030a06043d684cd0096134414f84650ca213ec0bf8175064e026c1f883ed107e21042b081cf019a17ec2ff8040819b04440c081850f5a05d426884cd016a026c1f8883f0ac2073c2b28829006209442a380750c4e052c3c8814301ed02d60c084af095a073c2b0883e813700c4128805180a213c434b809c80eb06140c087ad0a8e05d427583f1107e15942b08829039e0f7c3cb862680e705fc03a886f030a1ecc0258037010e002c03983f107ee22542ab889e80e713440bf81850f6600c41288181101212c414f84650ca2151c0ba832f0a060f543cb84f1090201ca049c5150fa101d60bf81850f66021c00581810a1a0ce403a8761049a0924022887b0aca22541f880cd012615fc2d04075806e05fc0c08809096206143d9804b010e134414f84650ca2002c2a3817500ea0134265809b112602d405d80cd07e20fdc1f68895113e225c2b2856107de01140e7887b05b6189c17d8916819b021c01b817f0302013405d84cb101212c402584d108ca1944005854702ea0cbc281874d0f2a01ca05dc32f0a0617ec31584be816b05fc0c287b302ea144429180b4813700cc1fa83d509e1) (q (ReplayFast.packedGroup 6 0x28d41e0822502b103660698339064e08f40c281810abe03645218a1f044e056641780550f7d036619c8327047a06140c081830ace077441787f10f7e1b6402a8d1d1a262894517819f01b20562016c4fb0a1a0f6c0168b3481a313ec286807107b61a8c19c8327047a07ac0c28181065e0874034839501a200ca069c52114a2010c591403386720c9c11e84fb0a1a0f6c19a8185065e060c56c8ae1156a2b54523855f01a608b433080170fe21efc01989f881a303445918b3504ba2982068c4fb0a1a0f6c01680430a422942016c18502fe060c58c8abf14aa0f1c11682690fe21efc43f8865005a03445028017150501c619483910a7201c4584432980e22c240bd8539051901c6038802114990a3627d8503094a15820bdc17f03020cbc19383f280e313ec2b58071004a0cd41978503064e0a240bd864705921784005844d0949021627d817f03020cbc28183390a6608741948085094d05ee19783390a661aac10e40718a1a15ac01280710ab20982038c32709f615ac32485670a1a01c41f08339047a142419a817f03060a340bd87f110fe24ec48e80d1152a171c2fa89368acf0cd41978339064e159a0bdc335064e0a340c2817f078a05ec59e86591245159e115822d1569157e1df83c514a115162b481dc843302fc19c832f07f6086215ac22505690e4627d850309521582162c4fb02fe0604281811d02360b1425240bf87221434281854503d60e542af8335065e159c55882f714e209d405f4567802606140c188cb00020d8c35e895b009d158e1e383568abf0e4428685030a8a07ac1ca855f13fa009c0048aad1a4a1dbc55c455f93fa0024465836b15d91526005832f064e0b1a1c8c339065e0e442af821c867b06140bf833c8723152410a83910d551586005832f064e0b222aecb0d0b4e2c522adc42511a9155e28481810a06060c21a80c68a97196c505836b16390e461978327072214fc164800a867b21f419e87bd00f21ed219ec18502fe0cf22a4c32f0672157c10d43298a1213ec0bf832f0a1a0c9c0058329058d148e1b5854e81a7034c5918a5100862b52069c33502fe0cbc19c8327030614845708ab5148e29f41e2822d0ff61fc4069887e8a4309745308a430a2b089c1df88bc84bb0f0402188bd044a2b1a0ebc25d03ad144e23880ec8877066421d819a89e30f1c2bb44ef88d611c420d44ed83820662275c2bb189113a62ef864489cf005c0b941fd840607a20e3c1fd038e065a127c25d127907e600983690d1d055612786e50b1e07e4113815481e70a8407944e5844e067a26ac67f0e2600e41a480ef0193108406444d38976136c16744d1800e06c44e344cf8b1e1be2266c1bd03fa065a04ac0110cfa06c404a8038810701a41fe80830675132e1cc8388898f0c0c16444c585920c0c08e44bf844a08ac65344b9844a08b465a44b7826a01b204bc405012d12d609a811a89630aac13a44af89461d42256c40504c111962998c8c88c7118c23244ab9b1e1bbc1a944659a3a344c1a98465033d12261408866890b06640cd81bf0b29114e2298bea88fb16bc23e4481801e197a23fcd2b02ed11f62d48d0088f711ec299853519b511ee67b853f19a511a613180ac88cb06bc49044638b1615d2230c6691a7111762178d6f04f504660a4811888b303d413b4453835e00da185c30b0bb11106007866a885f08043ec43f1844e19ac36586df07e10ac600782b087eb089c1f8c1dd0ffa067a1f7c20303350fb615d83a887cf066427c827687cb319c2d38c6287c7304c2d38c0e87bf0f7c2d285ab1a010f7e68185a719fd0f5667285a519c50f3664f85ab19390f2e2d28cf8879333ec2d58cfc878733642d28cd68767336c1d5c5a719ad0ea66a68d0a874b0c1c66043a1872e1c321c7c5ad0b5233fa1c6c5a919350de63fc871486ef08b403e437585c209da1b8c5a5089a33d21afc5a719990d6e13b819282970ea40a5435983e207721a3c22b06350c7e11581e0863b19a44814319864a086a18bc1eb0ed90c562d48cb682f305e41a54313845623da183c5a9199108ee183823a8617177c1858460836b06d40cf40db8906036a17ec5a919e50bee0e78c7285f30e5c17bc011085a2352179c3c11a610bbe2d48cd6854f178415385d885bb10b447a42db89ea05ca0a6c36902990b2e395891e85731c4436d8058856f07cc0ef40938366024a15ac1b30d1225aa128c2510bc10ac61cf88d4854716a45f4429f8b4e30aa14ecd6906a50a6e1e3822d06350a6600988dc852f338c2d38ce685230f1c11588e283b30dac0ec427d83e209a633586df1039096e1e3869284ab07c440e42518c6215da125c2710325090e2d48cec846f16a4620421f8b52318a109c5a9175507664a0834683ab169c63e41d38b4e2eba0e8c36f036e1f1a0e7c5a918f106ee60381b98b52303a0d2c00506d610ba0c4c36b06a505f62d48bc282f3242c3884175857624320b6c3691282012a0afc36b0ed5055e045806a82a723b4388414d887a0d520a5c3ab059d050e26c893e826702b40374131826a031a096c4ff09820cea036c0670fd201b2095c2e7043504a60f88d22823f0aac2358d6a81eb0ba417380f5065a0ba417380ad00cd044e233843682230b8413a410f88060eb2085c0a700d5041e1cb80f986d6232a07bc3ad067503d6036840300cd) (ReplayFast.packedGroup 6 0x111e24c80ec818f031c20d43d380120f3e1b5865f0eae1c54240411787a60f3c076846f088d012602482bb022d15860f589708abf0dac1df868e8abb04d403340ef893e0e4c1e983cf083a107c2538467098603b2064cd151a7900e6004867d0d7a1b1c01c80ef0191156636c86710aaf181c2bb454f8b5233822a5cc21084630a226fc13501890506034814100d5105e191832b05910bce24182f287c30da424080b486a30dac0048351071610e423a841706910f6626f83e086ff0f641bf45498c860a1c246450d8b4a2eaa079c01301e6115e0048b8c841b35bc10640f3801203cc00f8b8081e7115c004850d0012009c5cf845701e62e941b4843b174e169c2998bae81e7002411a845701e60ed40f58215174e0e5c2d38043058d14865d48531174d14365d085098a7e074a1bdc37b083d0bfe17f830902350c361db830d023508361068273017d115e0048baa846b00240078b6c81e7002400780f3046a009c5b742358012003c0798b6b16f2115c11a85a516f5115e004800f01e62dac26683b508ae14dc5ba445796e60da429e8b77069a05bc2a3858d0b3a150c5b883b108ad08d626685030012003c11a8233040908d610084cd06fa02fc14380d904690df60df8285035908d65bc80bf050e123432085a716f903ce2818009046a142410184cd0a7a07f429b83b50a8235bc1d3819b040a06bc0798027060a007c246850d06fa16942d58bcc86fb2e145e48bc5178e0f1c1be450d9776169c5dc450980122e4a11ac009046a080c5c9423580120ed4281823517320884013801f034e2e545bf803703260da45cd827101ea092c5ce8231047202fa125c3c7095508d62668233046a01b409c80bf034e092a281c01100122e1a1a3c3c7068d03ce17080f289b313641fc80ec88e711cc2fa4501873e07cc2aa4447883a106c247844701d913ee26f869c89c722ac0fbc3c703ed134e1e28399070d12fe14282870309129e08e83e10241121609a89510032031a240c43911fe0d2210ec41b08ea087222ec32d066609d221dc3970cc1047e24988d2818f047c063443788d6031a041c13501050fee24e841c81d303a43ea43f39b2e095c190824080a7005c02943e1860605ca1eec0dd00a502be20180ae87b7112c20f43d197fa12fc64543b785c20c0405f40c9831a0d2413380c886fb16341be43af877e089c6a54385865a0c841c281e887372eac2d28bac87230e445cf836917490e461b7850086ff0f44076433d8362001c23f433983de003447b43358b523082197c0131a41045e36f86a9022d0ca62d48c92864f0e6466942e597da0aec5ea42d1823a0b9416442cf89c60c442a0853d0c8d0b1e5d782c58a722ea20a1c41b0286107a146cd47033d057e004815e8017002c26940f3801603ca13dc00b087508360058484840b002c22e414b8016052a04cc00b013102ee00580ba830b002c2ca418180160832017c00b005d05fe00582d082b7002c0ad40ed80160b3a05fc00b04f502be03180ae810b113447d406f87820e1a02bc3c5070d013e394891e8017002c05f850d0a06013c33b83b6809f14d400585030a1a08141d7400b8016003c1fd8a2c805b035c0d1400b8aba14fc016800b009e0814511404f801615740c2818100de05fc0c08056801715740bf81810016013c02bc0470589013e0168a9a801700b419783270652197c395804f153e002c1c4404f8652157402788db1251013e2ab802d0aba1424281804f07322a7c21b8b39125216a4595404f805a157453982f7154a1504076402d8aba150401640338f82013a016c02d051a021416385090a0610dc0c2818114ea2ce40198127085a015c3d742c789021cac086832f064e002c2654085810a0a342ae842105620b1a194c39915e90b1e46a83990a662cc2037c02d00de28b2146c2051459002e23a82c700150a2e1b5868e84bb08ac11ecd4d03c10876210870c84331b7c3ac867b03bd081610283fa80af015c4124205817e19da0c1c205032d05ee6a6803e80e301c46a740ed82f61a7c57e40d3882a03b2042c1810306031a02ac39b044a2642019cb3905ee29d2016c02d0a7200ca016c23d005a034c10c8019030a0604197850d06720c9c12e824100aa070406c8033010a14cc10e859f00d214a435685d50f9e106a02ac339064e13ec286823d07b60974120802d003214241bf80550a960cf202ac509043200b400c850d047a0dfc27d83db04ba06140c08a5513da29645308a510516157c1b682150a9e1f2c4288055143d0a2e28683390b4214241bf84fb07b629544f68a5914c22974528836d0b95097600f802c847b009c01640d3805a007c0694159878a08ac33940d3805a008c0168027064e00cc19c80d30a720902069c327066a0a2c10c802d0032036457680d3149903660e081ac81a727f4581850909f614341a6836d07ba0dfc19e40d1872a0faa038cd1510cd00ce1c8817b051900b657a802d00e20344568817f0302046c159847503d60cbc19c83eb072a0fec01940d1805a14e41c8407182fe060408e8548806714c410e402d80e208640f584fb066a06140c0832f0a1a0ce419383db047a1a8c0688215005a2b645708ab5148e28a42af822d105e1efc02a8032805b0864068821509f6143403883db0d460ce4193823d03d606140c0802d01a603645918ac714c2))) (q (ReplayFast.packedGroup 6 0x2c417742138172008418340b18906084c0588341084d095600e80b88427197c69887350e2a104c1a7875e828b10f432b4123826a128447d80470ea203ac1ec4119828a048a05cc0130171036e1098ba28173036c05c8541180102e612a853301b6302c60480b90231036e299853f01b6087c1ab81b30a820ad4244847f0a8232dc2d2827d197112260d9847f0a820c5215accd3056a32b21abc2550a660d5c1c2c54119610dc61e2858086af19ac2e442f592a21ae426f427d995e02142eb8caa84ab150429982550a7e036c10f85fb05ea09f45258a4f1802302c2cc8c07125210842ac8c0e84fb0d5c1b8827d09110dc61e0838519bd0d5e26482fc85eb14cc12a853f01b6087c2fd82f51496293c6018c011816303c2d28c11010a0d5c60342f58a6614fc06d821f05ea16ec1b8827d196e32bc47d844d0b4a32e21b8ccdf19e60dc447d42f58a660bd2244ccaf11f610e41cb87fa85eb0bd418a43578846156217ac27d05f9095629f80db043e133c25088fb087209542a08cac84ab30142fd8225091232fc17a8cd304aa1b6468e83570a72164217accbf180a14442a3853119aa15ec17a8356891314cc012810919a630e466c85d50911133e29f840885eb1c6c6b386db0dc60f1c18f88ab0d8a01ec2bb82f503da1f4426782bc8bab345412a45d18a72331a003c36b000e197c3ab8715087223fc2c940db8026036a08cc5391819036e08c80db0ba20aa42998c0a816b240405a45d18a7e046460245cf8552302a08cc013023115ce69f818884a315cc5d041198a7e036c08c82510b9e06c4299847f0a8217422e9c2a919e1173e128853305522e9a128c5390b9d038e0718250851b240c14686cb08721ca420f847508a9173e2e78ba08233150400980db023217542e945d7878207e22eac3c1022a005c61a85d1053614c465a45d38a7e046400b8c39053616f629c8cd48ae70f041c24119802604621bbc5731991046600d853f01b616f40868017023205dc1548d43198a14c42c88377198d17461548cb28b7b006c65f40db8026036a166c017187104561128d31059a045411e42f385e60bba06dc5bd01b6301a2dec0db0a6616f22e4c2250d961b7c2e445bd8a8216f465740db8a66197c39585d101b60bf22e8c53f05dd173e18e8cd481670e6421280b28b9b14ec63045cb83e634f2166c2250599171600385c48b9325ac1ac8ce88b8f00545d245c58b5200545d540e781ce37142c945c3884a0ac22dec66b0dbe08941ac8cde856b07c415a45bb998a32ac0f88cab04d2300a18ec00703620c722dac3bf06a516ce1b5835282db0efc0b645ad877e0e121a9c3530ed61c6c21087271106107228ec3bf1a2206de468838a831b06dc36087530a3a0632248c49111a5041661785a7185903c607881050fdd087e10f83e48597197c165409586d602521c0c44d0212050c20d893f00360e022d1cc550b4e314a213c40d0ead087e10f84268ab30cbc0c7c713031d135e11383bf075d13261cb84d689170efc4a340c9877e07e205cc1f1019202e2231c00f128d109e2318c5a87d30e5c0c787130e520cbc4bc808f0712109c21483e90992122a231c5331892317c1be8c58875f19c4231426f8362168a0f0c227077e0784304860d0aee09bc1c541e1877e089c1d7855903c1168e33484e48b430e5c0374599872e004c26bc65f09ad165e1cc80b28b2b06c44c6428d878e08b4146432b865635b22c9c36b0ebd06d62108dc8809b013436881b4839309c40e4441186d210ea1b6cc4d0b4e312a1aac63f05da11bc1534345877e089c1b641538b260d54206841102a60d122c9c7170e361b1c3938345081e0e222c3c3c11a950dee26d85e085a30b44091432d864a0cb4164400d83de003448640df81be0dea2c1c5a71851160623a8d308aff11f4673436d86da35440da444f996633dc15d8c5e820b13bc08243938bb2002c20f40ef893e0e4c22780ee870313dc1c0430b897a130420c4117822e0c2a1bac50f06e90f5e2c68bee81df0f5c0774119986e300c0a48c5680f303c403c403f857600fc36e811889af1cac38a8389081e3482103c72b040d0876226821d02110e0627a84d707020d822b6c4970ad9136600784d88afb12ec21a4555837a06fc05f4513872e1552233c4670a2514762da851c8a2f030c28b446b97d2169c5f643b7878e1c3c18f43858cbe1cac1c588d10d250df600982a98cc6197c39382078e2a245206ac46b01a9070e15483b68157081c1c2406380c602aa04bc1c30be614a41da837d012e10aa23fc22508fd0346033806903d603422bac2bb023115ce2d28cca8adf230403d440985de333a1c6c24319b90cd619a8c2884ff0e34649425188120632065c27f04a1031e06380ca8adb123c07644d9873e232a005c46d00150b961728bda831b06dc003818c861b0c9418640f9801203e2123c4bd09b108162668204831f004c0f886c10dbe346c0c781df03ba0a54123826b05e21bfa23bc013072e07c43868d2108ee1c4438a86db0e8e1b0c0ef81dd0aaa346c0c782f1048e0b5c3128295122d00ae00a802a886f119c21b45698c7e12322a7c54f19f1159e216854a81c733240718c6e81af2edc5da858d176500be180802e81ab12f426b80ec80f31cfc3d487a500f21e9a02fc05f01ae03543ed408783e6021a240c44d06c1) (q (ReplayFast.packedGroup 6 0x38e01380cb010a038c60980b917f616ac60881090a86127c60083ed17ed038e01380cb010a056463e8c69061a05ec624849f0212038a0bdc22d01c604242a18475007e31b20acc027019602140c18159002616ac116817b0342127c08483de8343319422681090836006c24784211716045c0268481125a31741b9856c82f708b40bd831d0a86006c5c941598306056400981a1189e127c08483cc834319942d586a7193a04242a184750341060e64f831d00362eba0bbc49f02120f220a1c4730a51032e04280450765021629f8027008a0d34648821318e1020e131806c808b0114041801b004a021406580270212050c0ab81d708ea05dc0048b8882ef00245d48b8b029210fa0a1c027004a002c0bb40838036020a05cc01317f1020e065818300121432022c01b0196140c11b838307be0094226841b004e042421980830702050c49f848109ee136c1c985e10a4a01140cc80ad018602e40348037075902e611a80ca81070f7c0658235089a106c2188109004a0e0c09a8499017207b40418069080e12020f6c44d083610c40a581ec846f032c10ec01308ad075e0048b80834315d4643418380122eb20abc0091721038e2d58c7a8197032c0d08c0d01c6055c0c1853707e230020d1c6cb0dbe0fd20d0c5310307173c065c183089a038c1a280cb0a7214cc2e941838346060c0128c42830706840ab818301c5070e0cc81d70335068e0d180250b4a31020d1c0e30502068423083ca834314e4065c2ef043a038c0d0866b0ec6113411d8537097209bc1e280cb08c10686071821d0cbe06841408cfb1a0608b40e141a181c611841e441838cbe1cac33586cb0342060c1408cfb09a6114c48141a1855208dc1408cf4830706840d181af030612e21b0c2690ffa11fa127c199049e066a10ec3df0a6208741cb81b286ab09c40cc43458cbe0f1411684610eca032a186c025186105de226817682af038c0ab853300720c2e32f820718e903260648c810b4e32120abc3df02ae0752177c02505d331142d38c4080e70e5c039426f99f2169c67e425999de169c6764255996e090e2d38cba83ab075463c423b855206ca11bc4610ba5002e226801b0212106c25d800b1afe0dfc2bc85f10a4d002e084844d083614f4240837300160e4c2f0851f008a08ec2c441ed861607b20fcc6170a2507b61d683ff07f20d820e1c3c50e561d942ab84548227310c2d285ab188d02c60588112836733dc2d38cf282ef0d5420d4157889a042420d8475084234c432f83b90e2a25bc24040e3804e055c0714159804a30ca071c2a901c62fec64b853119320dc408440e381c6197c3b28bfb193e327464b853102b23262071c2a901c6321a0abc5390a6605dc32f866305521cac6b38bff195208ac18983c500ae134c03d81eb072a055c5ec41778a820aa4232416f8552325a08bc53b022d0556191830c82a70ba428b414d84b2070a01cc187007104de191854881ef00242af40f1890e34c2071c537192d03262d585a5190502e607684930832130c25340b589ee03da058c4f3026e124c25340a186d212aa049c715081a0d22047c39902a501ce364838680c331cc01cc01300c2038c01c834d016a053404780b90a7e17ec0ce8177012606cc1b480a1002a01cc0b780c903f202c44c683bb111e063436086cb0ea616c40c5896b0a3607b40aa40b181e202c411385bc81e3033c0788c1e81932e8406482c48127171c66881b105b214e4675406181c600e40bb81ef046e024c35f8060846f038c047853f04fa33420bbc0390a7e05dc2a08cad0192067e29c8cb482ef023c1c240e3829a023c66e853f199e00e4064853919c100e600980b9004205dc05c823701c606cc1b78039000102d60478255187614fc61c819f0172150461a801517120d1429c8c3e80c306cc1b480b500c108de00a8b9e833f067c05c4177811e02e40108cc2829b004c12182370b5205dc68e80b9029a00846644243811e090a11bc0b9003a08da0cfc021003a30da0bec01b1741023e2a0808e81cf152c2b3842519c5023e29f80b902fa023c47d892908420054137802108720434177819f01ce102c2fd89ff13f62eac1f48533174d0bbe20585fb195633245758aef07d20ad62998cc484df008421c8ba101ce32fa0cfc0e7172505f600982b5017214fc0be826f174632bc66782ef033e337a177c1b105b20bba0bec17d06ce0dac0008757081a1b1c2c9436781720d9c05c8533131607c40108cc482fb05f4047810d17260f64207c423175505f629f817c87b317ec4ff89fb0a662e9c2ac8476877b126c0b4811c862b0c54657437d881e132a1b3c02119550d5e0f5855c811f004c047426f80423302047c08f04de0d5c2d682a9000e0ad42904357811e09bc29f80b9002a0d3e0038ba0811f150404742d9877e15cc272419f86d61652058c36b036213440cf826709aa1b2a047c53f043e02c41378ccf0bf619ac3ac834f195e337c0f88129011e16e4289408f8cbe1cac3358759072e07c4094808f11960e2457f8afb0a260b641de83bb06ce11e428c434f82ee32bc26b82ef8a623382137c26f004202e2137c2b504260bbc2a0826f0a620d061be8cc484df2e7c655826f198d0bbe0588cc0856b005405c427d8cbe1cac1cc84cb121e2352109c0b9004214fc65f40b18172171429f821f0426) (ReplayFast.packedGroup 6 0x2fa0a6c467086900be0e5830103ea05340178196845314a4256852c844719bc6a483f4843f082c0c2817f02c612d210cc4ef1ad503fe16084df01fe02fa0fcc2c1017d07de008855a83eb09ec0e5c1cb06a907b60c3803483ab007c01a41d383e6086205ac4f301690436086838a82a301646aa850080c307540a88035039e01820d5c3db094d063e0ea853901bd054600581510317037c63741518a720752086c6b30e49038e26e8172806b054c01a81d5006a038c638810d0a660c2a094c36906a5038e01a80e2821b00d417d40cf8cbe1c5438f83e0808b0a8c5f04035803208740a880351702011408680cf07c5043601a8c07037200d60a88035021a0f0409485330b6603da094c151021a0f0414580da821b00d42988045021a00d40a8834d02520dac29a85910ed6108449483b2825314d45d0410d881201be29f816a806b05440228035078204342d98ba7072e01bc39186c70eaa0cbc2108929175e008c20d8bab05ee07e45c381f5090a2db2086c3c105162e9c5d1839700de1c8c363840f065d00d601a804502a2062c094853b19ae334c11d8af715e604342fd8541125232b4210818f0b2504a60228035031605ac08681510bf6150429f8cd715e62bdc6698129031e32b20c5c53b174100d60228151031603dc01a85430765062e267853f019e2e8207bc1d3175500d60d98255006a09ba05cc3c707823412022c21d008a2e2c5fb81510cbe1c7c10f81f70b9901160a88045017230145c0865f0e2a23cc3bf80f7181614c460640b9808a05440c580b880e70f041b580728317001c12840b9808a054432f871f0e2a036c05c812999ae07b46674045846a01140a881290316197c38f81f70a6a14ec678412982a201140c5803503e2197c335890d0e2a1d6c36086df057614fc6808b1301f204a42c9418b831614d45d3418b83e219ac48686df057622ac163403583e222ac27182370dae00d40d5412983e204a43ba8359073a062c14a826b0b7e088c1148550846f0f1c115856f115501160228c510a86087a022c0451802054411a8c0511e6232c1cb8537181508d629f83e281730f040c44045846a05440228cad172632dc1e0836b046e16cc657404582a2011432f872b0e2a0d3c1e080b9122a14dc5d3423b8b4e336a022c1510cbe1c5406d82f3199e0dac3bf8044846b150c11a8cb6846f213c4b042358a7e090a116c2fd19bd084e2848baa83ef0f1c0c441ed8846164a0c1c131096225420a8c18302a2075e66685a71991070e08e84fb094d04ae10d812b065506d6199845d1ad9060e0058151052e16bc0a8800b0afd05460c181508363002c17d4183804e14fc65f8183198214cc1a041a192a211c426f4183804e0c1a064c49f019105ee06f8c7e819f0dac0674177872e03e20b8c2c905c20caa0a1c1430a5505ae23e829682b30da41b58bbc82a30bec0a7c00b18dd037e05b854103a901860308c6a816f02dc63b40b98e3e1cac38a8350816f31b405c8151029e0d3405b8383048a0efc17d8bf9045630c40ac823f0b5a003c14c8bd70246087c06f8788817302dc05c8159816e0bec2d68153803203ca0a7c0b705f6005c0a74151816e0bec00a814f843a16b20a0c36b0b69042600785ac817331f40f08c68816f31c405b82fb028214fc0a78109017230c463e84eb05220db2084c49f0172042400782b302420a6409a8bd6829f002400a8b8c82830bec0a0814f093e2fe4467825a8213042420f414f8a7e31f4275825d17f105060a0853f18fa13ac1d4801f18d1050600a82fb093e2e3408bc36b0193107c064841c816f005c05b8c70819f23ec49480c9887206d205bc2fb0046007406480cf171a31245fc8c6906d607dc05b40c98a7e127c08280c88227127c09a811d01d61a72084c439076d0416228841e81df157403f84b481c731e42d380cf8a7e31f2065c3c70d8901c61e3868e80af015c39481a2808b14dc66f403f871e0f52005c021001500b6007827c80170094005804517ee00fc005853b181a038c226803f008a054c065854304f214ec013823f00162fec5fa8c13180202dc15d82270db221ec4928d130059011602280ee8017002c022c543007d002e022800b00e20094077810480e300fc29d8027047e002c022840b069a043413c80cf0b8211340128153186630d461f8c45097202dc15d892510f601c436c8151029e344c22189030e7a0a3c33c8282819f009402281130017011401f853b019e03bc07185c1004e002c62784b90341002e06780ef01c611340a9803f0a760114013823f04f2002c0a481090836123c24b801b0842045c240892d02b614d42b68373080e056422782b105ca050403480c3054e070c191864682b321ec44b80770f65054e0b8816b06121782077c03f0d3a00fc077849f0016111422485350132129c20e8153049d038e02283de8197113422f40458a7e00fe02283ab008a336c01f800b003614e42a08045195a2e8466a808580120fc2026c271017d00fe02280271921002e0128045007e14ec60280271922021466c844d0836006c00584211742334402682250a7a32b2042c03f0a7601146388027192200e42d58cda807f0214065802701c631dc64c803f004a30fa01fc01319fa303401f81770b9900fe0ac8cfb0212150c23a8cb5097200fa0acc66b0d96349c0d8801b1751)))) (q (q (ReplayFast.packedGroup 6 0xf9412d829b0872106c20f8421086211d424b815f013215b407b80a700d6005c03481eb188a04940244095893e04d408981aa811700e429d826f044e005419e80f6810b00e40b583df0706004c09d808507c6089404583e504d208f40f882bb08f5022e24f841d020a02c420f40858072004c0008095015501560c7803908d6001c29d8084800f063c00980390766001c0bb80f700aa0f9408a814880ab00e40b583df03b601542358135002e00540d583e308ea1264112808b0b0e0c841598173096905de01c816b002605040bb826f0a6206ca02ac03903de0e6428a868704de03dc2988054822b0f0408a4007831e00e41d9816b000e0f8c11280570cde0d640be81b2800f05ac00a800701ed063e022818e814b01fc05284470239062e01c81d682fb089402280610072076c0ce8265076605f41e0853103c208fc1228c2b1a0209b448d410b807205aa042c045031614fc19c822704dd02062988cd480af0f0438f872b036e1d3a022c057008a02140cf40458216011402b819d07de141c13b84e105c202040fe410b810a015c614810b010a015c0d1410b810a015c60e808500ae307c0428057179e042c1cc8057010a011429e82cb184d02160228543010906961f7850708b102160428045025315040b54085808a0214086c54107650216022800b0a8202140eb40ab802a03da042c011008a04342a085370a7a080c00580850af6093c09480f712e20962040c08101550436005804500ae042c0868be919ae33241cc82cb0a7a33e2086c0450a6e043402b810b04fa0692086ccd3021a2f7a0d2c2f917c902160228541002a071a022c0450a7e021412a41a38a7e0a7a042c08500ae01140d1853f1855068e02b8582833f002c19a4085808a14fc02280110a760fc41374045808a0c540228255001632ac0e5819e808b02140228c0500ae307c0088360810b005402284090016011402b8ba1183e335c65f837903490116022808501cf14cc0b54085808a015c11680e7072e0cd400888d4809f00441544045809e01140d18084835f00f403341a3806e0734299800b02fa09640fb81d6810b002c02b81af010a332460e8cc511ce174438981a2810b06bc00a8237010a14e46784085801614e4606857b044a02120d7c00b03ae06cc0a48397082208941e082590ac222f2027c1af0a6606bc0058057009e309460e8177170d013e02b85030016013c1218cc505f23322121c3f10a7205dc678404f80162e9c5cf8397009e0b120d7c045038e00dc0d7800b01ee05f416c81d6838f002c07b81b302ee075a037c00b03ad0116022853304aa011429983b3038e006c03741c7808a14cc0e341f786d2090a0e3c04508d605f41cc804f03ad05f6298826e808b05f4204817d008a015c073859682fb015c0be8bdf183e335c0868cd282fb00b402b810b179e2fa416e8be480ab06cc02a8149802a0f8a02ac3c100a904ee2c18c2a821b0e7c17b410b801e00445e740c383e6243205ec00500062f4a059c421056101be02b806f016602f45c98b6d170e2e7c0058ba3058a14fc299822702fa2e9c15c869a817b02cc03780570a06030c005810b195e14fc05e410b8a7e002c02b810b179e2f845ef842511ea14cc5f2410b925e19ac39586df0016015c29985390216043460f85c319a504361be85968217337c2e58ce0818714fc5ee8cbf00ae30741cc81f7005a3302059c06f03ae023e005816a80df01bc5b6806f00ae140c10980f717420e6416582c480df01bc02b8503079d01be02b816b011e01bc5d18be101f20e64204408f8a0614fc047836b16da2e1c0598ba0811f023c2128252811f307c0478bce817b306c5ed80b31959024e32f80930ead01ae1d1810a80af09cc12e800b00ae02f400a806b0446030c1f183b3002e075c045c255044a0f0404583e5022a264c622814912ba0a746a183431ac9022e1288475021a151404583568187015c12e800b03ae097405e8273002e015c035822304d600541f2825507c614ec112826f078e068c345895d05d102f605e805704ba11ac2a180c2817b09cc00a80bc818700b41d940bd80ae095423583e3001e0d82035c2030a6e071c1d383ef0a8600f41318d5700d604ec06183ad017a1072139c25d0016015c0eb825d00ae0f4c07b426b893e0942131c2c1026a05540fe425d80ae05aa128c135098a1d42111c273114d06261b4894280af14fc2a081890016015c2e8818900ae067c005853919aa0f4c16280150af6303411280850a6633c2042c397082222f42b08cea80af06240058085195632fc11180151806015c1cb82b48447002c5cf800903461c4c3948915056902160c481cb046e021466b822317bd02161138189046e15ac005808517420054091857b180a31640d1868b12ba0b32111c227046e17ec00782230e2a11ec1cf81510b6e0d2a0e5c56b195a0efc0168bdb04a22e4c00a8c0109720a340d780371966072c2088725075e32c2128ccad049f00242d9423b884224a462841898a7e06241d2801b0a72150418a80db010a153a0c4c541062a0624204838d06d208ec121c1a3077e1a520c4c541062a102411d84d703460efc36c871d1a7a06240f5897101b508ee29c854e809f013c0d1423783461c74394851c846b02fc0bf81f582ce12d20e5cc010b4232ca0e4c185032d071e21781c70392) (q (ReplayFast.packedGroup 6 0x12400a84b502e212541de860f0052006c0ea8073005603b401b843701760ab40414021802a04d40108047007900860b48029026a008421a8172804300cc00d81d5002a00ac3e282e7026a10dc01b80bb055a060c2368021007b01fc0344021802a00840f58029072a1594297803d05da00fa01ec01b00520e941c680db03a2037a01bc01b009204d4021403382d200a400d802b05ce0054024813504a2129429a80428057007400a8029026a00ac02382f4805704d403489510052068421a84bb00fe047200dc049005204d400d801500561d4408e816702c205c4019820b030a0cc413881a1086a01fc2608068806700ac3a88135003604740b38049002a05840b882bf005225544668047017e09c417a402b8056126c019402b805200ac24a816a8057014c4aa801b007a028c01b802b0052129407681a104e205fc0fa818480a7006c01e80a30056005401484bd015e1294111850f046900f601b802b026a019c0348215097a0eb201bc01b002a00a409a84ff0a0a0074031402b8056012429f80b0805700a4251816a803700cc09a801b011201a200dc037002e04d400d84f3097a129a00dc395007a082c10a8037026a011400c8c9b17f6006c024802905ea09c40c2817f02aa1d4425a84af08ea00ac0a38053075a324420083890b121c940af8d43031e01f2044c03d041600dc00b801900e604d4014803b02620314026843508de05fc21b84b500a6020e2ee803e807b00dc2ae803d032d00de09a8089011e13f4282833b012a129c25183ad042a00dc041855c812b023c2828095043e15742348196811f022409a808f012a087c4aa80d501da130425e8131033e047204ac0fd04e2137a047c029026a0cdc2be84a6811300a409a84f309ea126c08e816500c710d419b404d89e612ec25340498a8200ca023c4fd09820cda019c16b005304d4014853f093e01240898751023a0054181854302e100a609a80c7084210cc2188029003e005400e80a500ce01a40f58395006605a40a580470ea20acc0268043008a055c1a587110db6077c643404d805204d4063843308620294033804703ce1d42023c135018e10cc2188029014a01a401981690296059c033801f003a01cc00a84a1082a011c1678100808f04d4021818504e2025426f4043836a04aa019c135018e10cc2188029014a01a4033801d002a12d4023811d048e02240f1830102e100a60638431086604d40918029006601a4053804c8067031c0148017016a10c4021812300c600cc047812301820b8c26340c1826a1d44071849906420c940a5821a811f00a40638123008602d4031803300a610cc047801700e604d410483ad09ee129c20a8100806710c409a84b5023a0b8c24c815b029603a40ff80ff018200ca05ac123018e10c421980d5009b03b424c83db07bd010e0148135008606bc0cb4043811e01146488029002e048c0638431086604d40f58203016211d424c80ed014e01a4015815b0802013425a80cd008600cc26f404d8566034412a4029811e048c06384310866002c09a802901ca02d407680d503d6034c0228c910416080c1088bfb016211d4087804d096a0acc1648301060a03aa026c0dd02c6013426f410f991a2e3c0048c8881d705745fd40d3818e04d404780e5016a0394218843301da0354091800b0052043c26f8d71055a04d415080d301d60c8c27485dd07bd034e069811c821f03f406e84b505c603a40ff81f881d30b8c18c82c881cb002c0148123086204d40728209042e094424c841501d2058c17f84b5060a04062f083de81d3083c10b8209059202fc25a80fd01d2137c15685df07bd03960918955096e052c192853709320594168408f806a0064072808f042a0c9425b40e58046006401a8123018e10c42198135016a03b406a82030422068c19182ff1ada1f040aa81ac81ab15742018954818f031c0c080fa818f031c09a82031aae14dc4aa811f021d031e4a88131055604d4063855d12aa067c201811d01aa106a063c1350202039400e80c681cb040409a80e50046031a072c1010262002c01480e50835057606881df038a0ff436f85890e52057c1c541019252254417382510926126423a81eb0262002c09a8019002a005c01d810100d203b41ca815d029610040d1832502aa086c0228c9107121cac3378043096a0acc0ef8254808701a41ca8bfb07ba162412a80431931068e16480e2833f037409a855d024201fc0368d6b064a0b6a0c7c5a907a105ce0b98015066d062e09a806904be25520c0c95102620aac0c18d7102fb0b8407741778b4e326a090c03b0ab903ee0c1813512a204c419082e101ea03ec0714073826a0bfc14482a50542137a004c00900e5046e29f8c9081c70484071811a818b09c4062415f82be32841e28ca282bf0f1c1e08ca4829314142fa842a812313e404880be811f35bc0c0808f032d04ee2c586ac81e30efc0784115820a06e460a410581360f8a058c22304a1026e04d80ab8016300a04dc0ab0a6614e429f8c0d00322e04602809b011502ae5fd8099808a00e4030409585560abc0cc408f8aaa06043ec408b877e148a042c53f00d7169c64f405580aa00e4047800680ab01140d88007800e062c003804518dd012609a8113093e070a003c007031e004c01c83df02d60154042853b04de022c1f183c7012a) (ReplayFast.packedGroup 6 0x124015802d0b4e015464f853902123262015c049005a169c02a802a8093003403284750092003c00283a104760952032c0b3083901260028049093e32b2024c00518b212742d1402d805a001465b402d873e003400781f3056200b402e86830eb2140425986df00b20adc17882d703a61894032878a805b003c01685010cd61d62016c02d09b201d43c9858f08b60e7c07c800f06ca0da4024890700b501266a681f300b2092404e866b11561d6431a8552805b003c30180c2801b00b4044807f001a003c03981d519ee11040678759009233ba044c02d00fe003c03981d50882033c3ac80890a7e334c29c85ad19e1022600782b10552012421083fb19a100b6044807f001a01540168c9e811301fc02a808380e6325a03fc07f0a7e003c040c073000a32cc1548cac80ff00340028cba805b0e7c00788d5005a10841fd8c9080fb001461a400d8bf6001412a82bb00aa003c0398175001a033c0f581f319d231d41da8c9680e701cc03e800b00fe14c429a808100322ea4127801f0af501fe00c80f300fe14d42d68ba080ff03cc29981410a6a0eca03ec53300f30014035407380163324299835e80db2e4464c801b02ae0502035c25500aa00f2030cc9b00bf169c0154053800a0952026c01f020901260f9839f09b2154c1b1813a808f036418b83b4807f00741da402b80563242019cc8f1722002464b401b800a002c00d8caa800b000c00280390a6e06cc01982a9009100ce0098005800601140308015000a012429b8b8d043a041c63a4005800601140a74003807e0134036806b000606fc0cc82a103ca06b2001c04d00da01ac100803f003200142668033034a02a429b8023004e150c2a081030a7a02fc119805304ee06640d48047023204fc1748003048a15ec039805f180601e45cf405f8d26017c1f2812708d501ce60b8c1d1856309c0788c1e808f0c44023406d83ce00cc0268375033501ae026803f032e069c0f44005803e00fa001c0f7000a000c05e85a717a101a61ed844b06f5019e202859e80c72f045d88b83177a2efc0ac824a806700cc024c543021900ce026803f099a012400c8203076a007c036813900c609c42a0803307bd018e1f7804c809301240944053876a0364143801c806700fc02684cd017e08cc143848d035a0c140194049809a00fc102803f009a007c2668019015214dc01185430646150402484ed033635b40f5853d024a1674031800b01e6014c0168bf080a7002c1228397040e0414342805300ba0f145f94049809a00fc19182330a82019c1da819703d206a40244067809a00fc2a08233032206b414383de80c70f8c07b83c101e616ca029c3b100a6018c06b8399011a1f4a031cbf107ae2fca029c3b1135a0e641cb8bf0809b075401f4049860a011e24683de803b00740e08143095a052413040438a0a17d200ec01d0a9a12b42154041802a2e4201fcc9b0a8201aa01ec177193d00760df801c80770114648403784560efc27188bd06860c4a003c00700720952019c19103d100ae29f8c9e804b13e40124007808a001c6364029837a065a012c01f0332090419182768043011464d8045065100762a685288037015464740178092005c2ae80d5004a008400d84df006e048425a832d015a0074191802a803b006c00b84df0242157409a803701aa012401284b5065a02b400e8170803700940248029002e03540108955097a03b426e84b5003600ca010c017003613f427a81a1007600f425a845d0042139c25b403d804a068400d8049006500ee01280170342006c02480ef0067105c0884029804a01243a882e104a1009601d801d003600a40ea801701aa255401284bd093603b401d8135086e01cc01e846f006603ba01ec01b002e03544aa8025097a126c076803b034205f40c1403b802e25541ca801b03aa00942518099192211d41c487230d8e018407d84210e6d009609a811d004a00de00b80d512aa15744a884df0342130409080ed02d2059405683331ad500963a882bf003600940c1875105860afc09a811d003609d400b8955098200a419984b7086a13d42734025826a047400b807f0ab9005e0248017064200943a882c304a100ae00a801d1ad5009609a802509fa13fc25d84bd026201a401d8135066e007419d4025802e00861918321003600a413a82f4802f012409a8021002e038c17182c90a7e005c09a80210052012400d81d503d6038c15982e30592026401b83951922009423a84a709ea13cc01583ad041e10d4198403780560084014801b03aa04d400b80e305c60124164807300d2062c19d80bf007604c426f804d055a10d427a8437094e00ce307808280570084014801b03aa04d400b80e305c601241648099056607ac27f84f70a0a129c23a84a3192200941ca8069014e018a012c3eb190d005e0108017004a00cc07a802a8067005c00d802100c207ac01481350066099c01b80fd0262108409684350a0a0cec1ca8db2806f006c13a8033804a00ae06e84de804b009400b804900360754010804103d604d425a811d05660b8c16484750946183c24a849b0132324401581a101da03ac643402b826a047425a82e300920b2424a8029005603f4150814d026100ae00d84b505c609d2010c01d026a008408e8049002a12d40b88495005200ac00a850500c500ae09a8021023a))) (q (q (ReplayFast.packedGroup 5 0x6e003801b003200f200dc01b0026001c0068ba9172207541da801f03d603cc1898b80803700441b5807904de004c008800d03aa0ed400f81eb09c60f8a009c007001e00340088073000a32cc65a8c87003207545c980d90442007c0118c0100fa00241e380f306d632b418d80c918a1001e002800b00aa001a007c011001e037c00d8073002600a464b802d05523242016c01b000a14fc03540298022003c06f800500b9003e022801b001a00440028c87005a003c0e68b9102ae0504030400f801a006c008804500e60014643802d1936065c0f5800b0452014420f85a7193e1274007801d806e041400a806c8037013400881d5001a01cc00e828503820a1c0e4802900360ed40f584e306c61ab4048859b04c100a6008807319e200ac5f3401b802201cc0028cb300922f6a008c01b001a0064008800b198e07541da801f03d603cc18980aa803b07540e0801d0052065415081430062010c2cf40318286019c296400d801a002c01880391986002c6638073198a163400f80ab045601bc29f8cbf0af60a4a01cc00d003500c6006801180160014655400f992200ec01c817a801b003c0068005196100360078055192a0034007801f181233ac0118c3b0022308c00b8c5d02a60d1a008c01100e20dac00c8ba4801b00340078be2805b015464c400f86d2003c002802d0096011464d801f022a10ec02c8031197901661b480050a7e0954137822b049500c61b4843b017200c4682404b81be0754002805b193500b6007802d01be012c0ea805f000a016a025c369000a0e5c21d804b02da1c4c0c6805900bb067402dc03900d5016602c8015175101660f68bfa805b0f4c016403184560282016c00f00620da402c843b005a303202cc00f00b200c403980050016006402d8213172e2e0c115806280b72f0429f85a717950166018804506d22fec21d8085007500c6022801f1932017c016c3970311003e0398ce900e60014659800d001e00b41b4818700e633c400f8c0b09c608ac32583c70e36359c36d86e300f60c7c06584f1049a0b4c1fb860903f633dc373853f01c2334c127809e805b0114041400f80e607540168c96801b00c4015800d001e01cc6748c5f19e2016424f8019022e2e9a02cc00f064e122c6694031806200ac0414031805600b6039800500aa32ca015c04903e600b41cf800d001e169c015819d00ca0d2c0bc87110d021b6c3a3805b00ba016415b850104920fdc16f82f1057a1bec37c80e10dd6163c018809d045e15c40ec403187ee22ac03b8463006101960f9839f001e16dc214842d02a214043ac875b0d0619bc02e82b705aa0bc46c5812e8057) (ReplayFast.packedGroup 4 0x1c0028035003200040d6823904620832000c00d000e001401a800f026e004c034800b003606fc0de85550ad20614281839100021b1c00e83490a761084254841c803b001427f813d067e04ca00dc005001a001c0d6801b01ea09dc15685850bb5006e00381ad044200d40c9850303d619ac36f81dd0a76020200bc285097e0d6a009c01f000e14ec002801700e6002c0098cc5197e013c60e4013800e006c29d80730a7206cc00983b280370064003853901ed004e00483e280232e2461e8bf5001230e2007c1c1012e0f9a002c01f000e14e403981b3000a00ac2354005803201cc002800b199a2f746558b9f19923314055839f0c2e021c2858500801b002c1bb83df0a7e007c04d801907860f04127839a800f001c00d800d030e075408d800d0026001c0088073030e075464b81f1003a3262006c00d002201cc00280b7001e00fc00d8025013614fc01440258022006c00380730a7e0092007c0110036001c039853f001e009600f8c97193232441cb808b0081003e0068011000a02dc00d853f0026003c039800b013615ec01481c101b20ed4023809704ae0fcc01286d90dbe07240cc8491005e3474394830f05d61784309843908ea158c1c58cd48053004400280b70026001c006807300163264648822b00ae19bc0ee85610065)) (q (ReplayFast.packedGroup 3 0x102427180050012341a002c0f307060014008400f801a0004010400d80020bea001c001001e00340858002801f00040068003008a31cc0068003008a073a006c0010629002e000827e800f00041d24005828a06e2000c007000a000404c8052800f0154000c0011936169c64f8539000d0016002853b000d001600280010076011400a800100e6325c0ab82a8800b00540008073043a020402a816f1921000600f800103520064005800d000a00d400084bf002e03d40c9400b803200340028023006a0004142828704320d742aa81c8800300d400680070046001400c8001001607040df81bd026e02fc10c835c8017) (ReplayFast.packedGroup 2 0x80550005000600581d5030e003400780050002039a002c0050012006401380f30722024c00340098012009c0034009803e00040dd8011003200040b580db0012133a008c00119bd001600180010032008c1da8027003e07ac003816b01b606ec29f853906d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25602 : (runProg 6 (evenMask 217) (s25602,get4 s25602 0) p25602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  intro h5 h9 h25 h34 h50 h57 h67 h89 h98 h117 h122
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have good : Claims4 f s25602 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5058,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1126,Z5994,Z1126,Z1126⟩,⟨(R u112 Z2070 112),(R (R Z7107 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3109⟩,⟨⟨(R u67 Z332 67),Z5230,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1380,Z6260,Z1380,Z1380⟩,⟨Z2311,(R Z7564 u122 122),Z2311,Z2311⟩,Z3375⟩,⟨⟨Z606,Z5427,Z606,Z606⟩,⟨(R u96 Z1600 96),(R (R Z6508 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7731 u25 25) u89 89) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5733,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1870 u98 98),(R (R Z6737 u25 25) u89 89),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2823,Z3862⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5083,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1148,Z6040,Z1148,Z1148⟩,⟨Z2136,(R (R Z7241 u25 25) u89 89),Z2136,Z2136⟩,Z3175⟩,⟨⟨Z380,Z5265,Z380,Z380⟩,⟨(R u96 Z1440 96),Z6320,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2340,Z7597,Z2340,Z2340⟩,Z3436⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5529,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z6584,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2672,Z3658⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5775,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1948,(R (R Z6831 u25 25) u89 89),Z1948,Z1948⟩,Z2891,Z3885⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5140,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1198,Z6116,Z1198,Z1198⟩,⟨Z2212,(R (R (R Z7350 u25 25) u89 89) u122 122),Z2212,Z2212⟩,Z3250⟩,⟨⟨Z501,Z5312,Z501,Z501⟩,⟨Z1506,Z6424,Z1506,Z1506⟩,⟨(R u112 Z2385 112),(R (R Z7698 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3495⟩,⟨⟨Z720,Z5576,Z720,Z720⟩,⟨(R u34 Z1723 34),Z6632,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u117 (R u113 Z2725 113) 117),Z3741⟩,⟨⟨Z1019,Z5837,Z1019,Z1019⟩,⟨Z1990,Z6859,Z1990,Z1990⟩,Z2999,Z4822⟩⟩,⟨⟨⟨Z288,Z5184,Z288,Z288⟩,⟨(R u96 Z1242 96),Z6154,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2259 48),(R (R Z7440 u25 25) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3320⟩,⟨⟨Z545,Z5368,Z545,Z545⟩,⟨(R u96 Z1546 96),Z6478,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2435 112),(R (R Z7714 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3525⟩,⟨⟨Z761,Z5679,Z761,Z761⟩,⟨(R (R Z1812 u97 97) u115 115),Z6696,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2774,Z3823⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5930,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2027,(R (R Z6985 u25 25) u89 89),Z2027,Z2027⟩,(R (R Z3051 u115 115) u121 121),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5062,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1131,Z6004,Z1131,Z1131⟩,⟨(R u112 Z2076 112),(R (R Z7122 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z350 u69 69),Z5247,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1407 u89 89),Z6272,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2317,Z7569,Z2317,Z2317⟩,Z3385⟩,⟨⟨Z616,Z5459,Z616,Z616⟩,⟨(R u96 Z1604 96),(R (R Z6518 u25 25) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2483 112),Z3619⟩,⟨⟨Z894,Z5745,Z894,Z894⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6768 u25 25) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2838 u115 115),Z3868⟩⟩,⟨⟨⟨(R u67 Z139 67),Z5100,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1162,Z6054,Z1162,Z1162⟩,⟨(R u34 Z2153 34),(R (R (R Z7245 u25 25) u89 89) u122 122),(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3184⟩,⟨⟨Z400,Z5272,Z400,Z400⟩,⟨(R u96 Z1450 96),Z6348,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2345,Z7623,Z2345,Z2345⟩,Z3447⟩,⟨⟨Z678,Z5543,Z678,Z678⟩,⟨(R u96 Z1647 96),Z6596,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2676 u114 114) u115 115),Z3668⟩,⟨⟨(R u67 Z970 67),Z5787,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1966,(R (R Z6835 u25 25) u89 89),Z1966,Z1966⟩,(R u57 (R u49 Z2901 49) 57),Z4743⟩⟩,⟨⟨⟨Z185,Z5144,Z185,Z185⟩,⟨(R u32 Z1209 32),Z6124,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2226,(R (R Z7400 u25 25) u89 89),Z2226,Z2226⟩,Z3262⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5330,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R Z1514 u89 89),Z6436,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2403 48),(R (R (R Z7702 u25 25) u89 89) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3503⟩,⟨⟨Z735,Z5585,Z735,Z735⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),Z6660,(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,Z2748,Z3760⟩,⟨⟨Z1029,Z5859,Z1029,Z1029⟩,⟨Z1997,Z6879,Z1997,Z1997⟩,Z3009,Z4854⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5191,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1324,Z6162,Z1324,Z1324⟩,⟨(R u112 Z2274 112),(R (R Z7490 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3325⟩,⟨⟨(R u67 Z555 67),Z5381,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1557 96),Z6488,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2458 48),(R (R Z7718 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3534⟩,⟨⟨Z765,Z5686,Z765,Z765⟩,⟨(R u34 Z1821 34),(R Z6708 u122 122),(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R Z2786 u114 114),Z3827⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5954,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u48 Z2035 48),(R (R (R Z6989 u25 25) u89 89) u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3067,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5066,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1138,Z6014,Z1138,Z1138⟩,⟨(R u57 Z2095 57),(R (R Z7126 u25 25) u89 89),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z3151 117)⟩,⟨⟨Z357,Z5257,Z357,Z357⟩,⟨(R u32 Z1419 32),(R Z6282 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2327,(R (R Z7580 u25 25) u89 89),Z2327,Z2327⟩,Z3394⟩,⟨⟨Z622,Z5484,Z622,Z622⟩,⟨(R u96 Z1608 96),(R (R Z6528 u25 25) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2628,Z3635⟩,⟨⟨Z920,Z5751,Z920,Z920⟩,⟨(R u117 Z1905 117),(R (R Z6807 u25 25) u89 89),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2862,Z3876⟩⟩,⟨⟨⟨Z158,Z5110,Z158,Z158⟩,⟨Z1181,Z6080,Z1181,Z1181⟩,⟨Z2166,(R (R Z7309 u25 25) u89 89),Z2166,Z2166⟩,Z3211⟩,⟨⟨Z459,Z5287,Z459,Z459⟩,⟨(R u96 Z1457 96),(R Z6390 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),(R (R Z7637 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3455⟩,⟨⟨Z695,Z5551,Z695,Z695⟩,⟨(R u96 Z1651 96),Z6610,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u117 (R u113 Z2708 113) 117),Z3680⟩,⟨⟨Z992,Z5814,Z992,Z992⟩,⟨(R Z1973 u98 98),Z6848,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u57 (R Z2916 u25 25) 57),Z4763⟩⟩,⟨⟨⟨Z247,Z5149,Z247,Z247⟩,⟨(R u32 Z1218 32),Z6134,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2231,(R (R Z7423 u25 25) u89 89),Z2231,Z2231⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z518,Z5337,Z518,Z518⟩,⟨(R Z1518 u89 89),(R (R Z6450 u25 25) u89 89),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2408 48),(R (R Z7706 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3512⟩,⟨⟨Z739,Z5608,Z739,Z739⟩,⟨(R (R Z1787 u3 3) u33 33),Z6672,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R Z2756 u50 50) u53 53),Z3764⟩,⟨⟨Z1037,Z5867,Z1037,Z1037⟩,⟨Z2009,(R Z6914 u122 122),Z2009,Z2009⟩,Z3031,Z4867⟩⟩,⟨⟨⟨Z300,Z5198,Z300,Z300⟩,⟨Z1347,Z6178,Z1347,Z1347⟩,⟨(R u112 Z2281 112),(R (R Z7514 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3331⟩,⟨⟨Z567,Z5404,Z567,Z567⟩,⟨(R u32 Z1574 32),(R (R Z6500 u25 25) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2471 48),(R (R Z7723 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3566⟩,⟨⟨Z774,Z5697,Z774,Z774⟩,⟨Z1843,Z6723,Z1843,Z1843⟩,Z2797,Z3831⟩,⟨⟨Z1102,Z5964,Z1102,Z1102⟩,⟨(R u48 Z2045 48),Z7004,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3086,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5070,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1142,Z6022,Z1142,Z1142⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7204 u25 25) u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3164⟩,⟨⟨Z374,Z5261,Z374,Z374⟩,⟨(R u32 Z1426 32),Z6290,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2334,(R (R Z7584 u25 25) u89 89),Z2334,Z2334⟩,Z3417⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5508,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1631 32),Z6570,(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2648,Z3644⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5764,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u34 Z1931 34),Z6823,(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z2867,Z3880⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5133,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1192,(R Z6090 u122 122),Z1192,Z1192⟩,⟨Z2189,(R (R Z7345 u25 25) u89 89),Z2189,Z2189⟩,Z3233⟩,⟨⟨Z475,Z5305,Z475,Z475⟩,⟨Z1482,(R (R Z6406 u25 25) u89 89),Z1482,Z1482⟩,⟨(R u48 Z2364 48),(R (R Z7641 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3462⟩,⟨⟨Z714,Z5564,Z714,Z714⟩,⟨(R u96 Z1655 96),(R Z6618 u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u117 (R u113 Z2718 113) 117),Z3716⟩,⟨⟨Z1014,Z5827,Z1014,Z1014⟩,⟨Z1977,(R Z6853 u122 122),Z1977,Z1977⟩,(R u57 Z2953 57),Z4784⟩⟩,⟨⟨⟨Z267,Z5167,Z267,Z267⟩,⟨(R u96 Z1232 96),Z6146,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2249 48),(R (R Z7436 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5357,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z6462,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),(R (R Z7710 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3519⟩,⟨⟨Z743,Z5658,Z743,Z743⟩,⟨Z1796,Z6684,Z1796,Z1796⟩,(R u117 Z2764 117),Z3816⟩,⟨⟨Z1041,Z5872,Z1041,Z1041⟩,⟨Z2020,Z6966,Z2020,Z2020⟩,(R (R Z3046 u115 115) u121 121),Z4903⟩⟩,⟨⟨⟨Z320,Z5217,Z320,Z320⟩,⟨(R (R Z1357 u89 89) u122 122),(R Z6224 u122 122),(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2304,(R (R (R Z7519 u25 25) u89 89) u122 122),Z2304,Z2304⟩,Z3339⟩,⟨⟨Z591,Z5416,Z591,Z591⟩,⟨(R u32 Z1580 32),(R (R Z6504 u25 25) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7727 u25 25) u89 89) u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3594⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5707,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1866 u98 98),(R Z6728 u122 122),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u117 Z2816 117),Z3858⟩,⟨⟨Z1119,Z5982,Z1119,Z1119⟩,⟨(R u112 Z2058 112),(R (R Z7084 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3104 u122 122),Z5053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5059,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,Z5996,Z1127,Z1127⟩,⟨(R u112 Z2071 112),(R (R Z7119 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u67 Z333 67),Z5231,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R Z1383 u25 25),Z6262,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2313,(R Z7565 u122 122),Z2313,Z2313⟩,Z3378⟩,⟨⟨Z612,Z5429,Z612,Z612⟩,⟨(R u96 Z1601 96),(R (R Z6510 u25 25) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),(R (R Z7732 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5738,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,Z6740,Z1871,Z1871⟩,(R u117 Z2827 117),Z3863⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5091,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1151,Z6042,Z1151,Z1151⟩,⟨(R u34 Z2144 34),(R (R Z7242 u25 25) u89 89),(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3176⟩,⟨⟨Z382,Z5266,Z382,Z382⟩,⟨(R u96 Z1444 96),Z6328,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2341,Z7601,Z2341,Z2341⟩,Z3437⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5531,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z6586,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2673,Z3661⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5776,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1954,(R (R Z6832 u25 25) u89 89),Z1954,Z1954⟩,Z2892,Z3886⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5141,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1199,Z6118,Z1199,Z1199⟩,⟨Z2215,(R (R Z7351 u25 25) u89 89),Z2215,Z2215⟩,Z3255⟩,⟨⟨Z504,Z5313,Z504,Z504⟩,⟨Z1508,Z6428,Z1508,Z1508⟩,⟨(R u112 Z2387 112),(R (R Z7699 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3496⟩,⟨⟨Z721,Z5581,Z721,Z721⟩,⟨(R u34 Z1725 34),Z6640,(R u34 Z1725 34),(R u34 Z1725 34)⟩,(R u117 (R u113 Z2726 113) 117),Z3756⟩,⟨⟨Z1024,Z5849,Z1024,Z1024⟩,⟨Z1992,(R Z6860 u122 122),Z1992,Z1992⟩,(R u57 Z3000 57),Z4843⟩⟩,⟨⟨⟨Z289,Z5185,Z289,Z289⟩,⟨(R u96 Z1244 96),Z6156,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z7441 u25 25) u89 89) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3321⟩,⟨⟨(R u67 Z546 67),Z5373,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1547 96),Z6480,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7715 u25 25) u89 89) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3528⟩,⟨⟨Z762,Z5681,Z762,Z762⟩,⟨Z1818,Z6698,Z1818,Z1818⟩,Z2775,Z3824⟩,⟨⟨Z1070,Z5934,Z1070,Z1070⟩,⟨Z2028,(R (R Z6986 u25 25) u89 89),Z2028,Z2028⟩,Z3054,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5063,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1133,Z6006,Z1133,Z1133⟩,⟨Z2083,(R (R Z7123 u25 25) u89 89),Z2083,Z2083⟩,Z3121⟩,⟨⟨Z353,Z5252,Z353,Z353⟩,⟨(R Z1409 u89 89),Z6274,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2318,Z7571,Z2318,Z2318⟩,Z3388⟩,⟨⟨Z617,Z5464,Z617,Z617⟩,⟨(R u96 Z1605 96),(R (R Z6520 u25 25) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2484 112),Z3620⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5746,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6782 u25 25) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2840,Z3873⟩⟩,⟨⟨⟨Z141,Z5103,Z141,Z141⟩,⟨Z1164,Z6056,Z1164,Z1164⟩,⟨Z2155,(R (R Z7247 u25 25) u89 89),Z2155,Z2155⟩,(R Z3207 u122 122)⟩,⟨⟨Z403,Z5274,Z403,Z403⟩,⟨(R u96 Z1451 96),Z6352,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2349 48),(R (R Z7634 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3451⟩,⟨⟨Z679,Z5547,Z679,Z679⟩,⟨(R u96 Z1648 96),Z6602,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2677 u114 114) u115 115),Z3670⟩,⟨⟨(R u67 Z979 67),Z5788,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1970,(R (R (R Z6836 u25 25) u89 89) u122 122),Z1970,Z1970⟩,(R u57 (R u49 Z2904 49) 57),Z4751⟩⟩,⟨⟨⟨Z186,Z5145,Z186,Z186⟩,⟨(R u32 Z1210 32),(R (R Z6125 u25 25) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2227,(R Z7408 u122 122),Z2227,Z2227⟩,Z3264⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5332,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1515 u89 89),(R Z6440 u122 122),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2404 48),(R (R Z7703 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3505⟩,⟨⟨Z736,Z5586,Z736,Z736⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),(R Z6664 u122 122),(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,Z2749,Z3761⟩,⟨⟨Z1030,Z5861,Z1030,Z1030⟩,⟨Z1999,Z6880,Z1999,Z1999⟩,(R u57 Z3011 57),Z4860⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5193,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1325,Z6164,Z1325,Z1325⟩,⟨(R u112 Z2275 112),Z7494,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3326⟩,⟨⟨(R u67 Z556 67),Z5391,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1558 96),(R (R Z6497 u25 25) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2462 48),(R (R Z7719 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3540⟩,⟨⟨Z771,Z5692,Z771,Z771⟩,⟨(R u34 Z1822 34),Z6719,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2787,Z3828⟩,⟨⟨Z1095,Z5956,Z1095,Z1095⟩,⟨(R u48 Z2038 48),(R (R Z6990 u25 25) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3075,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5067,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1139,Z6016,Z1139,Z1139⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7127 u25 25) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3154 u121 121)⟩,⟨⟨Z359,Z5258,Z359,Z359⟩,⟨(R u32 Z1420 32),(R Z6284 u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2328,(R (R Z7581 u25 25) u89 89),Z2328,Z2328⟩,Z3395⟩,⟨⟨Z628,Z5487,Z628,Z628⟩,⟨(R u32 Z1627 32),(R (R Z6529 u25 25) u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2645,Z3639⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5757,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6818 u25 25) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2864,Z3877⟩⟩,⟨⟨⟨Z159,Z5116,Z159,Z159⟩,⟨Z1185,Z6084,Z1185,Z1185⟩,⟨Z2169,(R (R Z7321 u25 25) u89 89),Z2169,Z2169⟩,Z3222⟩,⟨⟨Z470,Z5298,Z470,Z470⟩,⟨Z1466,Z6396,Z1466,Z1466⟩,⟨(R u48 Z2360 48),(R (R Z7638 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3456⟩,⟨⟨Z697,Z5553,Z697,Z697⟩,⟨(R u96 Z1652 96),Z6612,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u117 (R u113 Z2712 113) 117),Z3684⟩,⟨⟨Z993,Z5815,Z993,Z993⟩,⟨Z1974,Z6850,Z1974,Z1974⟩,(R u57 Z2947 57),Z4773⟩⟩,⟨⟨⟨Z261,Z5152,Z261,Z261⟩,⟨(R u32 Z1219 32),Z6136,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2237,(R Z7431 u122 122),Z2237,Z2237⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z519,Z5339,Z519,Z519⟩,⟨(R u32 Z1521 32),(R (R Z6452 u25 25) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2410 48),(R (R Z7707 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3514⟩,⟨⟨Z740,Z5616,Z740,Z740⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6676,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2757 u50 50) u53 53),Z3799⟩,⟨⟨Z1038,Z5869,Z1038,Z1038⟩,⟨Z2014,Z6916,Z2014,Z2014⟩,Z3032,Z4868⟩⟩,⟨⟨⟨Z308,Z5202,Z308,Z308⟩,⟨Z1350,(R (R Z6190 u25 25) u89 89),Z1350,Z1350⟩,⟨(R u112 Z2285 112),(R (R Z7515 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨Z586,Z5405,Z586,Z586⟩,⟨(R u32 Z1575 32),(R (R Z6501 u25 25) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2472 112),(R (R (R Z7724 u25 25) u89 89) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3572⟩,⟨⟨Z775,Z5702,Z775,Z775⟩,⟨Z1850,Z6725,Z1850,Z1850⟩,Z2807,Z3832⟩,⟨⟨Z1105,Z5968,Z1105,Z1105⟩,⟨(R u48 Z2047 48),Z7005,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3087,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5071,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1143,Z6024,Z1143,Z1143⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7227 u25 25) u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3165⟩,⟨⟨Z377,Z5262,Z377,Z377⟩,⟨(R u32 Z1430 32),(R (R Z6306 u25 25) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2337,(R (R (R Z7585 u25 25) u89 89) u122 122),Z2337,Z2337⟩,Z3427⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5513,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1633 32),Z6572,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2651 u50 50) u51 51),Z3645⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5765,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1934,Z6824,Z1934,Z1934⟩,Z2885,Z3881⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5137,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1195,(R Z6092 u122 122),Z1195,Z1195⟩,⟨Z2203,(R (R Z7347 u25 25) u89 89),Z2203,Z2203⟩,Z3234⟩,⟨⟨(R Z484 u9 9),Z5306,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1486,(R (R Z6408 u25 25) u89 89),Z1486,Z1486⟩,⟨(R u112 Z2375 112),(R (R Z7642 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3465⟩,⟨⟨Z715,Z5565,Z715,Z715⟩,⟨(R u96 Z1656 96),(R Z6620 u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u117 (R u113 Z2719 113) 117),Z3719⟩,⟨⟨Z1015,Z5832,Z1015,Z1015⟩,⟨Z1978,Z6855,Z1978,Z1978⟩,Z2958,Z4793⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5173,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1236 96),Z6148,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2253 48),(R (R Z7437 u25 25) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5359,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z6464,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2430 112),(R (R Z7711 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3521⟩,⟨⟨Z745,Z5668,Z745,Z745⟩,⟨(R u67 Z1798 67),Z6686,(R u67 Z1798 67),(R u67 Z1798 67)⟩,(R u117 Z2768 117),Z3817⟩,⟨⟨Z1042,Z5875,Z1042,Z1042⟩,⟨Z2024,(R (R Z6971 u25 25) u89 89),Z2024,Z2024⟩,(R (R Z3047 u115 115) u121 121),Z4904⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5224,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1358 u89 89) u122 122),Z6244,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨Z2305,(R (R Z7520 u25 25) u89 89),Z2305,Z2305⟩,Z3341⟩,⟨⟨Z593,Z5417,Z593,Z593⟩,⟨(R u32 Z1581 32),(R (R Z6505 u25 25) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2476 112),(R (R Z7728 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3595⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5712,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1867 u98 98),Z6729,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u117 Z2817 117),Z3859⟩,⟨⟨Z1121,(R (R Z5985 u25 25) u89 89),Z1121,Z1121⟩,⟨(R u112 Z2064 112),(R (R Z7096 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3105,Z5055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5060,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z5998,Z1128,Z1128⟩,⟨(R u112 Z2073 112),(R (R Z7120 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3115⟩,⟨⟨(R u67 Z344 67),Z5236,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1395,Z6264,Z1395,Z1395⟩,⟨Z2314,Z7566,Z2314,Z2314⟩,Z3380⟩,⟨⟨Z613,Z5430,Z613,Z613⟩,⟨(R u96 Z1602 96),(R (R Z6512 u25 25) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),(R Z7812 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5743,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,Z6746,Z1873,Z1873⟩,(R u117 Z2828 117),Z3864⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5095,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1160,Z6050,Z1160,Z1160⟩,⟨(R u34 Z2145 34),(R (R Z7243 u25 25) u89 89),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3181⟩,⟨⟨Z383,Z5267,Z383,Z383⟩,⟨(R u96 Z1445 96),(R Z6338 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2342,Z7608,Z2342,Z2342⟩,Z3439⟩,⟨⟨Z671,Z5536,Z671,Z671⟩,⟨(R u96 Z1645 96),Z6588,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2674,Z3663⟩,⟨⟨Z967,Z5784,Z967,Z967⟩,⟨Z1959,(R (R Z6833 u25 25) u89 89),Z1959,Z1959⟩,(R u57 (R u49 Z2895 49) 57),Z4734⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5142,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1200,Z6120,Z1200,Z1200⟩,⟨Z2217,(R (R Z7352 u25 25) u89 89),Z2217,Z2217⟩,Z3260⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5324,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1512,Z6432,Z1512,Z1512⟩,⟨(R u112 Z2389 112),(R (R Z7700 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3498⟩,⟨⟨Z723,Z5582,Z723,Z723⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R Z6644 u122 122),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,(R u117 Z2731 117),Z3758⟩,⟨⟨Z1025,Z5852,Z1025,Z1025⟩,⟨Z1993,Z6872,Z1993,Z1993⟩,Z3005,Z4846⟩⟩,⟨⟨⟨Z293,Z5186,Z293,Z293⟩,⟨(R u96 Z1247 96),(R Z6158 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2261 48),(R (R Z7442 u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3323⟩,⟨⟨(R u67 Z547 67),Z5374,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1548 96),(R Z6482 u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2456 48),(R (R Z7716 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3531⟩,⟨⟨Z763,Z5683,Z763,Z763⟩,⟨(R u34 Z1819 34),(R Z6704 u122 122),(R u34 Z1819 34),(R u34 Z1819 34)⟩,Z2776,Z3825⟩,⟨⟨(R u117 Z1072 117),(R Z5942 u122 122),(R u117 Z1072 117),(R u117 Z1072 117)⟩,⟨Z2029,(R (R Z6987 u25 25) u89 89),Z2029,Z2029⟩,Z3055,Z4923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5064,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z6008,Z1134,Z1134⟩,⟨(R u57 Z2086 57),(R (R Z7124 u25 25) u89 89),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3124 57)⟩,⟨⟨Z354,Z5253,Z354,Z354⟩,⟨Z1411,Z6276,Z1411,Z1411⟩,⟨Z2319,Z7573,Z2319,Z2319⟩,Z3392⟩,⟨⟨Z618,Z5472,Z618,Z618⟩,⟨(R u96 Z1606 96),(R (R (R Z6522 u25 25) u89 89) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2485 112),Z3632⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5748,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1899,(R (R Z6795 u25 25) u89 89),Z1899,Z1899⟩,Z2841,Z3874⟩⟩,⟨⟨⟨Z152,Z5104,Z152,Z152⟩,⟨Z1167,(R (R Z6058 u25 25) u89 89),Z1167,Z1167⟩,⟨(R u34 Z2156 34),(R Z7304 u122 122),(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z3208⟩,⟨⟨Z404,Z5276,Z404,Z404⟩,⟨(R u96 Z1452 96),(R (R Z6358 u25 25) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2350 48),(R (R Z7635 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3452⟩,⟨⟨Z680,Z5548,Z680,Z680⟩,⟨(R u96 Z1649 96),Z6606,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2678 u114 114) u115 115),Z3675⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5792,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1971 u98 98),(R (R Z6837 u25 25) u89 89),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u57 (R u49 Z2907 49) 57),Z4757⟩⟩,⟨⟨⟨Z187,Z5146,Z187,Z187⟩,⟨(R u32 Z1215 32),(R (R Z6126 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2229,Z7410,Z2229,Z2229⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z511 u66 66),Z5334,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1516,Z6444,Z1516,Z1516⟩,⟨(R u48 Z2405 48),(R (R Z7704 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3506⟩,⟨⟨Z737,Z5597,Z737,Z737⟩,⟨Z1765,Z6668,Z1765,Z1765⟩,Z2750,Z3762⟩,⟨⟨Z1031,Z5862,Z1031,Z1031⟩,⟨Z2002,(R Z6882 u122 122),Z2002,Z2002⟩,(R u57 Z3015 57),Z4863⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5196,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1327,Z6166,Z1327,Z1327⟩,⟨(R u112 Z2279 112),(R (R Z7501 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3327⟩,⟨⟨(R Z561 u73 73),Z5393,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1559 96),(R (R Z6498 u25 25) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z7720 u25 25) u89 89) u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3542⟩,⟨⟨Z772,Z5694,Z772,Z772⟩,⟨Z1828,(R (R Z6720 u25 25) u89 89),Z1828,Z1828⟩,Z2795,Z3829⟩,⟨⟨Z1100,Z5958,Z1100,Z1100⟩,⟨(R u48 Z2039 48),(R (R Z6991 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3077,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5068,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1140,(R Z6018 u122 122),Z1140,Z1140⟩,⟨Z2110,(R Z7155 u122 122),Z2110,Z2110⟩,Z3158⟩,⟨⟨Z360,Z5259,Z360,Z360⟩,⟨(R u32 Z1424 32),Z6286,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2331,(R (R Z7582 u25 25) u89 89),Z2331,Z2331⟩,Z3397⟩,⟨⟨Z634,Z5505,Z634,Z634⟩,⟨(R u32 Z1628 32),(R (R Z6530 u25 25) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2646,Z3641⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5758,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1924,Z6820,Z1924,Z1924⟩,Z2865,Z3878⟩⟩,⟨⟨⟨Z160,Z5122,Z160,Z160⟩,⟨Z1186,Z6086,Z1186,Z1186⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z7332 u25 25) u89 89),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3226⟩,⟨⟨Z471,Z5303,Z471,Z471⟩,⟨Z1476,Z6402,Z1476,Z1476⟩,⟨(R u48 Z2362 48),(R (R Z7639 u25 25) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3458⟩,⟨⟨Z702,Z5562,Z702,Z702⟩,⟨(R u96 Z1653 96),Z6614,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u117 (R u113 Z2713 113) 117),Z3706⟩,⟨⟨Z999,Z5816,Z999,Z999⟩,⟨(R Z1975 u98 98),Z6851,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u57 Z2950 57),Z4774⟩⟩,⟨⟨⟨Z262,Z5156,Z262,Z262⟩,⟨(R u32 Z1221 32),Z6138,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2240,Z7433,Z2240,Z2240⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z522,Z5353,Z522,Z522⟩,⟨(R u32 Z1522 32),Z6458,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2411 48),(R (R Z7708 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3515⟩,⟨⟨Z741,Z5649,Z741,Z741⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6678 u122 122),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2759 u50 50) u53 53),Z3810⟩,⟨⟨Z1039,Z5870,Z1039,Z1039⟩,⟨Z2015,(R (R Z6935 u25 25) u89 89),Z2015,Z2015⟩,Z3035,Z4900⟩⟩,⟨⟨⟨Z309,Z5203,Z309,Z309⟩,⟨(R (R Z1355 u89 89) u122 122),Z6202,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2295,(R (R Z7517 u25 25) u89 89),Z2295,Z2295⟩,Z3335⟩,⟨⟨Z588,Z5413,Z588,Z588⟩,⟨(R u32 Z1576 32),(R (R Z6502 u25 25) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2473 112),(R (R Z7725 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3579⟩,⟨⟨Z777,Z5704,Z777,Z777⟩,⟨Z1854,Z6726,Z1854,Z1854⟩,(R (R Z2810 u51 51) u53 53),Z3839⟩,⟨⟨Z1114,Z5976,Z1114,Z1114⟩,⟨(R u48 Z2048 48),(R (R Z7057 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3101 u122 122),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5072,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1145,Z6026,Z1145,Z1145⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7239 u25 25) u89 89),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3166⟩,⟨⟨Z378,Z5263,Z378,Z378⟩,⟨(R u32 Z1431 32),(R (R Z6308 u25 25) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2338,(R (R Z7586 u25 25) u89 89),Z2338,Z2338⟩,Z3433⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5524,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1636 32),Z6578,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2652 u50 50) u51 51),Z3649⟩,⟨⟨Z936,Z5767,Z936,Z936⟩,⟨(R u34 Z1936 34),Z6825,(R u34 Z1936 34),(R u34 Z1936 34)⟩,Z2888,Z3883⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5138,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1196,Z6096,Z1196,Z1196⟩,⟨Z2204,(R (R Z7348 u25 25) u89 89),Z2204,Z2204⟩,Z3235⟩,⟨⟨Z497,Z5309,Z497,Z497⟩,⟨(R Z1489 u25 25),Z6416,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2376 112),(R Z7664 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3488⟩,⟨⟨Z717,Z5573,Z717,Z717⟩,⟨(R u96 Z1657 96),Z6622,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u117 (R u113 Z2720 113) 117),Z3724⟩,⟨⟨Z1016,Z5834,Z1016,Z1016⟩,⟨Z1988,Z6857,Z1988,Z1988⟩,Z2959,Z4816⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5178,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1238 96),Z6150,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2254 48),(R (R Z7438 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3317⟩,⟨⟨(R u67 Z543 67),Z5360,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1534 32),Z6472,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2431 112),(R (R Z7712 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3522⟩,⟨⟨Z746,Z5669,Z746,Z746⟩,⟨(R u67 Z1800 67),Z6688,(R u67 Z1800 67),(R u67 Z1800 67)⟩,(R u117 Z2769 117),Z3820⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5879,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2025,(R (R Z6983 u25 25) u89 89),Z2025,Z2025⟩,(R Z3048 u121 121),Z4909⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5225,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1359 u122 122),Z6246,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2308,(R (R Z7521 u25 25) u89 89),Z2308,Z2308⟩,Z3351⟩,⟨⟨Z594,Z5422,Z594,Z594⟩,⟨(R u32 Z1582 32),(R (R Z6506 u25 25) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),(R (R Z7729 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5720,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1868 u98 98),Z6730,(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2821,Z3860⟩,⟨⟨Z1122,(R (R Z5986 u25 25) u89 89),Z1122,Z1122⟩,⟨(R u112 Z2065 112),Z7100,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z3106 57),Z5056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5061,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z6000,Z1129,Z1129⟩,⟨(R u112 Z2074 112),(R (R Z7121 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u67 Z345 67),Z5242,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1404,Z6270,Z1404,Z1404⟩,⟨Z2315,(R (R Z7567 u25 25) u89 89),Z2315,Z2315⟩,Z3384⟩,⟨⟨Z614,Z5453,Z614,Z614⟩,⟨(R u96 Z1603 96),(R (R Z6516 u25 25) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),Z7823,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3618⟩,⟨⟨Z883,Z5744,Z883,Z883⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6753 u25 25) u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2833,Z3866⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5097,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1161,Z6052,Z1161,Z1161⟩,⟨(R u34 Z2150 34),(R (R Z7244 u25 25) u89 89),(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3182⟩,⟨⟨Z392,Z5269,Z392,Z392⟩,⟨(R u96 Z1446 96),(R Z6340 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2343,Z7614,Z2343,Z2343⟩,Z3446⟩,⟨⟨Z676,Z5537,Z676,Z676⟩,⟨(R u96 Z1646 96),(R Z6592 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2675 u114 114) u115 115),Z3665⟩,⟨⟨(R u67 Z968 67),Z5785,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1960,(R (R Z6834 u25 25) u89 89),Z1960,Z1960⟩,(R u57 (R u49 Z2898 49) 57),Z4737⟩⟩,⟨⟨⟨Z184,Z5143,Z184,Z184⟩,⟨(R u32 Z1206 32),Z6122,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2218,(R Z7396 u122 122),Z2218,Z2218⟩,Z3261⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5325,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1513 u89 89),Z6434,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2402 48),(R (R Z7701 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3500⟩,⟨⟨Z724,Z5583,Z724,Z724⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),Z6656,(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,Z2734,Z3759⟩,⟨⟨Z1027,Z5857,Z1027,Z1027⟩,⟨Z1996,Z6876,Z1996,Z1996⟩,Z3006,Z4848⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5189,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1307,(R Z6160 u122 122),Z1307,Z1307⟩,⟨(R u112 Z2269 112),(R (R Z7443 u25 25) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3324⟩,⟨⟨Z548,Z5376,Z548,Z548⟩,⟨(R u96 Z1556 96),(R Z6484 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),(R (R Z7717 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3533⟩,⟨⟨Z764,Z5684,Z764,Z764⟩,⟨(R u34 Z1820 34),(R Z6706 u122 122),(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2780,Z3826⟩,⟨⟨(R u117 Z1077 117),(R Z5943 u122 122),(R u117 Z1077 117),(R u117 Z1077 117)⟩,⟨(R u48 Z2032 48),(R (R Z6988 u25 25) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3056,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5065,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1137,Z6012,Z1137,Z1137⟩,⟨(R u57 Z2089 57),(R (R (R Z7125 u25 25) u89 89) u122 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3147⟩,⟨⟨Z356,Z5255,Z356,Z356⟩,⟨(R u32 Z1418 32),Z6280,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2326,(R (R Z7579 u25 25) u89 89),Z2326,Z2326⟩,Z3393⟩,⟨⟨Z621,Z5473,Z621,Z621⟩,⟨(R u96 Z1607 96),(R (R (R Z6524 u25 25) u89 89) u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2487 112),Z3633⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5749,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u117 Z1900 117),Z6806,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2861,Z3875⟩⟩,⟨⟨⟨Z156,Z5107,Z156,Z156⟩,⟨Z1173,Z6066,Z1173,Z1173⟩,⟨Z2159,Z7306,Z2159,Z2159⟩,(R Z3210 u122 122)⟩,⟨⟨Z405,Z5280,Z405,Z405⟩,⟨(R u96 Z1456 96),Z6380,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),(R (R Z7636 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3454⟩,⟨⟨Z694,Z5550,Z694,Z694⟩,⟨(R u96 Z1650 96),Z6608,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2680 u114 114),Z3677⟩,⟨⟨Z989,Z5794,Z989,Z989⟩,⟨(R Z1972 u98 98),(R (R Z6838 u25 25) u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u57 (R u49 Z2910 49) 57),Z4761⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5147,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1216 32),(R (R Z6127 u25 25) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2230,(R (R Z7412 u25 25) u89 89),Z2230,Z2230⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z512,Z5336,Z512,Z512⟩,⟨(R Z1517 u89 89),Z6448,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2407 48),(R (R Z7705 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3510⟩,⟨⟨Z738,Z5603,Z738,Z738⟩,⟨Z1770,Z6670,Z1770,Z1770⟩,Z2754,Z3763⟩,⟨⟨Z1036,Z5865,Z1036,Z1036⟩,⟨Z2004,(R (R Z6906 u25 25) u89 89),Z2004,Z2004⟩,Z3018,Z4865⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5197,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1333,Z6168,Z1333,Z1333⟩,⟨(R u112 Z2280 112),(R (R Z7513 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3328⟩,⟨⟨Z565,Z5394,Z565,Z565⟩,⟨(R u32 Z1573 32),(R (R Z6499 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2468 48),(R (R Z7722 u25 25) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3564⟩,⟨⟨Z773,Z5695,Z773,Z773⟩,⟨(R u34 Z1834 34),Z6722,(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z2796,Z3830⟩,⟨⟨Z1101,Z5960,Z1101,Z1101⟩,⟨(R u48 Z2044 48),Z7003,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3078,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5069,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1141,(R Z6020 u122 122),Z1141,Z1141⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7191 u25 25) u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3163⟩,⟨⟨Z372,Z5260,Z372,Z372⟩,⟨(R u32 Z1425 32),Z6288,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2332,(R (R Z7583 u25 25) u89 89),Z2332,Z2332⟩,Z3399⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5507,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),(R (R Z6532 u25 25) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2647,Z3642⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5759,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u34 Z1930 34),Z6821,(R u34 Z1930 34),(R u34 Z1930 34)⟩,Z2866,Z3879⟩⟩,⟨⟨⟨Z161,Z5127,Z161,Z161⟩,⟨Z1190,Z6088,Z1190,Z1190⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R Z7344 u25 25) u89 89),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3232⟩,⟨⟨Z472,Z5304,Z472,Z472⟩,⟨Z1480,Z6404,Z1480,Z1480⟩,⟨(R u48 Z2363 48),(R (R (R Z7640 u25 25) u89 89) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3460⟩,⟨⟨Z706,Z5563,Z706,Z706⟩,⟨(R u96 Z1654 96),Z6616,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u117 (R u113 Z2714 113) 117),Z3710⟩,⟨⟨Z1005,Z5825,Z1005,Z1005⟩,⟨(R Z1976 u98 98),Z6852,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u57 Z2952 57),Z4779⟩⟩,⟨⟨⟨Z263,Z5160,Z263,Z263⟩,⟨(R u96 Z1229 96),Z6140,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2248 48),(R (R Z7435 u25 25) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z531,Z5355,Z531,Z531⟩,⟨(R u32 Z1523 32),Z6460,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7709 u25 25) u89 89) u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3517⟩,⟨⟨Z742,Z5651,Z742,Z742⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6680 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u117 Z2763 117),Z3813⟩,⟨⟨Z1040,Z5871,Z1040,Z1040⟩,⟨Z2016,(R (R Z6948 u25 25) u89 89),Z2016,Z2016⟩,Z3044,Z4902⟩⟩,⟨⟨⟨Z310,Z5211,Z310,Z310⟩,⟨(R (R Z1356 u89 89) u122 122),Z6212,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2300,(R (R Z7518 u25 25) u89 89),Z2300,Z2300⟩,Z3337⟩,⟨⟨Z590,Z5414,Z590,Z590⟩,⟨(R u32 Z1578 32),(R (R Z6503 u25 25) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),(R (R Z7726 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5706,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1865 u98 98),Z6727,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R (R Z2813 u51 51) u53 53),Z3854⟩,⟨⟨Z1116,Z5980,Z1116,Z1116⟩,⟨(R u48 Z2050 48),(R (R Z7071 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3103,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5077,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1147,Z6030,Z1147,Z1147⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7240 u25 25) u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3167⟩,⟨⟨Z379,Z5264,Z379,Z379⟩,⟨(R u32 Z1432 32),Z6318,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2339,(R (R Z7587 u25 25) u89 89),Z2339,Z2339⟩,Z3434⟩,⟨⟨(R Z668 u69 69),Z5526,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1642 32),Z6580,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2671,Z3651⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5773,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u34 Z1943 34),(R (R Z6830 u25 25) u89 89),(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2890,Z3884⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5139,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1197,Z6108,Z1197,Z1197⟩,⟨Z2209,(R (R Z7349 u25 25) u89 89),Z2209,Z2209⟩,Z3248⟩,⟨⟨Z498,Z5311,Z498,Z498⟩,⟨Z1502,Z6418,Z1502,Z1502⟩,⟨(R u112 Z2378 112),(R (R Z7697 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3489⟩,⟨⟨Z718,Z5574,Z718,Z718⟩,⟨(R u96 Z1658 96),Z6624,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u117 (R u113 Z2724 113) 117),Z3733⟩,⟨⟨Z1017,Z5836,Z1017,Z1017⟩,⟨Z1989,Z6858,Z1989,Z1989⟩,Z2965,Z4818⟩⟩,⟨⟨⟨Z287,Z5183,Z287,Z287⟩,⟨(R u96 Z1241 96),Z6152,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2255 48),(R (R Z7439 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3319⟩,⟨⟨Z544,Z5362,Z544,Z544⟩,⟨(R u32 Z1535 32),Z6476,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2434 112),(R (R Z7713 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3524⟩,⟨⟨Z749,Z5671,Z749,Z749⟩,⟨(R u67 Z1809 67),(R Z6692 u122 122),(R u67 Z1809 67),(R u67 Z1809 67)⟩,(R u117 Z2770 117),Z3821⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5883,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2026,(R (R Z6984 u25 25) u89 89),Z2026,Z2026⟩,(R (R Z3049 u115 115) u121 121),Z4910⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5227,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1360,Z6248,Z1360,Z1360⟩,⟨Z2310,Z7531,Z2310,Z2310⟩,Z3357⟩,⟨⟨Z605,Z5423,Z605,Z605⟩,⟨(R u96 Z1599 96),(R (R Z6507 u25 25) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7730 u25 25) u89 89) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5727,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1869,Z6736,Z1869,Z1869⟩,Z2822,Z3861⟩,⟨⟨Z1124,(R (R Z5987 u25 25) u89 89),Z1124,Z1124⟩,⟨(R u112 Z2067 112),Z7102,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3108,Z5057⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25602 ok25602)
