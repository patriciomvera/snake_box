import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s33298 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3473761) (lf 106505) (lf 106505)) (node (lf 6936768500368374268044) (lf 7379508369780556333096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 1157554857613033508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441600868428) (lf 14094221394) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1187857) (lf 837753097467166744) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 9298239972726016966702) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 1157562559563251828) (lf 64327135158341) (lf 64327135158341)) (lf 139104664461493)) (node (node (lf 6789122479188201341064) (lf 9372062965723380514840) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399648923) (lf 9298140911126400680014) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 11141218316) (lf 50033349713947) (lf 50033349713947)) (lf 114852675792889672658419772)) (node (node (lf 125906229502117) (lf 1135026961187029020) (lf 125906229502117) (lf 125906229502117)) (node (lf 466993) (lf 1125988426924900364) (lf 466993) (lf 466993)) (node (lf 778321) (lf 93468555034646) (lf 778321) (lf 778321)) (lf 3424553))) (node (node (node (lf 91269532598408) (lf 3178869) (lf 91269532598408) (lf 91269532598408)) (node (lf 855780697969049742) (lf 9298140890235679752232) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854109071898132620) (lf 17248993446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 9224254835848416624682) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697043081) (lf 9150296712871999160344) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 9297996782744185028662) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771093) (lf 7453178234893030866952) (lf 134704738771093) (lf 134704738771093)) (lf 135805995245751)) (node (node (lf 14631256219) (lf 1134993975837704220) (lf 14631256219) (lf 14631256219)) (node (lf 9224227824150620029098) (lf 9372063002007264231514) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 7231862345302922264590) (lf 138003407855819) (lf 138003407855819)) (lf 1153061709118423230)) (node (node (lf 92919941079177) (lf 7379472335485979164702) (lf 92919941079177) (lf 92919941079177)) (node (lf 2105529) (lf 91270270844948) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 137449289236506) (lf 2105565) (lf 2105565)) (lf 3195187))) (node (node (node (lf 110512261177481) (lf 3309947) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653521) (lf 9150485875051465343020) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 1157559256599134258) (lf 5436465229) (lf 5436465229)) (node (lf 8523472943) (lf 16510386244) (lf 8523472943) (lf 8523472943))) (node (node (lf 116560313385109) (lf 9371702677753190219800) (lf 116560313385109) (lf 116560313385109)) (node (lf 9076653869361651826838) (lf 8043699252721969889338) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 115457848393736) (lf 135804116164759) (lf 135804116164759)) (lf 16712130745)) (node (node (lf 34636696870927) (lf 837765192095219740) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107373) (lf 10805641224) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 6272631656766815633428) (lf 8389369933) (lf 8389369933)) (lf 3416479)) (node (node (lf 163831125213227) (lf 7600896314765679738910) (lf 163831125213227) (lf 163831125213227)) (node (lf 1477229061658452036) (lf 141298385469462) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16443613413) (lf 7453367401470543560740) (lf 16443613413) (lf 16443613413)) (lf 3522881))) (node (node (node (lf 25840603766799) (lf 6862900443329807499280) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 7600896323561772761134) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 2015393) (lf 16174948553) (lf 16174948553)) (lf 68727597867093)) (node (node (lf 12282224791) (lf 9371765728147973521432) (lf 12282224791) (lf 12282224791)) (node (lf 16711622837) (lf 9298276008120105762874) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 9224038646573628030988) (lf 14564384969) (lf 14564384969)) (lf 140204578791643)) (node (node (lf 8191210140627843104918) (lf 1080966172666970140) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325111) (lf 738678858970333196) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 7453250299084138692628) (lf 6376054815) (lf 6376054815)) (lf 3424537)) (node (node (lf 90673421238059478307602444) (lf 8043708244528061857822) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129207314784459) (lf 17248239642) (lf 129207314784459) (lf 129207314784459)) (node (lf 131956697792680) (lf 909820594357878826) (lf 131956697792680) (lf 131956697792680)) (lf 3490125)))) (node (node (node (node (lf 172045) (lf 3178861) (lf 172045) (lf 172045)) (node (lf 8707709974640019669132) (lf 9150395800859894513704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629963) (lf 1157562554194542628) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057873069) (lf 16778575994) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854089) (lf 6198817661073102192664) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 9371765743541136310324) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 7231754255613330292744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9298276040563618513076)) (node (node (lf 7969822190145161560200) (lf 783713199668314140) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001394393243) (lf 9372062995410194464846) (lf 138001394393243) (lf 138001394393243)) (node (lf 104575551798932480008470554) (lf 1125991175703969804) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 139105067245805)) (node (node (lf 125356406538405) (lf 6346436652957855711262) (lf 125356406538405) (lf 125356406538405)) (node (lf 96718788214909369626001440) (lf 141298385403918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 16510009366) (lf 729169) (lf 729169)) (lf 3162411))) (node (node (node (lf 4899086345) (lf 3252619) (lf 4899086345) (lf 4899086345)) (node (lf 3288702993) (lf 8855220876281263800364) (lf 3288702993) (lf 3288702993)) (node (lf 52232104534031) (lf 11409825834) (lf 52232104534031) (lf 52232104534031)) (node (lf 9298240007368015970476) (lf 16510173226) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7674638256168252850312) (lf 6420223625954293252120) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669479) (lf 9371873831031705026614) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 747687707224080392) (lf 134704470204565) (lf 134704470204565)) (lf 1117028513516011702)) (node (node (lf 51129237069845) (lf 810740295393411100) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227823600260169882) (lf 88519813898248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 9002749776382260445198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056893)) (node (node (lf 11342766217) (lf 7379481342685233922078) (lf 11342766217) (lf 11342766217)) (node (lf 9445588753034933305504) (lf 801729254290505748) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 909818395200405540) (lf 1777825) (lf 1777825)) (lf 3326259))) (node (node (node (lf 1946296333) (lf 3416479) (lf 1946296333) (lf 1946296333)) (node (lf 32439284441139) (lf 8855364991469339918380) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 13154656324) (lf 7583965261) (lf 7583965261)) (node (lf 16577896691) (lf 16510435402) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 6641611576436974796824) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639543) (lf 8855364999165921312826) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 137448081276936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69827377979483)) (node (node (lf 52228882882575) (lf 837768490630152220) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091053) (lf 1157559253780561928) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 7748371182666264117268) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 129205167055019) (lf 8855274911780210950174) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455598217) (lf 1062938032812687382) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 111061680865316) (lf 16443547813) (lf 16443547813)) (lf 3424585))) (node (node (node (lf 9961593105864873607183) (lf 9371756716550672252944) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 64324987297813) (lf 7600959373956556062766) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 1157559258209747018) (lf 50033618231379) (lf 50033618231379)) (lf 1675407239156768820)) (node (node (lf 963870386419859607) (lf 8043618169236979400728) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1531963) (lf 8855365009061525962828) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 84671790792716) (lf 16711885013) (lf 16711885013)) (lf 9372081034555501134042)) (node (node (lf 270367) (lf 981894675969933340) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 765700456734605324) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 107762072190996) (lf 14967070927) (lf 14967070927)) (lf 3195163)) (node (node (lf 103915460059301) (lf 8043744273325080887326) (lf 103915460059301) (lf 103915460059301)) (node (lf 128657491853515) (lf 1157562553523453978) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846266603) (lf 135251340083242) (lf 16846266603) (lf 16846266603)) (lf 3277139)))) (node (node (node (node (lf 565269) (lf 3285391) (lf 565269) (lf 565269)) (node (lf 97318524510375) (lf 9371765736944066543656) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 141299190906930) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091621) (lf 135254024437842) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82208726765350394861289480) (lf 6715326495137909162008) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9002839869819446395028) (lf 9371864822732938641460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530389) (lf 7231763262812585050120) (lf 119311307530389) (lf 119311307530389)) (lf 9298276040562678857908)) (node (node (lf 50031738724379) (lf 900806791724777500) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 9298239993616737894484) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003542139091) (lf 1107993269868462092) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513899808129212)) (node (node (lf 12282306727) (lf 6862945487022662680606) (lf 12282306727) (lf 12282306727)) (node (lf 1564833) (lf 1157559254183215118) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 801732003472228378) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309867))) (node (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (node (lf 7583703057) (lf 7379535393577343860780) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1157554858015686698) (lf 114912858300559) (lf 114912858300559)) (node (lf 925775) (lf 107764085456946) (lf 925775) (lf 925775))) (node (node (lf 29139004497941) (lf 7379454317788934766616) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 9372026953419035902006) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834291348) (lf 882796795557085192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528305946681)) (node (node (lf 85837127537679366701088780) (lf 963862685005709340) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107771) (lf 134151224172660) (lf 8389107771) (lf 8389107771)) (node (lf 9224362949183415074970) (lf 115458251046926) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105597)) (node (node (lf 12416524453) (lf 7600869293167915466782) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 909815645347594260) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 93469494558756) (lf 1925349) (lf 1925349)) (lf 3506487))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816619602099) (lf 9371900847131911159852) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 141303754555460) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 137455329034356) (lf 16846348531) (lf 16846348531))) (node (node (lf 1252030385236410391) (lf 7600842268271616311320) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639529) (lf 9371900854828492554298) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 5682263784414951669772) (lf 8120901719) (lf 8120901719)) (lf 1702429936701104218)) (node (node (lf 86441664369572614550765582) (lf 981884780365135900) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 1157503178955145228) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 765703206050545684) (lf 16980353229) (lf 16980353229)) (lf 3375377)) (node (node (lf 128655344124075) (lf 7600959365160463040542) (lf 128655344124075) (lf 128655344124075)) (node (lf 972891882211803272) (lf 1125988427595989014) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16711983273) (lf 16510124068) (lf 16711983273) (lf 16711983273)) (lf 3162443))) (node (node (node (lf 13892722831) (lf 9371873810140984098832) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740197) (lf 9371864819434403758126) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410953392339) (lf 141303754670162) (lf 120410953392339) (lf 120410953392339)) (lf 139104664576213)) (node (node (lf 84628054252200188107210760) (lf 9298059816646293913624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67624193450011) (lf 8855419052257054507084) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 7231862344203410636812) (lf 16711884953) (lf 16711884953)) (lf 9298289549712696230074)) (node (node (lf 1319071) (lf 1144026463994478620) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 882794047046451212) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 134150351650836) (lf 17114587351) (lf 17114587351)) (lf 3375389)) (node (node (lf 130303739125901) (lf 9371927861033094037534) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 1157518573728776228) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 945853789423419442) (lf 16846250155) (lf 16846250155)) (lf 3424597)))) (node (node (node (node (lf 1368201) (lf 3457393) (lf 1368201) (lf 1368201)) (node (lf 7010555477762724118670) (lf 9150485872852442087464) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 111061815795786) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057627309) (lf 97867943788586) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 7600770210677578252312) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796951) (lf 9371927873127721943092) (lf 31339772796951) (lf 31339772796951)) (node (lf 117112149942421) (lf 5682272789415183171592) (lf 117112149942421) (lf 117112149942421)) (lf 140204444672215)) (node (node (lf 120409073901723) (lf 963857187447488540) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001260109995) (lf 9372062999808240975958) (lf 138001260109995) (lf 138001260109995)) (node (lf 122610245066955) (lf 16509927436) (lf 122610245066955) (lf 122610245066955)) (lf 8523833407)) (node (node (lf 1333096279248805896) (lf 9150341752166807830558) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1548449) (lf 1157509776561881108) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 1125991176643493914) (lf 2105567) (lf 2105567)) (lf 3457325))) (node (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 16174686383) (lf 9297996777246626889772) (lf 16174686383) (lf 16174686383)) (node (lf 114363102478478) (lf 1157562554597195818) (lf 114363102478478) (lf 114363102478478)) (node (lf 7583948847) (lf 137450899849266) (lf 7583948847) (lf 7583948847))) (node (node (lf 46732801187861) (lf 8043537104443686584344) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 7896107285733515526202) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415315) (lf 97865662087176) (lf 135804250415315) (lf 135804250415315)) (lf 1693423836756377656)) (node (node (lf 1302559) (lf 837764092583575580) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 725160912994074632) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 82473304375316) (lf 8389369947) (lf 8389369947)) (lf 3219847)) (node (node (lf 32438747504683) (lf 8043600158137004769310) (lf 32438747504683) (lf 32438747504683)) (node (lf 125358017413317) (lf 1157559254585868308) (lf 125358017413317) (lf 125358017413317)) (node (lf 1941733) (lf 9002776810074652622884) (lf 1941733) (lf 1941733)) (lf 3408193))) (node (node (node (lf 112161729937549) (lf 3539327) (lf 112161729937549) (lf 112161729937549)) (node (lf 1089973376620331187) (lf 9298239971626505338924) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448465) (lf 17248632906) (lf 14027448465) (lf 14027448465)) (lf 16846315699)) (node (node (lf 118208171548823) (lf 7379508360984463310872) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 9371927876426256826426) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 6567707499954620760076) (lf 8120901705) (lf 8120901705)) (lf 140204713140467)) (node (node (lf 105014032031887) (lf 927843783054671900) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341879) (lf 1157507577001721868) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 909818394126663700) (lf 8523604059) (lf 8523604059)) (lf 3490065)) (node (node (lf 59926403964941) (lf 9150485867354883948574) (lf 59926403964941) (lf 59926403964941)) (node (lf 181425459003467) (lf 1157522971104264218) (lf 181425459003467) (lf 181425459003467)) (node (lf 16174882985) (lf 1126035157779693604) (lf 16174882985) (lf 16174882985)) (lf 3293515))) (node (node (node (lf 13892837519) (lf 9372080975723843518480) (lf 13892837519) (lf 13892837519)) (node (lf 99517816152213) (lf 9371873826633658515502) (lf 99517816152213) (lf 99517816152213)) (node (lf 133055269994707) (lf 141303754883180) (lf 133055269994707) (lf 133055269994707)) (lf 139104933028053)) (node (node (lf 119307280507029) (lf 9150512885654113337368) (lf 119307280507029) (lf 119307280507029)) (node (lf 67623924883483) (lf 9372062994310682837068) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232909905947) (lf 9224110704167666089996) (lf 52232909905947) (lf 52232909905947)) (lf 68727732084797)) (node (node (lf 3557138469) (lf 981902372551442460) (lf 3557138469) (lf 3557138469)) (node (lf 516153) (lf 945844441829752844) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 9224317874148572020756) (lf 17114587295) (lf 17114587295)) (lf 3490077)) (node (node (lf 103915460010125) (lf 9372080983420424912926) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 17248321572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 945863685028069444) (lf 68727060930637) (lf 68727060930637)) (lf 3318163))))) (node (node (node (node (node (lf 172041) (lf 3490145) (lf 172041) (lf 172041)) (node (lf 8707709976289488486564) (lf 7600869298665473605672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 1157559255659610148) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441600868396) (lf 15839051884) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 9346855575561) (lf 900803493189877784) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 9372026949020989390894) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 137455463571578) (lf 46734814781461) (lf 46734814781461)) (lf 139104664330421)) (node (node (lf 7969714099905612644488) (lf 9372080980121890029592) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001394393267) (lf 9371927887421373104206) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694811) (lf 909818393589792780) (lf 67626072694811) (lf 67626072694811)) (lf 114852675792889672658288700)) (node (node (lf 98967590600869) (lf 1144034160575987740) (lf 98967590600869) (lf 98967590600869)) (node (lf 1056825) (lf 1157562552583929868) (lf 1056825) (lf 1056825)) (node (lf 761945) (lf 107762206408726) (lf 761945) (lf 761945)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3228021) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 9372026945722454507560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 141304022745210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 111062083518506) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114910844559501) (lf 9297870665461944008728) (lf 114910844559501) (lf 114910844559501)) (node (lf 101717107957911) (lf 9371783759039157452854) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 7748326140072920563720) (lf 134705007206597) (lf 134705007206597)) (lf 140204310192311)) (node (node (lf 119859250970779) (lf 1144001175226662940) (lf 119859250970779) (lf 119859250970779)) (node (lf 9224227824150620029082) (lf 9298276037806919712880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 90169483231246) (lf 120410684874907) (lf 120410684874907)) (lf 1153061708849987774)) (node (node (lf 11342766245) (lf 8043555122140730982430) (lf 11342766245) (lf 11342766245)) (node (lf 1450145) (lf 141298385453076) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 765703207124287524) (lf 1810593) (lf 1810593)) (lf 3227955))) (node (node (node (lf 110512261243017) (lf 3342715) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 7600977387255553949740) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 141303754407986) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 137452107808836) (lf 1974385) (lf 1974385))) (node (node (lf 14228553877) (lf 6420241640352802766872) (lf 14228553877) (lf 14228553877)) (node (lf 1515577) (lf 8855355991966666555450) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 129751499767816) (lf 135804653068439) (lf 135804653068439)) (lf 16712114393)) (node (node (lf 52228882915343) (lf 900815587817930780) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091067) (lf 17248092168) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 6567779561946705330196) (lf 6241755165) (lf 6241755165)) (lf 3449251)) (node (node (lf 163831125229611) (lf 7822257243650597011486) (lf 163831125229611) (lf 163831125229611)) (node (lf 1477229061658451976) (lf 765700457405693974) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15906676933) (lf 9002893903664964468772) (lf 15906676933) (lf 15906676933)) (lf 3547567))) (node (node (node (lf 43432789811215) (lf 8043492064049366286352) (lf 43432789811215) (lf 43432789811215)) (node (lf 29140480991253) (lf 8855274920576303972398) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 2105590) (lf 14027399313) (lf 14027399313)) (lf 68727597867061)) (node (node (lf 14429708439) (lf 7379535382582227583000) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 9372062984415078187066) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 6051225687487578062860) (lf 16711885015) (lf 16711885015)) (lf 140204578660539)) (node (node (lf 8191210140627843104910) (lf 1116994970222805020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 1157515273583230988) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 7231925398996240449556) (lf 6375989279) (lf 6375989279)) (lf 3473689)) (node (node (lf 97318390292645) (lf 9298086841542593069086) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 1157536165243994138) (lf 129207314800843) (lf 129207314800843)) (node (lf 136354744303784) (lf 945849391376908330) (lf 136354744303784) (lf 136354744303784)) (lf 3539277)))) (node (node (node (node (lf 303117) (lf 3244397) (lf 303117) (lf 303117)) (node (lf 8707709976289488437388) (lf 9371756729744811786280) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 93469629751338) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127639757) (lf 945866983562952778) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 6346391613663047041048) (lf 44531361898505) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 7822257255745224917044) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 76974940848136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9298276040563618382004)) (node (node (lf 1269787) (lf 810734797835190300) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9372081009808703979598) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 93467883945996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345131228)) (node (node (lf 125356406571173) (lf 6420223629252828135454) (lf 125356406571173) (lf 125356406571173)) (node (lf 1564861) (lf 10805690382) (lf 1564861) (lf 1564861)) (node (lf 1056857) (lf 7231862351899992031258) (lf 1056857) (lf 1056857)) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 9371729710346070769708) (lf 7583703085) (lf 7583703085)) (node (lf 5302214671) (lf 17248370730) (lf 5302214671) (lf 5302214671)) (node (lf 9298226494919463764140) (lf 137450362978346) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7674638256168252833928) (lf 6641584554839210524696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 9371900852629469298742) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 7231862342004387381256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144050661371592886)) (node (node (lf 33537051025421) (lf 837761893560287260) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124085) (lf 88520082333708) (lf 4094124085) (lf 4094124085)) (node (lf 8191345281055680184474) (lf 11141234702) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056889)) (node (node (lf 97318121808009) (lf 8043564129339985739806) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 1157522970701611028) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 945847192219435044) (lf 2105553) (lf 2105553)) (lf 3391797))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 168228903354419) (lf 9298086849239174463532) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448785) (lf 17248583748) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 137452510462026) (lf 16846332147) (lf 16846332147))) (node (node (lf 47830836387863) (lf 6715398552731947221016) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 9298086856935755857978) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101206) (lf 9224317867551502254088) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 69827377979451)) (node (node (lf 52231030431767) (lf 981883680853491740) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564735) (lf 135250735857672) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 8707601874500905631764) (lf 16980353243) (lf 16980353243)) (lf 3383707)) (node (node (lf 102266259734699) (lf 9150422816960100646942) (lf 102266259734699) (lf 102266259734699)) (node (lf 14564270277) (lf 1157554856673509398) (lf 14564270277) (lf 14564270277)) (node (lf 15369543845) (lf 115459727441956) (lf 15369543845) (lf 15369543845)) (lf 3457353))) (node (node (node (lf 1216014783430770703) (lf 9371765723749927010320) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93089501971846011145191444) (lf 7822320302841473335342) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 185823237144659) (lf 1126010968322555978) (lf 185823237144659) (lf 185823237144659)) (lf 1675405039931916340)) (node (node (lf 13745439023113) (lf 7600959361861928157208) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487963) (lf 9298086866831360507980) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368537) (lf 747687707492515852) (lf 14564368537) (lf 14564368537)) (lf 9372081034555501134010)) (node (node (lf 270365) (lf 1117002666804314140) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 1157518572118163468) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 7453367392674450538516) (lf 17114587355) (lf 17114587355)) (lf 3244315)) (node (node (lf 95119232770189) (lf 8855419026968287068190) (lf 95119232770189) (lf 95119232770189)) (node (lf 128657491869899) (lf 91270472278052) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726091) (lf 1125993376472055850) (lf 15906726091) (lf 15906726091)) (lf 3293523)))) (node (node (node (node (lf 565285) (lf 3375473) (lf 565285) (lf 565285)) (node (lf 97318524510351) (lf 7379535391378320605224) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 141300398866500) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 1126015366704611410) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82209907429036952849072140) (lf 6862900447727854010392) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9002857884217955877012) (lf 9298086853637220974644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330785989) (lf 78074452492296) (lf 121510330785989) (lf 121510330785989)) (lf 140204444672243)) (node (node (lf 50031738740763) (lf 918821190502694940) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610987) (lf 9372026969911710318676) (lf 138001528610987) (lf 138001528610987)) (node (lf 121510733439131) (lf 111060070252556) (lf 121510733439131) (lf 121510733439131)) (lf 9445872510601273245884)) (node (node (lf 12282355879) (lf 7379454321087469649950) (lf 12282355879) (lf 12282355879)) (node (lf 2105535) (lf 1125988427059118094) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 11141333018) (lf 1827037) (lf 1827037)) (lf 3326251))) (node (node (node (lf 11342585993) (lf 3473785) (lf 11342585993) (lf 11342585993)) (node (lf 11879702701) (lf 7600896322462261133356) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 1157559256062263338) (lf 122609439694991) (lf 122609439694991)) (node (lf 925743) (lf 111062620389426) (lf 925743) (lf 925743))) (node (node (lf 46731190542357) (lf 7600815246673852039192) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418967) (lf 9372062982216054931510) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 11141185544) (lf 1761367) (lf 1761367)) (lf 1693423836756607064)) (node (node (lf 85837127663781805736280084) (lf 981877083783626780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 137449759055994) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956382669815962) (lf 134149948997646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105593)) (node (node (lf 11342749833) (lf 8043591150937750011934) (lf 11342749833) (lf 11342749833)) (node (lf 125908377215173) (lf 1157536164841340948) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 7453250307880231714852) (lf 1990885) (lf 1990885)) (lf 3359035))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 133602945179827) (lf 8855419034664868462636) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 1126007669787672644) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 16779231354) (lf 16577880275) (lf 16577880275))) (node (node (lf 1252047977422454807) (lf 8043564126041450856472) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639513) (lf 8855419042361449857082) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 6051198665889813790732) (lf 5973401625) (lf 5973401625)) (lf 13946306041455445753914)) (node (node (lf 87421577519247) (lf 1144014369366392860) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 725160913262510092) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 801732003069575188) (lf 1826911) (lf 1826911)) (lf 3408145)) (node (node (lf 1417261) (lf 7822320294045380313118) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 738678859909857306) (lf 1663051) (lf 1663051)) (node (lf 15369576617) (lf 137449960325156) (lf 15369576617) (lf 15369576617)) (lf 3195211))) (node (node (node (lf 96217938927759) (lf 9371900831738748370960) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740181) (lf 8043708253324154880046) (lf 101716973740181) (lf 101716973740181)) (node (lf 133605361361107) (lf 1126015366369067090) (lf 133605361361107) (lf 133605361361107)) (lf 139104664576181)) (node (node (lf 84628054252200188107194376) (lf 9371846792941266337816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 32439015923739) (lf 9298140910026889052236) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 90169349013516) (lf 1794139) (lf 1794139)) (lf 9372076526007534436538)) (node (node (lf 1319065) (lf 981897974504865820) (lf 1319065) (lf 1319065)) (node (lf 17114325151) (lf 10805673996) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 16509992980) (lf 14967038111) (lf 14967038111)) (lf 3391773)) (node (node (lf 97318390243469) (lf 9298239963929923944478) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 882795697723179044) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 1062947379735265330) (lf 15772246187) (lf 15772246187)) (lf 3539285)))) (node (node (node (node (lf 1237135) (lf 3482023) (lf 1237135) (lf 1237135)) (node (lf 855780697969082534) (lf 9298059825442386935848) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8707854109071898132676) (lf 141301338390610) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 8707664936990316838954) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316511015053) (lf 7822131139562495524888) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638307680279) (lf 9298239976024551850036) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704470319253) (lf 6567716504954852261896) (lf 134704470319253) (lf 134704470319253)) (lf 140204444672183)) (node (node (lf 12483543195) (lf 981871586225405980) (lf 12483543195) (lf 12483543195)) (node (lf 138001260109979) (lf 9372081014206750490710) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245066907) (lf 137448349712396) (lf 122610245066907) (lf 122610245066907)) (lf 14093889002893577273406)) (node (node (lf 10920724719606218129416) (lf 9297915704756752678942) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 2105533) (lf 738678859507204116) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 93468823470106) (lf 1826977) (lf 1826977)) (lf 3506477))) (node (node (node (lf 13490266249) (lf 3219847) (lf 13490266249) (lf 13490266249)) (node (lf 11879686313) (lf 9371783753541599313964) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728590) (lf 17248436274) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1040463) (lf 111063828348996) (lf 1040463) (lf 1040463))) (node (node (lf 117110136316053) (lf 8855193843688383250456) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 8043681238323460374586) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 7748434226463977652232) (lf 119311441748119) (lf 119311441748119)) (lf 13872528070710125068344)) (node (node (lf 17044242358287) (lf 900814488306286620) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107757) (lf 1157506477221642248) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 6051225691885624573972) (lf 6241869853) (lf 6241869853)) (lf 3285391)) (node (node (lf 1342104577880981547) (lf 9371765731446508404766) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 125358554284229) (lf 141303754162196) (lf 125358554284229) (lf 125358554284229)) (node (lf 2007269) (lf 9224137738959569895460) (lf 2007269) (lf 2007269)) (lf 3440961))) (node (node (node (lf 13691617421) (lf 711647907975233552) (lf 13691617421) (lf 13691617421)) (node (lf 133053122248883) (lf 9372026947921477763116) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432137) (lf 17248698450) (lf 14027432137) (lf 14027432137)) (lf 16309182643)) (node (node (lf 12282175639) (lf 7600869289869380583448) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 9150666026733141884986) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 7231790286609372577804) (lf 5973286937) (lf 5973286937)) (lf 140204713140459)) (node (node (lf 122606218076303) (lf 954865381221548060) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 725164211797442572) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 1098969578476568596) (lf 6376087583) (lf 6376087583)) (lf 3522833)) (node (node (lf 59926403915789) (lf 9298059819944828796958) (lf 59926403915789) (lf 59926403915789)) (node (lf 181425459019851) (lf 882794047985975322) (lf 181425459019851) (lf 181425459019851)) (node (lf 16711753897) (lf 801734203300790314) (lf 16711753897) (lf 16711753897)) (lf 3342667))) (node (node (node (lf 13892968591) (lf 711652306021744664) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573477) (lf 8855419035764380090414) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055538430163) (lf 1126029660020228204) (lf 133055538430163) (lf 133055538430163)) (lf 139104933028021)) (node (node (lf 101715094446217) (lf 9371873814539030609944) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665770) (lf 9372081008709192351820) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 765703205513674764) (lf 52232909840411) (lf 52232909840411)) (lf 68727329366077)) (node (node (lf 99517413531813) (lf 1144031961552699420) (lf 99517413531813) (lf 99517413531813)) (node (lf 516145) (lf 1157540562351046668) (lf 516145) (lf 516145)) (node (lf 9371950412022486253726) (lf 1126035156705951764) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3359007)) (node (node (lf 130304812884133) (lf 6641611585233067819048) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 909817295487451172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1062957275339915332) (lf 68727060930605) (lf 68727060930605)) (lf 3375457))))) (node (node (node (node (node (lf 303113) (lf 3514795) (lf 303113) (lf 303113)) (node (lf 8707655931444491223180) (lf 7896017203845363302440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 141303754293284) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441399271468) (lf 16375922804) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 26939175854093) (lf 927825091356753944) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915996881045) (lf 9372062977818008420398) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158293) (lf 141304023400570) (lf 64327135158293) (lf 64327135158293)) (lf 134705544077493)) (node (node (lf 7969822190145161576596) (lf 756691601501437980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399583387) (lf 9298239990318203011150) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072629275) (lf 1062940780920668172) (lf 67626072629275) (lf 67626072629275)) (lf 114852675792889672121417788)) (node (node (lf 1026919682631073957) (lf 1144046255204073500) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 401441) (lf 1157506477624295438) (lf 401441) (lf 401441)) (node (lf 761937) (lf 115458787917846) (lf 761937) (lf 761937)) (lf 3506473))) (node (node (node (lf 1677860873) (lf 3309941) (lf 1677860873) (lf 1677860873)) (node (lf 3288719377) (lf 9372062974519473537064) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 1157522972178006058) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 129753781469226) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7674566190327676371080) (lf 9371657641756916432920) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669491) (lf 9371846809433940754486) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 8707556831907562078216) (lf 121510330671253) (lf 121510330671253)) (lf 1144050661371822294)) (node (node (lf 15944730714125) (lf 774711497837576220) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 9372063014101892137072) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407855771) (lf 7453223274187839537166) (lf 138003407855771) (lf 138003407855771)) (lf 2105473)) (node (node (lf 11879653543) (lf 9297933719155262193694) (lf 11879653543) (lf 11879653543)) (node (lf 2105521) (lf 765700457271476244) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 882796797436133412) (lf 1777873) (lf 1777873)) (lf 3277107))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686353) (lf 8043699245025388494892) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 1125997774183022642) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 1126035159927177284) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 116560313385109) (lf 7379472332187444281368) (lf 116560313385109) (lf 116560313385109)) (node (lf 3825655861) (lf 9371864826031473524794) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101266) (lf 134149546344456) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445854497302812229816)) (node (node (lf 52231030431771) (lf 927837185984806940) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058221) (lf 1157554855733985288) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 7231862348601457147924) (lf 8389369885) (lf 8389369885)) (lf 3482023)) (node (node (lf 102816082665643) (lf 7896044219945569435678) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101460473106039078920) (lf 1157518572789252118) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676901) (lf 1107993271479074852) (lf 15906676901) (lf 15906676901)) (lf 3375433))) (node (node (node (lf 43433863553039) (lf 9371657637358869921808) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412517) (lf 9297996778346138517550) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 17249026170) (lf 16174948497) (lf 16174948497)) (lf 66528305913909)) (node (node (lf 118209782210711) (lf 7527109335172172431384) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622825) (lf 9371864833728054919240) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 747682209934295052) (lf 14564384921) (lf 14564384921)) (lf 138005018534075)) (node (node (lf 8191210140627843072142) (lf 1135009369000722460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 91270270779404) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 97866467393556) (lf 8523603999) (lf 8523603999)) (lf 3490073)) (node (node (lf 97318390292621) (lf 8043735266125826129950) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860593524939) (lf 1157554856941944858) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355549610152) (lf 1062942981688754218) (lf 136355549610152) (lf 136355549610152)) (lf 3359055)))) (node (node (node (node (lf 565261) (lf 3309933) (lf 565261) (lf 565261)) (node (lf 1433647) (lf 7379517376979811090472) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 141298654036010) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 1126010968658100298) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361882121) (lf 6420178589958019465240) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759972) (lf 8043618184630142189620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 5460875831733246869512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9150688575524852891828)) (node (node (lf 32437673631771) (lf 819741997224149020) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 9371909876321398472788) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 97865930522636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872513900345131196)) (node (node (lf 100617059377319) (lf 6641584558137745408030) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564857) (lf 17248141326) (lf 1564857) (lf 1564857)) (node (lf 729121) (lf 90170288537626) (lf 729121) (lf 729121)) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 6862999537914772619308) (lf 3288670225) (lf 3288670225)) (node (lf 6375989263) (lf 909820594022334506) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007367613317292) (lf 9224281857446180896810) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 6715371531134182948888) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 9371909859828724056118) (lf 105015642841239) (lf 105015642841239)) (node (lf 8117540287063797563540) (lf 90169080578056) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144050111280234678)) (node (node (lf 51129237069837) (lf 900812289282998300) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124077) (lf 88520619204628) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 93468018163726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056881)) (node (node (lf 11879653541) (lf 9371729702649489375262) (lf 11879653541) (lf 11879653541)) (node (lf 46734412161093) (lf 882794047583322132) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 1098969579550310436) (lf 1712289) (lf 1712289)) (lf 3424565))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 168229171789875) (lf 9371873825534146887724) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965257) (lf 1157554859760517188) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 137453047332946) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 6862972505321892069400) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639541) (lf 9371873833230728282170) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 6051171644292049518604) (lf 1777753) (lf 1777753)) (lf 68727731871803)) (node (node (lf 86441664369572614550798358) (lf 837769590141796380) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 141303754063880) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1107975678219026452) (lf 14832804045) (lf 14832804045)) (lf 3211535)) (node (node (lf 128654538801323) (lf 9297996769550045495326) (lf 128654538801323) (lf 128654538801323)) (node (lf 119310502109321) (lf 1098966829831716886) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175112393) (lf 129753378816036) (lf 16175112393) (lf 16175112393)) (lf 3490121))) (node (node (node (lf 10671497359) (lf 8043618164838932889616) (lf 10671497359) (lf 10671497359)) (node (lf 93091568025198314593337364) (lf 9150485876150976970798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 185823505580115) (lf 1157554860700041298) (lf 185823505580115) (lf 185823505580115)) (lf 1675407238955171892)) (node (node (lf 84626873552489231146975240) (lf 8043681219631762702360) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624059232283) (lf 9371873843126332932172) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 6272631652368769122316) (lf 16711885001) (lf 16711885001)) (lf 9372081034555501002938)) (node (node (lf 270361) (lf 1144024264971190300) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 801729253753634828) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 9224254823753788719124) (lf 14967070879) (lf 14967070879)) (lf 3277083)) (node (node (lf 130303739125925) (lf 9150566932148176764958) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 141298385584164) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 882803394640117810) (lf 15906726059) (lf 15906726059)) (lf 3342675)))) (node (node (node (node (lf 1171593) (lf 3408241) (lf 1171593) (lf 1171593)) (node (lf 105015105904807) (lf 8043618178033072422952) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793800333) (lf 1360033) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 135256306139252) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907429036952849072136) (lf 7379409281792660979736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9002857885867424645268) (lf 9371873829932193398836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330785941) (lf 81372987424776) (lf 121510330785941) (lf 121510330785941)) (lf 136905775538391)) (node (node (lf 1270064576834273307) (lf 927828389891653660) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001528610971) (lf 9372062998708729348180) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733373595) (lf 129751768203276) (lf 121510733373595) (lf 121510733373595)) (lf 2089087)) (node (node (lf 100067236446375) (lf 7527028273677414498334) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548473) (lf 725164212334313492) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 909818394529316890) (lf 1827033) (lf 1827033)) (lf 3391789))) (node (node (node (lf 13490069641) (lf 3506553) (lf 13490069641) (lf 13490069641)) (node (lf 11879702697) (lf 8043618180232095678508) (lf 11879702697) (lf 11879702697)) (node (lf 122059751022794) (lf 141303754342442) (lf 122059751022794) (lf 122059751022794)) (node (lf 8523751503) (lf 134152364916786) (lf 8523751503) (lf 8523751503))) (node (node (lf 3556974613) (lf 7822176175558769311768) (lf 3556974613) (lf 3556974613)) (node (lf 105015642742935) (lf 9372080996614564446262) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 1098969577671262216) (lf 48934106587159) (lf 48934106587159)) (lf 1693423836756607032)) (node (node (lf 85837127663781805736280076) (lf 1116985074618007580) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 725156514947497992) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 16509943822) (lf 6241869909) (lf 6241869909)) (lf 2105585)) (node (node (lf 6789194545579406164104) (lf 9371756724247253647390) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377247941) (lf 945844442366623764) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 7748398213060121411620) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 11543904397) (lf 3383707) (lf 11543904397) (lf 11543904397)) (node (lf 133603213615283) (lf 9298140892434703007788) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448521) (lf 1157562556342026308) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 1126035160329830474) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671562903) (lf 9150368770466037219352) (lf 10671562903) (lf 10671562903)) (node (lf 12416639157) (lf 9150566947541339553850) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 747678911399362572) (lf 8120901717) (lf 8120901717)) (lf 1702428837122097210)) (node (node (lf 105014032031895) (lf 900822184887795740) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228309039) (lf 666609719321985036) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 882796796362391572) (lf 6376087639) (lf 6376087639)) (lf 3440913)) (node (node (lf 24741897609229) (lf 7896107270340352737310) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 1157515274522755098) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081609) (lf 9224281854147646013476) (lf 16712081609) (lf 16712081609)) (lf 3244363))) (node (node (node (lf 113810124972175) (lf 9372026932528314974224) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995749) (lf 8855364992568851546158) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605361377491) (lf 1157562557281550418) (lf 133605361377491) (lf 133605361377491)) (lf 134706483601589)) (node (node (lf 84122774184073) (lf 9371864807339775852568) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924949035) (lf 9371927886321861476428) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278171) (lf 8707601870102859120652) (lf 51133398278171) (lf 51133398278171)) (lf 2072701)) (node (node (lf 1319057) (lf 981901273039798300) (lf 1319057) (lf 1319057)) (node (lf 9371806279240076607646) (lf 17248124940) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587343) (lf 137448886583316) (lf 17114587343) (lf 17114587343)) (lf 3440925)) (node (node (lf 130304007577765) (lf 9372026940224896368670) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 1157532867380150308) (lf 59928551661581) (lf 59928551661581)) (node (lf 1126029664986939562) (lf 1125997774518566962) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 3359067)))) (node (node (node (node (lf 1368207) (lf 3506545) (lf 1368207) (lf 1368207)) (node (lf 792729753094504590) (lf 9371864816135868874792) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8117504253868195217548) (lf 141303083221100) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 107763548586026) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059469) (lf 8043492068447412797464) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437260579666835947542) (lf 9372026952319524274228) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 134704738771141) (lf 82472499068936) (lf 134704738771141) (lf 134704738771141)) (lf 136905775308983)) (node (node (lf 14631026843) (lf 1080950779503951900) (lf 14631026843) (lf 14631026843)) (node (lf 138001260044443) (lf 9298239996915272777818) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610245001371) (lf 6051198666989325418510) (lf 122610245001371) (lf 122610245001371)) (lf 140204578889919)) (node (node (lf 97318121824421) (lf 9371702681051725103134) (lf 97318121824421) (lf 97318121824421)) (node (lf 1515697) (lf 738671711406555156) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 97866870046746) (lf 1810649) (lf 1810649)) (lf 3522861))) (node (node (node (lf 92919001391241) (lf 3244411) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686289) (lf 7822320301741961707564) (lf 11879686289) (lf 11879686289)) (node (lf 122059751022734) (lf 1157540564901183538) (lf 122059751022734) (lf 122059751022734)) (node (lf 1040431) (lf 129755526299716) (lf 1040431) (lf 1040431))) (node (node (lf 12080840853) (lf 9150341748868272947224) (lf 12080840853) (lf 12080840853)) (node (lf 7010591510958326464662) (lf 9150485882748046737466) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068499) (lf 107761266884616) (lf 135804653068499) (lf 135804653068499)) (lf 16712130805)) (node (node (lf 34636696870935) (lf 981879282806915100) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107741) (lf 738678858701897736) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 747682210471165972) (lf 8389369941) (lf 8389369941)) (lf 3318163)) (node (node (lf 1342104577880981547) (lf 7379535385880762466334) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 125358554316997) (lf 1125988427461771284) (lf 125358554316997) (lf 125358554316997)) (node (lf 1876165) (lf 97867541135396) (lf 1876165) (lf 1876165)) (lf 3473729))) (node (node (node (lf 112161729937549) (lf 837748699420655632) (lf 112161729937549) (lf 112161729937549)) (node (lf 133053390684339) (lf 9372080991117006307372) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948557) (lf 17248911468) (lf 16174948557) (lf 16174948557)) (lf 9224480056519836713138)) (node (node (lf 14429659287) (lf 7379517368183718068248) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 9298239979323086733370) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 81373255860236) (lf 8120901657) (lf 8120901657)) (lf 139105067229371)) (node (node (lf 7010483411371519295630) (lf 963872580610506780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 693631317086257164) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 7231889370199221420052) (lf 6376054863) (lf 6376054863)) (lf 3211543)) (node (node (lf 90671650296583557193433100) (lf 8043699237328807100446) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 120410416455883) (lf 1157532866709061658) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549839560) (lf 882798996593606698) (lf 136355549839560) (lf 136355549839560)) (lf 3391821))) (node (node (node (lf 113811198828687) (lf 756688302966538264) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702322573461) (lf 9298140893534214635566) (lf 134702322573461) (lf 134702322573461)) (node (lf 133055538446547) (lf 1157562559026380908) (lf 133055538446547) (lf 133055538446547)) (lf 136905641074869)) (node (node (lf 119307280490633) (lf 9371900836136794882072) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550665754) (lf 8855419053356566134862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195803) (lf 801732002532704268) (lf 67626341195803) (lf 67626341195803)) (lf 68727329235005)) (node (node (lf 125905692598437) (lf 1080983764853276700) (lf 125905692598437) (lf 125905692598437)) (node (lf 499769) (lf 1157554856002420748) (lf 499769) (lf 499769)) (node (lf 778333) (lf 90170020102166) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 130303739076749) (lf 6715398561528040243240) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 1157536165915082788) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 1126007670123216964) (lf 62129722466349) (lf 62129722466349)) (lf 3408225))))) (node (node (node (node (node (lf 565257) (lf 3539297) (lf 565257) (lf 565257)) (node (lf 8707709976289488486540) (lf 8043591156435308150824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1125990077601628196) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 2015398) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898509) (lf 981868287690506264) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460773) (lf 9372080992216517935150) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 6051162634893771505672) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040563618513108)) (node (node (lf 7969822190145161576584) (lf 774706000279355420) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393259) (lf 9372026966613175435342) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961290) (lf 1098969577939697676) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 114852675792886373586534460)) (node (node (lf 125355869667493) (lf 1144050653250650140) (lf 125355869667493) (lf 125355869667493)) (node (lf 1056817) (lf 91270270795790) (lf 1056817) (lf 1056817)) (node (lf 1056861) (lf 134150485868566) (lf 1056861) (lf 1056861)) (lf 3522857))) (node (node (node (lf 2751602697) (lf 3342709) (lf 2751602697) (lf 2751602697)) (node (lf 7583703087) (lf 7600842279266732589100) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 882798996258062378) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 134151828045866) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7674638256168252850316) (lf 6346436649659320827928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 9371864823832450269238) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 9224065665972369047560) (lf 134705007206549) (lf 134705007206549)) (lf 1144050661371822262)) (node (node (lf 33537051025429) (lf 783718697226534940) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224218816401005428890) (lf 9372081028500401651824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003407790235) (lf 8707601871202370748430) (lf 138003407790235) (lf 138003407790235)) (lf 1056895)) (node (node (lf 12416524455) (lf 9371720695450234617886) (lf 12416524455) (lf 12416524455)) (node (lf 2105505) (lf 1157518572655034388) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 11141414948) (lf 2105561) (lf 2105561)) (lf 3309875))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 1157562555134066738) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011597390000) (lf 134153975529546) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1237015) (lf 7600833261072361553944) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 8043708259921224646714) (lf 3825655833) (lf 3825655833)) (node (lf 999917878962176150) (lf 16509894664) (lf 999917878962176150) (lf 999917878962176150)) (lf 2056315)) (node (node (lf 34636696838159) (lf 981880382318559260) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 1098966828892192776) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 90169885884436) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 129205167038635) (lf 8043618172535514284062) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399365) (lf 17248206870) (lf 14027399365) (lf 14027399365)) (node (lf 16443547845) (lf 9224254832549881741348) (lf 16443547845) (lf 16443547845)) (lf 3408201))) (node (node (node (lf 1216014783430656015) (lf 7600842263873569800208) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 64324987412501) (lf 9371783754641110941742) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 1157540566511796298) (lf 1728595) (lf 1728595)) (lf 68727329169461)) (node (node (lf 14429905047) (lf 7600896311467144855576) (lf 14429905047) (lf 14429905047)) (node (lf 16711622809) (lf 9372026963314640552008) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 7231817308207136849932) (lf 14564368585) (lf 14564368585)) (lf 138004481663163)) (node (node (lf 1318945) (lf 1144016568389681180) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 141298385387532) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 7453286327881157722132) (lf 14967070935) (lf 14967070935)) (lf 3522841)) (node (node (lf 130304007577771) (lf 9371900839435329765406) (lf 130304007577771) (lf 130304007577771)) (node (lf 128656686547147) (lf 1157559254988521498) (lf 128656686547147) (lf 128656686547147)) (node (lf 1117024664285675688) (lf 1098971778707783722) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3227987)))) (node (node (node (node (lf 303125) (lf 3342701) (lf 303125) (lf 303125)) (node (lf 3154468879) (lf 8043600163634562908200) (lf 3154468879) (lf 3154468879)) (node (lf 130306155323589) (lf 97867676262450) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1062964971921309778) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398537) (lf 6641539518842936737816) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759956) (lf 9298077846437966217268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 6051171642093026263048) (lf 119311307530437) (lf 119311307530437)) (lf 9298262528114529304756)) (node (node (lf 50029859676187) (lf 837756396002066460) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610995) (lf 9371927890719907987540) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510733439179) (lf 107761535320076) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345000124)) (node (node (lf 11745435815) (lf 6715371534432717832222) (lf 11745435815) (lf 11745435815)) (node (lf 1564849) (lf 1157554856136638478) (lf 1564849) (lf 1564849)) (node (lf 1056849) (lf 765703206453198874) (lf 1056849) (lf 1056849)) (lf 3260715))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 9371765739143089799212) (lf 7583703081) (lf 7583703081)) (node (lf 12322848423588720623630) (lf 1157540564364312618) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1040497) (lf 9224317886243199926314) (lf 1040497) (lf 1040497))) (node (node (lf 1946361877) (lf 6862945483724127797272) (lf 1946361877) (lf 1946361877)) (node (lf 135802505322675) (lf 9371927874227233570870) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406036) (lf 765703205245239304) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 85835946946058649289785356) (lf 927833887449874460) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 2105377) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 107761669537806) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105599)) (node (node (lf 101716168319113) (lf 6862999530218191224862) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747322053) (lf 1157532866306408468) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445732885817342951584) (lf 7231889378995314442276) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359031))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 168229171806259) (lf 8855392013067104190508) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 1157559257807093828) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 134156257230956) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 7379481339386699038744) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825541145) (lf 8043735281518988918842) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 78074720927756) (lf 5973401685) (lf 5973401685)) (lf 69827243499579)) (node (node (lf 86441664369572614550798350) (lf 900819985864507420) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 1125988426656464904) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 9224110708565712601108) (lf 16980353237) (lf 16980353237)) (lf 3293455)) (node (node (lf 128655344107691) (lf 9371783745845017919518) (lf 128655344107691) (lf 128655344107691)) (node (lf 13490495625) (lf 141303754178582) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 134151425392676) (lf 16711983305) (lf 16711983305)) (lf 3539273))) (node (node (node (lf 11745239183) (lf 9371864802941729341456) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593222676) (lf 9298059828740921819182) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823505596499) (lf 1157559258746617938) (lf 185823505596499) (lf 185823505596499)) (lf 136905641320629)) (node (node (lf 84628054252200188107210772) (lf 9150485864056349065240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638576050203) (lf 9371900864724097204300) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564270233) (lf 6567779557548658819084) (lf 14564270233) (lf 14564270233)) (lf 9372081034554964132026)) (node (node (lf 270353) (lf 981896874993221660) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 1157522970164740108) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 111060607123476) (lf 14967038159) (lf 14967038159)) (lf 3293467)) (node (node (lf 103915460059277) (lf 9298140884738121613342) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710789) (lf 765702107411333156) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250187) (lf 11946737714) (lf 16846250187) (lf 16846250187)) (lf 3391829)))) (node (node (node (node (lf 1237129) (lf 3441009) (lf 1237129) (lf 1237129)) (node (lf 105015105904783) (lf 7822320299542938452008) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886822541) (lf 2105510) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 1126034058402283636) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82209907429036952849055752) (lf 7526983234382605828120) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 9371900851529957670964) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 1107966881320566792) (lf 134704470319301) (lf 134704470319301)) (lf 136905775538359)) (node (node (lf 1270064576834289691) (lf 954849988058529820) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 102816351084699) (lf 9372026971011221946454) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139035) (lf 134149814779916) (lf 138003542139035) (lf 138003542139035)) (lf 8523833439)) (node (node (lf 1384489) (lf 8043537107742221467678) (lf 1384489) (lf 1384489)) (node (lf 1548465) (lf 693635715132768276) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 945847191548346394) (lf 1827025) (lf 1827025)) (lf 3440941))) (node (node (node (lf 11342651529) (lf 3539321) (lf 11342651529) (lf 11342651529)) (node (lf 11879702673) (lf 8855274919476792344620) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728590) (lf 1125993376136511530) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523751471) (lf 16510238770) (lf 8523751471) (lf 8523751471))) (node (node (lf 46732801155093) (lf 7895963151853741735960) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322663) (lf 7822320309438543102010) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 93467615510536) (lf 52232641470487) (lf 52232641470487)) (lf 13872528070710125068344)) (node (node (lf 85837127663781805736230924) (lf 1134999473395925020) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107765) (lf 1157502079175065608) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 9002920913168100835342) (lf 6241869901) (lf 6241869901)) (lf 3187075)) (node (node (lf 1400875) (lf 6863008537417445982238) (lf 1400875) (lf 1400875)) (node (lf 116561924391109) (lf 1157540562887917588) (lf 116561924391109) (lf 116561924391109)) (node (lf 16242262244) (lf 8707628904894762926116) (lf 16242262244) (lf 16242262244)) (lf 3375425))) (node (node (node (lf 13691388045) (lf 3506559) (lf 13691388045) (lf 13691388045)) (node (lf 102266796671155) (lf 9371927868729675431980) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 13557309514) (lf 16174948559) (lf 16174948559)) (lf 16846315731)) (node (node (lf 100615985504407) (lf 9371729699350954491928) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 9298140900131284402234) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 6272559594774731063308) (lf 5973385241) (lf 5973385241)) (lf 1702429936633724986)) (node (node (lf 122606218076311) (lf 918836583665713180) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309023) (lf 1157506477490077708) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 11141283860) (lf 6376087631) (lf 6376087631)) (lf 3457297)) (node (node (lf 59926403964965) (lf 8043681222930297585694) (lf 59926403964965) (lf 59926403964965)) (node (lf 181424653697099) (lf 1157518573057687578) (lf 181424653697099) (lf 181424653697099)) (node (lf 16712081577) (lf 9224317882944665042980) (lf 16712081577) (lf 16712081577)) (lf 3260747))) (node (node (node (lf 11745353871) (lf 9372062961325334003728) (lf 11745353871) (lf 11745353871)) (node (lf 103915996995733) (lf 9298086850338686091310) (lf 103915996995733) (lf 103915996995733)) (node (lf 119861130461395) (lf 1157559260491448428) (lf 119861130461395) (lf 119861130461395)) (lf 139104933028069)) (node (node (lf 101715094462613) (lf 8043708241229526974488) (lf 101715094462613) (lf 101715094462613)) (node (lf 67623924949019) (lf 9372026965513663807564) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 9002749775282748817420) (lf 67626206978075) (lf 67626206978075)) (lf 68727732084845)) (node (node (lf 1351717) (lf 1144030862041055260) (lf 1351717) (lf 1351717)) (node (lf 516157) (lf 909815644810723340) (lf 516157) (lf 516157)) (node (lf 14966972575) (lf 9224281845351552991252) (lf 14966972575) (lf 14966972575)) (lf 3473693)) (node (node (lf 130304007577741) (lf 9372062969021915398174) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 11007172644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 13154697284) (lf 1941613) (lf 1941613)) (lf 3490139)))) (node (node (node (node (lf 1368215) (lf 3539313) (lf 1368215) (lf 1368215)) (node (lf 855780697969082510) (lf 9150512894450206359592) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8707800064226900869260) (lf 141303620092020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 7453367404769078444074) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316510998665) (lf 8855148807692109463576) (lf 97316510998665) (lf 97316510998665)) (node (lf 1396149973103861782) (lf 8043618185729653817398) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 119311307415701) (lf 84671522357256) (lf 119311307415701) (lf 119311307415701)) (lf 140204310421719)) (node (node (lf 119859250970779) (lf 1116979577059786780) (lf 119859250970779) (lf 119859250970779)) (node (lf 7010609527555859234970) (lf 9372026973210245202010) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003676356763) (lf 81373390077966) (lf 138003676356763) (lf 138003676356763)) (lf 140204310257855)) (node (node (lf 101716168335525) (lf 6862963501421172195358) (lf 101716168335525) (lf 101716168335525)) (node (lf 1515681) (lf 1157515274120101908) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 107762474844186) (lf 1810641) (lf 1810641)) (lf 3162419))) (node (node (node (lf 110511187435657) (lf 3277179) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686381) (lf 7896107278036934131756) (lf 16174686381) (lf 16174686381)) (node (lf 122059683872910) (lf 1157554858552557618) (lf 122059683872910) (lf 122059683872910)) (node (lf 647215) (lf 134153572876356) (lf 647215) (lf 647215))) (node (node (lf 14228324501) (lf 9297915701458217795608) (lf 14228324501) (lf 14228324501)) (node (lf 9076653869361651925142) (lf 9298059835337991585850) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 111059801817096) (lf 122609976631447) (lf 122609976631447)) (lf 16712130777)) (node (node (lf 52228882915351) (lf 1135001672419213340) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107381) (lf 141298385354760) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 7231817312605183361044) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 163830319906859) (lf 7527109338470707314718) (lf 163830319906859) (lf 163830319906859)) (node (lf 1646665) (lf 1157515274254319638) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 107763145932836) (lf 1876133) (lf 1876133)) (lf 3506497))) (node (node (node (lf 1171471) (lf 981863889643995152) (lf 1171471) (lf 1171471)) (node (lf 133053390700723) (lf 9371765740242601426990) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432081) (lf 17248977012) (lf 14027432081) (lf 14027432081)) (lf 2007157)) (node (node (lf 118209782161559) (lf 7600878297068635340824) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 9372026955618059157562) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 8707529812508821061644) (lf 14564384981) (lf 14564384981)) (lf 139105067032763)) (node (node (lf 8191075032088930599054) (lf 981886979388424220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 1157509776025010188) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 93468420816916) (lf 8523604055) (lf 8523604055)) (lf 3408153)) (node (node (lf 90673421238059478307651596) (lf 9371864810638310735902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129206509478091) (lf 10805788698) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549839528) (lf 11409866794) (lf 136355549839528) (lf 136355549839528)) (lf 3457357))) (node (node (node (lf 927837191354318991) (lf 783709901133414424) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101716973625493) (lf 9371927869829187059758) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 141303754948724) (lf 1744981) (lf 1744981)) (lf 139104664461525)) (node (node (lf 119309428007061) (lf 9372026936926361485336) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399648939) (lf 9150566958536455831630) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072694859) (lf 882796795825520652) (lf 67626072694859) (lf 67626072694859)) (lf 114852675792889672658419804)) (node (node (lf 125906229469349) (lf 1117012562409111580) (lf 125906229469349) (lf 125906229469349)) (node (lf 499761) (lf 1157559254048997388) (lf 499761) (lf 499761)) (node (lf 778329) (lf 11141300246) (lf 778329) (lf 778329)) (lf 3490079)) (node (node (lf 130304812884109) (lf 6715425583125804515368) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323595) (lf 1157540563961659428) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 13557350474) (lf 68726792233005) (lf 68726792233005)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p33298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c71d81f90276042c06385cb0e722fec5f78bb497f71d740bd88af1c3e284a5f7c27f033e06225dac0c700be008239cc05f063e38bc1c6836301a61ce43ae817b03291d7605e8bb501851ce61078de081a726a470f888c81a304ec012808101a6015402b81e503e207bc0f5800501a2195432c8dd881a30fb40018007000a2fbc14b80d10eba1ce43e98bfd17f60f6427985011832353c6a48d45173e17c418c86f108f6125c2498712983330646e38ea11bad30662f883190de20974398855104fa1c4a5fec4071b8e36940c98eac97f736a45fe8bfb1b5d2fbe12f825b06160c646a78c07181238b25dbcd6d080e35da3b6cd61080e3572069c0c70006001401180d30b66195432c8d7b1bb209e405e80c303121da61718bb48e771db40ddc8110f1d034e069813b004a017c5db8c531b6a042c0638025004e020400281bb052e03443ae87390ed21e2c3e9811705d209746bc82d503a60d140df8da317de2fc4155815d18320ea20ddc10b004e020412f825b05d238bc08b876d0e761e3c3eb8d79067e0ba4001800503a630640dd8dbb1a822fbc5f8830f1c5b09cc1d44c53976e034c09d802500be314c6dac0651d71314e06380250102000c629829701a21d7439c87690f161f4c08b82e904ba0b5413a82791af2074c0f981bf1aa20aac5d24c538216009c040800304be096c1748e2f04f209c408b876d0e761e3c3eb8c531af33aa402e4c53867e0ba40e981f302f606ec4c5836317493066119823b13152ede5db8081000e001402b8dbf000a101c6e44bb781a604ec02f810b018e00a401280270102000c003802300aa015c0fc81f3176e306414b80d10eba1ce43b4811705d2097416a8279175e35545d68e54984f101c1078d6081a7031c00180050046314c28080d30b66196432d8dd71af2384c13c8189017a030c0cf8bb589d61d32069cc530a02034c032811109e604ec085805f17692e9e13c80bc974b2e945d383a8976b031c0408003000e0014011805500ae074c1f68bb51b8236d46134dc187ae356673081c0976b020402b83ed00aa031c01280270006008c5da829701a23ac43ae4bb584be096c7178bb498a7034c10680c70102000c00380050046356432c805718a637542038dc698a7196463585b318a6094c7164c6b9c1a101c6fe4c5398d6101c6fe8d6d18a63702635ce0d1aee31ac6e0c19504f2067c05e8eb5018536ce2e185b69b5f0a8472a4d5981a6044409d80250102001c002805500ae074c6ac8dc1052e03443ae87390f1636cc0e08dae9b67101c0e08db29b83083412f83411d9237046d2840d1d8d3b261068407082e36a4763c203047606526acc08100aa074c02b81110276042c0638029004a009c02f8003000e001401181f903e62edc14b80d10eba1ce43c58c190382309a60cc40718320b5413c8d5917662ec472ac2ab075130662e5840704ba062472a819105ae02f40618c191d692ede12f825b1d8e38bc13c817b04e2101c4c98889175a2eda759c6590b6d395620385cb1ab235dc5d98bb103120c3c0cf83a89c9b06741d44e1f82e62ede2778106976b09c45da817b08f611f444484df0e9b05cc08340d3822204ec06380250102000c003800500aa015c0e98e1f03761e2c39c874d0eba01ac06980d1052e12cc21384f31d9239542808bb70cb2196c7264bb788fa097c12d8dcb176b0d040f9827904e235e45da8bb71d653b2620383eb0b6a17bc12d8d6d04f2371a72acdc91d8e195432c8e549d8f097c12d834103e609e41388d7717662ec4759c30f0751387e1f68003000e00140118c27080e387a717c17106ca057270fc003000e001470f8e2f085601ac1eb883b8e9a20ec3e94e2f8b6a16c46f08db31ac209e412d8e2d8322062270fc4f31c3e140471686590cb638ba716c5b70b9636d2613cc271bba38846d78d5d0cb209e412d80c3017a0a8475a4e1f9c5a36cc70f86591d653b162368ec387b23b063ea87e69d7f045c36a876f0ff221023d0c0d10eba1ce43d0824e9d7b17c42db4ebb8be616da75cc3db1d3a1f4c174873904be1d7414b80d09d6f0cf47534eb589d6041a759c5cb0b6d12de2f983ea896b12dc25a85909b6b36d47508d409d631ce43e983d69d5b17c47564eaf90aa1eca756c31903a1388e70e84071c453aae40d87769d530fb41ec4ea78e5215141c481370f723a9642487729d470e2440c881b0f793a8624c847a9d3f194c23e4e9d822e1db439d87d707b53a6e42488149d331f9c41ec82910793a5e0f580549d2b17242db4e938caa16da748c65504b51fae23687eb0cda1cf44124e8f90722022746c2890315161e3d587ad0e821d0c3dc87750712161c09b4e8b8e6a1cc43978b0b0c6e2c12737c6531cdd1cfe39f87929d130f6c743ce6103853a1609d811700d61da4741c83b0e993a0632b85b68fab20a43ea4e778e6a1cc473b4e7f880e0ef273cc7350e6239e273ec6630cc239ce1268e7308d939ee3fc87ea8fd320443f44e7983da189273bc4050c4539d6237824f1ce71fac3fc87a69ce331fc2408c509cdf1ccc39783a107261a9435384c1057939b605b8bb89cd709941264e698932030a733c7330e62126c3434e6590221e92731c7330e6209ec3444e618f22397e3fc87d89cbb0fbc1ec4e5b875e106a3c6c8290f19396635282b3098d395e2fe85ff1639) (ReplayFast.packedGroup 6 0x644450889105923adc45288a2941f01540f781f102021d345fd859d09d613bc27880c3132635242dd86871d7a1c42469cc0d036a202444a85d30bb606440c788a11122034c16483551d6e228c39888a58aa2283c388864b1d7920260b98bb702011f66085805f02e220240ae420d81a204ec08580c7004a009c044816f00be000c0008005041a0b0c1c6839514360c7c39e832f18a6222416e82d7111e309c448420d841a034409d810b018e00a40128027011205bc040805f0006001c000800500461f641c5839117f62024444889511a6350c45280549a870e2c0858d431a820a2c179888f1aa2224a452c10b02f6223c6a888a51125354619a838b06960c9c1b086dd1122228c1628ea691a702fc05e867509ce3524146805d0a9a0ebc25581a30cae37f2404c10b101204444694bfb8b6604043a6859509d613bc0af80c313260eec02a817b1a92192c6e347d98216031c50d8bfb111222546a8805502161ce411d87d903f2350c1798d409aa302fc05e867509ce352402e854d075e12ac32986571c8935260bd8c6b868a0a325fdc17302022edc02a420d81a204ec08580c7004a009c044816f00be000c0008005041a2fec1c6839514360c7c39e8c5311120b7416b80bd111e22441248d4298a70cbc16182df05c60b644c6898f184f09241a68c198b0e09aa5fdc20d01a204ec08580c7005200940408003000e00140118bfb1a8635046a78d4505e6015402f873907160e3c1018c118bd236ca5fdc20d01a204ec0638029004a009c0408007000a008c5fd8054981f17a42dc85b697f7042c02f8c0f07160e3c1018c11017e02f45fd828c98231d3427584f101860a342e086870c1a16da607ca1b176e02fc05e8889068a08ec146820317f716e425485b70bd2371a5dbc1730e9a169c27584ef0186264c5d5c34504760ea239cca1b0e6e0d0439c420d8102083402a4ba1826e1dd43bc87430e8e1fc4427848d0e061354451867b114128862e285cb083523de0b9810091a70e4402f815f06de16542b685770e9a234c03288f6943705c40ae48cd8bd216da404c39100be057c1b2836f0b2a15dc3a6876d91ce01944664737863e1cdc0ae87399126387c4de420d81a204ec08580c700520094013805f0006008c0fc820d0e720e341cf831f02ba1cf4404819f1112264c27781028e7b264417188928e7308340f981f90276042c0638025004e017c011873902f61db460681011112057c1b2856d115e044445c4739841a07cc0fc80d10276042c0638025004e017c001800700461ce40c4876d181a172c0808d631aba22241798365115d1ce60018739041a034409d80c70e7a22960d188099aa60bcc6a847d9974a0bcc5d48bab07511cf60fc810b004a02240b7805f00060004011873d06960e4408087d91012224c44b888f06c20d9c2a183351122229409b82c50e4e23963bc83890e8e1efa404c39102be0d942b6857711ca23a41ea88e68fb3074c1f681a3000635442158dc08e7b0c7c39b815d0202224a39bc17102e6224a1bacba117460ea2106c73907a607cc0fe81f90276042c0638029004a009c040805f0046015c1ba875d041a05ec5db8c0c86eb0e341cf827f02ba02f406182e30a9a06244c985cb08b6106a106c08100ae0fb4011805f004e009401480c7021604ec06881f917f604441978c190e7207cc0fe81d3011205bc00180010eba0a240bd818106ea30341a58393141e202439b83d90fb21cf43c8820d037d283e2a8871290131db40638a0f10123a9c14c8a21131d202645f8e1f14351cde19780030002386c17d87b307b21d2c3e887710e6e04dc40485450c0930363b6815d075222242d3874c8edb05c40b9888886eb020402b83ed02220cbc068810b004e02240b7805f000e309c20a876d07261c4c1ba83d90fb21cf43c88c0b841e06fa1bac3910696031c00180011bb637ac50785b70dc208741ba8a218ada057a3b6c73b05e6304460783a88e77302c60683a88e73074c068813b0102000c00387391442314c02b876d080e1cec6b14c539ac2359c39dc2f3022e1cec0e04a2181a2314c5104bb786d62eda629c08100ae008c02f8027004a00a4063810b027603440fc8bfb000e101c6138c530b7e2fba629c00701a2008c02f8027004a00a4063810b027607e45fd875d0302314c1798e3098a738842f785b6984f37b41798ddc9443008c02f8027004a00a4063810b027607e45fd808100ae28841798e32841b08340ca4a21800e388a507ca21141e0a647534bfb98322fec1c6839f04fe057405e82e31321306618f8e2f071a1d740bd8bb79326387c4444739822207e4068810b018e00a401280270102008c02b8bb70e722ff45fd827f05b202f25fec361063d2ede27981fd03f204ec08580c7005200940138003000e008c5db8bfd1832101c20585ef175e1bc474a87129833000c6b74bfd83f2017c18f8e2f071a0e441b1810101a622240328c2702fa22646b58bb587be16da39cc08100ae04440fc80d10276042c0638029004a009c02f800700461ce41938c6b17f6067c1c6839f02ba264239cc08100ae044427981fd03f2034408580c70052009401380230e72102c20085ef07d62ed45fd86f10de60e7c1d0827f0e2615d406184a10b5d2ed618f838d07260d9c3ae86e905121c4a39cc11101a200a40128027000e)) (q (ReplayFast.packedGroup 6 0x235c03288fa912f232c03288de9117068c01047d99192019446d479790fe0194442473d818e017c0b9874d0b2a13bc0af89108e731eac42487b88e6f1cac24687ef0d671d042c3c82d0d6d034609d810b018e0094013808902de017c0018001000a034436386b305860e341ca8a1b0e6e222416e82d7111e224419a8c270e7a0c8c1928247036e09ac3d685870e860d543cb888d03ba07144454737872a0e3416182df05c60b646298991131e26341918325066a091c0db826b0f5a161c3a183550f2e262c0ee81c513111ace068813b018e00a401280270112022c0b7808100be000c0038001000a008c3ec86b311121ce439b8cd30346335239bc8950d8e000c0038001000a1cdc44d8cf1112e02fa44dc6c7017e225c5b647378006001c0008005004602f439b8277067e0a1444982f719dd1cde6a7888b112a1cdc13e8279017e2d8c5b88cf0901311b43b5c1170fce20a43b547398046009406387d9027600a40028001000e000c040816f0116009c06886b3112a2224044873906960e2c1c7889f13aa20240da8b9d052a0a2c2ed865f0556228444882c913a63adc44d868311452026040816f0276031c3ec86b3101127560028001000605bc0448025004e2224014889507260e2c1a586c7111e0cd42ed88a1059a3adc2c3826f1146197c332870f0a9e226a4e9c4d50a7e12343f787f10e821d0c41687750d760df409b489f8d8e02fc273889700ae116c1e8489787260e2c25284a9112e1c3c19e88a28e73008c01287d90052225401388890d8e02040018007000a1ce440489d31a8a275444f49d393a627561a2805493a7274c11d805493a7274c4cd80be93a72fd45f983a893370ebc02b48098766222239cc025004e222436380810006001c0028809017a351444f805503de0d0439c8d40913f2e6c5cf83a90476090c02e888b113e105420b8d4b0e222752404ce9700aa08ec0fc80bd0d8e042c5d283250e730be444946b38d8e031c0b981010e9a13342ce85a709d613bc27888090186264c4e989d907161ce429f872b076626544cd865f091a1fbc3a0882d0d65266e3878dc30cc2276a4cac5bd07750ece0bd805481a304ec08580c700520094013808902de017c00180070002001401180d107660e3450d899511120b7405e8cd3033e33524cac3a1073e0e741ca80c705be0b8c16c82e718a626444c98999131a13bc19a810301862d840c1898919e212941d784a9132a33dc2a18663026e266c3bb87130e8a17dc3cc81e096c32dbc1008b6119d52dbe0c485c50b96081c67f8b61838a06524eac5fb1145225e25283af0952225c2a181370eee1d143ef83fb0bee1c4c45185f90bb2227a1d9c023000a0004003800302de022c0448027004a00a406880c70fb20ecc1c5813b0e72222444a89d51116357419c8b6116de33846698b55051e197c603889b0a7e2e82603ccdb0b96222c6038683112e228c2ff8cdf0bd218aa5b7cd5d017e2dbc6788cd789520a325b7c17f03462dba5b8c339094a0ebc44b8543026e1ddc3a2879903c217dc2ff871311452dbe4458cff1a120ebc2ec8897113e17f46b08d0496c32d8413c8ce1134233525b0ccf9134233aa4eac0250046031c3ec813b004e00140008007000605bc045802901a202241d98739111227540bd8cd319e233e467580bf134212a46a449d58046009406387d9027600140008007000605bc04580270052034404483b30e7202f44478ce119b6334c66a85cb1342275410a85f1062607424eaccd902760e3c1c5810b19ae081c17985e9112635442db49a1861e0aac32c825e8e730e4406381010e9a133427584ef09e21394061899313aa274c4ec853f0e561ce44d083391a851ce61c7838b02f633c410583bb0c3e0eda1d9c13b00be0eca39bc339112a1cdc0db81dd0f321d143bb81370a7e150c2a2889b112e228c1d7873119e22dc47268cfe8767031c4048889112a1ce444583391aba0ecc5b08b5719a633645a98cd5033a0ea419f83471126228c179854503ba04dc755879896c30ce444a80bf16c206dc0ee87990e8a1ddc09b8543112e0ebc6788b6d834633fa5b0c737067e0a1467688928e6f042c39b8b6116de2db41d4819d19db33b41798cee96db2db41798b6896df33ec1798cfc96c32dbc1798b6a876735741d98b5719a62d4c66a82751c990ece44580bf04f209dc5b18b6119e233e41d483af0766090c44b889f0bfa33d46b0c5e90c4d357605e8cdb19a635562e5818a8e7308ec39c8d4f017a2d5c6698b5303d20ea26a7c23b068a05ec5b18b6107511ce611d810b1aa602f46a78cd719b20bcc39c4d5384760d140bd82009a9f02f46708b5716a619641d48d4d86820972404c0c70e9a202426684eb09de13c427289a113aa274c4ec83390a7e1cac6a1c1370ee61dd43a087430ffa1fc425a8488984f0cd46134c0d8406105c6a24c07875e068c6aa4bfb980e30241d44a0f82e61d342d383a8914b04dc1378775041b20c43d640d181a204ec08580c70052009401380890102017c001800700020014011820d00aa015c0f588a5071a286c5078889112a0b7405e8d4f1a8a17c41d88d4d176f19442db4a0f873e0b7c171899309de116c08180c311a70ebc1e848a5810201540f581ef03e2079402b810b02de017c3ec88d306960e441c98a0f111222540da85d30bb6) (ReplayFast.packedGroup 6 0x228e19f811a912f225c03280631351225e4e8806114d11ece3a684ef09d6169c0b981010edb030c5d58055053111a64ca8d8a8533338c673817f077506e60688025004e02240458003000e000400281b908d20a622a9c71b11d60e2225ac18f044111a6063805f02e20e340b285790ae615b42c9855307420e540b7876d10fa230445c88b70e4e14ec2348131116a1dc43b9874b0e821fd43fe8591096a134428588bd0d8e1b2449888be8edb031c02f8171071a05942bc85770ada286c161808105ba0b5c172896b0eda0b741ce838d02422dbc199476d82de226c3cb87d9112e0cd41ac88c318310d7635582fd8d4e194c263429986ba0dcc1b7836b06ca0e4c1a581b902e203440148025004e02240b7800300021db4458887d118222bc45688a90e4e0cbc032812f11661dc43b9857708aa1d2c3a087b30f720e241648299117a0bf427686cf0d9616bc45c854b117d1db61ae837306d60d941c9838b069606e40b880d1018e00a4012808902de017c001800112da22ac3b685771146057a3b6c37306de0dac1b2834b0ed922ae44188f311c62374393832f025e1dc43b9874b0e821ecc3dc838905920a6447782fd0d8e1b3c36588ed11e219ec2a5870e9147228c27380810006001c0008005017e048422a843713aa0f7466d88e519a5228e22a85af018e02040018001000a008c45581210a8e02fa3b6c16f112e228c44d876d0f2e1c9c197812f0ee61d043dc8389059223e62ed88f900ca23524b6c35d06e60dbc1b58365072606e40148025011205bc02f8003000200144b689250aee27ea492c92511e527ee063817102be27fc4fd49d593aa015a4ffc4e7018a11540408003000e00040028121066610dc4fec3dd00ae334c66d817d077927ee22a80c70102000c0008005004616bc05e88ab8242152402b88aa92db05bc44b876d0f2e1f6449dc2c5184d24d615e82c11253195412e48ab9116334a1aec0c700be05c40b285790ae615b42cc85930aa606e40688025004e022c0b78003000e00041ae88ab10fa230445c88b70e4e14ec2348131116a1dc43b9874b0e821fd43fe8591096a134428588bd0d8e1b3c364867d115e22fc19f870e9157031c02f817102ca15e40dc8029004a22ac393896b0bb623ca455c0050002000c04480250052031c06881b906ba22ac02f8a1b02e224d40b248e582fe0ef2461c16f11361e5c44b812f06b20a6447248ab80be05c40b285790aee15cc2cc816f067e0ea411d82351146226c3cb85db11560ce409787730eee1d043a287b90f3207740db88c3112e094415f8321118f194435248c386b20e2410782c911a922ae4618065118d0d76063805f02e205942bc85730ada154c0dc80d1004a009c045816f0006001c0008005125225ac1ae88ab10fa22f445c88b7066a24ea4b5c7270e56240249dc53b025e134439c49378e92201a1aec0050002001c00180810372017c0638a1b02e205942cc835d126b15b40904929818e017c0b881650af215cc2b685990b26154c0b78929115621f446088b9116e0cd409787270a761dc43b984690e961d0445a87f50ffa12d428586c70d9e1b2445788bf068624c633c870e9253017c0b881650ada166450d808106ba0482492c72702b91e860c682bc82bb237446c815d11c50d760b8833304760d041d4433380aa35720dcc171027203440638029004e0224045816f00be000c0038001000a008c0dc82c3071a0e541ce83a105be0b8c16c82e7143605942a985930ada15cc2bb8579004e0d74199812086bb1c9c3958a2486670ba40688025004e0224045816f00be000c000800506ba0ccc3d0812f126224a449a84d116c2198c32f89370e1e0c7410f47a1800600143b987750e821d0c3dc87ad07122494135829b0f412496505835913fd0cce49d8929066624944a7c1c5043d250e3a1882e92770cd45038a09140a14ec268892782621ce62c8877310921ff21aec16f0e72249c19a812f0ee61dd43a087430f721eb41c4826b053628441ae89fc924f24bc03289268e7327ec0328a02837305c406381010e9a13342ca859d0b4e13ac27784f109ca05941b2836b06de0dcc0dc44698a6a11a20dcc34b0372284c50c8a0d125a0cbc39582c90e6f239409741b981860d2c39b8943129e25b44b589550e4e0b2439c817b12760cb40dc838903ba1ee4518c8490f291ce64ca86ab1b891cde1c58737025e1dcc3ba87770e821d0c3a287fd0fe21e6439c817b051228c429f8489091a29ac51e81e103ba17dc0dc871314da19845374a3d947e28f45204a6b95722af451ec72b096928c651e8ab714d606e40ee4739932a36fa39bc38f07160df4197833d06722adc55e8abf146214fc39b817b0cbe06d414689a10e1d11a62aa846882bb0d3439c40d1804e009409d80d102ba017c063810b071a286c5b688890046017c0d3802096df07140c7821896db0b8c4824b618e56276e137873d8d661eaa0aec0d10276042c014802500461cf40ae887a93b316ec1de49d588b610f2234c4cf08d2164424487fd13a721243f748038e8e200c2c8498b8a0a3a724c4c33b11f715042ff81e107f61e6c3f0c8050fc123ae3db88d790aa214a0aec023004a00a4085813b01a21cf4063805f02e205740af836f0aee1e5a451c8cf00ca23aa39cc32b058a09241c4873904d5227e42487aa9137))) (q (q (ReplayFast.packedGroup 6 0x2862097c2c305ba0b8c17288d9112a220c0bf88ee8207034c1ce838d058606e40688025004e02240b7805f0006001c0008005004604c4081888910fa01840a388a9025e1cdc1978339115e253c453412f8e561cb445e85d51175040e1d0839f0586031c0b7808100be13bc16f82d905ce040c097814700c6052422a8299023a0f442de88b485330a646718ce70667172c0c4429980ae0a646c5829b8b7e062214cc3af018509ae32c825a8293280c50f815d125d04be482898d1332263c19a872b025e1dcc3ba87410e861ee43d68389053609aa098c0d307420e7c1ce838d058606e40688025011205bc02f8003000e000400282dd05ae0b8c172813102920a641998cdb19a6172c0cf818b0432071408f84690f2d0cce17182d705ba0e841cf816f0102017c02a805706663a5c0e28d45023e1e5c1d8846980c622d44424333873a0e541c68219033e303214cc16f112e0a64030835510f6223c0ae88a08533223443f88c911aa05fe0a3815d866a1cac39b41499a76067c69e413181a6040617182dd0179034e0dc80d1018e00a40128027011605bc00180010046034c08088b1132624b43a68149099a13ac2788a17143214fc39589268203034c0dc80d1018e0094013816f0102017c0018007000200140118e1f111221f403081470292018c45488b3020204c40ae8b5719b6334c5a985cb0312061c45a83450466047c1b183a882bb001400080070006008c0638e1f111221f4459813108aa015c0ae839107260d8c1b4811f115a15a42a480cf0b5e138445b415d80aa08cc02b876d023504c65ca8d3b173234fc5cb85cb0312061c45a8233068a04c2080c0c71c3e21f4080817f02b90776119820682ff02fc27384551112031c08e802103260f442b488ad0932033c26388b682bb2d6c5af8ce319ce2d742e58189030e22d41428233026322e41d4853b06e20d8c09888c1115e1dc4367874b10a61c6a080c0c71c3e22fa069c1b901a200a4012808902de020402f800300020014080829901a622544418061028e233c234817f16ae2d546698b5302ba0e2c3ec415d846a077419983a9118a07a41a08219031a0572234c883017a05fc199838b07260dc41b1836911550cce0ee8d4f118905fe11a805502360d8c5b740d3853206e4040805f0006001c0008005066622441c883931116232c66d8cd302fe034c45a811c81a706e414c88910202031c0148025004611a406948cb871601540bd828b061a046a448c023004a00a406381b90202232c0698333000a222c00080030102224402a818f19a90ece27384ae81a7034c1d9489184762242465c88b06660a640dc808100be000c0038001000a232c11d8055035a334a465c89100aa2d5c66d8cd316a605fc1d4833f023e22d622a8569114622d42d783dd09ce0ef2448c17b068a2262445c333053204040dc8029004a017c01188910046031c11a888b031e06d2448c0c701a60ecc08d80bf018e017c44848c38ca20afa44dc3af0a9a1072448c11d0ad20cfc22a84e7086e0f441f185d30952222c2db82550519221644288db11ce24ec46f479790f62244449893b111d1db61f681d30006001c00282e90682226474b8ba51b821db41d48bb3080e2eba3b6cbad080e2ec2069c06500c6034a199c101053206e406880250112000c0038001000a1e5c2348393072202f4040805f023a046c19983670eda11542b484370a2a27f427385ae8edb1db4393889a8f2f040414c81b90006001c000800500461e5a451c5470a920ef23cbc0bd0102046c199834104761e5c44ccb9f17360ea21d9c89900c223421a5c7b907110a6608081b901a200a4012808902de000c000800505320d2c1c583930766225403088cf0fb30dc41b18369115624921d9c0d10102000c00080050fb2228c69d83b319a122fe22a80bf09ce266c1e848a382021f6406880c700be001c00080050046228c4458ce2914702fc040899b0766362a3ecc02301a2000c0028101017a34ec3cbc0c700be222a3b6c34b02de1e5c3ec8335025e1dcc3a087b907120b3447c4299820206e40688029004a02240b7805f0006001c0008005053222544418061119e08d445181dd118a05ec5ea876c83bb08d419c812f0eee1d143cc81dd036e087a451c0bd172a34ec5cc8d3f19a2172c1d487b383f2062a14cc10101a2020400180070002001414c87b3114522d622a84368f67020405f87b316b62d7c67182850752067467248979122018446547b38f66225c5ea47b38eda1ecc02e48a3972a2e646688bab00a9225e5ee817b075e01723d9c3af1b162f6c14281ad07511db60bd8bd317550a6605e8b951a762e646688055047607e41d441018372034406380290102017c0038001000a008c0b981010e9a16542d284eb09de13c427287b30eda0a6444b811d02360d8445189950d563442451c05707ba10da44bc89708d30d8c08d429988d2031c04082988edb008c063874d09de13ac2d385a50b3a05cc08081b901a200a40408007000200143b680c3175601544518235112e04740038001000a06b467883bb076e170c1ee8420914705cc080874d09d6030c4518a0e8edb1d3427784eb0b4e05cc08080810ed91ece06380810f660d9c08d874d09de13ac234874d09de13ac0b9810105331d741d982988f671ecc3a685a70b2a047408d86e30e41) (ReplayFast.packedGroup 6 0x2a9c2fc83cf16891e661e0872f0e662acc39a8ab10e622ad439285ab0b4e168405684b10cbe254c35d88a9024a20bc2fd85f90e8628bc5538755084a014c4358231099b114404b43c18b7213342fb872f0e662acc39a8ab10e622ad439285a70b42166431286230f320f042c1858909a2135426c84dd155a2aac55288e1075e12ac256865f0176254c344833d0c921c1c264884701ea1d04446881510d622be118864487831e6439a8731099a188c2fb872f0e662acc55a87250b4e16842cc88af015a22d432f86610cc62aac54484ab01760eac20283af11c2254c552816d0a8a0cf41e087410ee6211c0998705021614ac55788b78a06141463343c18e5e1cd4558844d0f8e0f0245ac8af015a17dc397873315661cd45588731156a1c942d583a7074a254c0b58545067a22a4383838105a20b4c423884f142223843a08747102a1de43228137089a11440238aa510d6010c05548b38462114432248b1866e1c1a457c7990e5e22bc4a985f70e5e1ccc559873515621cc455a87250b4e0e9c1d08545067a1c1c454884707020b4416987411422238440a81090c8a010c2268aa4915f1cbc3998ab30e622ad42d385a10cbe19842578aaa91530cf42a288a18d761c1c44bc82d112b2124423488d8b560e9c1d280530155222624589d310591e663cc887f8e661cd42ef47998f3222a243ec65b0b6d1e6639a8731099a1894397873315662ad41d0839b07261e642db865b0cae3524544866310fa229c446487d899a1cd43988625074a0e8473c81f116fe00ec43e801d03691e6632685b68ecf1d243b344cd91121e6443f85b10e6616d439885ed0bd2225c343865f0e5e1a9c2f585f70e6a169c2d085df0bba22542568417099a2a9a44ac497007622462d585a707a122262d885ed11221e66397873315661cc455a88950f32197c33088a1155617ac2d887350e661cc42d585df0bba05ec44d862c8f3322240bb85f70e5e1cd45588731156a1c9402381fd145e08ac19d81e10f2a1e643a08745102a213438385850c89222644a887f0bd616d42d885f70e5e1ccc39a8ab10e622ad439285ab12a6151419e8707108e1d0440a88890d0e22a444d862d154e05ec2248a11045e191244ac87f0b6a16c4397873315661cc455a8a890d12198c450888890ff16c42fb872f0e662acc3988ab50e4a02b443f8177112a2a240c58663066e0b34307826f154e1eb42a0874310961c1a44ac87f112a22842f485eb0bda16c4397873315661cd43988ab50b560e6c1c9827906422a8c4538661155622a444d862d115b05ec2ef48a98e661cd42ee48958b6a16c4399873105121a22446c321154521fe397873315661cc455a887f111a2a2433185b10b6a1a243538c7e90ff17ac2f685b50b621cd439987310b5616841d2839b040218b420e887f09521a1a43fc5ed115221fa446c5eb0bda169c1d08895111a005405f88ab80361d3244ac5e90bd617b4398872f156a16842cc839b072602ec4708953112a0c942978aa3155e04443668be8915317a42f685b50b621cbc3998ab30e622ad41d0839b072619843318aab151202ec146825f11c20c9444888958e5e1ccc55984dd05a602b40b68731156a254c2a2833d021604cc3b987410ebe03cc01187fd0e6a2ac439285ab074e0e9444a860f154e015c22480a90b2201c40368aa90ac626ea44ac5ed0b622252450c8a1015a17a42f685b1008e17dc397873315661cd45588731156a0e6c1c9817703fa28bc0c5822b0676078413c879906421d145518777114e198455580bb11c2254c0b68545026d229e6408c3305ea3102450c5b50b62011c2fb872f0e662acc39a8ab10e622ad439285a70b42225c0bb81fd145e18b4115833b03c2105c3cc84b10e8a2aac42686610a7a1c1a44bc72f0e662acc3988ab507420e6c14a8a890cc6300c5dc826304b63102266c72f0e6a2ac42248731156a011c39983a107361a24266828b12a61504392839b072605ac19e8707109e1d1c3bc813502160c9412f44cd8e661cc434486870e5e2acc55a87250b4e16842cc80ad1cce02ec29488e112a62abc0b684dd067a13342628aac912b224402380ad0e5e1ccc5598731156a1cd43928a2f0c4a18b419d85b50bbe1774353889518fe1a1c34480bb11c2254c0b682d309ba151435d81371d4a20b244ac72f0e662acc3988ab50b4e1984555805500820a62448c72f0e662acc3988ab50e6a16ac2d083a507360804312862d0b6a17ac2ee841d075e1a1c555866110fd223e6188b7d03aa3002446c72f0e6a2ac42d58599074a0e4c10f843b1117297c31c8aa891132ee40048b7e910b196c12f48838b4e0e9c1d08105002e042243fcc3316fe1cbc1d2839b180608040ea8a2e90fb2e4439785ab074e0e945a480a9010621aa429c6590636097a3fdc5b304bd1f662e4864f1cc51e5e18d811a8edb1e343f3473989fe11b239bc7350e6217b431144cd8a7615540dc4469847605ec0da42e585ca0cc4196893e85cb24e419d896485871cac26885550b210a6622d88d283731ce409b417f8b3210f20aec3930b32058a0a4c5bf030d04c62de83bc825f195412f41038b2200a43ff40d38b221c6c46b87fa81a31eac13740298e8620bc35c4027837203440148025004e02240b780030002034c1618103025e22c44c9892d05be0b9c0a38a0102ba)) (q (ReplayFast.packedGroup 6 0xe9c1c9809907820d540b243c1877e02b439a87330e621cbc1d0839b13f227dc4f38661016e31dc5a489b50b72179c0d9829486ab005400e8b3e844f1954353414b8b72177203ac7350e5e16641d38393089a113c22189f510ea2c1c03a81648133169c2d084b1095e0b1c39a872f0b5616641d383a5072602640a5816513ea08bc118899d10ca00cc054414b8e6a1cbc0a589f5044e08c44d6806f10c9052e2d385a109620eac39a87330e5e0f143e5874510660344592822704622a14039887681a31c9435c4099875616641d3839301a202640b240d18e6a1cbc39289f5078a19143e48831102d026602f846707560b1c0b687350e661cc439787250b320e9c1c9816102160f143e287c90f961d2c3a187450fea1d5440b8833012a191443a8b27164a2c5c04c80750d7611c437c86fd160e2c7c2ab850a8133017c163816d0e6a1cbc39287550f7602541c4887506aa01cc541402f8e6a1ccc398872f0e4a169c2d08ab515622acc3cc8aa5089a136444588bf01a223840b682d3005e28bc11585fb0c8a205c3a187610f92026407988b90789026604c80470e5e03444708799154a16ac1d383a5004600b4055886a81331cbc39a8ab10f322a94226873315661cc455a802f145e17ec392822b0c8a20643a288010f7a205c3a18761102a1d043ca8773117e0f0463b866315120cec06888e105a605b426c83a1073607840bb8295015a03bc0a58952805f1cbc06888e10e662acc3cc8aa507821cc455a85ab074e0e941d0839b1176198c54484cd154e232c105809900ae008c01780a91422007423448cb8e6a1ccc0c0817b0bcd02661e0872f0e6a2ac43988ab50bf22d143998ab30f322a942a080d111c20b4c45f888b09b2113439283a50726011c4658645044e08bc1188a5f142221ac0d480990441232e0b685a70b42205440b87410e861f743b083fb01e622e61d587cf815a12c2266c72f0e662acc06888e105a605b43cc8aa509b21cd4558844d11721f3c023805312a621ac11884cd0ea61d543ab87410e861d143b987610f7a20040a580f08f9f22e4397873315661cc455a88bb0cc62a2406888e105a61cd45588799154a136422683c10b5616841d2839b084a082c1d5817702f60f1450887cf045e066c3c3c7490f0d22ee39787331566034447082d3117e1cd45588799154a136422683c10e622ad439285ab0b4231dc35d85f910662a9c3a287cb11720f1445d83ab084922e639780d111c21e645528023005a223443540d191161cbc3998ab30f322a9426c83c10e622ad439283a50736232c4688883015a02ec5448953066e0b3435d88b9105a082c3a0817701a12346445872f0e662acc3988ab50cc62a24467c0bb1105232e45f888b0e5e1cd4558873315660f043988ab50b4e16841d383a1073628bc2fd8c770cc62a2405d84b1052a04242de88c98366061a45fc7350e661e6445a48bb8e5e1ccc55982d312a622e6023872f0e6a2ac43998ab30f322a9426c8731156a1c9445488b90bf221ac0298aa691171e644ca87310e5e2ad43998ab31556198439a8ab10f322a941e085ab0b4e16841d0888b154e109402388bd18ee17ec517805310d6254c45d82d105a60b3450888e1151200dc45f48bd8e6a1ccc45ac5bb0bb9222e2fc83ad18991e663978735156222d455384490e622ad42fc85410e4a22f41d5879910d608c432288150e821f741fd804d12a51e66397873515621e6401185ab074e0e94054806f00e2222a462c17b052922f63cc8023112122d63cc80230b4e0a64397873515621ccc55988b514220b443cc80230e622ad439285ab0b4e0e9c1d08aab0cc2135429e86bb105a1d043f788bd0bf628bc446886b0056238408480ad091a0eac1e848bd8e621cbc55a873315662aac33083c118ee16ec46448b5916a0f0445e8c770ba62314464c3c10e661cc4343864918f123163cc80230b4e0a6245ec79900461cbc3998ab30e622ad42d3866105322aaa45ac799004616ac2d388b507a122e6398872f156a0cf42a2873515621144118816f0e662acc39283a7117122ee398872f156a0cf42a2873515621144118816f0e662acc39283a70cc2135445cc6bb105a20bc3a087430ee61d543ff813501261644085814300be05744dd48b58e5e1cc455a88bb0f32008c3998ab30e4a169c1d383a107560ebc555866109aa14f435d882d0e821fbc24680ad0212238405989528297031c398872f156a1c942cc83a70726151419e8591026a0e240a5810b02c226ea3ccc3c10e5e1ccc559873515621cc455a85ab0b4e16841d383a1117a17ec2fc8a2f154e22ec45c88b5084a011c029886b12a605bc1188545067a13343a987410ee604d409b80ad0f32137447088911183005c08248bb8e5e1cd45588731156a17ec51787331566169c1d082d105a60b3445d8a1111c22a2445fc469003e1d3245cc72f0e662acc55584d50e622ad43308735156222f42fc8aa70bf628bc1e08725074a0e6c35d882f0e861d5445c888d169221ac2dd82310d221334456820a91731cbc3998ab3155613543988ab50cc21c9435d882f0e861d5439a8ab1117a17e455385fb145e0f042d585a1117213341e78424899b011c029886b02de133245ec3c118b922ee16882d31422010c47048b9845e08c4508804110d522d61e0872f0e6a2ac43988ab5075e) (ReplayFast.packedGroup 6 0x122446984450b21234e4198405117e11fc2e183bb0e661cbc2d5859911b227dc2b188d291b3169c1d080bf11ab00e406a874c91a710d458444898a7a02b4399872f0e4a16842cc87fd0e821dcc3f7884709121c1423386c70a522c842818133130d2346399872f067a261a222c44508a22c2443b8071086d22fe1d5853d015a1c9433084d5091a1fbc3f887410e8620b4425870706fa1aea419c47f117a16e441948bd8b860ef2437c0f30d1604da117c7350e621cbc117886f164d22ee39987310c9e09f4344487f815621d243cc5c9031118a62dd862910fd21be2fe8a5c8c5318a439a8733007622d23a9c2890b9202f439ec037031118a6314862d0e6a1ccc2d585a70ea6172439e4753828e21bc02b87c50ea521be39987350b56169c266886a8ea71cc43978735164e16ac1d383a5073602ac105887914ba013c2fe8b7c8c5318b42d585a70c5202fc06182890ea60f4445e4753828e0e941cd803100ae1d4c3e2c7350e620e941cd83c10b821cdc10046298c5a051c1d2839b10de18a405e88a5006e00c402b87c50b921d4e1058753045f1cd4397822e8f8b1cd439783a5073606243e248a58e6a1ccc2d585a707a222d2445c3a507420e6c1c98019003e283a437c62d0d0a20ce419874890d70f442f248658e6a1ccc1d283a1036a177a419c7350e6620cc2ee48498e6a1ccc2f248338e6a1ccc3e5c03b0bbd1f163a9820b045f17e42ff8a5a828f1cd4399822f0b76051c31685df0b56169c45e803b07a11d2639a87330b56169c39ec3d10bb918b625489d8828f1cf4117865f0106011c0a387330e5e2be439a8af70e4a16ac2cc83a50742220c47a816d09ba1aec41787430eaa1d24266886f0462114404b80930046017c0da818f087a18b23a4c749045d1cf6397873315f20b444198a1c845f051c397873515ee1cc457d873d015a020c023873315f21c942d583a7074a25c402b816b0a8a0cf409b8773099a1d0450e85e50f7208bc01a80a900de01b453889df06b60b441c4473d8e7a051c397873115f61ccc57c85a70b420e841cd8295110612bc54888f515de198c736473d8f96091c0a3872f0e622bec1cd873315f21c941d088490b7a0ef424c8883052a23d454884dd05a61f1439e48498e6a020c39985ab0b4e21242f28057006a0f42424c1470106015c266c5ab074e0e941d08033099a06d239ec663066e1cf413648338e661cbc57c85a707420b4c16488f5005e00dc06d874c8f971ccc3978af90e622bec0a383a107360a34548866318bd1e5673784ca85170e841cd8cd705151d6e1e783b88e9316ec43f41a98e6a1ccc0d485de8107051c285872f0e622bec39a8af7074a0e6c1058a470bf61d4c0a3850b0e6a1cbc57b873115f60e6c1d2820b148e17ec3a4886f16fa2d140418b8f003a30723a9c01918391d261d285ab074e1be6055817d802a029a0a4c7490eb5051e0a3817d029111361d2839306ab086c115c01d043d05f6399817d03021cd40a385de82fb0a6c0a3c355008e05dc39787330e622bec39a8af70e4a051c572844d0456291c0be85dc845708ac2fd833b03c2191474d8794828f0d5402381770e5e1cc457d873515ee1be4011804110de05bc1188451012e1d4c3a08795028e2a440bd8a470bf60cec0f041478e5e1be402188f5008221bc3998af90e622bec33181468df30d54397873315f21cc457d86f90cc62a440bd805a8df30d5402381770e661cbc57c873115f6169c1d383a112e2016c2a2833d02f62a4416687cb015a02c437c47cb82d622920a3c72f028e1f1605889708f330e243dd8743105e1aea2c3c7250b0d051e399872f15f21374166873115f60cdc39a8af708a208c40b78355008e05dc3928599074e0e4c13787ab0e821d4c3af87b9012603bc1c4805f018e051c0b289de86ab1cbc2df87330e6a25c41aa85de8df3042447a43558e5e1be4548850b0e622bec39a8af70b560e9c1d2817b0366291c055835510dd1bf62df87350e66068c2ef46f98e661cc413085bf0e6a1be434486490bbe068c61046f98e5e1cc457d873315f2198c348c5bf0e6a1ccc2ef81a3183d142e37c850b0e621cd41e087330d2205ec0c085de8df3142c398872f0e662be457d85ab074e0e9454886290cc62dfc34885c50312307c0d080ab169221bc041801d17211a46398873507820e941cd82010b721cda314c7350e661cc42e086890b6a188a285c0470e621cd41e081fd0a16008c31487330e5e2be43988afb07420e6c32f86630cc22a445778295015a02ec4b888f502d6151419e813709ba0b4c079868b8ee621243af450b8e661cbc57c873115f618a4331850b152118a63988735078207c402385f70e5e16e431185e90bd618a44b8462d94e2019457646298e5e1cc457d87250b4216641cd839302d6151419e8707109e1d1c3bc813502160c942978ac502222bd22f3c7451031142e3988735078207f402385f70e5e1ccc57c8afb15ee1c942d583a7074a0e841cd865f0cc20a5457780ad017625c447a816b0a8a0cf409b84dd05a61dcc3a0875f102a03cc2858a1d045e00ac322886f088a02a40388aec8a171cc41d08735078216ac1d383a508d2015c266c01d01510f0631685b10c510d560e985fb009601745be409986aa02621dfc6910b661a2a1aac3bf11790266063802f019201d406680ad0b32)))) (q (q (q (ReplayFast.packedGroup 6 0x2442c0844b01d6051c0a882990ef62c4c3a5866110561aea19dc72f0e661cd459282d309ba05b43988b270e4a0e843aa87570e861d1441787bd0d760e24331833b153a11a452d40658b5605fc1fb872f0e6a21d458384b5150601945c644b5874a0e4c25a43f78e5e1cd443a808f11fe05b40238a23005608b43d787cb0e861d5404b809100be0fda3e5c22d00561cbc3998735164a0b4c3c081988f5f1cbc39a8875144608b404788ff005601842628733164a0b4c26e816d008e1c9400a87af012e00a601487548f5f1cbc39a808f11fe1ccc2d585a70b4216641d0839b0896111c0a38b07086e101c2ef85bb0b7e1d9614a84b1153a02dc58940618e5e1cd443a8733164a023c47f82d309ba05b439280610f5e112c223844f028e2c1c57387cb144600ac3b247cb8b56169c2cc803b07a2101c21a4061898a1cbc3998735164a023c47f82d309ba05b4392822914b601843b2c0f30eca1d1c41a86b88f5f1cbc39a8875098a1ccc592808f11fe0b4c26e80470d6a0154030c02307420e9439787350056288c03081b502ee1ccc59282d309ba1cc459387250f5e11a454e866313b5018639a872f0b320e9c1c9801d003e063c5c28165150601844fa47af8e621cbc39a8b27067a2612262c72f0e6a1cc459384c50a8a261235ac16d01e6025c358c76110621d52262c72f0e661cd4592808f11fe0b4c26e87250d7202b43978735011e23fc0b680470e622c9c262882c8a171cd439785a70b320e841c984cb05822c5c066802e899b16ac2d086291cce17042e3841a898b1d043b98385130911d60da85bf0bb90fde39787350b560e941d380a910ea169c2cc8447089e112c5838ae7028e10dc20383d0811f011c398872f0e6a2c9c3998b250e4a16ac1d383a507ee220c267801701b6037400d80ad13ea00bc3558b17015226140b482c906ae13442b088750a8a0cf475b81b9011e2d32224c7310e5e1cd45938733164a19843318b1301762a72222c8550f5d0fde1d283a107360e4c2228a0e87ab14b43638702829b17dc212414b900a1d92068c7350e6616ac2d380d107a2052a068c5c30e6a1ccc2ee85c3029a1cd439987310e5e16ac2d385a10b32034458a82990932051c31185e90bd610d42948b0916420f5462c42c3803a086a068c7cb029a1cd439787250b56169c1d383a5074211d416183f70a16105c14c80ab16262c34439816f08a208c43228815102e20643a087430e8a211c41787bd0892131406882d3059223f401780df0e99131639787250b4e0e8426e86b111fa1d3406c80df12ee279c017833d06ae0e22224c72f0e4a1124383833d12ed1126397854512ed0fde2e183ab0f961cd439987310b5616842cc83a7074a0e6c1f683c10262188c39b84990bd217ac21a85df0a5211041fb8741102a2cbc22480ab0402354c37e84c50cc6307a262c7350e5e1c9443488af15391126398873507da0f042a080ad0e661cbc2d38599074a0e8402381fd07f606d43ef87450eee0e144bd84c7098a0aec3534385867a04da161c14d0f9611d42e183ab0e6a1ccc39885ab0b4e16842cc83a7074a1ad414c8499028e0f0431187370a8217a42f584350bbe14a422083f70e821ff440a82c3015607f426642c389a21cd43978725058615742c8816f070a191443a42c3960621c40b782c287ef11042a0872f0e4a1f7442388b1111a0fec1fb804707aa354c54a44418e6a1cbc2248441160d223639a872f163e2a642248d53008e0fea35ac4b3015a1cd439787250b5616842cc83a7074a2c4c45e8405082e02ac439816f08a208c4322881510321d043a2877310020b0c58784790a56042c4bb8545067a04ca23ac5c30e6a1ccc398872f0e4a169c1d085b50bbe188c3128e7705322234589887302de11441188645102a205c40c87410e861d14423882f100211d458682c3114a2c3c36386590dca35245688a970656198c38044758e5e1c942d38599074211d426286550d4235240178a970592198c35a44758e5e1c941d084750cb62c3c6a48539152e22c633188b0914b1cbc39285a10b320e8426882c3161e14a432d8d49152e198c16686ba858714e416147cb829a1cd439987310e5e1c942d585a70b4216641d383a50c52170445284a9080a105c5898b150d0e02ac324864b0c9a21cc262852902de11441188645161a2c3c40c85390e8a2004161414d8e6a1ccc0a685b90f9617720a6c14d0b4e16ac1e887350e66052a45fc5ab02fd21de2d583a7074a01c405348338b22204e3b088310ffd16263a28756899f169c2cc83a707420e4c06a874d091300540b244458e661cd401c80370bc90536419847f0e661cbc2d583a7074a170c20b83bb117e05340b6816f120221dc01f80aa829b1ccc39788bf08fe170c1dd8833082e169c1d084450afe162426784d716322404244810b029a00e43a6414d8e5e1ccc39a8b250e4a16ac1d383a5018e03d406f80d9015600bc4fb887706ae0532244c72f117e1ccc22284cf1632135c48085890afe11fc2e18833082e10142d08599130e1224295852f08ea2332244c7330e5e169c2cc8b210912132c263865308f5122639787330e6a2c9439285ab074e0e9406380f501be0364055802f13ee21dc1ab810f029b08c4322814d102621543bd44458e661cbc45f8735164a20cc20283ab0a7a1c942d5859911a2) (ReplayFast.packedGroup 6 0x16ac1d38bcb16fa012c43a81a1802e02aa028c03b00521cd439783a50736051c0d0820b14b608bc0288b7c8343051c01d803d0e82211c3b987310e5e1cd4593854502d600a43998b250e4a16ac1d383a507420e6c2fb87c511622a7414a80ad070a0134042c6f910e900ee01e8741108e1f743b987310e5e1cd4593833d0a8a1ccc59287250b56169c2d08599010a06842b185f70b8a22c43838705153a197c3308b130b0e051c31187370bd600ec25883ab086a110426c83fa80771b1c398872f0e6a2c9c19e854502d616842cc839b072602b413c81330642042c56f852f0075161e39a872f0e622c9c3998b25067a00f43a088470a8a1c942b185f70e0e198458987050d8e197c4588a9d0b8a0684042877302d600a42d585a70b420e6c1c9889b075e17ac2588e79015a09e4190813315be005c17c8bc48ac70684042803d0e821fbc398872f0e6a2c9c2a280290e662c942d585a70b420e9c1d08563084a0eac1d78b130cc2135424680ad0166230447f4563810a06840a380290ac2005c5ac45618e6a1cbc26cc04d006a21d21d6c5cb0779068601e8741108e1cc43978735164e0cf42a280290e662c9439285ab0b422b9c0d08b130cc21c1c2fb84d1084a051c1d6822f189e232c1df44d18b960eea262c421045e051a0d0c72f0e6a1314056884903422a74058888311fd0686042872f0e6a05ec0d08a5b002a1cbc39a80290b560e9c1d280a710ea012c5b344c5810a05dc01e87410f561dcc398872f0e6a2c9c19e854502d600a43998b250b560e9c1d2838501be2a74045c08b02fb05f443a408b8e6a1cbc040804b0116296a06fc663059a09ba045c17b119e0112042c03d0e821dcc398872f0e6a2c9c2a2816b00521ccc59285ab074e0e9405588750116197c3318a9d01be0e140258a5b02f621243978735007a1d0404380851625037e39a872f010e2c4c2d583a5074e00a405588750fba1dcc3988b270a8a169c2d083a1015a037c08484b111fe0eac1d78147009a112c26283fa81171cd4397803d0e82021c58988470ee61cc4593833d0a8a1c9438187070bee022c04280de898b08bc59b817b096b00ac51140df8e5e1cd41d383a10b4e02b408488ff01622a742d583a5005202ac43a8ae7109202240bd804b14b5022e363872f0e6a16ac1d283a7005202ac43a8731164e0cf42a2816b0b4216641c28133009a042c0418425075e2b9c04584a9093214b46378503163d022e39787350b560e941d38029015621d42d383a102122cec01688fe810f1cbc39a85ab074a0e9c01480ab10ea211c3f787730e622c9c19e854502d61ccc59287250b42198426a87070bee021c1c2848d009a0eac2128082810f1cd439785a7074e0e8405680b3010d022639787350b560e941d38029015621d43988b27067a15140b585a7074204dc59b80ad005a021e08488fe810b1bf439787350b560e941d38029015621d444883af028e01345b3403d8e621cbc39a8b27067a05ac0148733164a1c942d585a70b420e9c1d2875f105a021454e803d11fe137416980f101de008c05680b301562c4c43a802b005a288c573808902ee05ec52d804b0116021c258408b84520eac1d78147089623ea044c72507420e6c14a80878cbe1aea01ec72f0e6a021454e882d0e662c942d383a7074a0e841cd8393007a041450780bb1626135404382d1006e288a043c3a70742169c08284490e5e1ccc39a8b25007f1c9435d403d80521cbc39987350b560e9c1d2808710ea02ac01e803f0bc9021e39787330e6a2c9406e8b1709a21ff43be8731164e15140b580290e4a02241bc82c9005e220c06b80f513ea15842c881510116021c59b4089905a1cbc39a8733164a037458b84d10e4a220c22486b6810b1ee43be875f0e621cbc39a8b27067a05ac0148733164a1c942d583a7074a0b3425a88ff098a15fc26884d9162e2b9c2b180d901be27d401783570712054402f80a710ea02140444563874a0e841cd83930072283a042c7350e5e169c1d0837b045a02145118151008627d406c874c81131cbc39a8733164a131426c8ae709a22c5c2bf875f096a23fc16687b90efa1cc4593833d02d600a43928b5901b2037c4fa802f06ae0e240a8822d0112288c0218b36898b1cbc3998735164a0b343988b270cc6161a25ac2cd02d6137405880ee87ef05b42a280b10709089e399872f0562089a19dc81b0f05053e0b6886e81231ccc39884970c9a1a1a047c38901e21eec03dc8310ec101863dd838880771b3458f4029805200ec00d8bc70e5e1cd4014808f11fe00ec03689f500e22c1c2b1806f15060d6c00e801b00be1ccc59282d309ba05b40238731164e1c941d08393019200bc35c82bd105620b43a587410ef61dcc0a789850a8a04341c28adf0162094454e403b8e661cd42d583a7074a02a401a80330bc900a6262872f0e6a023c47f87330b4e16841d0839b00c20fdc014803b036617742dd85bd0ec900a6397873510ea023c47f802900cb2b9c0168b4280530fdc030872f0e6a21d404788ff0742019402f801d00f62c1c22380290452296c2348a9d01622612014c72f0e661cd4592808f11fe0b4c26e816d008e1c94014809280f7019400e805f07ee1cbc39a808f11fe21d40308733164a0b4c26e816d008e1cc459387250b4e01e403d89f515060d6c112833b0126)) (q (ReplayFast.packedGroup 6 0x21639787330e6a2c940178b1309aa1cc4593866100ca00f4085833d0a8a05ac39280ad026602fc3b980370e82288c41682d10d7500be032803d0e6a1cbc0178b1f0a46042c01d8731164e0cf42a2816b00521c942d585a70b42021425684ab015a197c3148133084a1de42fb8747109e1c1a042c0c70e6a1cbc2d38599074e0e841c9801502ca131c4fa8b17019623fc08284490952317a032c03b00ca1cd439780871626021439a872f007a042c3998b25074a0e4c1cd83a10076031c50788ff05a613743988b27067a15140b5872501d604cc3b98741105a1ae2043c72f0e661cd459283a507260e6c1d0803b018e283c47f82d309ba1cc459387250cc21acc04340858e5e1cd42d583a5074e00a405588750b4e2cdc0268299010501963978735074a0e4c1cd83a1018e283c47f85ab074e00a4055806510e900be01d80c70e5e1cd42cc83a7072600bc2ab855b160e03444fa402f89e600f409084f3007a042c01d80c70e6a1cbc2d383a7074202240a6815d020a021447f80b1153a094412a802f019a2c5c399872f0b4e166435384ca82bb13cc01e811d02160f4c01d87310e5e1cd4593833d0a8a05ac05681330ee21d2c3fa850908ce05742da8599018e0e4c1d381650e6a1ccc39785a7099e007447f84c70d4a142a0aec5990076031c1c983a7007a04740b2807907d5053601e803b018e16641d3839b07260c8425b811d01a301e40b240858076031c01487350e5e169c1d383a1020a2d5c04288fe811313cc01e810b07a600ec06387310e5e1cd4593833d0a8a05ac2d38599074e0e841c986c7063617bc28686e90fea194432b874b057e13243b8802f162e04cc06680ad0093041447f403d87a600ec06380290e6a1cc43978599074e0e841c9816113ea00f458f810f0ab62d7c02488ff019200bc04280b1153a02245f485ef0dde1ba412888c281131cc43978735164e0e6c1c986c70d9a2b7c1288322810b1cbc3998735164a0b4c26e8731164e0cf42a2816b00521c942d583a7074a04cc3b987410ebe1ff407985910046023443f40498e5e1cd41c985990076031c1d3816113ea156c0878731164e0cf42a2816b00521c942d585a70b420e841cd8105015a11240998be70ee21de4314874b0e8e1fd4427850d0e0e1b1c36685f715be109419185c7117500f601d80c70e621cbc39a8b27067a15140b580290e4a16ac2d385a1074e0e8401e804911fe0414056844902662f9c3bc86290e8e213c38380850299012601e872f0e6a0e4c2cc803b018e0e9c0b089f50e622c9c3998b250b4e168406580c9162e00bc0248089162611c429684c90bde1a84375408985a6137419e854502d61c9433080b302661acc3b9404980761cbc39a83930b32031c1d3816113ea03240658733164a137401e84f30e622c9c19e854502d60ba40248051162619840598be702662e641df827d0eea2f643a18e750fe2122a01ec72f0e6a0e4c2cc803b018e0e9c0b089f5021a2b7c024803c80a31cbc39a83930b3200ec06383a702c227d43988b270e662c9439285a70b42137416980cb01922c5c0178471099214b435086c70b6e014432f866309562a742e582510515014619e85450e06225c35b404987360e4c2f985ef064900f639787350726166401d80c7074e05844fa813b00520e941d0839b009200f40a383e710ee21d40268b51002a00745078b37036a12d447f403d87a61cd439783dd007a2c1a024c03b00a21cd4397803b0b560e941d38029014e21d409d804916a1014606387350e5e0e941d0839b0726005400e8a0f11fe032c064850b0b7e2c5c01786a10b6d00f639787350726166401d80c7074e05844fa810d15be04fc09d80290b560e941d0839b007a2114425874b0e861f940288015003a02ac50781b510ea23fc3e58a2280a31cbc39a80290b560e9c1d280a710ea111c217403d8e5e1cd41c985990076031c1d3816113ea00a43988b270e662c942d585a1074a0e6c01e85f70416109452d808500a22a743318c0303b62dfa028c3a10736014414a4085867a151439285a10b32197c2e3809107a90146063872f0e6a169c1d0839b051a094401780c911fe1d3405d8039132900f601d87310e5e1cd4593833d0a8a1ccc592872507420e6c4588707153a197c146829504a2112401780c911fd00ee398872f0e6a2c9c19e854502d61ccc59287250b4e16841d0839b007a1d043b988470076014404485f711621c1c3828a9d0cbe198414a8b13015a112409988ff09ba0b4c07787610e861ffc0428a5b0c1e187c0d08e77095605741ee8471160e2c5c2ae8591088e110c43a8ae7006a03420aec0510e621cbc39a8b27067a00f43a088470a8a1c9404485f70e0a0e8401d8733164a22c454e839b0e0e197c14a8661162605ac3b980ad02660684085808514b6183c1d38b1f07d6043c4fa807902b9068608586c700521cd439785ab0b42166420e852f093222dc58f40858e621cbc39a8b270a8a05ac01e87410ee60e8401d87250e662c9442380890bee22c454e839b067a1c1c32f8295015a0e1401485ab074e0e9402580848113014401e87410ee600a439a872f0b56168421281a116b2005c043808916260ebc57341a189b21cbc39a802907360e9401d820b14b616ac1d3804b03b621d40d08bbe89b31cbc39a802907360e9401d820b14b6) (ReplayFast.packedGroup 6 0x29dc36586c91d111aee36786cd01051ace3508b030d962c02350c7310e5e2b1c56686c9159518e65148635144d18a632086390051161e13c80c28ac72bcc57885fb148915860a387350e622ba431a8a430bf62baa2aec16b01660b3c079450d805a08a402586b48a1719c433f85b6814f08f405345098ad61c8a083c037020d136623282450151135622d85490b5d03660b980d902c9133e341854f0e1d133639882e10cf61b12262c33d0e0912d62de875a891b170c1dc44898b26165c210447589c215bc22a85ae8893168c2c983650911110e31088bc888305bc0268543026d10be0b58339009604da1fdc7290a7a199c38343f584ca09a46b2415d8c9a126c23d40df85a613742c8881301dd020e06f80830e6a1ccc2d585a7074a0e8400a801d07a211d42f240eb8ca21baa06fc0df0e5e1cc41d383a10106006c2d38015020e240c00e8ba3178e03ac5a140df874e0e84041801b0b4e0054083801d0b7a1cd43998599074a0e4c1fa80df058219542ef815d036a131c13c84990181037e3978731074e0e84041801b0b4e005408389030e662ad406f87330e5e169c2cc84c70996196c35343f58e5e1cc41d383a10106006c2d38015020e240c00e859907260af455a8bc1019a2c6c3ca84c687ab194c0ae42d185a2066a1aec40700ad0a2e059853f029d08be15e86550d49020e45f872f0e62020c58541a1900a1d62041c7310e5e00a439985a70b320e941c98639150e08844458193003e240c55a835d010505f6118845101250576399872f0d49020e2658082829b148c1f4413389520eea06fc6ab0105034632480998b7616da048c5c91d1902262a2838501121c1a045c5c70121020e398872f01062c6a044c84f010f20143bc40858c9216da041c0cd179d01d632785b6807b00f44c189670226248a01ec03d139e043c56c4065875e1092028c05100ca0bdc17c8c2480cb30e41798c4680a32f5c5f482f517b101262e08624807f3a8c322403d822204344f8403b85ee39d2017c2f9038100a63978735130a00a4398872f0e6a2c9c3998b250b560e9c1d283a107360e4c01d80c7007a02ac507887511fe00bc0a3804d166e03ac016802b16ae2b9c511862916fe198c54e803f078208bc5be403f874a0e6c0bd8d530ba61cdc105402f8e5e1ccc39a8b25074a0e4c1cd83a10076031c01e8a0f11fe0b4c26e85ab074e00a40558875005e1cc4593833d0a8a00fc02886610cc62c4c54e804911362b9c424802d166e019402580ad118a296a028c5ab005200bc2d084210bee1cbc3998735164a0e941c9839b074200ec063803d141e23fc16984dd0e622c9c39288a8807f16ac014802f0b4210842fb872f0e661cd459283a507260e6c1d0803b018e00f450788ff05a613743988b27067a1514392865f114100f601787310e5e1cd4593833d0a8a00a43998b250e4a16ac2d08023007a2c4c02888ff09ba0b4c03a865f007e020c21085f7114100fe0b587310e5e1cd45938545067a008c01e8b13009200fc09a80290b560e9c1d2804d02f901d60b587310e5e1cd45938545067a008c01e8b13009200fc09a805111fe1ccc59284dd05a601940588a9d015a169c2d083a1073612c414a85cb00ea051c2b083b880eb1cc43978735164e151419e8023007a2c4c024805111fe1ccc59284dd05a6019405685a70b4202c454e83a1073612c414a816b007e04d401485ab074e0e941d7808a807f1cbc39a8023007a2c4c02888ff0e622c9c2a2833d00921ccc59284dd05a601940588a9d015a00bc01d80c700521c942d585a70b420e841cd87730ef21d043a387c7109e00fc32f84af09620a3c1d5808501060ebc2108ae70bee0264382825115be1b3458f8471162e032c03a83c4810b1cc43978735164e151419e8023007a2c4c024805111fe1ccc59284dd05a6019405685a70b4200fc32f80b1153a0e841cd82950962172c1d587770e8a1f7c01783ed077202142b085ab0b320fec21a8440810b1cbc39a8731164e151419e8023007a2c4c024805111fe1ccc59284dd05a6019405685a70b42197c25883a101622a741cd82950b960fb41dc84af051e00bc01483a50bee1bdc11780850ac2081c5c185f1062e1494377403f8ee61d04416872f0e6a008c01e8b1300a223fc3998b2509ba0b4c01f408597c60fcc5af406582d6021a028c049005e00ec06387310e5e1cd4593833d0a8a05ac0148733164a1c942d585a70b420e9c1d283a10736041422480bb015a2a7409987750ef21d0c3a387ad109e037c38381770bee082c2624049805e00ec06380290e6a1cbc2d585a70b4216641d383a10726042c0b089f5021a043c56f8b1f0a5e14ac37386e500a223fc0828449099a12645bf8c4f18d210741f88146807b00bc01d80c70e621cbc39a8b27067a15143998b250e4a169c2d08599074e0e841c9866109aa00f4085816113ea043c58f852f0a561b1c233870310961d0c3f8848b015a02cc024403d8e5e1ccc39a8b2509aa1cc45938661005e00ec063833d0a8a05ac01487250b56169c2d083a70742022447f8105015a04cc3ba87790e861d1c3f8884f091a1c1c1d5841d028e18a41fa8b7e805f00ec06387310e5e1cd4593833d0a8a1ccc59285a7074e0e8401e810b00ca008c0178b13011223fc0428104811313540b582d30166021e079868b0265))) (q (q (ReplayFast.packedGroup 6 0x23ae3178a808a1b14343c848e78c6a2a02319c63d0c6600a243ac8750fcd239618e81d091c70f7429447ab94c21cd439787ab14cd238618b81d08f5718d453146f98f5616ac2cc843503920e941cd86f9182e1bf410086390f4a2fe40ea8b7491bf083c5c446f9982e237c39a85b90b5616643d584350e6206a420b86230bd200743d28b8d18ca1d5c10786f891bf1eac62c46398e6a1cbc46e86391455237631487350e5e292431b8a4c91b717ac20683e68f571eac2f581c90e6a1ccc39885ab0b4e0e941cd85b90bba189431185df07a210340d982008f57170c3d548d98bd60f9a469c5470a5d234632c88be919f195c292847a919b39ec23748cb86d20afa462c1870312074c130887291871c0c44a834a9183176c34648bf84f209723fac7f5031522de2df85b69167149443748b1868a08cc1d448af96f62de41d448a9890219b2408c65904ea2042452c189030e09840e9824b037606fa450c23f0c8d226e0d98188912f1bec29c87489123074c0e0483f89e620fa446c27b04b5029e22f80a691171e443d387de8ddf1bbc3ed4883800e32a243fc3470e2521de16d86c490eb1e340e04873838206ec1264871892a11ea437c65708f921ae04d80548fdf048408e80bf01860c2418a81710fdd21a622e864690ab0c6c090445788ae191a424c3db108f3b04236483f85d2048241cc013000a006465e40998c9602623a7c74f0f2120c61e789948ddf1cfc0df46ed8dde16d4376482f80da03540b2482d8efe0e22415c4e30d8920a60058d00904316f42db481b8026001465848199cf6397c40bc50107b211b4409c3ed08fe0eb2408c30304b9201e184880685030a040cf88789017117c0544807862a0ea2402c4f101812006142818a8fff1b642db47fd8cd61efc3cf47f9882a0ef23fbc36b02c91fd6130824c8fe30d2438947ef85be0ea23f2c7c10c091f7e179824d038209840e9818a8fbb0d0410347cd8f521f6a286ce5f07b506e62f387bc82d705ac0dc416d889e143206fc16d01bd02260b580888f971ca4454428b89ae0a2a3e4c16b1d6d1e0e73787828abb135c2ae410785c6041a262c72909891f0e39588b0870b05ac1c247a185ba2eaa38dc2d70f411ae639586b8826b05ac09a413782d604da380c7270e351ade39586b682df1ca4380409782de025a049c16f01251916396864481e705b407940ef82da03ba076c16d01d903c60b680f08e071ca438147078e521c1a37fc7290dfd1c1639487048f3b1f0c3ce47b5900a1f323bfc8050efd1ea63da87a88edf1fe43b747c790361f7a3e2c8310f911f06414880a8f7f20e44104591900e16423dec8010b211eee3ff85908f271ff42c843898f7e0e22283c7bd071105a639485590d9214e4283409582de02520a8c16902a114262f7879281b315cc06c44cf8e5e14221fdc731099d029e0ba80a6866f0cdc1fd417d82de05f23dcc72d11650a66273829888d30b7423447b785ba35223d7c6291d1502ae0ba80aa814b05d405240a982ea02a20b2c17102c905860b881608c8f1cd4323410982e60422082c17302091eae2f58e768e271cc438947238e5e1c8a362c7330d89057e0b8815e82c705c40b147218e5e1c82388c7310e211c3e398870e8e1b1cc4386470b8e621c2a26cc17509b11e960e48c2a8f0320c43c0474b849e06ec0e047498712164449b87c0887f1edc1c4443987121f0c3e043d5849e070c0ddc1bb0f490e9e1078dde844710fc2cb8438843b08741c7822283931cc439783a70b5616641d0839b07260724631865307aa13043a485f10e9603ac37480d10b6e39bc18e85210b7e058421a828d003a2f1c61d8c5f17c22fe45c6813b04ca1d5c4d847498392318c32987350e6216ac2cc83a1073631943a485f301a216dc62f85bf0efa2fe40418c17044e30ec146801d04ca10f43d547498392318c399872f0ca61a9c39a8c170e92318c60b822718761bf45fc8c5918ca072432987310b5616841d0839b01a216dc62f828d0b7216f43be826518ba106c62583ef151d1d262d881910bbd06a60d487488efb16e42dd874718b90726399872f0b4e16640e485f10e96318c32886a50d4e131c15d877c8f5b06342ef41c98e6a1cc42d5859907420e6c6328c630ee630ec60b86fd17f21ebc0e4843d0be60f9c06887ad18be0a3462e82650dee020c3d5ca9b0c6a2a4a0e4c7af171a316c63187731876319439a87330e6216ac2d08599086a316429484ff0eae1eac3508afd15fe2c0417486371cfa29cc62f81c901a11ebe00e8c168f5b1cd439985ab0b4e16e420285dd03520f423d5cc6518b61cbc2d0859918b214a43ab84ff16051dce399872f0b4e16643b947958be21d2a359c5ed03e2073a075c7310e5e03aa350c6a10d761cc439786b28f271cc439785270ca21ba23c1c7330e5e169c2cc83a107260af426386aa8efb1ccc39783a107261a9c352877b81ce0af23a7c7f90e9d1de639a87330b56169c1d283a1036a21aa3b9c6551cb21a9a3a5c7310e5e19643a547718a460faa3b2c7310e5e14843744761902220fa3adc5270dd11d6639a873114ea17ec53b4757885631623a5c3190dd51d1e37b8c5e8e8b140c56c45078a0e1c6c3fb880510ad1d0e36b8e9908dd1d0631487350e5e2b2431b8acc8e6f1e4c36b87b510851c9653186cb15011be6398872f14f2) (ReplayFast.packedGroup 6 0x1cd4398802915021b2453d456195ae04344c0444d8e6a1cc42b143b18b5616641d283930876087c31c41bd8a0211b2028c9250b7e01442d985b10e621cbc2ff86e90dd613cc17483b10c522fe43d281d7037a1e4472f8c5907b218ec1ee43b18b7e0e6c1d286f90392080c02885ab0b3210d449287350e6216842268a4b160a17f41d88aea889b16fc1cd83a50df2072410180510b56166421a89250b4215842df839b074a1be40e4820300a216ac2cc8435089a18e22ffc0510bfe31623a7c7350e621d3a2ffc5bf07360e9437c81c90406249439a87310bfe31943d28bf903ae1df43a7c0830c6a29622ffc5bf07360e9437c81c9040601442d58599086a24942d0874f11ba1ebc2b0c5ff0ac20ec620d83b1076a26523a7c5bf07360e9437c81c9040601442d58599086a249439a87310e9e240461c8a4b149217e4377474f80a216ac2cc8435124a16fc1cd83a50df207241018bf90e621e943be81d7149519966ac83d882ff0fb402d416998f2075c602405180a224940b486650eca020c31781690cca0144638875b02fe074c49285b1074a0e841cd83930c020fb43a78773185e076402d88ae8e9f1d3c4214773839e0fa417484f30da919960b4817f124a16ec2df86650dee300c0eb81c9186519962d085bb0b4e01442de84ab0b7e1cd439880830c5e2c447388c5f0e621ccc39a8b2307420e6c33284811536304c113828c8d0b020c39a873111ce29da0bfc16902fe1df4041403b8a0600ea0bfc17f02d2249402886850eb618bc30187658b761bdc637475b80a2203c3a7c7a90e661cbc2d986a7052e23d42dd85bf049631bc1328bfe8d0b05fc0b489250d0a1d3c35d86c90c0a203c39f8633037a1e923a7c74f0e661cbc2d986a509661d6c30286f70ec91d3e113874e8ecb16ec60f475b919a20323a7c5b30e5e1ccc35284b308de1f9c3e0874f0c091a160e486848e9f1ccc39785b30d4e0a5c35284b30dee1b2c73a85bb18811a1637c83a5073624b40b486c700a205fc492873507360e4c34285f90d9628dc3b983208d0b1cd4398862f14b10f7601485f9010505fe2de85bf18a2004c602416982d2072437c83a5073605fc2de82030e5e1cc42d985b102d21ba40e4805102fe24042dd8c5518ea1cd439785a70b423204255848114a218bc527417f8e5e1cc42d985b10dd223c20b4c17f02d20f740bf84f3124a01442d985b10e621cbc2d085990a5a1bac3ca8c7105d230d42dd8c7f0b7a16fc6288c050902075c43a846c87bb01442d985b10e621cbc2d0859907360e4c1ee852d0dd6072418f43dd82fe05a60b48c8482ff13cc02885b30e661cbc35286a709660a5c0bf8c7507ba311c23787ed0f52092c4788c090b76099464043dd844e308a0bfc7330e5e16cc35280510b4e166426385b30b6205fc0e480ea82ff1ccc39782b30d4d05a62d985b10e621cbc3ad40e7983a089c63c40518df2317407381390f56014431785b10eca072402886850e9e0e4c1cd832501ce04e40bf86f90e5e0e9404185f90bf61bdc0a38a3b07ba080c2e4803d17cd01460738139039205fc2d8876507360e4c3d5832500a20f740b486858f4a1a1417c8be08d0b16c43b28c6482d31be439a8731074a0e6c56e8ac30bfe24b451b405182721eac014835f0b6611ec2d88765072607241cd832502fe119c1e986f90b56169c2d08599074a10f41f483b5084a05a4028825d0d0a12c413c820300e201520b4c0290e6a1cc456e816915a5039e3bc81c90b621d9437c8731074a0e6c07387fb17d22f5c2dd85bf17ce080c5ea86f703ae26923fdc0e70f57148c08e40e782fe039c2cc839300f205923bcc1c901ce16c43b285b30df21cbc2cc83a507360e4c0858161064a1eac0148083139e17ec02889a70ef209723d5c5b10eca0e4c0e4839b02160c94073859902c21cd4398862f13e627243658c648ef30604101474f8b7a16fc62a8013181114263a7806a819b27144db80cd11250d5636489ce82ff16c43b2839b07261dc40bf81c9064905fe073839307360e941d085b10ee205fc49185c70b9616cc3b286f90416073c447892704ba0a5424c80bf141e0064284863882ff1e940bf85b10ee21d940db80510ff616c43b287710f560d5439a87330b7e1de40c885e486ab06dc37c83a507360e4c1aa47ab836e1be42d585a7074a0e6c1c983d106ab16fc00a8203043e18e448082f917ca075c5ea417f86aa1d02073c5b10eca0e941cd839302fe1dc40e4832501ce014400d821f0e831d043d540e782fe0724073492d8b7e080a073c01b01cd249e1cd83a50df2080c1c983250e6a1cbc0288a33147618d451b4923880e0f9a0bfc923098205fa492c6f918b9248e2d987330e5e1a940bfc5ab124605fa073c5b10eca0e4c1cd8771064a1fec2d9825d0df216ac2d385a1074a005c07383e7015211e41da8685084a12c413c820300a9248e00e8c20920707ac0c349018df20e941d0839b072631f45fd81d71871223e447890117e207645b1490183ae076c5b548ff9d0e0f5a47cc64911f123f618e86b28ddf1bbc1eb4509874a0e4c10d40eb87360e4c0758509063d1d9632b87648e6f1cdc0e148fb8ec21e3a37cc6f906ab0e941c981c906a923e62e085b691eb30f41138c1a91e717b40f881cc91e31bf461148ef8b8a16da392c7350e621c92476c8950f25)) (q (ReplayFast.packedGroup 6 0xcfc3924731863a0482397c3630e4b08d4045471983160b740c34717835e062237ec1eb12060b740c546f989be132a35dc54d01cd1a860c383450311108e0d18186883f108c2cf841e8d2315d4390468b8aea1c8a2b7c5690ade11f2342c1d10682073231cc4e1035118ce21583da8c6317b42db4307860e073a314c2d70c4903961b580e50ae60592035c42b07b620ec03546278be6073a312c23b0682022a2e9c1a30bc517360b98ba68b5f12ac04884ac8b4f0c8408d45a18cb611e22ccc6250c4e0d1c2a8870e8b1b15cc0af456389be13562b780e688eb196412e43d787de0f5a0b0c3650ada04640b043df90ee1a5c60743d58b06162c2c686cb06a6230a1d8c4c10ca611e209ac545112a3a945188705026a0be40ef42cd859a198c35b43a9880a23621d2c3490c421c421d0c5d30b6d0e6e2e685b70c12191a04cc0990e250e4e34580ee865316fc0c243278a420fa2164c41707710aee0e68363039d0a7e2cf859d0b26007426584c70ca60a44149c5490a9a11ea148c05b00ae08f40544219818602fc16f874c805300a445841e780521fba0e4c029100d06a601484d482d300a423a40eb80521e82073c0290b5d022e01483a881070c9c1c5832880fb0a4c1ca829080a3079c0e64029843200a42f781c900a203ac6314051843200a42f780511d6500a61cd83930392022c073864f0642192403e80830052319437c872f074a30d463c8c43184217ec17a86fd040628ea073c07d0106319437c81c901160e6c1c980e7064219540b486f718f105a61c981c90736039c04581a90641039e0e4808b01ce05a445381a98caa31fa0b4cc6500fa020c07386f90392022c37b8c3105ea06a2073c07d010600a40e486f90e5e0e941cd80e718ee17ec51d86910405039e399872f00fa2b8c041816908ce319437c808b0dee198433180e7024213cc73981a9987e1954631407d98ca1be40e4808b0e6a1cc41cd839318c61954190807d186230fc17a81a903921be403e8c3118ca022c6318655187e0bd40b4864918ee0e6c1c983210e6a1ccc3648e7d0c5e2b6a03ec08b18c6192463287470116318c32a807d18ca30ec17a87a480fb319438c871707360e4c0e4808b18c61954190816908ce014439a87330e620e9456e86370c6a2994565821b043e017c03e89cd0f5a1cc43998ae10e5e169c2cc86ab1542131c16480c7053e05443bf87b082d3022c37c82bb0c9a194c63f8c790392022c15d8653186a319432d8c4305ea1bdc1cd83930392022c15d865b06420e8439a8731074a2b740b486fd043618dc532416987360e4c0e4808b0576196c1908653186a1be439883a5040605a451c42bb98ca1be40e4808b07360e4c6178c6d18e2192432a8c6f064230f417a82ba8743022c63286f901060e84324865318de1bdc63643a198e21be463c808b0c9a020c63286f718fd08ae2b089ee844f043c4b2408b8432014475d808a81cf1be45f28c650e5e16842cc8c6d0a5a1d12045c6f90116039c61f86330df2022c6188c6505ea1ccc39783d5052e1a9c63c40e781161be40734147915a080a045c0510b6e319404584f304320e6c1c9822b0d9200a40a383df044e0c8431886a0844f319404586bb04561bdc36480290bf608640a383df0742089c63143a18df20e941cd8393043618e43a0820306421f6460f422b81061cd439883a5072618cc115821b11d508ae3198c65011613cc1d28393074208ac2b143a18c5e020a045c21900a21cd439883a50726022c2db86290e4a089c10d83a10fb20ec434283e314fa18dc58e46858f5e1a121d8cc650dee307a1d0c3a50726022c3928227043601442db83a10df20e6c10183b10c72075c5f6472598ca022c02885b707421be41d2839b0e4a3014101816907621d3c37b8c7f1176003c5dd474f8e621d3c525472598ca18a410c87350e620e941c987d918fe1bdc3b28b1d07c61ebc39286848ecb086439883a5072618dc31a86fd043629dc1f18a7c8c53086437c872f074a0e6c1c980290106051c2fd83df07c22c0c52b8629040629fc392c6fd04350e8661a808b074a0e841cd8393044e1cea045cc6500a21cd4399872f074a0e841cd83930642022c37b80830eca30d435386330c5e1cec3d687248ecb3194045839b07260c8415d82f518750aee37b80830e6a1cc40d4c62f15b9022e399872f01161a94631408b98c6317c399872f0d4e0e4c1d0877b0e661cbc35382bb00a2169c2cc84c7011606a21d8c21907be0f8c1d8475b880e12d23acc65b08f91d5e2b2835f01a51ba6373811a8bff194475e45ab92de27740868ac0889b149408e4437920e268c088899e87bb151409b414787ba051a1d8c7350e620ec45228a550bf2294a1d8c1d30e6a1cc472b844c85fb196c12e421984321e92117c4990779086660b81b707360e9437c82190dfa080a10cc2190dfa014410c801f07621cd4399872f0b4e16642ef8191045e0bf4265422f8e661cbc35581698df205a210cc1b7045e0e941c9821907621be42d58599086e237c62e8b8d0eae1d62117c0510b4e166400e801b002a17fc0c5822f09961e0c13c86e88bff0144432422f845e30821d8c1b7074a0e4c1d8801d043617fa374c3a507420e6c1c98b3f00060dd22ffc5ab0b3210d431c43b1836e0ec22fec5f111c908be399872f07420e4c11786aa8ac7) (q (ReplayFast.packedGroup 6 0x261243bc65f0cf215842a28702853b05d4436822d046228542eb8ad2828f20b40ba817102ce22740a3810d065e218c14e857f0b16134c26d84dd13d2275c4f6833b0d3200f442b8859087208b411889970bb227aa42cc171059e176c4cb485790b21c0234cc59b07221a64391433b82e20d341a989b905a30bec01e429d82e2051c086817510c60cbc44e839f02ce0e6414e8997005608b41678857007a25dc4f5872d08a221dc1a689b905f627b419d86b5012e02b405887551366250c3c086b705a2197c0bb829486770b3c116802b02e20e641d180470096049421b80f304161d8c0bb833b05a121de167822d00560e2443b81a11301215e44e82cf02ea05c40868863045a00ac19781670b5a0e8c393835310ee0e2409281a1012e11444bd429d82e2051c086817510c6227441681670732168c4bf829d06f20b1c16982cb137227b44d985d713d6114417d803d069e1a744f4855f0e02215c40189530d3719ec389434f85f616a426686ed19050bee2cd83910d361c8a14ec147021a05c414e834f069a0d4c4d589b9007a06360c6898f0b360e8c1c882fa931f0e642d18711131b1ae438942fb8e461c8410d86510be21bc214ec147021a05d40b888630b5a0e8c14e823112f50a760a3810d12fe05d40b88863065e22740b38061071201ec0d0898513ae0a742ed89ec853b051c0868171053a26cc44e817510c6059c4bf832f00c201ec1c481a1130a275c2ec89eb087e3abc21c88510732168c17d87130d06261c4f2429d82ce051c086897f065e018403d889d01620a7407949878166009407942fb828e0cbc086882d02e20e641d1895313de131438186630bf6197c4d984370f6e05ec1238203036e0bea4c2c02d089e260e0798981824a025a4bfc1710e5a1cac4f585d713d925ee32389ea853b051c0b8810d113a05d40128862828f22740ba817102ce0e642d181731236217c1a8829d13021c4c0a3867b0cf2252c062897506560b2c05b84d7165a21dc49985d712fa08c4030807b01e600b42ed896890ef00ac116887701e5051e14e8981113a25fc16984dd12fe1cac2d183990e221c4c325865f02e2246c1a8817510be059c2d683a30b761adc323883712fa08c421c832d065624f44a586b90de617c40a346b98b360e4436d80d10e450a760b8891b06a22274198829d12fe0b4c26e86b892ef16b41d186468d731ca40ba885f02ce16b435c8837087208a4118893d114225f214ec6f5113a0a74376882d02ea217c0b8891b088a2d3c016802b12d2176c4994445802a005c5c9813b17a10a762cd83910e460cc439486f502e2246c1a8817510be227441681670b5a0e8c0b986930d361a644a880e901920b1c5e886f10c8e17c44be8bc304620bcc21f8445053920b62cd83910d8e1c84416497182ea05c44308231139125b60b889cb021e258a113c171044d22060b881731102043c449496b82fa0494077496792fe04344f64953821a15144f7489d82e205cc44e810d110d040e39582d309ba040a416c171007a168c1cc86c70e22253c49f85ad0746191c3178ad282a30324163882d02a1253e0b886cf0d9608aa49fc1710d92089e11389cc927708cc105493786020972084c2df017613ac08449318be60f9a055c23d0155128e27584aa893b127425180e6925f10141f4492d8ca217a437945098a12070a3b5c66f0a061daa493c3e908a60faa492c5e90c961c2437849078a921082480c64d11dd08be2e5822e91eb1e8c3f3824d08da23c613088eb88fe030a473c3170c4d239613d864f0d1d237e3b88523042f16d423e4213842e084c045486f84ba0b5412f472f880e0f92314c5ed0b8a1cba2b1c361031618a443c429388a6195c149865710de158c23d48dd891e265225dc491097611da187c30f055e097a46cc46d1d321b52466c3a90ad20fa2461c1a30bc122ee2d685a3083622b2161c17502e20e8c1c882c300fd22c61cc83a3040622ba3f5c6f70fd5121e2d685a3104216dc2dc842484d31bdc24382690cd922be0ba8054915b05d402b48a78d7a1a22447c6530b6d21de03d806087270ddc1bc8393026d21d619e870290cb16ec35e85e29093193c12d419782ea05cc0cb802b008a2cd241dc1fd0315203e13c829a8cdf140c23742098bbe178427682e10cde1b1432a828e840b08141cb82088d630e741ca82d50312060c2e282068af30b4c26e80f10d62025225fc2d30d6d058e2bc816481cb196c072825f1c5e0d940b184bf101d039632d836b01ca058c407c56d08f9201e281846c8ff707ec0fa808a8fdf07cc0fc808a87f70d1c1fd46eb8e121baa3ecc5ef176d110e22183be814b068c00c84d9014a118c2f047c1834600640c384d903e617843d8c46301511ebe22c87ad8ad210f23d5c40d03fa01623d2c1eb039d1e861b687208eff078c3bf4795839e07440f481e3042a022a3c1c1a30b7e0b840c4477f83d2068c2df81c5032a0d840c482d50115108e2df84228efb07ac0e681cf05761c923bdc57702391de60f581ed08491dce2f9837106ce07423b2c5f306d20d840e8474f8dda1bcc32587128e8f17cc3a0c74107cd1d162b380e709c2137c26847418b960eb41f483b909ce15a42a3845501cd18e62b386388e4b07ac48186fd0e4a062a39ac4ff10911cce47687028e5f073c0e6818703161c6419f872e8e4b) (ReplayFast.packedGroup 6 0x247c1d786c50b9e1a545da841a81a7059c069424991ae1c020c6c09900ca044c0b88111031a242c2d183990e2624841988539024e05d442d8977123a1144118872d02e621ec416859b02ce16b41d183910e461c8412486510de21e4c3de85ef0be222542c487050bf217ec48984370842080c023817b012e00ac482418d80ca05c404c81130222168c1cc871312420cc429c812702ea216c4bb891d08a208c4396817310f6059c165818d04921eec3a48943069a0b3448682fb123d09260b8817310f6134c26e89190d32247a0c6c09900ca044c0b8811112ee24740a3c62f0079040e093809900ca044c0ba81710222216c4bb891d08a208c4396817310f620b40b3865f0206248429c83310e06213c40184d709a6137448b8919123e19f434c890b007a0b2c1ea41038cbe049c04c8065022605d40b8811110b625dc48e84510e5a05cc43d8167020619ec341891f122e0b4c26e85350f76250c35b41038b460e64388812701320194089817502e2044442d8977123a08c4396817310f6059c2d683a30722242c19582cb020600f43a783530bde17c41c481a10c6e242410f805f02fa011c21082071226013c21b410382e2168c1cc87110c9605d442d845102e621ec0b386db0b6e142c33b8917123e14d40814127813201940898171022205cc43d859b0732168c1c885550ab2155c48c803d122a1c8c39086a30d3e051c48685ef0b6e1bc4389867f0d02245c48580c504b202dc1248ba880cb05d40b885ad0746049c430806508a2191c4e440658b5a0e8c3238171024e019401e862f1391019604c888100ca25b40b88127121e14ec0b3818d02050a763b381491305063604c806512da05c4093890f0a7622042aa84f90aae27144e084dd02e2243c2cd83990b460e4439187210d3e051c2f786f10b6e1c4c340865f0cfe26bc25f89c3016222220a3c59b0b5a10d2032c29d02e2049c04c818d00ca051c2aa8559138a1a6401e429d82e2049c41683990b461c9c3948b33007a26344e6406582e2049c04c888109ae136c4e189bd00ca17544b88171031a05d443085db132200ac16780970eaa1e040cc406582e205d4430890f0b5a168c023804d00ca26fa0c6c17102ea21840a5c451089e27242ea89bc828f02640b88127121e14ec0ba88611102059c40187930b22213c3c28ea502921d9c0a389c90bae17544c889bd045a0b3c4c24147813205c4093890f0a7605d44308881105a0e642d685a30c8608c40a3865f0e26089c26285f90bf626fc21b814b138606344d782cb07ee26140238065137906360b8890f067a05d4430839f0732063402383dd012e02b4015829502f626420c6c3990b5a168c1d1820b084a16fc0bd83af0bc1052e0b8817510c2243c1cc83a30166199c1c289af008e082c0bb817b132200ac167819a828f05c40ba8861121e0e642d18875139a1c4c33c867b138626bc1658986824f0264440817502e2059c1cc85a302e6043c2ad885d028e00f4393897712c2114409387110e261d3c32f85ef029625b433c867b12b62524062853509ae02dc3c98bb113a61404245414b8132043c4bb855b02e2051c01e87270b460e6409387130cbe1c443a785ef11020b4c26e85b10d5e05d442e896108a2059c2d685a30bba1adc41a88030a6e14d44ab8e5b12b5049e0ba8099021e21744bb896108a208c40b88147007a1c9c093855b110220b40b382270dda14e463d814b12da0b4c26e874910061bec41a86b6829705d442e8445169e00b401589550bb624aa0a3c099021e16b41d181470c8e25820a3c1270132043c2cd83910e42052c4b6818d0a72259436d8146831b02644408175021e2174228855b02ce040a0a5c59b07221c8c0ba810f10ba1144118872d0ab622040b881670732168c0b982fb0d322534074895d01920b1c5e484d30d7a1c4c5e68897044d051e1cc85a30a7214d44b2895b0a161c4a093c1750132043c42e888102e20dec1af8141027a0d6c1ab803d128225344bb82fb12c225b42288579005606344954099828e16b41d180990c8e2b4a04cc173028e23a414e8ad509ba0b4c04c895f02ea21b40b889c702ce0e642d183a30462114409285610e221c4c325814b02520cd419c812702562a3451a86b50d0200ac50a817b1d7a080a0a5c171138e0d7c35c803c82531a6c22882310e920e24094812d0342052c0be813b01dd1a6e118869a824b08c426e82d3067a049434dc145028604fc1c481a1029625aa092c33d0a8a114411884dd05a61d242c88141027a05240be812501bd0a7604c814702e623a44af817510da05c44e3882d02ce0e642d1869b053a0b3c16382cb142a2a7c54685d705f62b4c01e84510aca1ccc38985db0ac22aec2a284db0ead1cce0b988e912be05c44e381670cbe19f433d8acf0ac214fc26b87328133051c0b889c7105a0e642d187270e522ccc01e85610db6026214ec14713021a6c14e817311d2257c0ba886d02e2271c41681670732168c1d18389069601840d0814b12f622543c08abb12fe2854015855d159e21dc38985610baa1514262819b15a605dc22885fb012e28d4023820a92ff051c4c0869b053a25fa4c0c171138e0d7c1ab803d05f62a7a34dc14712be05c44e383990b460cd419e8a8d0d3615824bfc17311d2257c0ba886d02ce0e244bd85db157525ee0a581a109b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185430c822b086e012c09a4089823e01940ba817102ce05cc4e388e910da04ac09b80890166108439584dd024a2494166803d06be04a40a28ad2825b141c3a48589025a024a092c17311d202cc21084dd0e560224095817510da05c44e3811f00ca059c1cc85a302d62b4c092823108a204a456b835f028204f4387803d0af217a436c802b005a28541d08aba82d705c44e3811f00ca166c1c8816b06be00f40bec7210e4605b63288c0e82d705cc47480b3084213740448137025605d4436806502ce051639585f70f961adc56b88370c2e10e41148a348167022409b812b02ea21b40b988e9023e01942fb8167130202cc598803f15a6175c2ea8a15008a00ac5a340b3823e26040448137025605d4436817311d205c44e380650bee059c49282cd007a1c9c2228ad3046204a421c858309ae214456787070cf22b5a044c137025605d4436817311d205c44e3811f00ca17dc0b38383058e0b4c16583dd08422a3417d803d0aca051433d867d04562b3c2a284d701661c1c044884f009601344018a350b56114430c8ad2828b05cc47482d308420b1c1ee82cf142a0e0403285a90732168c2eb83df15a61c3c27c822a826f05cc47480650b520e642d1865f028a2b5c3878137058e0b4c1ee83df084104de03283990b46197c0a28ad70e1e17a40b988e90b5204dc05680b3159e12c425785c31d0104de0ba886d026e28d4114812b02e623a408f816702d6162c2c184dd085e10840438981071105ae03283990b46197c0a28ad70e1e17a40ba886d026e28d4025822902e623a408f85a902e205b455d816b0b0a150c29f86b50b562b3c01583af142a12ac32b83a082d705d4436817311d204dc51a816d1576012c114812b02e2271c08f8167085e053c3ba8087005601ec50a80ef0bb604f4210872b071105160ba886d026e28d4025822902e623a40b889c7023e15140b5842109ba0b4c0a280ad0f9204f41c9414582d610843308acf0cc62a340b988e905a605140ba886d026e28d402582290cbe04ac08f80650bee16a41cf83990b460a542588177075e078455d897b0f3505ae0ba886d026e28d411484f915a61ca4095817311d2047c0b389810bae175450a8abb059e25ec1c4414582ea21b409b8a35045213e4569804b02e623a4560805d028a10842eb85d5032e28520a2c17510da112c09b8a35009608a432f812b02e623a40b889c7023e16a41cf83990b46198c33084dd05a62a345678145015a0a542588177075626220a2c5450e521f240a2816a826f197c095817510da05cc4748171138e047c032839f073205f411587290a8a15841c0822d0462285456985d70c321084560866309ba112c0268a8d02f60a54056813702d61dd409f807b01dd15860be822b0a8a05d44368171138e01942fb859b0b5a13e456986191582112c02685cf0b121f1c04983f900be018c2b045cf82ea21b4032817d045613e45698619158201343048613025605cc47485a9073e0e642d1877708820fdc05680b3151a0a3c567887d095d13e62a28729025605d4436817311d205c44e3811f00ca17dc0b3812508a210844c087b9103a207c2f381a1087213e41638a1507ba176c17d8abb007a136c2b287bc82fb04ac0ba886d02e623a403283990b46185c30686210e1e18745698ac1009a150c0be8777026e02b42e780b11519173e1cf83991d660a3a0bec17510da114403285f70b3616b42c487c702fa0fe402f842b0ac30f4c21d8ac68257047c032837f067204ac19e8a3515ae185c569856102ea21b422880650bee025c0d0881d0c8915860ba886d02e60094474448b8e0e112c476403f8462114401f40c582ea217c4af811f00ca08a4118893d0c2e155205bc173110e193c338867312ea252c06280b7175106e630a893e82df11440dc87b8811b05c408f8065124a05bc19a810f059a00f42ac872702ea218429d88810cbe059c0b986790cf603144e189af09ae02cc165808c866b047c0b7888100ca249432f85f702ea05c40b3817310ba243c166855b007a1c9c2b086790cf603144ad89490a6a135c16580b7011b2ef428285031762122c2f583350fe6274c5a987670f260234079456182e2243c1af855b044e24fc29c85cf0dfd05be03289250cbe047c2fb81710222044c166803d0d9e15641a9856112420cc40b785cf849221122b0c17102e621ec33c867b018a245c48580b71779155e0b8811f00ca2494166803d12360d4444e865f02ce0bb44a782f70cf219ec4ba894b059602dc1a5889f04d915560b8897d021a27aa222c6bd088913e601582cf012e04ac21c444582ea21b40b988e90bae175450a804500562d2a210c11f08422b52115c11f02e208aa212c5a9073e0e642d180ad016602c414784af151510860b8896687bb047c0b88a9f136e043c4a643d580ca17a437886f3070b17a430d87fe86b71bc437686510d150d5e36c8820823f05c408f8bde86ab0ac412f434d8bd60cd620683e8859b166c1c8872084b316ec35e85dc831b16ec35e85de80cb05c408f806517bd049e215820f0ddd040e390809981321b3436589f081330d544e34065824e0264032811302ea05c4088885b12ee2474228872d02e621ec41685a9073e0e642d685a302061c4c4908539031a00f4376835318f617e431a8913122a034c26b84d309b6137448b89191222) (ReplayFast.packedGroup 6 0x207c0d08787012e002c0cd4087823e018404780650bee021c2ed80b302ea220442e896101262552059c061023e01942fb817502e205cc089885b10f624744888093846211443dc84db005a20740d087b5012e00341e2408f82e225b4089891e810f021c2eb8962810f018408f81710226175c48f4061823e05d4043895f10be01841168231126615540598065010e018408f895f02ea217c1188555011e03141158229127a18644b785410896184c304822d126608944a38381070e05c448d8173110e17dc0b3839109ba024c07880c7019204fc4a888030e36213c3e1812b1295024e0438061018a08ac0ba885f045224f4032811f12be08c42aa861912de15041bf85f70ebe22540498704815f04ec0a1883301e1023e0ba885f045a24cc0b98887005a17644b4406182e2021c48d8173110e05d442f895f023e01941cf8399021a032c02f813b00c625cc096806106fa0cb4175832b127a252c30681030842137404780f101de00ac01680ad126625a40bd8295016e0e82047c065010e04344af8061023e0cb449e86170aaa02bc2fb87630bce1912030c171023e0194043810d0196017c48d817510be018c4b9812d007a1c9c09b81430276257c1a88173110e059c030808f084204a42a9408f89ba0b4c047412d8b3616b41c8872108760e142f483e880c304dc0438171123605d442f80cb023e050c086895f06a205cc443806502ce00ac016893312d2176c210872b05a610fc03088d7128604b42f48701026a00f209bc08702e2246c08f810d12be0d440b9888702ce0e642d1813681970434043895f023e05c448d835102e6221c0b383990b46032c09bc6c705da1c3c32f82cd007a1c9c2ab842109ba0b4c3cc40cb810e05cc443817510be009406541358db20e82096c173010e221c49989690bb6108416984dd0732168c387865f0d6d032e08680af010e257c0b8891b06a205d442f80650b520e7c0b380950342032c09684210d8a04a4266892512962ccc1958388825b05d4043885f015e02540d0810d12be05c448d835102e6221c032839f02ce0e4439582d30af20e2406380c9065a0cac4a8893d12960afc306861d0257094c2db40cb82ea021c42f80af012a1d4446b81a112be05c448d835102e6221c08f812b084215e406480cb027e25444bc87010d4600f2095c10d010e257c0b8891b06a201940b3812902560e24196832b127a252c306861d02061a4c2db412b810e257c08f806502e21cb43938b330aaa00f42f486d90c2216da094c173010e221c16382cb12a2252c17d8102821b02bc043895f023e05c448d835102ea217c086857d012604a401e812b025a02541248750825b05cc4438175004a217a095c171010e246c0ba885f0b3616b402f8063087a25ca094c171023e08ac08685410b56021c2cd8391025225cc34587210ca20f52094c0870456043429e897502e2047c2a085ab0afa257c1988729015e246c1a88173110e05d442f816700c605444a882fb08420b4c2838589012a008c016829912d10436115810d01271b1c2cd839102e2047c11580870126257a086c08712be0cc4394817112360d440b98887023e01942fb81670e0a211442888d708720b1c169895108420bec01e85650e0102be043895f02e2246c1a88173110e05d442f811f00ca17dc0b3858f0b0a112c22885ab0aaa186430a822b05ca02bc382885108720b3c16989330167175c21040af823e166c0b883910d8e024e36580898e4200f2043c11f00ca17dc0b88089113a0434043812901660de4178833b08421374049822b12a61314425807b025602bc079412b823e0224086817102ea218c44e8087025202cc1bc80650bee0bc4049895304561314427897b13ae21342f3802b132e17643dc85548127047c044889d021a021c09480b30676108426e817106a600f4177817510c60cbc03285f70b36059c2d6812b0aaa114409684370c4227740268543026a20740d087e11006024c1fc842900be0f4c21d89e0826b05d40b8886308a21912096c4510096077c51888150c8904ae0b8817510c6166c1c886150c22185c4ee805d0e421c8c02685ff16d104a60ba8171023e0224086886300ca1cb4394855513de185430b89dd00ba0134595408782ea05c408f8089021a218c032859b072208a411884370aaa182430b80870e421c8c092c6510de1021e0ba8171023e02240868863046215540328229086e18644ee804d0c2e254c11586130c120cbc44e85f7073e0e643768099098a2e0442786b303fa021c61b844107ee0bcc2db80ad136631143278294816705c408f8089021a0cbc44e81670732168c059857f09a6135c26e84db13d2279421089d70d32216401e843910ae1b1c4a786790e1d02ce0b8811f0112043444e80650bee02cc16382d3059626e421089b305f600f4081822b12a6253c262884511ae1c042af89e90d3a0d3a081c0650b520e642d184cd0cf624b438740b382ea05c408f8089021a218c19780650bee059c1a580b3020604943a489530a8616ac30a803f0aa9049602f8171023e0224086859b0b5a10b421e89e08207059c044832f069602cc21c88510a0e16240ba8171023e043443180650bee166c1c8812d012615f4025804d086e16ac310822b0e0a1b1c08140b382ea05c408f8089021a218c19780650bee112c22885ab0aaa)) (q (ReplayFast.packedGroup 6 0x11c395811102ea216c0b9887b05a6012c21b802d007a01942cd8391007e2484306861d0ffe1c82025c32d045210e201fc047023e0184012811102e205cc089887b05a613740ba885b0e5601942fb816706621c1421c884f046208a4401891d086e112c30c8912805b011c08f8061004a04440b88173022621ec16984dd02ea216c39580650bee059c367855906a600b4490853906621c144278851100610e422584510452244c48e8619086d00b6012835300c2011c08f811102e205cc089887b05a605d442d872b00ca17dc0b3802d0a6e244c30a8621123a10dc196803e805b019408f8061004a0444089802b06a61564367804702e205cc43d84dd0e56034a015c17502e2216c22584511226185448e4025808e1cac030811f00ca17dc0ba817102ce220426e82d300c6197c4928025021e14ec43082cd007a1564015802d089e026403d880306fe08a44278707086e185c113402b80c205c408f806500c62494012810f059a00f42ac817510c214ec32f80471102137439581670056112c4018835097d00ae030811f004a043c0b8806500c6170449282cd007a15640ba88610a76011c44082d309ba1cac2fb89bf005601ec30c8607086e0ce4025814f016226bc14585b70cea270a03dc17102ea21840b389c912e21144049402b82e226f40ba886109ba1cac015808d1321009608f8061110205d442e802502e2047c0328063124a0b3401e8061121e156c0ba885d0cbe011c44082d309ba1cac2fb816700f6021c4b0808906fe08a449c86190c2e255c24582268113059c440817510ba05c4487855b010e25841af80af0896023c0dc8956810f08c422880ae80f7047c0328063124a018444085390a6a13dc27a822712b631cc341815d129202d45de406380c2047c043810f1102025c032811f00c2022429c8227010e043c0ba885d00f625842fb8171012a017c0318959025a051a04bc175004a217204ac17510ba11441188095034220743dc408982ea018408f8087021e217403d89610ab6011c44084dd0e5601942fb816702dd01ee030811f010e043c2ad80471102137439580650b3605c40b38391018a01ec49580c90b22200c0a48767109e02cc49c809712ae18540658089044d02ce062817510ba220416984dd0bee0e7c1cc8617044e1f0c4a4817b052a02b405980f2812f05d442e8229009e025c059c02d0165032e06285f70c3218541728705044d0326030811f010e043c03d892b02ea217422780b38bb2255203dc065023e018408780c502ea21742ad804711020b4c26e872b0b3605c40b383910166112c4ab8615044e01ec044c6c70d92022203dc10f02ea21740b388810ab60314059844b12ae1854113861905ca00ac11685f7011e1c1409e884b00f603c2062c5390a6e089c30a8956816700ac11680af815e16440a48094811f05d442e85f702ce161422589570c3218541728227087221443824087808e047c030888105a6137403285a902ea05c42d18861121e14ec04389910056023c01e80c50166112c22889bf1392186430a84370dda0ce40258b810516053c20b87cf1385023e0b88087132205d4430804700c2047c032859b0722023c2258451137e272439187210c0e1854092408f910205c40ba8861005608b4487853b05a6137439585f702ce0e642d1829d10a2164427e84c5044e1c3c36c8c0e810f05c40ba8861023e01940478971045210dc30c89bf0896021c062408f80c205c4487853b02ea2184023811f11020b4c26e872b00ca17dc0b3808f007a156404c808d1379031608f806102e200f40598559121e14ec023888109ba1cac03285f70b52166c1cf81670732168c1c881731006213c26282270e1e17a449686f30cb2195c21280df018e0afc26480cc81670e642d186c70e1e24fa046c17102ea21840b385d901190266016844f01270a742c8408f810e0192046c16f1391021e2cd839102f9011e030811f00ca17dc0ba817102ce05cc043810f0a76044443088931396011c2ed85d7137a052c4e4897109b61cb43dc881d12f6200c163855905a20f72023c061023e021c08781710222272c0b9889302ea218429d80650bee0e7c0b3839113220b3c116802b008e197c49282cd011a00f41138727127e0cf43838b4f1096214403d820d087215741ac89c307ba19f44d780b104da03b412380c700320af2023c11f00c2021c088817302e2043c449817510c200ac11689cb00ca17dc2d4839f0d8a052c0478097008e012c0268437137e18843078487044e1a4c34b86950ca2026406680e917a1023e0b8817510c216a40a58173112600ac11682cf0b461d540d0807b0f8a20742ae8645138627242ea89bd09b60f1445c80f2810f018408f80650bee05d40478335010e024c440885d018a02cc228844f12c217544aa40b382ea2174495802b045a02cc04a40c582ea21740b8890f00be018c4ac80b78b3616b421e40b382ea2174495802b045a0b3c0b8890f0ab616a40b385a302e61d540d0814900f61f1440e864512c2175402289551652136c1e2859101e60eac29a80ad0962256a049c061023e05d40b881730226216c43d8905059e08b40158093123a175448880b30f0a0662059c17502e2216c227817310f6136c3da83c2812705c40b9811f00c2044c43d817510b600ac11682cf00ca17dc22887b9103a) (ReplayFast.packedGroup 6 0x346a092c0f304c20622023c46b0fda1ea40638467008e16d42f985eb03861af409280130676093c14b86a90d4e138409641258d7a09642f182430c8e165c2d284c70249070e2f585f300260cec6e98503038623646db86f71b71011e23587e7107a03442db82d1008e00740098dd30a060bdc36b863b0c7a3a1469481df1a4d0b460098dd3038636c2023c047003a004c1a1813b001a0b4467c4343801a3332088c43b08d61fb43d487e70f1a1f7c0888de11c1a03cc130818b001a07ac681411188d61f9c3c687ed0f521f7c41e8441068616d42f98deb0222140c17b803b0dae0e2421c41119bd63794281811086870d0c217c00d085d1106220834388d60d0c6ef44418bd611ac3f687a903da073c17487f4887f1924453443b8026369a21cce170386379a21bc5f106950e6e2f7864b07350c9e2f7832685a717bc169442f982a1df4680442d89be1aa2214c4ff07de1992212c5e30843090c32343df8512226c664404787be1acc1a6854b008d0f7e2f981f107bd0bc632486bd0d521a9417882b70e2a1c8439b856b0c7e2b1a20cc6490d7a1a1a209c4811c090fe62f5864687ef07f404843e5848202a21cdc70907350f7e206862a87371a3c344811307350f763258c0e87ab17b447c41178276045a099c501108e04ca1e2c3e9004a102407343c38c821b5a081c48102050e9627f846f0e861f9c3ea863b07b50e862808e0c873713a425643938ae21c82178c2f10d49070e17c85030cde1d0c3f3878d0c7a070a1c4c6bd052e04da1c3c1e910010e1632483838d7a1a321c0c80706871f9c1a187ec86ff07ac048437d851202440c481d30c0a1bd42ed83be86f707ac0c543798c921af435243778be207421afc50507b1018e35e818b0d1a018c344435b8116084c18881ca86b3041c073851507c90d4e32c8ebc86a30624350828e869f0db415e434b8efa07ac457434983d20a1c0c543438f1a1ea43ef433b85e60bdc6dd42fb8b7e0bea133c2671b9d0ce619f828e866b083c28443318b2e106a197c13b05e61422149c41305250cb610781c286570e3c10143278a4e0fa2187c13b10110c1e17b8e2a85f716ec6e742f18d520db434842ef8a023972172c3ef05c90bb62ca81648377075c17982cd037639aa175c2f503850b962808ec3037b12040de416b84ce05aa169c52707d50b4617b876a835f06bc13f8182859f1bdc45442cd85e60702165c7a910850b2665e801119290b1e18c81ce853f164c2ce84c6853b07940e742938832039a145c59f0a9a0a42136c5b30b620c2c12f836903a1092602a880b00b508e61a2820284630b7c272874c845b0cfc442422b868a05f41cb834501520152114c3e907ce15a4296422785620652112c4ff0fd5078622f841a83bf1bdc36a41b986d200a20d0cd33090234c20cdc5a5099506662d2819788360a420bec05b08be01520b7c3610115041e200810682d70bcc126416787d6249c26a41638b26165425841518ada057a0a3c479028e11f2066c0190199053e1b78164829705cc05e4149846e02a20a3c5470961051611c821e8287016c11e805682831744353413f823614ba09ec1ff03ee022a09bc7150d4d04d628082f31ce504ce28083d8825b15c4263412b8562096a094c45900b1049635287a10d51047e27580bc8227151c2a683e882231bdc17b86d4821f0c6417e40998a42026414983ea821b0c5c12e406183de0182083c40b01cd040e13280f385ee140c73940f184720e6a077c5c90ac502963e080a481db0d8c392402b868200aa06fc2d70d61034e20288cc819b007c14f40cb8bd624ba064c5c911c903162e38132816b0f2c46e40b383da18a2058c653061d02be2df85d2813317bc19340978cb622fa04ac173020d00fe2e2803e807b0d9c01e40938b8a20ea047c37302c502362e182c8811315441d240878be6074203dc5cb07710196327888c80c70d242a7871080c317c4183405d8a66164c298404f8caa0acc12d404b8a961c3a023c3430dba1c3a01fc1fd030d00f6371802d8ad61c82015c6e7038e0c82012c59b02e20e44032811f005a00f401287210e4617a4092402582e2047c016803d00c20094089811100ca00fc01584fb0b0215f4023817310f60b4c0ba885b0e5617dc0b382cd0bd21b641c285b71226187421b805d009e2ddc1fc86270fc62da4177804a807f1b1c166402b82e2047c016803d008e0184012811102e6044c43d84dd02ea216c39580650bee166c0b38391007e0ddc043802b12421c144278803089611442238913123a2454303835b0e4100ae03280470e56047c03080250222044c0b8817310f6137401f8377005a00f4043807b0f3a0bbc1bd817510b617dc0b3802b0f7a179c0318913011210dc30b87b91239022602781de80c717dc0b8861500c62472043c1710732168c29c85370a6a248448989170c160e14285870e80c705d40b887b910b500fe0b8811f005a00f40238061004a04440b9811310f6137439580650b360e4401f8063086e0cb403d85390a6e248448983850e4101ee42885f702e2059c2c8870500562482031c17502e2216c0b380630b22112c22889130c322472031c17100c500fe023811f00c20094088817102e6044c43d82d302ea216c395806502ce012c21b803f00c714e429b89210c42244a01fc11f02e20184012811302ce))) (q (q (ReplayFast.packedGroup 6 0x168c18f86e90a5504fe2cd81710732168c1c88321027e009217dc39f07320e8c1c8820f0e75094e2158b8a837f14340df420184a60e8c1cc88ad0401094e05b83a30732080c1008417189103262cd81710b46047408d831d0a5102de00983ab0b5a168c05b877917d6006405b83ab0b5a168c3bc800700262cf205bc0b70b4616b41d5841d07320e8c103860f0c3e188430c8253019208042d483d10756168c2d6841d0b520e7c47785dd0d8a19543298651078903261d183990402081c1d580c903120a241ba40c98b52168c0bd814b120212b417d80c9078b16a42cd8171073216b42d1839106420f1408d852c86eb08244774253816e094a192c1b30089094e00c800d16c902de1d5817309b607f445d832504a60f8405b837509ba052c27c80be89bb004427a437587560e7c1cc83a3072213740088374816f0eac0fe88bb002a02dc1f543e187c2136c0fe83ab11760c9427b81730b9a052c05f831f09f3060423985b689ef0eac26e83e089eb0e7c1cc83a307220dd226ec5a90b4605cc0a580bf051212aa129c01d04a60e8c1c8821e84a7136c1d581fd11760c942df825287c3001c0088b38864b05c41cc839107c217bc19242538b5a0eac2d484db00320f441cf8391034602bc2db8189032a007c34b8253057d136e26d83990746080c2068c5689b70eac2d685a307a6106c20e81f10c1e187c2db83d309b6166c0b883990b460e4418f84dd0cae0c8409f44dd8b3605c42d1852b0a521b9408d431f82e20e641c88025023a0c7a26dc59b02e20e642d183910cb2196c2948325804a047419244d79716049c61444d581f2128405f44d3893e129407344cd833e09c42668188899f16f42f144c98b7e1322266c5b304b508f62df81ad0479132614d8625031508b6158822d0599131638687130a22153c22541918322060a25fc723099e15c43ac44b389ca13ac23c410589d60412095c655025511d62df88c886070c0c23a426f8b76178a106c84b041a09ba258c5cb030d12be00b8164891716e42f1448783d6072a237c1e308d706ac0c3423d847a061a163c251024105be16a816e83730b5416381b91d590a96152827304b51146327825c889f06940ca4105817604121d0c3a11c26365c2828e0a87430e8428184ff1b290e861d08d988897196c23d4429822610a213dc5f30399061613d85c90309013e1d884c10566013c00b810901d1111e08d836b04bd11160f48275039e16c40c54371833a0dc2220c65b04b50dc60f183710b62061a1b8c1e304220732077c64f04f6096c077825c8327193423c85c70705051635e8649003a064c0c786a7031a0dc40a2443f83460a6a21cc05708b201c4148442989be059a20cc54709be159c073438387060eea209c8050d190f7e1b28320874b13fc368439b86420d9408e43898c72100c0b483ea87070ef431c847a86fb0eec1dc84df0d750d3e20383b880eb16ec03a43438366203a19dc2f51ce50c3e144887885f717041cd42f180f2048a104c5b3041103c623080f0813317bc04c40a58b7e0292168c5bb08310b36329812a858f17c416340d38bd6034a165c2dd0369047e08f80c285930b7c14642438a4e048209bc019191504b61f88d00824b1184450404785e609343d1878d059900ee00380470076040e00c8cc681e716fc1a540479c0e00ee01d804701e6049400980070d7a16ec1d5810307de0bbc00c81330fa20b24656847f1d1e0df4057410382da040a092c0f3008e00ec003816d02060b9409641038032330a079c0130022001c0798da71aae1d4c65940f3800e004c006803b1c0a34046d38cb305ca06cc01f8e02808f00ec280801301e6001c08882f7008e0bec09b8242808f0bdc2408047074903ce2808011000e040c2dd82cb01e611fc09242cb8b7635d41ef8dd28207040c17d8242820712041728e031c12040c6d34243800e00346e78d171ca2331417b81b31206061c01f8e2703a610a472741258b760bdc092403b8076090c6ff8019000e32fa121c7d90b7e070e21d8013000e006465641a183660a6a09bc1a101e71af432482f70a06201c07987e70fda098441e87a9087e093c37a8297026e1b4a0d0c47f0249040e07982610126033e0068d008077033c01d85bf0385033e01d85bb0b7e090c00e81a10902040c0678d228487369c0818e04819f0bdc281830e807700ec23f84830902033c6ba8e510c920e0c14481c38026374a067c03b090211fc28182f7019e391c092c6490706106413086f5049a042e16586d4819f091c08580cf024a12cc0e1808305ee140c240847f003a090c09d8ebf0dea10640d042439a5a0bc469941c389023aec32481a1800e04b600c8cc4824b033c17b850308de1d0c3f387ed107a1ea436a824d0c7618f437a82611d0a10fc233801d0341033e23f80c7048e033c25984130c921af41c186a90d4a0b541a740cf85ee140c240846f0fce1fb441e87a90daa093437a8261087e381201dc03b019e011c003811180323322067c03b1c12011e28182f7100e1fb43d4824f019e202201dc111008e00ec0d181251c9500ee0e185b508d61f9c41e8e4b0a060bdc01d86d7071204b20e1c46b0fce20f4068812d00263752096c50305ee1b5c31d863d003a3a1469b81031a49011e23580470346049409687ed0f521f9c3c687df1c5504b60d18903001a) (ReplayFast.packedGroup 6 0xf3c23a81a10366014c321c045020b0b7c08241ab81160f140d5818281db171435980ed11e50c4e189808a8c830afc045823f031918fe28e872e8c7b06cc1e7814a89db13b41e840498e12012231dc5950b3a238a31cc36b0115182e2a8860b0e210e661cc856708220df231bc5970b4a131a31ac3fd01cd09ae4688279064a09aa1c9c6a90d4e0d9c1c946298b7a03ba312c5cb04f20c9412d460d8dee1832310c2b110a5187e1c6839504e60c8224ec3bb04b2117424e461d8cae03ba30dc4b3020d185e2b9853a8c2b39fc20386138b620f9a308c5b308f1183e21c83e68bf709f442445f984f224a219dc4ff0675173e13e812a832308ac14640978276262a02fc05f000e004c656405f8b9a001c2ea805f012e16fc21f842317de09e40f983c5197217e40c84097803e17342ea85cf000e16fc21f842317de098413c81d303e60f1464d85f9008e326202fc00700be0074649405f8b9a1754003805f0bf632e413c80968c1b04ec4e645fb8bf610fa303ca21030d17ee2e6827f04c217542e780070846074c0f981fd078a174c2fc85fb008e32922fdc047194e026465083ef024d17e613f85d704a6179e1b0836b0235175e296836f0235017e02f85cd0baa173c00385d7197610fc130827f0846074c0f983c50ba6332c0238ca30352048408d851f0aae0dbc12945d784f210fa0c8c03b193d025e19b809708820d841e281908bab00340038c8a8ba70bd443945cf800e00342e78c8a8ba3067c15481948b9f001c21181eb196d173600880071929171e04583c5035a061a266c2bf07160a3a19bc2a109990a8e151827304ad01462f6805082df0cfc0b7420d8ad2114c07340b98cce0cdc05c820c8b5b13b4362432586c2062c0c482d7064910b6274842c8b57105c25a458f84ba163c12f45a98ca611ec23c850f0972039a1c4c4991d4216d42d983e907120eea2d1c52307fa100c24780e70b3704742c8c5730aee237a1c4c3af08f611dc2da838885cf193c2e3868d018a030412d82e701b614e22c7c2d5010e189c3b28028855b0ab418582568b170e1c0c4818b0476022a2c4c11d0a7604822c2c397073a0a322c1c5270e6115f62d985230afa11f22c0c09d00ad15fe208805a8a27144c4384231846202fa2bec5b30b62148c214847a8af3139405f456588f2143c0b444f78eb210a4225404f89ee0394027456384ba21bc01445618cb2214c0dc810c8abf08dc3d8455d81ae05922adc2d70115156623180350151155e07087f68aab0b8c0da4553803614f22a7c32301060d8c0e6454b89260ef424985458b6611ea2a1c36106491506326849b08f114fe1e589948a7b0b9c278874c8a770d940b245398072387a29bc0d5011d14d62a6845b01cd02ae22f80aa883f08fc30c8207040a107c1a283328a6713c417386c483b714d42998e2503b6342a29acdcd19e607646d8453383ae075468a45318ca612f423e452d867e0d8c045446d9cca1fa43b0824d08da199c36a452b891e039a288ce7f08321cba24bc407038d064e24b81928a1b001c0068c868a170e5c1c582210395141e26983ba89fb0e5c1ce828e89f70b7c47b40ef893203ba27cc52510a913de02784c1025e04643ac44f58ada15cc3ac44dd862e097a26dc30502350d56329835487070f1c1dc40ef870611e2012c02501dd0e0e012838286fb00941be44d3804a134a214c0250851059e0128166832700940c941b9804a06e220cc025083105be012816e871300941c444c9804a1322149c02505250d66012835886b700941ad4099804a0262083c025020d04f6012813c893b009424e43c5804a1fba1d1c0250f290e7e01287fa816700940594213804a084a1ccc0250c710e46012877e864b00943124201804a1d12076c02501d907260128746838f00943a04029804a00a20d4c025039105d601281a882d300940b440eb804a03aa073c02501cd022e012808a82e71204762412f856604ba055c0530155052e25885bf00f618642f040858b8e0212064c5e9176d02de1308d54809b19544104025809a009400c8390809b01345f58025001e13d2012c325074622bc02680b702ea0d742cd839f0732168c0b98201019214ac01281c7029602fc254828d04aa20821d1c04d064a02dc45684171161032605b820101910e460268391167a003c59c4391809a0e7c1cc83a3072200140018898809b0c9405b817506ba3a5c0264325878a2dcc192800116810c9605b817502e60f3c19244d78f6e0112256c657181d02de62484ad000e02dc59a801916c912b60068c48816f22b405b88ae883b196418c825e87c30c6444243c596e6002c5fb43758b8618aa026c04d115d0bee23880e8840305cc0b8c499017d04fe17481de809b01346308201003205d41cc85ad07460e441ba821f0b7e068c129822705f604fc0b88c0f040e191c02b85df11861a7414c847886eb0074026431f8ca20c7a17dc6530ca20dd2161c5290239094e0d1819484370fb4332404d985208041f081fd0b3616b421a82c303a6315c1e28253170e0e8c1c8821b02ea0bec4a28867009a2d921f0c3990746081c0ba805707da166c2d684350586074c1f084d718590f8662b83c5824e2e2a1d5c657063d0dd62cd83990b460e44190852900490c7e2f488ee82e308041cc83a302e223bc2db82070b9622ea0b8c59b02e2)) (q (ReplayFast.packedGroup 6 0x177a368c24104911a2e3ac868b0b411b3e215832e8d9b36940058cfe8bab1754658800119fd1b0640d86c08d971b2c647801319211b2e00280071a411b263648c8f001e3232364c00500063472360c8831b4919ce2e5861c853709fc14d46498936030a2ebc1f70ab1154601f809304ea15ba035c20f00d502de3d3879105ea070412681d3016d0ce62e5833880c7192403142ff85fe175a0d3c2a9034d13361c684cc81131544044414d8a4605321bac40506e9152e201854a89c7138c33946bd8be613da337c0db0cdd01262f48048883311c420c46bb89de2352091c5bf1185038609180e08a5b08d429642a58caa0a92031c5bf00c51ae614a83450a151ade0e785b6832f165c0cb46b5850614e2358c2f30c6d0636432812503191aa6223813d10d6022a1bbc51f02b6047212cc5bb079e0962189c06106260dda351c08d082e1a8a2ffc5bd196e17fc66346a3878e0a4234ec31d0d3a17f230bc5251166113409080e30c2d1a76090869d02351a7e18e85fd0242046c28f836f095d1a7628f814e8d37046c28f87f68d33030c05e841709451a5e0078005192915e62e180ee889f12d422788308aeb0794045444f88fe15e2178c5bd07960d3a091c52705a60c6c17840e18a4e0b4c2f780e10cb20c6c09185750de5048e429831b0fee048a070c52710a60c6c070812282f305e4126421d843a0732204c04f1c510df627982e90bb108460d3837d1d22102412f82950616084422785d686fb16f41be46938ca220821bec6490d7a0df231bcd8d1b2600640028c9e844f13cc75041a5856208b444285f906161b040458211034a089a20ec2b1083918c60e088fb03bd182e20b88bc8b53194c24c83b104610e1641885a909690b46068862d09520e1430582d08bf319541c9825e8b1709942408e72805b194c260802c8633194c18c412f898204ba0dcc1b90839131e41e8822863316e431841b98cb20c640dc825c88870a2404884a90885061619b839f03090df6354849d003e18dc263837c86af195431285f88263031425480d107960f1c09882d1070a154430580e706ae130c1bc42ad84f20ab42c5452b872a1d72244c6530b9616dc33a81a301e20ccc3508193051d04160d08831020a06cc25a83cf0c7a1914244852b08be0112348c2790c251a3e06886e106f104be09787588d1b094c33084228d17058c469461388820c9417e43cd84fe1c5a1e4c3cd079115ae2b586ac8c230e3c1cb832088f70cfc19044298ca611ec2148e9e8b530fb423f83d91d821ce22b8c1ed07810dd62f5837489270e5c11042178ca616a428c847a829b085c0a6448f85ee09320b4c611093205a41db416782ce0d1c02b846308b2184c1dc4167891e124c3ac81670e5e05a43444435876e0ef422a8434886310c42b84611893218441de44e189ce13842d0454b8a1e152a344c5b107711a1e2e589028a571534295467f8cb6163a0a4c45f02910d1e247836c8113022438883471aa90c1e33f8e19060e366a33fc6870cfe0be471c46879b3a0bd46d0420789fa0d1410346818b6a0faa19ccd550e320ce233fc2f705e638aa33dc23f0bc919e611d87dc8cef05a41a745458926151424987f887930f240734635880618d233ac65301dd102612f833f04b50db628c836c87ff10241ff80e68ce719cc0058001195519ce6788005191115be0ce819f0115114613e84508acb061c0c481d304c2174a21ac5b30b6215bc21a86730aca11ea2b7c5b30add19ce08984e701cd084610882ff011519c627485a0898b006402f402d805a11f2181c4c5068e0c0a173c27d05cd197e13b8936839f16cc2d8826d039d1396272865e8a5b0b7429640a783de142a029c053014d19be01882d90e99069e2da85b1003e069c36086a9093a178c263c4e1098d03c60d385b10d82177c2da84230ba203c40574667815601fa31dc5b305b20b7c12d421b80aa015c0e9821a8bbb16fc2dc8dcc8bb310ac1078e888baf0c2c152808a8ae310cc073432f841e0cba0b5c16b05e615c43d1457987da04ca2b8c78d065913ee3b987208213172c08484fb04fe387c1dd4425884a1772118c23101850db628780e6805b1af41bc86a906da00b22aec233046e01521bbc37700c2084a16bc5bf04f217e44078e9105ae062a2a1c499132913361c785d688271284209433d85aa133205cc33d01710f061e08d5485cf12a41734447861a111a210c5cb084114d631d820c8a1b148c1c4436b86d61572271c0130a19111617f844485af0b5c2a1420d8a92083226fc4e70a690e1635e86490b761a1c1a38384828b05140ca449d8d5215c43534421811a105c0fe803f012617646b083c080a30844028404188c601041f243c1896222f403d83fb0bb20f020d6c08b078a06b425842598772127412c86bd0b2e108426744198c6e106214fc6ad0d4e0a7c31b857309c6039a15dc5f31245087610e8237057608821fac4df0af1098e1318e3507ea36f2133c7090d11098e133826304ca35c2133c2671a8d198e28f80e68cc30d8c014465f8a92159c07345638a36039a159c3cf106206840d980bb008904be159812f098200f432d86ac87c3159c265859d0a5d043e1f081b9021d073e18b88e10ac6073a1d4c301023508c6118847881a7170c20283a901a6197a1abc6db06ad197e1de83b908aa134a322c4b51062) (ReplayFast.packedGroup 6 0x4fc70e406b827610ac00281110a0a025c03582e906aa38a2081c65b0206137435b82b11c82006402c86f0820718dc21580050222025c17488850562040a027c1170256014415d86f9009e00640028c9c857713e431b89a102760b2415d82b1110a0ba42158334857712fc15d42c98592006420e8704859306e471442bb8cb610ac107806b0a1213cc174844b05fa1bb437986830bd20c0a108c4091b01069600f81a51b1104ae009812a826339040278d828257014408b865b025604c471d8e49027f0b3411682b10bf204de0c982e10c520a52098c051022e002c00280191916059c37d412b8032026438a4127813e0152026c6550562084402641179072001400780190dde330464a8131003232dc0288c930b7a040c32a82b10b9e04ac12f8cc504c20ba419687910f121dbc3df8117199217e41ac86af0dee19ac0938cc2822f007c64e86210fb218dc65f8501022d04c6002800f003232546498cc10dde16f4028813106a6157c65f8cc9198613fc3198cc70fae195415885cf0ec2097c09f8cc4826300140058131026d075e2b68164824f11fc305408f811e046a034c405086501662d885b501dd014600c805900d2374c6de8cad00a236c417a801f000e000435c8dbf19e6049c30d81791b9637240b9832704921e44448405180b232b40288dcb000e000435c8dbf024e33ca028c05900d232b40eb8dc9003e374c00380010d7236fc679832700a205e440688411b9a373c0b986f704920e940e9862f0c05075e02c8cad065e04c436e4085817e0b2406140598032021400c80590e0505e625480c501861ad405f40598032001402c86970df616a466341398c9a126c11841278326150a02cc019024d01060208058824f075c09381390576003c38a80050df632dc64a82f5003e0c9c3c887a702f20702193c4ff1cbe39ec1ec873907da11fc06180bf076e0b7c29c412780d2049a0eac2f503a90aee00c8069001e049c15d86ef000a1bec6608c950abe13fc21586331986331c39a87d10fae0b442de847f1d1e1d8466283bd0dee0fb41d2862f0c01014602881f104910aee09c8714837f14c42c441b7823a16442c441a7880e148c2be814d0a8a19dc397413980321c4409c86fa8323080c11c852a82e70e742c2875c8273006430d410b821639aa09ac439126104c620382bb003210e2093c005199101a60348dbd00d20064042c005197101a62ff8327026a348c6e4817300d2372c372852502b901a669183dd041e372421583891b1a1b940db8dcd1ba202146df83ef07ae049c47f87d303a6076c1748e8300aa046c040813900d1021623380850952031400c8131034e387c05f4173826a05cc6e585ff1a460c9c6e486570dca1494750870682e705cc2fb81350bba03246e84173826a37342ff8327037e36346e78dc91a46083c21581911b7e0fbc0b9883f11fd064609a86e51ba2194423388210032069c656800119e6007c0c8875c837f37240df8d22826b109c09a86a300321c02351c0190d4604d419385ff0e2a18dc00f870903261bea384c6cf1b091a8e00c85ff026a1a8c31b8701800a1c3a351c0190e021c2425681d7800a330209ac019026a0c9c2ff87150df6192c608800f000a3254661862d03ae1c4a0dfc2f30a02176209ac0190e2217fc19381350df61c543518005198a330c107842b04ca075c0df883f10e504d62ff83270e2a1c4431b86fb0e021c2420b88bd08fe04d238ac005197d1c3e30b8cc0826b0bcc28081351012099409d870e8e270fb4093471180321bba193c3270d27348c213c0190e050c9e2ff869300320c9c197c05f1b7d0c9e38885ef080e248c00f8327084e35f41978d8c8e2333cc00c800119591c3e00f8d868e0306ec3804709800a330a349c0190df616f43ec8005198d17fe2ff8db10d261c1e2628dbe8d2717c43498dd08e0b001465b45ff907200642ff4703800a324a380c005198917fe00285fe8dff149c169811d0aee162237dc013000a32f237cc01f1b111bc60078005192d1bbe00580051915099e14182668dd3075c3024615882e1852373c8070eda00ba35fc15b0a5118fe190833f0a5516b62d685e08b7716ec31f44258b4a1afc1e584248dcb1ae400c8da68dc312dc493877b08791b760008cf28d73351c0018cac858f196c18b84dd021a0b1c08d851b0aad166e18b810d10de1ae22a1c4990a8639a2191c5f306450e0e20883828647148c3b889270b3610f2105c93b0416021c1c783228abf105c04681f111e6157c02c46858b3a165429443978be60e2c1cb82210d091ac635f86aa8a4b13cc29286b10bb11b0e22586f90eb112ee29184bb023a1644071810702991af62ca85888d13130474f45738832132c2b9811c8cd30154036811a8a8702fc16f819088db11b43eb438985e6140474440b58a8602d41e3836d071118fe36184248c2b12a445e4433893222f21acce910c2a17e2178c5bd080e1d6c178834f0c3610e41e38359086618fa30dc40708720d74148892308c61a2230ac2610d5e19a221ac491042d059e2038167086a18521ffc5eb08620ffc1f342ff8cb619fc35e82ff013e079428c80450c36016220ac415052107560ea88728db7104426946d98ffa093236bc013001a33aa2a7c1eb043a3a5a249c5f304f6189c1b184930a9d1b4e13f808a89ef148c27b45ad8b5a)))) (q (q (q (ReplayFast.packedGroup 6 0xc9e193840707fa341c0048d5b042e3852193c32700b208bc683800b1b590c9e6ad8003001232d43ad8d06811316fc193808889bb1bdc56b425785ce0c9c24441ab84f206ac0c480bd03160b8c1e2830d0bce095a0ebc12103ae046a215c42b1bfd122610e8da68563169436280ae830b0ac4013406580ca068c155818485630cdc15886551d221a3412f42f18b8a2fbc1cf82f1030d0226187828909520ef404480c4859b030c05e84eb0956164c28a811d01aa162214ac82b0ce21b120f6c2cd0911069e0d181ed030d032e29181930a1a032c0d38294839f0edc1cd40ef8b96023437e837b01de073c14744c9899234bc2628d2a899334ac01384c9091234d2264cd2b004e172c30e8d1f13420cdc408856f0712002466742cd866e0ac4166868d11090bc62e282f0886b0b7c171818887d30cdc0cf82810ba22fbc0ca833d867a0622178c56f073e2002133c7f110fe355205bc0b709fe099a10bc217086a125417880e687ab0fa43d683e68633100421a810705e30db429842d19816377a132c1770262087212cc177026108760698dee821717b40f8821d00a9034e26e826504b2042c6ff80131bee034c264410b84b213746ff8e031c1217cc0098df705a238040688e050dee042c6c982f11051042e17b850302150b460098df70be6194c410425989ba0964132c5f10ca22084283425989ba09642958e091bee0c6470084ff07aa38142c5800d09f1096627b84dd0a0e380c704852d1c0216f421282591c0a0994112848508fe355c418821884b30b4412c86968a5b194c31484c889ef137427b85070a57025c41444f985d21acc68044f789f2382428384f70fae1fa439c847f106214960028cb289ef13fc27b4509803634aa283c0131bed13e67018e091c0200b41d886891c0a11fc27982650dee19b44128e5f09ef006c3198d2a89bb05dc0988e068993003c6ab44bf8822039a0dbc4bb0a4606da09cc015003604e2243c49700b6015c04f8486897301b404e8563023912d613e8648892f125c13980fb0179125e32f8447011604f40934487840608e46a642af8c76022a152c2a50ca6148c157865f0eb214c404584b9013611be083805688d717ac27b446785721ab2079c5f301e5115e37b87e5104507261f681c8882f148c2d184768673172c0f5837b0dfa0ce40e5828f1d2e01bc053408d8b6a16cc1a54041807e07f420b80410119111601980548887005c32243878006002464543698eca156a11ac1eb088a0da42d8826d039a0e1c2ae823486d311140f5834b0dfa240c2da80550482022c185848706d2097a213c31709ba21bc31c441d862e048220ac93504ad104e64a800119b90ece1dc83b30779068600b80150341103e4518528881309d449b4405802e068211ac2710115073e0e78317088a1bf426e8487046a0da404543f987f21782157c65b055e06ca201c5bf0c2609c42e343e1800632f20b1c16307c21a2a0b1c44b02c61b0a1e7c08b078a11aa0d9c30d04bd06860d9847503420f3c25a883100a6190a1ebcd6f0012344a14ac523052a081c19c8120838f17ac20281c68183172406042ad88ae21a449840c1855a126c144830f0c9a104c04a80c0877f194c45b42ad89360a242a080dd0181040613c8101055a1d7211ac1e3030e08d40e543878b7e0dea080c27f020206221adc1eb10d60e1c37e835a86c311842ef40638512018a0d5c2790b66096c12e83610cbe02f406d863b03561d721cdc39b02410ede14287b286fb0df446d80710f550e9604581a90727056408d4389878a061a1c2c38708de0f34045437d91b61eac3d7834c82e304dc2df836302e214b4330818686b317bc24b435580360ddc1a9801509a60c6a1a9c4110b010cd60f983c503520cbe0aa811a864f192c2e584a9018a0c3c14488c0845b172c116429b8cb20a6a18dc0bf0212030a0b4c35f0f9a123a02cc54b00b2101c0b48922807315a426983b7007202fa181c311017a03ec04542c98dee1ba20eac26503a90aee20783c709190ace062830f0bb6110a14dc2790c4a097214ac18b066619e409042679cbe39ec1ec88130e7108b6116807b077a12941e4422d88060ff41e48506844f0c440454211896a11d402982b28113176c04483be837f16942dd41b18c96099a0d2c59f0829065e36b86cc82e304dc264413f826236aa09bc1b1053502960528026809f05dc0274131803a009a095c593032d045e17c804c8223023420b80570bae016a081c31b10a61a6c42a40c789fe0e12053c305014d025e20b81f100b501ae269853f01cd01460138da6809b04ec75f40278d26025c0278051018e01ac013804d1b61009e028809700d61954158804f04be0ba400c8cad003e35f4107832d0f16009c0008e8300ce33cc215861b1b91031e04b804f00a2196c31486e4812f013c383406b9ba2013e03580510562045c32d8885012e0e4c166822d0032013c09b86ca812f006402786cb00a2045c03582b1110a0b3400c822d009e196c09b86a70dc63a84364406b9a6a013e009812b022e0144027806b0262025c108865b0df20b3411682b10bf2064c44282e105d20a5411385d8812f0694028406b8256045c028804f020601ac31b80c7012e04440078005027e0ac400c85f9192a14f40b8413f8cb600643148c9682233904158888506fa06fa04bc65b1c52) (ReplayFast.packedGroup 6 0xfb408d811d05d211ec279838f049200746ff83d90fae39941268dee81b3030c05f82df00ce0364070801d0272006c2a98469030214e42f140e1818602fc16f80e1004e05ec1e285e7020713340ca40e181b2233c03380c3068a0e6c27981d3017e00841d880d502360ba46ff8d2b1bd2036e0e087911cbe10ac1ed40d9919e019c0618345073613cc0e980bf003200540188dff01af015c1f68d2b01470f643ed873f05a101c619081d680cf13fc0338dff00e2148c152844a80e301c418b841d084e046c2b688e7010e07940f78077029e0dbc151808a80e3019c27f8dff014617ac46d840d00ae01c422c83d4814713fc06b80a307160e5413b83a9060202f406a841481af019c27f8dff01c2040c27f81ab01b2046c1d4811d05d20c3428e823100a2035c11d82cd1c0a0984139808b02860fb406d81d300aa027c36040db81b6004c6fd86311bf908ee13e80c304a212842374231823a14540708015003608c405e875d03660b642fd423182360c3408e83a904e6022c0a1886b013614d4330807e8367030c25180bc81b306cc06180bd09d6036416684ab00da102c02b40d98c9e1144128811901b201520d9c27304ee09f412080bf0462015402d806d081612ac2ca84e909ce155c11d808b049206cc01985b30bc508ee1188055048202fc13e805b081612ac27384e90a8908c612080bf04fa09dc0d5820301b2050c11d823f0a2a15b411884aa848306ac13b827301aa1aec0b2820301b20e3c11d823f02c2075c00a85530bc9059606a805509f201b4124874d071e0bb2081c4f302420474180830d0146040c02a805b02ca102c03680d704a209cc13e808b013e09041228255017e035435e874c84ab12ac27484e70bc9094606180bd04b613ac337423189be13a42f241658206015402d845f09e6048418080a3061a047420d85930b3a153405f852d0a55040e03384ff1bfe13cc06cc121060206ac101823f04760e74186811d10aa036400a815300f2056c3ae83eb0e4209f412a82510b620a7c2d640d982420c040d5820302860fb41ce81d301460c34174811d10aa13fc02880d701b2098413e8e0501b607043c48e8f002637ec1648dfc81b7378c6f58de5059e377206cc4ff017a0b3412d80d501b214dc1bc82c081af193c12a82cc8147019c27f81ab1bfe101c2af406780ce13fc040c6551c0d019e0408067017a197c223825b05b2022a040c067018602f427583d309fe020432d82c709320bf4220836b05d219bc08e84f30436377a040c3d300ce0204286864f017a1954299814301860ebc05180550476133a051c14301860ebc12084ce8103019c12e82e904b60f4c2138143073a030c05e84eb09fe19bc06d8055012a14e411f8ddf043613cc08e83d3084e019c061836b076a1782033c3d304e609dc0818081088e022c03381428103196412a843480cf0e3c08180a307a6019c2ca80f909de13c4040816510d608ec33d40818b2a16743cb82c280cf028c05d8067023a020400a81530431020613980a301760f4c033811d0102035408e81210432162422484970661020635d899480cf0fb41e98103014602ec27980d70ada046c174823110620f4c0818427014602ec27f81ab0432006c02883d90fa63a0c033821b000a32ba033cd2b07a6020421583a700cd08c61e980a30206035c2cb854909fe06ac20d84970d81035e2a480e70a520a4c20880d710a5040e05180bb04ee09cc27f81ab0cb60b1c25985a10896144c22380dd09e6146c045823101ce14ac0a1801509f2104408d83ed00a2074c174866500263772051c27704e602fc081865b0922111c045814301460a4c27a851b0239028e13b82730206196c223808b028602fc24a849909fe0f4c0d5841b0146116c02a823b008a1b02081c0bf04ee09cc1e981ab084e127c1cc8015002e040c21a8255061a121c24b808b0aba027c1d780550476011224fc42704ee09cc0d584a50a9a143402d8143088e04f41014399817e09dc13983d30732127c28686a90ab9127e13b8273093e0d4c073837702b610d408e830d0ad2022c04d886b046601fa2aec27d04ee09cc28684ab088e1694045854b8836050a1ccc3d3084e02fc13e82770356152c25581110aba0e642afc05b0286080a1ccc0bf076a1044073815702360474128839901d1157627f80208ab708946f5454b87a602fc13b82730b4a127c27484e70522143420d8447027a022c02a8545848209142f245438b3a165429fc5290b1114b606a811c8a5714ac0b240d781760944090811b0a9215b406b841b0fee1694295c01504310dae12d80bd05b2030c275825d0356035c3a680150892121c24b833106d5143632c864f086a095418680c3017a13ac25585930a8e153408e882f00ad10d6090811b0ada14a42ce85470a9202fc02b80d500620862213c561062e107408d856d0a52151c2a480bf0186016c16f827703ca109c04585b5099a2382163c65b088e10d416344ff835604c2152c4910a4606dc25d8759054a15ca09cc0c3017e0b7c09c808518d6115e19f8668839f16fc0e742cf88ae0b3a27cc03100a9060e1ca838b078a0a14222818281eb021406180bf07160cfc11580f503ad0af62f382bd05b20b5405e44f79146198a20bc00f1b4d053620b814c83b3076431844358cbe043418b82730aea19a21fec4350e99)) (q (ReplayFast.packedGroup 6 0x165c17484f3052202a41f6803d01860c6c144801f007100f603385cb076e009c046843506420e3c1cd840f0b2e0a441f680a906c6179c17484f30952094c01ccdff1c0a086c1ec8de31bb611b46f54027811a009c01c8061007a129403b811b023a0c7418880730a51029e6f981df1be901de0338039007a01dc0ab84d30afe07ac030826500a101de0308039004e023434e8435062214ec039c59700e63a5c2e58687070a0f92039c06100a2019c132403d8072019c05f80c305be00f406a86bb02ca05e426881ef010900f605f80c305be00e40308027011a046c08e831d060a0c44342808b0286079420884e500aa13e401e83e5029219bc0ca81cd0b6a01be3568e0680c301bc013808d0072018421a8305003605e41a9806702b601b42698e97010901be00d8067011a0184013801d002a04743428219027200e4033801d00b60ed41ad848880c317f418e8077023500e6013808d007201bc05f80bd014e1a742fe806111fa0c74109812102360a0c28b80730956015c2d2841a814f01bc05e80bf004e019c05380e102ea0c1418880fb0b3a15342a384a700b6050c08e87b701160b840ae40fb804e01bc05f80e102ea0c4418280bd011a03ec02a805b02fa21ac20d808b11e60a0c03984ab0d0a047207dc02700de02fc070817506220c1405e808d03ca07c4045828309561694342841b023a03ae036805681c3029c03780bf0072009c046828b01c207c4095853e81c3023403780bd014e02fc14580270072150c25582890262016c0be810b0835029e03780bd017e00e4013808d002a006405384350622021c2a184ab0506022c0f28126810f164c2a3858880df009c046808700de005427c80fb0d3e029c070843480df00e4013808d00de07c4075869d02561624294868505160862075c06f03de0794013808d02e603ac07f816081d705cc0758039010e01bc0f285550a7a009c046821902ba04742a385290b2e04620aec0390432056c0ae4175811a048408d85470d7d05ce0758039010e01bc0f285550a7a0c741bb831302360b7c07f815d01850586342808b062204820aec06d00ae038c14c80e702ab11742f241198a7a0234342821907a202ec2a3826f036501be01c802700aa016c0be80e3083623cc037814881d700e401381eb01da016c0be84f90836038e2ce854d0431021e098801d06e207ac27c8248807300e400f8086807300e400b8027011a02fc05e80e303ca07bc0f8808b0506006c14581990955038e05f8017004e015402d817d0a9a106c479801b0291021e01c802701ee021c182808b028607940be886b0216106c2a4852c810f035408d403986220cba013c5f3010e1b8404385f3007204640e8829d0f4a0dbc01382208073147428a80870be6023403384db0072007c00b860f0c36041c26a83f501f206cc07482d50a9e0a3201cc08701c609ec0f580270042046c18884db01c609ec0f2808b010e07ac013805105d21474279808d00ce0c0c07d826101d602fc23f80451262015c050803901b1011602984df0089038e08d831105d2136c28e84f3010e023403381c500aa016c11b8407020e0524045801901fa0c0c0d780bf04c2014423f80d9802602566fc8e731bd9021e2c185f3011a005400d860f012a14d4043811b01b201bc0e2805481b3199c13d408780ee05840434095812a0472046c067011a026429181b70976048408e801506ca18fc04ac079096d023604684950922025425c805701b2056c149815900aa0074033801b002a126c071813983d61222071c06701ba04dc1e240dd82e6064206cc08d092a124404a84b900ae015400d801500ce046c226811d041a01fc0e283630c7d0256046849b09221254033861701b2025407180dd00ae050c01880a1006a00cc05e80e7068a31ac28d82e1073607c432385e481bb038c04a805101b2005c30b808d0922019c02980dd04ca185c033813906820f7a09cc12103ae146c1c5838f0526080a06ec49b0922019c08d811d0682146c0ba829301ba079418180bb09ad038e04a80d9002e023424d8491092a019c02a84f902fa111401a80bd01ce146c29881210ae60cfc23e828d0b66035e17085e2812b03640468495012a016c0be84450c0d025604a8dff01b2185c0468491092a019c0e981eb039e13cc28d80e70142035a06cc0950c2e023424884950932019c01080d90256039c0be81d301c637fc0f981eb03f2073c2798ddf01de046c17480da81df03540aa86d30179036e06d8d2a81c7023424884950932025406c812b01ce05f401086170936019c07780bd18d60b541c6813901c60b84390814f8d56381a09cc2fb023903be03380f701aa046c1a080dd01c3079411340dd86820cac19040d98042185c24d849100ce03640f881fd03fe07dc1cd851b08e611c4149805709b2156406e838d02aa179c0da811b01d20d9c35685330bc903760fb81ff00ce022c07b80bd0f6e0b842f240d980b60a4c28d8157023902560138019012a0bc40fe838f0491025600f8019004e185c046849b0922125424c80670256039c0be81eb03f201c41c685e70eba1edc081408d80ce023409c80f5017e150406e815d0c9a12cc04a80c305be14e42b388650995023606c80c303d63a5c0488285011a03b402d80ef0a26078206cc0c304c202fc16f88cf00ce036402d84f902ca) (ReplayFast.packedGroup 6 0xa401e81d706820c8437f802b07da00a401c8131007a075c0138d2b05d2074c6ff842b1b82377a015c02b0052023401c813100ce00f40eb8341004e0c8415e805702860a44101808b006216ac05f80bd010e0b8414184ab0b2a0fd42c486e3029d00ae014808d007204c4033803d03ae0d04013832105d2074c2cf85970b4a1624279802b0dbe149c6ff804507da015c0a1846508c602841018623091a08642e084aa808b0f6433287d51bb623d46f1403d8052005c01e805304560112029c017007200a40468131004e014c2348063073a03dc1708283040602fc088828b0956169427380610521018e01c801700a600f40ab802900ce0a3404584d50286018c0d284be80c7005c01c80510262206a01fc027011a019c01f4053807a011606a80bc807f14a41cd403d804e00e4098802903a6019c08d811d05d20d0419084f30a4e37fc06d8dde8053006c01e8345002a00e40138067007e046c31f837700520d4c0bc84d3010900a601f811d004e0054033811b0c7e145c046803d008a00542d2809d0432015c2558453050600a403f4045807e0474013801500ce046c31f851706ee149c01c8131007a11a41a280e700a604f41ee82e1010a139c245403f802a00fc07180ea807f056c04680390262005401e8469007e14ac0738353013a12ac02b867d0532055201fc03f008a00e40988067002a00f423483450b4a014c09e83dd05c2021427380eb00c318642f240538072009c03380dd047205e42a5403f82b6023401c8067007a0d1400a8027073614a4036807900ae236c08380dd04721284141823f017e14e427888b4807b005401c802700ce030c05e811f007a129c00d875d0a7a0e741ca82030b8206c4190811b02ea056c1ff403d8036005401c8027011a019c06e81ff007a038c34c403d8186009c0338057013a00f4269806d06ee169a01ec0570186023408f84ab0a8e01b408e4039804e02340338039002a00f4090811d02b2054c31f8355007e07cc1e281e704fe02f408f876910f212ac036854d00ad00fe01e8121007204740ac8027002a019c0a9863f06120d54046805b10d60244071808b04fe06ca01ec03f00720054046806709e600f402985930b2a147c2b6811b05d2018402d809107da28840c58261003a006c6ff8e0500ee108403183d880c3014c2b6811b05d2147c2ca84f3007e00e400a8027011a019c0e981fd03f20c841c6801d003637fc10c875d08fe09841448e0500de0704030878e80df378c2ad8de480a700e400a80530b3a151c00d821880c71f5c030ce650ec2023a029c06100b600e4029809b007a00fc046852901ce047c13f81a907260f12030c03900a6026c01e803f002a02342a48a21015614a41db87190749014e01e803f0072005402a805703fa1524030841a807b00e400a808d0b3e16941a9809d00ae006c2298219007a12ac05e8769061d00fe01c80530a3a00fc2008580807f014c28a803f01ce0a1408f40538072009c033811d039e011603c82d2807f00e400e806700360af400a851501ce0fd408f827f007e015c02d860f00da0f142da811b06ce01ba01fc039003a047c2938067011a09fc1fa801b057a14d401e809b00da022c08d83670d62381a01ec055007209fc1e28159099a01fa01cc027011a019c01c803d007e015402b81fd03f20e6c2a480630836014c28e8753020e06cc07e817b008a02fa031c5490b2e10042944053807e015c0138067007a01540fc839b0a9207cc0fe80390836147408383f500a603e407780bd023605bc0744053807e01540138067007a07e40108071071a179c3ae817b020500fe0398063007a019c01381cf0a92014c22f8039011a1a1420d85af007e02fc27c83e480ef038c2d7821880e7018c029809108be00f401c8027011a019c166828500e6007c00c8071071e02a2039c06308be01cc00b823d015101ce031805308ea0082031c03d004e0234033805b028607f40fc839b00ee02a426c859f0b2e169423184590a5201cc1f3801f0b62027c0318e06813f00e404681b302f61782047c24d014d01de0138067007a016c0fc839b028600e4046801700321d4c0508031006a00cc03882bd017e02f404384ab09d210640c0868500ee1aac1b3808e80ef197403b83f907cd01de1f185b6807b00f403b80570066027a03bc03d002e01dc2c985490b1101de1f6807703e6074c01e8753003234ac01c8027011a06cc13f81a90242090c27980a31bfd027e03b803d002e1d4c01c808d006200d405f80bd010e12ac27481810bc501de01e801700aa016c0be84f9035e00cc04f80bf030e06a40438243144100f601c803d01c216742d2829100ee1624293841b03fa00fc368805480ef03842d282910b3a00f403b833500aa0f940c38a21087a0b4a070c03d00e601dc19a805b02fa039c2a68549017e059408e407781ee09fc05e40738072023410c85890a8e12ac144830f017a0b8c3ae403d807202342c985950a3e04740ab857704320b4c25583f7025500e62e583b7007200f40d280610b2a147c090811d062a055c1fe80bd04fe171a030c06109a6039c05f80f906350186208805708c601ea01ec5cb076e0f341e783150242145c28f83c907761b6c1dc40398b960edc0138067073600e430d851d045900e610880670b960edc013808d086a0c841c7839b081e))) (q (q (ReplayFast.packedGroup 6 0xdc2e58094813702cc70182610512123c702879f001a1bdc7478df70392181201bc18901e6340405e8037012f0004659409384f202f4049873d0201024e13682ae8123364c0468e03010a37fc313817104f5023605985c51b261b1c6ef82f9012237bc44588c51cbe024c13082890f6e123c70287a3107a025c36a86f5011a37fc1ba809b1bee38042408380811b02341af409b851217142f585990c56117410b8e068127364c04980978a0a140c6ff8e010bd601e447740939bbe364c17c85c50316074c0e0878f0ec202446f788730e960b140498d0111161dbc2fb8177022a1b5405c83811c0239a404ac00d1bed024634882791c02062c0e986e708fe161a046c0851c061b1c1f6808d1bbe15c4076812d1bed02361f680851c06171428282f9011a37dc1f88d010126098413c8def1116093472f87a307b61e3441e83c305d5023636383c108660eb40e98e0108fe1b9a042c08d1c0a024417482f7010902460468e050182380404787910122074c14485bf0382377c1bd8d0107e623ac099408f9cbe39ec17788171bed0236282808d03be210472f8e7b07b20fb41f78df7045e205c700408d8b7e0be417b8ddf1bde0d0c080408588a237ba03cc6531c0d01360258df7006a01166ff80271b26140403c804d08a20112026cdff004e364c28080790d66377c0258df71c0a06f43f387ed0f1a1ea40268da70b8a024c3ef82791bdd01e604280ed00f102166ff82e91bbe012c6fb85d91a56005403fc007196501166f78079009637dc1be80ed07ee024c6ff8ddf1aae0984241804506763822025c04b084200146d340799b4e01360098df7000a012e2d58cb2805308d46d38079010a043c695804d0052012c704865b02ee023c70283d3011a01fa025c3fb0096112a047c0270b3501fe6958d9301ca04ec111842b13c50136702810f1c12196c12e810d05d2364c282807f1afe0134046c0130dee37dc04b8e02810f000c6ab40859afe01fe0978e0680f300542924077891207ac03b80791bee172c6aa843704c238240bf802a80f307ac0038475196501de0138d57067201ce0088df680e3000c659406f8d420152036c19d030d019e09184ed0bbd018e6878061800232f202ac01d0312087c1c6828e80a7068c129801f067901260988da6808b05b4703403f870e104a01ec5c301923044325801d0846068c00f82bb03ea07ec199814b079613dc01e83bd0c3208245f785ac807b0ebc043812107662fbc0d44039873e15bc0c340358022355a019c61d0326195c21188b7034612b42f883330d42081c27e828f0706191c018c7830bbd00ae6f781691b2500a61a2833f0a15009e0338027005201540be802b006200cc05e803f09f2046c30880a9006a0e340314035806600a405e84f900aa00fc0be8067004e00ac08d86110152006c31f4033806200ac014817d00b60154013806700a61524073856d0236187c23d838f006613e403180a8806700ac033802700a600a40be803100b61524073856d023611ec1c780390c3e0cfc146851d026202fc254867d083600cc00a8299036a122a019c067005600a402a803100b6014c0be854901ce009c2b6811b08f600e430f833f051a02fc33e851d0952106c1c78249006a00cc2454031805600a402d8039011a019c2ce8595023e014c3428407009200c408d8045017e12842c2803d095e0922022c031023600a4022811e806301240158029023e015401c802700ce187c19f847b051a0e3c2508249006202fa024c02b0052047c0298039004e019c0248669017e187c19f84a10519014e015802700ce048419f839a809313bc08f80bb011a00e403380290056016c342840d0cd20cfc0df8084805700e4098802902fa016c01585490a3e039c08f8049002a21ac165852700a6106c03084df09d2122a030c03900ce00a40be805b0056152428f80e70a4e014c20d83dd0092047c22b808480a70124015851f005205f401c80670036134c334817906120212024c02902fa016c01585490a3e039c01c80670092134c05f80f501f205e2024c02900b6023401c81310056149c279805102fa152428f80e7023e0984033841b07ba03d42c2803d08fe09240098017012a0ba40eb402b823a00fc0908309005200ac02480390052016c01f806709520ed41d7828d05ba035a01fc02902fa016c02a80c3017a047c2a684f901ce056c0ab80a9073a1d32015c11d005200ac01f8049817e011616f8164807f048418a8309023a00a40be805b00aa00e4033854d007e022c146824509420124073841b0aee0b4a01fc02900b61534046839d050609242558595095d00ae08e802900da0152014c02700ce00a41c5802b02420c541cd402b80ce023401380390262074c01584f3007e15b408d82e900a60fb40228dfe80a700a401f856d02360ba42ca859709e600e4013838b071e080c1c6808d00ce015c0298061017a018c018829080c70054455406188fe0984635861500c2005409886c080c304c406c8050807f00fc2ce859f0a8e1524029c0bf00ae00c410c801b052100fe0158039004e00a41c5838f040600fc18a85e9023605641b98111007a192c375403d871a0e2c01c808d00ce0a340d9402b8072009c014838b071e080c1c68067069a103446d85150a3a015c21c84590062039c05f80bd094231aa014c02700ce) (ReplayFast.packedGroup 6 0x377c2568e0905ea014c2ec850880af00dc70340538b7200dc44785eb1bfd012e0068d0c8087000c6b24033806638da01bc033006e13147184037808600dc0c984ad000a014c7028e091bbe012c0ea8d0080a737bc021c259006f010c09881ed00a6010c09884210b86064c00281a30846094c0c481f500de071c13f80370865014e02b8043026210842e18193000a037c46581a30846014c2d68069083e10ca02bc01f0087010c31e8da68087010c24c860b016632ca021cd5700960e1a020c597033500ce00f8006801307b40984007800e006400480330086001c02f803f0122343a019c0330086001c03b8247000a00641be801d0132010402b8061004e030418380830e1601d402f8d2f1c7a390c6cf860d1c7d01d603a815f02a2028a030c033000e0064021801d008200a202bc0190a1e033414584768083101c03d829108c6015a019c033000a001c02180851c3a07b47144033800e00240218085048e010468780330102346a020c0070086018400e8041032607b402c406180c2001c042801d1a5e02a405c8d9f004e00a205cc6cf00ed02a600380190086021471d8cbf0b96000c6b786751c910216003801900be001a030c019000d002600680070262002400c806080b300d421140438262001a004c009000e091c0194009800a002400380190017000465b4009800e02a400480071ba6394c0f6800d1c85002612c8007810a00240038da7001e355c02c8506800f0214004800b010a002404c8005048e020c6c9837d1c06377c70482f500ee010c6ab8059018237dc70280070dee32cc00a81831a561c3409d8117139a13cc03a815f014715dc3404043800a377c0018011196637dc00a8193064e05ac695400b800a091c051802700f100260428d010172002c6d380051bbe003400080091bee32cc6ab85cb093202fc2b2804309a102e604c8e08810b02e46d380851a0202cc659800d034237da059c0011a0102360048d56810b02e46d380b3010a10846fb80111aae02341d58e08816702e46d380271aae000c0088cb3020a37da042c0b31bfe01dc6c980851aae000c05d40858166364c70180b91b4e37fc03b80851c1219cc6fb8007017732cc00a86cf1a5502e605981770386003c0058df71aae34040c9804b004e381470181bb1b2502ce0028dde815302040984091893239a408480be8103068c2df85648067172c01940779afe04c42df8d891afe006464e805f0006360c33a8d38806f107c2d640298b9a0f846b44005800a00dc0598081015200a401b8081015207a40028371017201da045c2ab04bd02060028081072200da040c0b901220204002803706e2062c38c833f01160c2c14740b9800a00dc1b88281012202e405d80bd0116085412940bd81220d2401b40bb82de0c9205cc005006e02a40f58019010200fa05ac0af024a177a054c091006e00140c3818f0395029e15382b50115027e29884bd0ad5024e2308646812316fc01b4081800a00dc21f803704fe0a141448005006e0dc403bc08b042a027c2118253056e00d203ac58d02a211f201bc131000900d601485bf034616b409282b1114100c62d286c4805316fc0188783024a02ba002c0051aae105c0148df7000a355c015c0091a02000c2218cb2805300d4002c0291bee00140068d0106fe10ea014c005006e031431684a908b601d40148027120e047405f80c305061aea014c0291c020014173862d07da00dc6ff8d9304ae04cc70488f1005501d60148e01000a00dc02282b31a02002c6d34005800a340400680811bed001670280291c0200dc0028df7009a364c0138034809b37fc172804d1c0500160148e011c0a00dc6ff80751b4e01dc6f781b91c1200140638cb280ef381405380758096380c0148e01006e37fc2e581eb06f610dc1308e09044a12146ab8027012100a601b8dff00ea064c0498d01005201da049c075010300040058cb30342369a03cc0731aad01d66fb80351bee033c01b8dff00ea01dc10e837f1b4d01d601b8dff096a00a201bc037010201d404c8e0900f217cc70380a908523a4c2de83bf01a219fc6fb84f31b4e38141748e031aae077c2638268806f020403a8093016a00dc2ea40a980ea02042f98e07077e122201bc0750132020400a80a9017200dc24940b9812601d405a85f3010202e42df8196806f01d404c8079010200541cb8093015200dc10540a9802a0c8a049c0bb00ea020404c80f30152005402885f308520c6410b80930a320e5c27d893108aa079405e82ff043902f62f983690ca6050444740a9815204d205dc0811c0d02a603a80810632381a049c319042e04a4498407580ea020470040798b7201d40408079015237c42f98092815301d404080790166034c09f40798b72020403c8eba81273a4c7084075810201d2018c19f00610206049813080eb02a40dc8e0901020c5c17480bb0be601d470280bd0dee02e42dc8e02817b120446c85031b25020605480810b1d02ee0548df70be616f405cce931c0d02a66f785f3014e16fc1a58d01015202ae6fb81a1012d02a62f980a70b7e10ba053c0d31b4d028e2be80ca81130acc04440a18b7a109204fc5c5034d027600e8184813739fc20381130451024e1b885bf0be6069c15684230346177c1c88783074500de6c98e0901e6024468081d303c607a40498def0136)) (q (ReplayFast.packedGroup 6 0x331c40780031ae5002e004800b0039009e0048e308047002465c401f813a38a200ec0431971005e04e8058802b002c6ab4013802600640134013802a00646ff84050eb600b40284009802e04c40d185bf000a091c005800904a6007c14b801d08461a840c483e903a60984147824b00261e8c7148d350f1a302a004c017000a091c0058009002604c40d185bf000a108c350823300a9002600b80190012000c6634009802e002400580191929002601580170262091c00580230346108c19981d31ae6098400485d31ae9008e011800b005100ae002800b1abd005e00b8027801601e200bc00b1aae00ac20b40138262068c00f814505520adc21f82870c82108a004c1310846068c005831f0ca20634004400b802600c401380170016018a013c013002e017c013802f0016367a017c0130262108c0e9843f04c20014005802f008e38740098031802e017a017c0170026017c0098131087e09e40058e30802f0064009c0070026002c6fb8e011bde00bc68080271b2600ec6bf8df7002e01fa010c007004e364c0028ddf1c0237fc01080451c0a380c2e4808f111500be00580948043001c6fb8e01001a3404013804d1b25006e13c85bf004a09ac0c58e051c12074c00684810dce006a009c013001601fc6fb4013802a002c1a1850700a1002e0108013001600b600c88288043002c00c8da70342002e0098005004204c421f826104f200b401781310846074c00580070262011c0408031000233a401e8d1a8063001c0988cc9007a327a016c0210262108c00e843f04f20a140d185cb002600140ee8253052e002c0168ccf0002324a016c02d005f34340008cb8805b083c452400b8016342a010c0971a02004e0098131004e364c0098021026216f41c1802d1bfe1d6c2038290805b001c009802100a204c4700844f0a49008600a8013026214946d34013804e00142e583b7070604dc21081ad006e164c009801d087e108c05282890fe20d7401a81a30b26172c15b871f04a61a341b780b50446008432886ed04021ab2010c0070bea017445b86950af5004e00385cb006e16542c98137076e06b42108383004e00140448e050342099c0198e091c0e0d5c38f8013069e026c73f8d930b6a11fc01880210862144435286af0bb612c419981d304c219ac41288231cf61e34403802f005900de1c1806b09a61fe2019ce0706b2068409b85cb076e06b42108383004e194438e80a100661fe40358031043100ce6c98dff000e194438e84d300620224252826708fe0a6c0d08e05026e001401985670dda0ba45fe849d0d5e1d74130866b0db2209440c8df08067001c328871d00620a6c0448e050d5a231c14b86af0eba09843358825104e397c73d87a9102e092c6f840318986119a009c007000a020c6ff805d0742004c0188d8f1bca0bdc26e4031800e0bd405b8ad70dee383a009c007074201740028ddb000a020c0098ad70dee37ca016c0071bc5006e6c980271a01004e17a82f91b2100262df81a3116e03c41a840078012004c01680070066004a003c0130032027400f8007026207b402f8e308013004c00d809d003e0aa415b8007001238c409885bf03460e24025401b802600dc0188193002600dc098801b007222842114039834600642df80668037004c00d8131009e0b6c01c838f003e0afa01cc0130262013c01b803100720102027c1a30b7e0d840574041802604c40d1803710f200c201cc64d050e19f4053804108f100c609881a30b7e00d4036832905aa16b401c80310c8d006e00982a1003604c201cc5ad0126178a00dc0370b7e00640d180250b5a0a5401a80af0962118400d402d910a110409882710d19006e27083d0802700146ef8e07006e001432980131bde001c2608689076200b401c804f0036014c02b8523002e17d41df84e280af006c01c80131bde001c016868909e600dc00283071c06381468081d91c11014e3298037000a208431485f5029a14641b6863501060c1c1e3807b03b60814131807d1459006e01c80131bde001c1d886890ca600dc002801b0b7a0e0c41083470be9006e0098def000e00e400d865309820ec4027802d000a051c013830700ae0a5c04f805280af093c3d1878d065a34aa029c0131bde001c344802700720ec42a3852f0ca6130402780e708020014183802d09e600dc02d81d31c12380c3188e04809f1654274842d0d4a0ae43904039802637bc003868909e6130445985211bfe006c26485d905e6364a016c68909821a3c0164013802634044148da705ae0232009c6530072369c009800f1bee18a46ab4039806e194c00285bf05ae22dc3098d5704ea100c05885f502ce01ca01bc03700a60274030803900ae392201cc053026200e401b8053013a1714348806506fa1084027406180a600e401b809d0cb60f4c03785c50d2201942a8842100c2013e00f80688073014c01c804f07a600dc04e865b0b72007c2db806f066e1a4403281a300d216b430484b080df04c40294069806e12b40b14039807204c2030c30d011500e601b865b0812171419b84470071015e2358036809f00dc02b801d009e01442e2869107ad015e2f58259003a00dc028865b116d014e02980370cb6015c6ab8579038637da02bc41700a700dc2e286911aae00446fb863d00e100de02b80371bde001c34484f3000a) (q (ReplayFast.packedGroup 2 0x40114003800e00140098003001638046fb80111aae006c0108dee8017000c00c800b015a00a2005c1a3098a16fc0c480031ad209e401340038016068465980030029002e00c800b0842009400b4005800a377c004801f1c31004e00e83d30026002a00ec3d3002600746598e0705ae021a00ec09d0346) (ReplayFast.packedGroup 1 0x10262012400780148003000c000800500123432002c0030002340404e8d1880030034055800500320002002c0030032068c407803e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33298 : (runProg 6 (evenMask 217) (s33298,get4 s33298 0) p33298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h55 h57 h67 h78 h99 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have good : Claims4 f s33298 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3761,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1142,Z5342,Z1142,Z1142⟩,⟨Z1954,Z6384,Z1954,Z1954⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z7598 u19 19) u35 35) u99 99),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z353,(R Z4910 u78 78),Z353,Z353⟩,⟨Z1348,Z5582,Z1348,Z1348⟩,⟨Z2144,Z6708,Z2144,Z2144⟩,Z2990⟩,⟨⟨Z612,Z5055,Z612,Z612⟩,⟨Z1498,Z5830,Z1498,Z1498⟩,⟨Z2313,(R (R (R Z6962 u19 19) u35 35) u99 99),Z2313,Z2313⟩,Z3180⟩,⟨⟨Z927,(R Z5185 u78 78),Z927,Z927⟩,⟨(R u32 Z1636 32),Z6098,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),(R (R Z7334 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3510⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3842,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R Z1199 u119 119),Z5410,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1974,(R (R Z6444 u19 19) u59 59),Z1974,Z1974⟩,⟨Z2780,Z7651,Z2780,Z2780⟩⟩,⟨⟨Z392,Z4934,Z392,Z392⟩,⟨Z1388,Z5661,Z1388,Z1388⟩,⟨Z2178,Z6785,Z2178,Z2178⟩,Z3041⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R Z5071 u78 78),(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨Z1514,Z5867,Z1514,Z1514⟩,⟨Z2338,Z7085,Z2338,Z2338⟩,(R Z3261 u119 119)⟩,⟨⟨Z1018,Z5212,Z1018,Z1018⟩,⟨(R u96 Z1654 96),(R Z6182 u19 19),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),(R (R Z7460 u35 35) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3555⟩⟩,⟨⟨⟨Z186,Z3871,Z186,Z186⟩,⟨(R u96 Z1244 96),Z5470,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z6524,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2807 55),(R (R (R Z7739 u35 35) u59 59) u99 99),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4951,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1411,Z5720,Z1411,Z1411⟩,⟨Z2231,(R (R Z6849 u35 35) u99 99),Z2231,Z2231⟩,(R u116 Z3087 116)⟩,⟨⟨Z738,(R Z5104 u78 78),Z738,Z738⟩,⟨(R u96 Z1547 96),(R (R Z5994 u35 35) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z7203,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3331⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5260,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z6244 u19 19),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u113 Z2553 113),Z7523,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3619⟩⟩,⟨⟨⟨Z308,Z4773,Z308,Z308⟩,⟨Z1307,Z5534,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R (R (R Z6594 u35 35) u59 59) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2958⟩,⟨⟨(R u67 Z555 67),Z5001,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1452 96),Z5750,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z6916,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3145⟩,⟨⟨Z773,(R Z5144 u78 78),Z773,Z773⟩,⟨(R u96 Z1599 96),Z6046,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),Z7230,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3434⟩,⟨⟨Z1121,Z5287,Z1121,Z1121⟩,⟨Z1905,(R (R Z6316 u35 35) u99 99),Z1905,Z1905⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7570 u19 19),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3810,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1146,Z5349,Z1146,Z1146⟩,⟨Z1958,Z6400,Z1958,Z1958⟩,⟨Z2764,(R (R (R Z7604 u19 19) u35 35) u99 99),Z2764,Z2764⟩⟩,⟨⟨Z359,Z4921,Z359,Z359⟩,⟨Z1353,Z5597,Z1353,Z1353⟩,⟨Z2158,Z6721,Z2158,Z2158⟩,Z2994⟩,⟨⟨Z617,(R Z5059 u78 78),Z617,Z617⟩,⟨Z1502,Z5836,Z1502,Z1502⟩,⟨Z2317,(R Z6970 u19 19),Z2317,Z2317⟩,Z3189⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5193,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1642 32),(R Z6120 u19 19),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),(R (R (R Z7368 u35 35) u59 59) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3517⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3854,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1215 32),Z5427,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1992,(R (R Z6458 u35 35) u99 99),Z1992,Z1992⟩,⟨Z2784,(R (R (R Z7658 u35 35) u59 59) u99 99),Z2784,Z2784⟩⟩,⟨⟨Z404,Z4938,Z404,Z404⟩,⟨Z1395,Z5686,Z1395,Z1395⟩,⟨Z2182,(R Z6793 u19 19),Z2182,Z2182⟩,(R Z3049 u115 115)⟩,⟨⟨Z678,(R Z5075 u78 78),Z678,Z678⟩,⟨Z1518,Z5875,Z1518,Z1518⟩,⟨Z2342,Z7092,Z2342,Z2342⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u116 Z1025 116),Z5225,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u96 Z1658 96),Z6190,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),(R Z7493 u19 19),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3561⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3875,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1255,Z5484,Z1255,Z1255⟩,⟨(R u48 Z2044 48),(R (R Z6534 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2921 113),(R (R (R Z7774 u35 35) u59 59) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,Z4966,Z518,Z518⟩,⟨(R u32 Z1420 32),Z5728,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,(R (R Z6855 u35 35) u99 99),Z2238,Z2238⟩,Z3108⟩,⟨⟨Z742,(R Z5116 u78 78),Z742,Z742⟩,⟨(R u96 Z1560 96),Z6020,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z7208,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3339⟩,⟨⟨Z1083,Z5264,Z1083,Z1083⟩,⟨Z1857,Z6274,Z1857,Z1857⟩,⟨(R u113 Z2557 113),(R (R Z7531 u35 35) u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3654⟩⟩,⟨⟨⟨(R Z324 u5 5),Z4837,(R Z324 u5 5),(R Z324 u5 5)⟩,⟨Z1327,Z5543,Z1327,Z1327⟩,⟨Z2084,Z6620,Z2084,Z2084⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨(R Z561 u73 73),Z5007,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1466,Z5792,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R (R Z6937 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3152⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5152 u78 78),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z6054,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),(R (R Z7248 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3443⟩,⟨⟨Z1126,Z5298,Z1126,Z1126⟩,⟨(R (R Z1922 u69 69) u97 97),Z6348,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R (R Z7576 u19 19) u59 59),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3823,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1175,Z5362,Z1175,Z1175⟩,⟨Z1963,(R Z6408 u19 19),Z1963,Z1963⟩,⟨Z2771,(R (R Z7616 u19 19) u59 59),Z2771,Z2771⟩⟩,⟨⟨Z374,Z4925,Z374,Z374⟩,⟨Z1357,Z5624,Z1357,Z1357⟩,⟨Z2166,Z6738,Z2166,Z2166⟩,Z2998⟩,⟨⟨Z628,(R Z5063 u78 78),Z628,Z628⟩,⟨Z1506,Z5848,Z1506,Z1506⟩,⟨Z2327,(R Z6999 u59 59),Z2327,Z2327⟩,Z3208⟩,⟨⟨(R u67 Z970 67),Z5197,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1646 96),Z6160,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R Z7412 u19 19),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3524⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3861,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u32 Z1221 32),Z5454,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6476,Z2007,Z2007⟩,⟨(R u55 (R u51 Z2793 51) 55),(R (R Z7688 u35 35) u99 99),(R u55 (R u51 Z2793 51) 55),(R u55 (R u51 Z2793 51) 55)⟩⟩,⟨⟨Z471,Z4942,Z471,Z471⟩,⟨Z1401,Z5704,Z1401,Z1401⟩,⟨Z2188,(R Z6808 u19 19),Z2188,Z2188⟩,Z3068⟩,⟨⟨Z693,(R Z5082 u78 78),Z693,Z693⟩,⟨(R u32 Z1523 32),Z5943,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2346,(R (R Z7138 u35 35) u99 99),Z2346,Z2346⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u116 Z1030 116),Z5239,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1750,Z6202,Z1750,Z1750⟩,⟨(R u113 Z2507 113),(R (R Z7503 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3578⟩⟩,⟨⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z1281,Z5493,Z1281,Z1281⟩,⟨(R u48 Z2050 48),(R Z6564 u59 59),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),(R (R Z7795 u35 35) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4971,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5737,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z6902,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z749,(R Z5133 u78 78),Z749,Z749⟩,⟨(R u32 Z1575 32),Z6032,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R Z7215 u19 19),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3392⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5269,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1866 u99 99),Z6290,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z2669 116),(R (R (R Z7537 u35 35) u59 59) u99 99),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4882,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1335,Z5558,Z1335,Z1335⟩,⟨Z2110,(R Z6648 u59 59),Z2110,Z2110⟩,Z2978⟩,⟨⟨Z590,Z5019,Z590,Z590⟩,⟨Z1482,Z5807,Z1482,Z1482⟩,⟨(R u112 Z2287 112),Z6949,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3156⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5164 u78 78),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z6062,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2433 112),(R (R Z7262 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3451⟩,⟨⟨Z1131,Z5306,Z1131,Z1131⟩,⟨Z1931,Z6356,Z1931,Z1931⟩,⟨(R u113 Z2725 113),(R Z7581 u19 19),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3829,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1195,Z5379,Z1195,Z1195⟩,⟨Z1970,(R Z6418 u19 19),Z1970,Z1970⟩,⟨Z2776,(R (R Z7634 u35 35) u99 99),Z2776,Z2776⟩⟩,⟨⟨Z380,Z4929,Z380,Z380⟩,⟨Z1363,Z5646,Z1363,Z1363⟩,⟨Z2171,Z6764,Z2171,Z2171⟩,Z3031⟩,⟨⟨Z660,(R Z5067 u78 78),Z660,Z660⟩,⟨Z1510,Z5861,Z1510,Z1510⟩,⟨Z2332,(R (R (R Z7007 u35 35) u59 59) u99 99),Z2332,Z2332⟩,(R u55 Z3226 55)⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5205,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u96 Z1650 96),Z6176,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R Z7422 u19 19),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3866,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1236 96),Z5462,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2026 u99 99) u119 119),Z6492,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u55 Z2797 55),(R (R Z7704 u35 35) u99 99),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z478,Z4947,Z478,Z478⟩,⟨Z1405,Z5711,Z1405,Z1405⟩,⟨Z2218,(R (R Z6830 u35 35) u99 99),Z2218,Z2218⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨Z724,(R Z5091 u78 78),Z724,Z724⟩,⟨(R u32 Z1533 32),Z5962,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),(R (R Z7179 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3320⟩,⟨⟨Z1044,Z5253,Z1044,Z1044⟩,⟨(R (R Z1761 u66 66) u97 97),Z6224,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7509,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3886,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1302 u81 81),Z5504,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2065 112),(R (R Z6572 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2937 113)⟩,⟨⟨Z545,Z4981,Z545,Z545⟩,⟨(R u96 Z1445 96),Z5746,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z6906,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3132⟩,⟨⟨Z764,(R Z5140 u78 78),Z764,Z764⟩,⟨(R u32 Z1579 32),Z6040,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),(R Z7219 u19 19),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3397⟩,⟨⟨Z1105,Z5274,Z1105,Z1105⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6308,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2673 116),(R Z7566 u59 59),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4903,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1341,Z5565,Z1341,Z1341⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6684 u59 59),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2984⟩,⟨⟨Z595,Z5033,Z595,Z595⟩,⟨Z1486,Z5815,Z1486,Z1486⟩,⟨Z2308,Z6958,Z2308,Z2308⟩,Z3165⟩,⟨⟨(R u2 Z900 2),(R Z5178 u78 78),(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u32 Z1628 32),Z6074,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),Z7277,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3456⟩,⟨⟨Z1138,Z5312,Z1138,Z1138⟩,⟨Z1948,(R (R Z6368 u35 35) u99 99),Z1948,Z1948⟩,⟨Z2748,(R Z7590 u19 19),Z2748,Z2748⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3762,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1143,Z5344,Z1143,Z1143⟩,⟨Z1955,Z6392,Z1955,Z1955⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R (R Z7600 u19 19) u35 35) u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z354,(R Z4911 u78 78),Z354,Z354⟩,⟨Z1349,Z5583,Z1349,Z1349⟩,⟨Z2145,(R Z6710 u59 59),Z2145,Z2145⟩,Z2991⟩,⟨⟨Z613,Z5056,Z613,Z613⟩,⟨Z1499,Z5831,Z1499,Z1499⟩,⟨Z2314,(R Z6963 u19 19),Z2314,Z2314⟩,Z3181⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z5186 u78 78),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1638 32),Z6100,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2461 48),(R (R Z7353 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3845,Z141,Z141⟩,⟨(R Z1200 u119 119),Z5414,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1975,(R Z6448 u19 19),Z1975,Z1975⟩,⟨Z2781,(R (R Z7652 u35 35) u99 99),Z2781,Z2781⟩⟩,⟨⟨Z395,Z4935,Z395,Z395⟩,⟨Z1389,Z5662,Z1389,Z1389⟩,⟨Z2179,Z6786,Z2179,Z2179⟩,Z3044⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z5072 u78 78),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1515,Z5869,Z1515,Z1515⟩,⟨Z2339,(R (R Z7086 u35 35) u99 99),Z2339,Z2339⟩,(R Z3262 u119 119)⟩,⟨⟨(R u116 Z1019 116),Z5217,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1655 96),(R Z6184 u19 19),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),(R Z7489 u19 19),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3557⟩⟩,⟨⟨⟨Z187,Z3872,Z187,Z187⟩,⟨(R u96 Z1245 96),Z5473,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),(R Z6528 u59 59),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,(R (R Z7740 u35 35) u99 99),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z4952,(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1413,Z5721,Z1413,Z1413⟩,⟨Z2234,(R (R Z6851 u35 35) u99 99),Z2234,Z2234⟩,(R u116 Z3092 116)⟩,⟨⟨Z739,(R Z5105 u78 78),Z739,Z739⟩,⟨(R u96 Z1549 96),(R (R Z5996 u35 35) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),Z7204,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3333⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5261,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6246,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u113 Z2554 113),Z7528,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩⟩,⟨⟨⟨Z309,Z4779,Z309,Z309⟩,⟨Z1315,Z5538,Z1315,Z1315⟩,⟨(R u112 Z2074 112),(R (R (R Z6596 u35 35) u59 59) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2959⟩,⟨⟨(R u67 Z556 67),Z5002,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1456 96),Z5751,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z6932,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3147⟩,⟨⟨Z774,(R Z5145 u78 78),Z774,Z774⟩,⟨(R u96 Z1600 96),Z6048,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),Z7238,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3436⟩,⟨⟨Z1122,Z5290,Z1122,Z1122⟩,⟨Z1911,Z6320,Z1911,Z1911⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7571 u19 19),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3813,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1147,Z5351,Z1147,Z1147⟩,⟨Z1959,(R Z6402 u19 19),Z1959,Z1959⟩,⟨Z2768,(R Z7605 u19 19),Z2768,Z2768⟩⟩,⟨⟨Z360,Z4922,Z360,Z360⟩,⟨Z1354,Z5601,Z1354,Z1354⟩,⟨Z2159,(R (R Z6722 u35 35) u99 99),Z2159,Z2159⟩,Z2995⟩,⟨⟨Z618,(R Z5060 u78 78),Z618,Z618⟩,⟨Z1503,Z5837,Z1503,Z1503⟩,⟨Z2318,(R (R Z6973 u35 35) u99 99),Z2318,Z2318⟩,Z3205⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5194,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),(R (R Z6134 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2466 48),Z7401,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3519⟩⟩,⟨⟨⟨Z158,Z3858,Z158,Z158⟩,⟨(R u32 Z1216 32),Z5430,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1993 55),(R (R Z6460 u35 35) u99 99),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2785,(R (R Z7659 u35 35) u99 99),Z2785,Z2785⟩⟩,⟨⟨Z405,Z4939,Z405,Z405⟩,⟨Z1397,Z5692,Z1397,Z1397⟩,⟨Z2183,Z6796,Z2183,Z2183⟩,(R Z3050 u115 115)⟩,⟨⟨Z679,(R Z5077 u78 78),Z679,Z679⟩,⟨(R u32 Z1520 32),Z5879,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2343,(R (R (R Z7098 u19 19) u35 35) u99 99),Z2343,Z2343⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1027,Z5230,Z1027,Z1027⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z7494 u19 19),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3564⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5486,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),(R (R Z6536 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2924 113),(R (R Z7775 u35 35) u99 99),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z519,Z4967,Z519,Z519⟩,⟨(R u32 Z1425 32),Z5730,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2240 u99 99),Z6868,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3109⟩,⟨⟨Z743,(R Z5122 u78 78),Z743,Z743⟩,⟨Z1572,(R Z6022 u59 59),Z1572,Z1572⟩,⟨(R u112 Z2377 112),Z7210,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3341⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5265,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u116 Z1858 116),Z6276,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2558 113),(R (R Z7532 u35 35) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4848,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1328,Z5544,Z1328,Z1328⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6626,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z567,Z5013,Z567,Z567⟩,⟨Z1472,Z5794,Z1472,Z1472⟩,⟨(R u112 Z2281 112),(R Z6946 u19 19),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3153⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5154 u78 78),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z6056,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),Z7249,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3445⟩,⟨⟨Z1127,Z5303,Z1127,Z1127⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6350 u19 19),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2713 113),(R Z7577 u19 19),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3826,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1177,Z5363,Z1177,Z1177⟩,⟨Z1966,(R Z6412 u19 19),Z1966,Z1966⟩,⟨Z2773,(R Z7617 u19 19),Z2773,Z2773⟩⟩,⟨⟨Z377,Z4926,Z377,Z377⟩,⟨Z1358,Z5630,Z1358,Z1358⟩,⟨Z2167,(R (R Z6739 u35 35) u99 99),Z2167,Z2167⟩,Z3026⟩,⟨⟨Z634,(R Z5064 u78 78),Z634,Z634⟩,⟨Z1507,Z5849,Z1507,Z1507⟩,⟨Z2328,(R (R Z7001 u35 35) u99 99),Z2328,Z2328⟩,Z3210⟩,⟨⟨(R u67 Z979 67),Z5198,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1647 96),Z6166,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7414 u19 19) u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3862,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1229 96),Z5456,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z6484,Z2018,Z2018⟩,⟨(R u55 (R u51 Z2794 51) 55),(R (R Z7697 u35 35) u99 99),(R u55 (R u51 Z2794 51) 55),(R u55 (R u51 Z2794 51) 55)⟩⟩,⟨⟨Z472,Z4944,Z472,Z472⟩,⟨Z1402,Z5706,Z1402,Z1402⟩,⟨Z2189,(R (R (R Z6809 u19 19) u35 35) u99 99),Z2189,Z2189⟩,(R (R Z3073 u52 52) u59 59)⟩,⟨⟨Z694,(R Z5083 u78 78),Z694,Z694⟩,⟨(R u32 Z1530 32),Z5951,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2347,(R (R Z7142 u35 35) u99 99),Z2347,Z2347⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u116 Z1031 116),Z5242,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1752,Z6204,Z1752,Z1752⟩,⟨(R u113 Z2508 113),Z7504,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z1284,Z5499,Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z6566,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R (R (R Z7796 u35 35) u59 59) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4974,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5743,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z6903,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3128 u57 57)⟩,⟨⟨Z761,(R Z5137 u78 78),Z761,Z761⟩,⟨(R u32 Z1576 32),Z6034,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2401,(R Z7216 u19 19),Z2401,Z2401⟩,Z3393⟩,⟨⟨Z1095,Z5270,Z1095,Z1095⟩,⟨Z1871,Z6294,Z1871,Z1871⟩,⟨(R u116 Z2670 116),(R (R Z7538 u35 35) u99 99),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3663⟩⟩,⟨⟨⟨Z334,Z4888,Z334,Z334⟩,⟨Z1336,Z5561,Z1336,Z1336⟩,⟨Z2115,Z6650,Z2115,Z2115⟩,Z2979⟩,⟨⟨Z591,Z5020,Z591,Z591⟩,⟨Z1483,Z5809,Z1483,Z1483⟩,⟨Z2295,(R (R Z6950 u35 35) u99 99),Z2295,Z2295⟩,Z3157⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5167 u78 78),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),(R (R Z6066 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7263 u35 35) u59 59) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3452⟩,⟨⟨Z1133,Z5308,Z1133,Z1133⟩,⟨Z1934,Z6362,Z1934,Z1934⟩,⟨(R u113 Z2726 113),(R Z7583 u19 19),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3830,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1196 u119 119),Z5380,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1971,(R Z6424 u19 19),Z1971,Z1971⟩,⟨Z2777,Z7638,Z2777,Z2777⟩⟩,⟨⟨Z382,Z4930,Z382,Z382⟩,⟨Z1372,Z5648,Z1372,Z1372⟩,⟨Z2172,Z6768,Z2172,Z2172⟩,Z3032⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R Z5068 u78 78),(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨Z1511,Z5862,Z1511,Z1511⟩,⟨Z2334,(R (R Z7008 u35 35) u99 99),Z2334,Z2334⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z1015 u52 52),Z5206,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1651 96),Z6178,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R (R Z7425 u35 35) u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3868,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u96 Z1238 96),Z5463,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2027 u119 119),(R (R Z6500 u35 35) u99 99),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 (R u51 Z2804 51) 55),(R (R Z7733 u35 35) u99 99),(R u55 (R u51 Z2804 51) 55),(R u55 (R u51 Z2804 51) 55)⟩⟩,⟨⟨Z501,Z4948,Z501,Z501⟩,⟨Z1406,Z5712,Z1406,Z1406⟩,⟨Z2219,Z6832,Z2219,Z2219⟩,(R Z3078 u52 52)⟩,⟨⟨Z735,(R Z5092 u78 78),Z735,Z735⟩,⟨(R u32 Z1534 32),Z5964,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),Z7188,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3324⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5257,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6228 u59 59),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7511,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R Z4751 u78 78),(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5505,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R (R Z6576 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u67 Z546 67),Z4983,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1446 96),Z5747,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z6907,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3133⟩,⟨⟨Z765,(R Z5141 u78 78),Z765,Z765⟩,⟨(R u32 Z1580 32),Z6042,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R Z7224 u19 19),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3399⟩,⟨⟨Z1114,Z5275,Z1114,Z1114⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6310,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),(R Z7567 u19 19),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u67 Z345 67),(R Z4904 u78 78),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1342,Z5577,Z1342,Z1342⟩,⟨(R (R Z2134 u73 73) u97 97),Z6686,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z2985⟩,⟨⟨Z605,Z5035,Z605,Z605⟩,⟨Z1488,Z5816,Z1488,Z1488⟩,⟨Z2310,(R Z6959 u19 19),Z2310,Z2310⟩,Z3176⟩,⟨⟨Z920,(R Z5182 u78 78),Z920,Z920⟩,⟨(R u32 Z1629 32),Z6076,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2453,(R Z7292 u59 59),Z2453,Z2453⟩,Z3460⟩,⟨⟨Z1139,Z5327,Z1139,Z1139⟩,⟨Z1950,Z6370,Z1950,Z1950⟩,⟨Z2749,(R Z7592 u19 19),Z2749,Z2749⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3763,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1144,Z5346,Z1144,Z1144⟩,⟨Z1956,(R Z6396 u59 59),Z1956,Z1956⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7602 u19 19) u35 35) u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z356,(R Z4913 u78 78),Z356,Z356⟩,⟨Z1350,Z5585,Z1350,Z1350⟩,⟨Z2146,(R Z6712 u59 59),Z2146,Z2146⟩,Z2992⟩,⟨⟨Z614,(R Z5057 u78 78),Z614,Z614⟩,⟨Z1500,Z5833,Z1500,Z1500⟩,⟨Z2315,(R Z6966 u19 19),Z2315,Z2315⟩,Z3182⟩,⟨⟨(R Z931 u81 81),(R Z5189 u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1639 32),Z6104,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2462 48),(R (R Z7363 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3514⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3848,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1209 32),Z5416,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1976,Z6452,Z1976,Z1976⟩,⟨Z2782,(R (R Z7655 u35 35) u99 99),Z2782,Z2782⟩⟩,⟨⟨Z401,Z4936,Z401,Z401⟩,⟨Z1390,Z5671,Z1390,Z1390⟩,⟨Z2180,Z6788,Z2180,Z2180⟩,(R Z3046 u115 115)⟩,⟨⟨Z676,(R Z5073 u78 78),Z676,Z676⟩,⟨Z1516,Z5870,Z1516,Z1516⟩,⟨Z2340,Z7087,Z2340,Z2340⟩,Z3264⟩,⟨⟨(R u116 Z1022 116),Z5220,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1656 96),Z6186,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),(R Z7491 u19 19),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3559⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3873,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1247 96),Z5476,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z6530,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u52 52),(R Z7768 u59 59),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z4956,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨(R u32 Z1414 32),Z5724,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2236 u99 99),(R (R Z6853 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3101⟩,⟨⟨Z740,(R Z5107 u78 78),Z740,Z740⟩,⟨(R u96 Z1556 96),Z6012,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z7205,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3335⟩,⟨⟨Z1070,Z5262,Z1070,Z1070⟩,⟨(R Z1844 u52 52),Z6248,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2555 113),(R Z7529 u59 59),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3652⟩⟩,⟨⟨⟨Z310,Z4783,Z310,Z310⟩,⟨Z1316,Z5540,Z1316,Z1316⟩,⟨(R u112 Z2076 112),(R (R Z6600 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2962⟩,⟨⟨Z557,Z5003,Z557,Z557⟩,⟨(R u96 Z1457 96),Z5760,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z6933 u19 19),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3150⟩,⟨⟨Z775,(R Z5146 u78 78),Z775,Z775⟩,⟨(R u96 Z1601 96),(R Z6050 u19 19),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),(R (R Z7239 u35 35) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3437⟩,⟨⟨Z1124,Z5293,Z1124,Z1124⟩,⟨(R (R Z1919 u69 69) u97 97),Z6332,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7573 u19 19),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3816,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1148,Z5353,Z1148,Z1148⟩,⟨Z1960,(R Z6404 u19 19),Z1960,Z1960⟩,⟨Z2769,(R Z7611 u19 19),Z2769,Z2769⟩⟩,⟨⟨Z366,Z4923,Z366,Z366⟩,⟨Z1355,Z5603,Z1355,Z1355⟩,⟨Z2162,Z6731,Z2162,Z2162⟩,Z2996⟩,⟨⟨Z621,(R Z5061 u78 78),Z621,Z621⟩,⟨Z1504,Z5842,Z1504,Z1504⟩,⟨Z2319,(R (R Z6983 u35 35) u99 99),Z2319,Z2319⟩,Z3206⟩,⟨⟨Z967,Z5195,Z967,Z967⟩,⟨(R u96 Z1644 96),(R (R Z6136 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2467 48),(R (R Z7402 u35 35) u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3521⟩⟩,⟨⟨⟨Z159,Z3859,Z159,Z159⟩,⟨(R u32 Z1218 32),Z5432,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u55 Z1997 55),Z6462,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2786,Z7666,Z2786,Z2786⟩⟩,⟨⟨Z459,Z4940,Z459,Z459⟩,⟨Z1398,Z5697,Z1398,Z1398⟩,⟨Z2184,(R (R Z6797 u35 35) u99 99),Z2184,Z2184⟩,(R Z3051 u115 115)⟩,⟨⟨Z680,(R Z5078 u78 78),Z680,Z680⟩,⟨(R u32 Z1521 32),Z5887,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2344,(R (R Z7109 u35 35) u99 99),Z2344,Z2344⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u116 Z1028 116),Z5234,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1723,Z6194,Z1723,Z1723⟩,⟨(R u112 Z2485 112),(R Z7498 u19 19),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3566⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5487,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6552,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2927 113),(R (R Z7781 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,Z4968,Z522,Z522⟩,⟨(R u32 Z1426 32),Z5731,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z6887,Z2242,Z2242⟩,Z3115⟩,⟨⟨Z747,(R Z5127 u78 78),Z747,Z747⟩,⟨(R u32 Z1573 32),(R Z6024 u59 59),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),(R Z7213 u59 59),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3384⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5266,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1859,Z6282,Z1859,Z1859⟩,⟨(R u116 Z2666 116),(R (R Z7534 u35 35) u99 99),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4854,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1330,Z5548,Z1330,Z1330⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6636,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z586,Z5016,Z586,Z586⟩,⟨Z1476,Z5795,Z1476,Z1476⟩,⟨(R u112 Z2285 112),Z6947,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3154⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5156 u78 78),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z6058,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),Z7256,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3446⟩,⟨⟨Z1128,Z5304,Z1128,Z1128⟩,⟨Z1924,(R Z6352 u19 19),Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R Z7578 u19 19),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3827,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1185,Z5368,Z1185,Z1185⟩,⟨Z1968,(R (R (R Z6414 u19 19) u35 35) u99 99),Z1968,Z1968⟩,⟨Z2774,(R (R Z7630 u19 19) u59 59),Z2774,Z2774⟩⟩,⟨⟨Z378,Z4927,Z378,Z378⟩,⟨Z1359,Z5631,Z1359,Z1359⟩,⟨Z2169,(R (R Z6755 u35 35) u99 99),Z2169,Z2169⟩,Z3028⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z5065 u78 78),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1508,Z5851,Z1508,Z1508⟩,⟨Z2330,(R (R Z7004 u35 35) u99 99),Z2330,Z2330⟩,Z3211⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5199,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z6174,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R Z7415 u19 19),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3863,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1232 96),Z5459,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6488 u59 59),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u55 Z2795 55),(R (R Z7702 u35 35) u99 99),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u2 Z473 2),Z4945,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1403,Z5707,Z1403,Z1403⟩,⟨Z2193,(R Z6815 u19 19),Z2193,Z2193⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z695,(R Z5085 u78 78),Z695,Z695⟩,⟨(R u32 Z1531 32),Z5954,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7143 u35 35) u59 59) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1036,Z5246,Z1036,Z1036⟩,⟨Z1755,Z6206,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z7505,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z3881,(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨Z1287,Z5501,Z1287,Z1287⟩,⟨(R u112 Z2061 112),Z6568,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2934 113),(R Z7817 u59 59),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u67 Z543 67),Z4976,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1440 96),Z5744,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z6904 u19 19),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z762,(R Z5138 u78 78),Z762,Z762⟩,⟨(R u32 Z1577 32),Z6035,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2402 48),(R Z7217 u19 19),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3394⟩,⟨⟨Z1101,Z5271,Z1101,Z1101⟩,⟨Z1873,Z6296,Z1873,Z1873⟩,⟨(R u116 Z2671 116),Z7545,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3665⟩⟩,⟨⟨⟨Z335,Z4900,Z335,Z335⟩,⟨Z1338,Z5562,Z1338,Z1338⟩,⟨Z2121,Z6652,Z2121,Z2121⟩,Z2982⟩,⟨⟨Z593,Z5028,Z593,Z593⟩,⟨Z1484,Z5810,Z1484,Z1484⟩,⟨Z2302,Z6954,Z2302,Z2302⟩,Z3158⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5173 u78 78),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1624,(R (R Z6068 u35 35) u99 99),Z1624,Z1624⟩,⟨(R u112 Z2435 112),(R (R Z7264 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3454⟩,⟨⟨Z1134,Z5309,Z1134,Z1134⟩,⟨Z1943,Z6364,Z1943,Z1943⟩,⟨(R Z2731 u119 119),(R Z7587 u19 19),(R Z2731 u119 119),(R Z2731 u119 119)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3831,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z1197 u119 119),Z5389,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1972,(R Z6432 u19 19),Z1972,Z1972⟩,⟨Z2778,(R (R Z7643 u35 35) u99 99),Z2778,Z2778⟩⟩,⟨⟨Z383,Z4932,Z383,Z383⟩,⟨(R Z1383 u59 59),Z5649,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2176,(R (R Z6770 u35 35) u99 99),Z2176,Z2176⟩,Z3035⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),(R Z5069 u78 78),(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,⟨Z1512,Z5864,Z1512,Z1512⟩,⟨Z2336,Z7039,Z2336,Z2336⟩,Z3250⟩,⟨⟨Z1016,Z5207,Z1016,Z1016⟩,⟨(R u96 Z1652 96),Z6179,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),(R (R Z7435 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3534⟩⟩,⟨⟨⟨Z184,Z3869,Z184,Z184⟩,⟨(R u96 Z1241 96),Z5466,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6508,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u55 (R u51 Z2805 51) 55),(R (R Z7736 u35 35) u99 99),(R u55 (R u51 Z2805 51) 55),(R u55 (R u51 Z2805 51) 55)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),Z4949,(R (R (R Z506 u66 66) u73 73) u78 78),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨Z1407,Z5714,Z1407,Z1407⟩,⟨Z2227,(R (R Z6839 u35 35) u99 99),Z2227,Z2227⟩,(R u116 Z3080 116)⟩,⟨⟨Z736,(R Z5097 u78 78),Z736,Z736⟩,⟨(R u32 Z1535 32),Z5974,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z7189 u19 19),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3326⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5258,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6230,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7513 u35 35) u99 99),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),(R Z4757 u78 78),(R (R Z299 u66 66) u78 78),(R (R Z299 u66 66) u78 78)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5508,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),(R (R Z6584 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2942⟩,⟨⟨(R u67 Z547 67),Z4992,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1450 96),Z5748,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R (R Z6908 u35 35) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3138⟩,⟨⟨Z771,(R Z5142 u78 78),Z771,Z771⟩,⟨(R u32 Z1581 32),Z6043,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2406 48),Z7228,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3424⟩,⟨⟨Z1116,Z5280,Z1116,Z1116⟩,⟨Z1899,Z6312,Z1899,Z1899⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7568 u19 19),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3672⟩⟩,⟨⟨⟨Z346,(R Z4905 u78 78),Z346,Z346⟩,⟨Z1343,Z5579,Z1343,Z1343⟩,⟨(R (R Z2135 u73 73) u97 97),Z6688,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z2988⟩,⟨⟨Z606,Z5041,Z606,Z606⟩,⟨Z1489,Z5828,Z1489,Z1489⟩,⟨Z2311,(R Z6960 u19 19),Z2311,Z2311⟩,Z3177⟩,⟨⟨Z922,(R Z5183 u78 78),Z922,Z922⟩,⟨(R u32 Z1632 32),Z6084,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2456 48),(R (R Z7311 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3462⟩,⟨⟨Z1140,Z5328,Z1140,Z1140⟩,⟨Z1951,Z6372,Z1951,Z1951⟩,⟨Z2750,(R Z7596 u19 19),Z2750,Z2750⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3764,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1145,Z5347,Z1145,Z1145⟩,⟨Z1957,Z6398,Z1957,Z1957⟩,⟨Z2763,(R (R (R (R Z7603 u19 19) u35 35) u59 59) u99 99),Z2763,Z2763⟩⟩,⟨⟨Z357,(R Z4916 u78 78),Z357,Z357⟩,⟨Z1351,Z5586,Z1351,Z1351⟩,⟨Z2156,Z6717,Z2156,Z2156⟩,Z2993⟩,⟨⟨Z616,(R Z5058 u78 78),Z616,Z616⟩,⟨Z1501,Z5834,Z1501,Z1501⟩,⟨Z2316,(R Z6968 u19 19),Z2316,Z2316⟩,Z3184⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z5191 u78 78),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1640 32),(R Z6118 u19 19),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2463 48),(R (R Z7367 u35 35) u99 99),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3515⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3849,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1210 32),Z5423,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,Z6454,Z1977,Z1977⟩,⟨Z2783,(R (R Z7657 u35 35) u99 99),Z2783,Z2783⟩⟩,⟨⟨Z403,Z4937,Z403,Z403⟩,⟨Z1394,Z5679,Z1394,Z1394⟩,⟨Z2181,Z6792,Z2181,Z2181⟩,(R Z3047 u115 115)⟩,⟨⟨Z677,(R Z5074 u78 78),Z677,Z677⟩,⟨Z1517,Z5871,Z1517,Z1517⟩,⟨Z2341,Z7090,Z2341,Z2341⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u116 Z1024 116),Z5221,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1657 96),Z6188,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7492 u19 19) u35 35) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3560⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1254,Z5480,Z1254,Z1254⟩,⟨(R u48 Z2039 48),Z6532,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2890 u119 119),(R (R Z7773 u35 35) u99 99),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z512,Z4958,Z512,Z512⟩,⟨(R u32 Z1419 32),Z5727,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2237 u99 99),(R (R (R Z6854 u35 35) u59 59) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3105⟩,⟨⟨Z741,(R Z5110 u78 78),Z741,Z741⟩,⟨(R u96 Z1558 96),Z6018,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),(R (R Z7206 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3337⟩,⟨⟨Z1077,Z5263,Z1077,Z1077⟩,⟨(R u116 Z1856 116),(R (R Z6260 u35 35) u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2556 113),Z7530,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3653⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4818,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1317,Z5541,Z1317,Z1317⟩,⟨Z2083,Z6604,Z2083,Z2083⟩,Z2965⟩,⟨⟨(R u67 Z558 67),Z5004,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1458 96),Z5785,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z6936,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3151⟩,⟨⟨Z777,(R Z5147 u78 78),Z777,Z777⟩,⟨(R u96 Z1602 96),(R Z6052 u19 19),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),Z7240,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3439⟩,⟨⟨Z1125,Z5297,Z1125,Z1125⟩,⟨(R (R Z1920 u69 69) u97 97),Z6340,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 Z2680 116),(R Z7575 u19 19),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3817,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u55 Z1164 55),Z5358,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1962,(R Z6406 u19 19),Z1962,Z1962⟩,⟨Z2770,(R Z7613 u19 19),Z2770,Z2770⟩⟩,⟨⟨Z372,Z4924,Z372,Z372⟩,⟨Z1356,Z5623,Z1356,Z1356⟩,⟨Z2164,Z6734,Z2164,Z2164⟩,Z2997⟩,⟨⟨Z622,(R Z5062 u78 78),Z622,Z622⟩,⟨Z1505,Z5846,Z1505,Z1505⟩,⟨Z2326,(R (R Z6992 u35 35) u99 99),Z2326,Z2326⟩,Z3207⟩,⟨⟨(R u67 Z968 67),Z5196,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1645 96),Z6152,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2468 48),(R Z7411 u19 19),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3522⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨(R u32 Z1219 32),Z5453,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1999 u35 35),Z6468,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u55 (R u51 Z2792 51) 55),Z7672,(R u55 (R u51 Z2792 51) 55),(R u55 (R u51 Z2792 51) 55)⟩⟩,⟨⟨(R u2 Z470 2),Z4941,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1399,Z5701,Z1399,Z1399⟩,⟨Z2185,(R Z6806 u19 19),Z2185,Z2185⟩,Z3052⟩,⟨⟨Z692,(R Z5080 u78 78),Z692,Z692⟩,⟨(R u32 Z1522 32),(R (R Z5918 u35 35) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2345,(R (R Z7128 u35 35) u99 99),Z2345,Z2345⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1029,Z5236,Z1029,Z1029⟩,⟨Z1749,Z6196,Z1749,Z1749⟩,⟨(R u112 Z2487 112),Z7502,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3572⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5490,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6560,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2928 113),(R (R Z7788 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,Z4969,Z531,Z531⟩,⟨(R u32 Z1430 32),Z5733,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),(R (R Z6892 u35 35) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3121⟩,⟨⟨Z748,(R Z5128 u78 78),Z748,Z748⟩,⟨(R u32 Z1574 32),Z6026,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),Z7214,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3388⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5267,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u116 Z1860 116),(R Z6288 u59 59),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2668 116),(R (R Z7536 u35 35) u99 99),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3660⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4875,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1333,Z5549,Z1333,Z1333⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6644,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2976⟩,⟨⟨Z588,Z5018,Z588,Z588⟩,⟨Z1480,Z5801,Z1480,Z1480⟩,⟨(R u112 Z2286 112),Z6948,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3155⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5160 u78 78),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z6060,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),(R (R Z7257 u35 35) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3447⟩,⟨⟨Z1129,Z5305,Z1129,Z1129⟩,⟨Z1930,Z6354,Z1930,Z1930⟩,⟨(R u113 Z2724 113),(R (R (R Z7579 u19 19) u35 35) u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3828,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1188,Z5375,Z1188,Z1188⟩,⟨Z1969,(R (R (R Z6416 u19 19) u35 35) u99 99),Z1969,Z1969⟩,⟨Z2775,(R Z7631 u19 19),Z2775,Z2775⟩⟩,⟨⟨Z379,Z4928,Z379,Z379⟩,⟨Z1360,Z5637,Z1360,Z1360⟩,⟨Z2170,(R Z6762 u59 59),Z2170,Z2170⟩,Z3029⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z5066 u78 78),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1509,Z5859,Z1509,Z1509⟩,⟨Z2331,(R (R Z7006 u35 35) u99 99),Z2331,Z2331⟩,(R u55 Z3225 55)⟩,⟨⟨Z989,Z5203,Z989,Z989⟩,⟨(R u96 Z1649 96),Z6175,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R Z7416 u19 19),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3530⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3864,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1235 96),Z5460,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2025 u99 99),Z6490,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u55 Z2796 55),(R (R (R Z7703 u35 35) u59 59) u99 99),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z475,Z4946,Z475,Z475⟩,⟨Z1404,Z5710,Z1404,Z1404⟩,⟨Z2202,(R (R Z6820 u35 35) u99 99),Z2202,Z2202⟩,(R Z3075 u59 59)⟩,⟨⟨Z697,(R Z5086 u78 78),Z697,Z697⟩,⟨(R u32 Z1532 32),Z5956,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),Z7149,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3318⟩,⟨⟨Z1042,Z5247,Z1042,Z1042⟩,⟨(R (R Z1760 u66 66) u97 97),Z6208,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7507,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3885,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5502,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z6570 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 Z2936 113)⟩,⟨⟨Z544,Z4978,Z544,Z544⟩,⟨(R u96 Z1444 96),Z5745,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z6905,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z763,(R Z5139 u78 78),Z763,Z763⟩,⟨(R u32 Z1578 32),Z6036,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7218 u19 19) u35 35) u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3395⟩,⟨⟨Z1102,Z5272,Z1102,Z1102⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6304,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2672 116),Z7551,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4902,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1339,Z5564,Z1339,Z1339⟩,⟨(R (R Z2131 u73 73) u97 97),Z6680,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2983⟩,⟨⟨Z594,Z5031,Z594,Z594⟩,⟨Z1485,Z5813,Z1485,Z1485⟩,⟨Z2305,Z6956,Z2305,Z2305⟩,Z3163⟩,⟨⟨Z883,(R Z5177 u78 78),Z883,Z883⟩,⟨(R u32 Z1627 32),Z6070,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2436 112),Z7271,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3455⟩,⟨⟨Z1137,Z5311,Z1137,Z1137⟩,⟨Z1945,(R (R Z6366 u35 35) u99 99),Z1945,Z1945⟩,⟨Z2734,(R (R (R Z7588 u19 19) u35 35) u99 99),Z2734,Z2734⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3832,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1198 u119 119),Z5394,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1973,(R Z6440 u19 19),Z1973,Z1973⟩,⟨Z2779,Z7644,Z2779,Z2779⟩⟩,⟨⟨Z391,Z4933,Z391,Z391⟩,⟨(R (R Z1385 u19 19) u59 59),Z5658,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2177,(R (R Z6784 u35 35) u99 99),Z2177,Z2177⟩,Z3037⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z5070 u78 78),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1513,Z5865,Z1513,Z1513⟩,⟨Z2337,(R (R Z7044 u35 35) u99 99),Z2337,Z2337⟩,Z3256⟩,⟨⟨Z1017,Z5211,Z1017,Z1017⟩,⟨(R u96 Z1653 96),Z6180,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R (R Z7444 u35 35) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3553⟩⟩,⟨⟨⟨Z185,Z3870,Z185,Z185⟩,⟨(R u96 Z1242 96),Z5467,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6516,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u55 (R u51 Z2806 51) 55),(R (R Z7738 u35 35) u99 99),(R u55 (R u51 Z2806 51) 55),(R u55 (R u51 Z2806 51) 55)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z4950,(R (R (R Z507 u66 66) u73 73) u78 78),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨Z1409,Z5715,Z1409,Z1409⟩,⟨Z2228,(R (R Z6848 u35 35) u99 99),Z2228,Z2228⟩,(R u116 Z3086 116)⟩,⟨⟨Z737,(R Z5100 u78 78),Z737,Z737⟩,⟨(R u96 Z1546 96),(R Z5980 u19 19),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z7192,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3328⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5259,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1818,Z6240,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7522 u35 35) u99 99),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3618⟩⟩,⟨⟨⟨Z300,(R Z4763 u78 78),Z300,Z300⟩,⟨(R (R Z1306 u73 73) u81 81),Z5531,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),(R (R Z6592 u35 35) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2946⟩,⟨⟨Z548,Z4994,Z548,Z548⟩,⟨(R u96 Z1451 96),Z5749,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z6912,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3141⟩,⟨⟨Z772,(R Z5143 u78 78),Z772,Z772⟩,⟨(R u32 Z1582 32),Z6044,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),(R (R Z7229 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3433⟩,⟨⟨Z1119,Z5284,Z1119,Z1119⟩,⟨Z1900,(R (R Z6314 u35 35) u99 99),Z1900,Z1900⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R (R Z7569 u19 19) u35 35) u99 99),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3675⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4907 u78 78),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1347,Z5580,Z1347,Z1347⟩,⟨Z2136,(R Z6704 u59 59),Z2136,Z2136⟩,Z2989⟩,⟨⟨Z607,Z5053,Z607,Z607⟩,⟨Z1497,Z5829,Z1497,Z1497⟩,⟨Z2312,(R Z6961 u19 19),Z2312,Z2312⟩,Z3179⟩,⟨⟨Z924,(R Z5184 u78 78),Z924,Z924⟩,⟨(R u32 Z1633 32),Z6092,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z7323 u19 19) u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3465⟩,⟨⟨Z1141,Z5340,Z1141,Z1141⟩,⟨Z1953,Z6376,Z1953,Z1953⟩,⟨Z2754,(R (R (R Z7597 u19 19) u35 35) u99 99),Z2754,Z2754⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33298 ok33298)
