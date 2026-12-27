import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s26978 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3359103) (lf 106505) (lf 106505)) (node (lf 134702322573477) (lf 7379535393577343860780) (lf 134702322573477) (lf 134702322573477)) (node (lf 133605361361107) (lf 11945787400) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320629) (lf 909834881834975270) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 116560313385109) (lf 7379472332187444281368) (lf 116560313385109) (lf 116560313385109)) (node (lf 103916399648923) (lf 88521021014024) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 9002776796880513089548) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134010) (lf 115462277578826) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52228882915343) (lf 6862972507520915324956) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 738678859909857306) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 738671705299648532) (lf 8523604047) (lf 8523604047)) (lf 3211543)) (node (node (lf 130303739125925) (lf 7600896314765679738910) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 945832893064773640) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 765696601867206682) (lf 62129722466349) (lf 62129722466349)) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 9297870661063897497616) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307680279) (lf 9371765743541136310324) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530389) (lf 16375513096) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298262528114529304756) (lf 7453286339975785627690) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101165808427156) (lf 7379517368183718068248) (lf 101165808427156) (lf 101165808427156)) (node (lf 9224227824150620029098) (lf 738667313360044044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139083) (lf 9224254819355742208012) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 137455463252086) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270353) (lf 8855274910680699322396) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 1157562554194542628) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 1062930883167961108) (lf 778321) (lf 778321)) (lf 3391773)) (node (node (lf 25841409253391) (lf 8043708244528061857822) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 738671705165299720) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 765702099425345572) (lf 139104396091565) (lf 139104396091565)) (lf 3424597))) (node (node (node (lf 918828892453732493) (lf 7600761203478323494936) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655861) (lf 9150512902146787754038) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 81373255860236) (lf 1761367) (lf 1761367)) (node (lf 1144050661371822294) (lf 9224317886243199926314) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120409073901723) (lf 9371873814539030609944) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 90170758299662) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 9932275726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445881521099733975230)) (node (node (lf 1324087980348211239) (lf 6420223629252828135454) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125908377247941) (lf 882803394304573490) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810593) (lf 9224254823753788719124) (lf 1810593) (lf 1810593)) (lf 3391789)) (node (node (lf 11879686313) (lf 7600869298665473605672) (lf 11879686313) (lf 11879686313)) (node (lf 1504253957957607438) (lf 84664945688584) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 139654084772046) (lf 8707664933691781955620) (lf 139654084772046) (lf 139654084772046)) (lf 3285391))) (node (node (node (lf 114359947894924) (lf 9297870665461944008728) (lf 114359947894924) (lf 114359947894924)) (node (lf 16711622825) (lf 9150566947541339553850) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 7453223273088327909388) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 9002956961756329164850) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736280076) (lf 9297870667660967264284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 1157532866306408468) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1062964968028782606) (lf 16980353243) (lf 16980353243)) (lf 3449251)) (node (node (lf 102816082665643) (lf 7379481342685233922078) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 16509747233) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 945863679390810134) (lf 15369543845) (lf 15369543845)) (lf 3408193)) (node (node (lf 133053122248883) (lf 7896044225443127574568) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448521) (lf 93461307244552) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 135250937036836) (lf 16443662515) (lf 16443662515)) (lf 3539321)))) (node (node (node (node (lf 172045) (lf 3506559) (lf 172045) (lf 172045)) (node (lf 103915996881045) (lf 9150485875051465343020) (lf 103915996881045) (lf 103915996881045)) (node (lf 133055269994707) (lf 909834881834975240) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104933028053) (lf 945866977925742630) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47830836387863) (lf 6862972505321892069400) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393243) (lf 97867339808776) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195859) (lf 7453286323483111211020) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372076526007534436538) (lf 135253487173706) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 52231030431767) (lf 8043591149838238384156) (lf 52231030431767) (lf 52231030431767)) (node (lf 499761) (lf 10805788698) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 7453223277486374420500) (lf 14967070927) (lf 14967070927)) (lf 3408153)) (node (node (lf 130304007577765) (lf 8855274911780210950174) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 1125976880843948040) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639371844329504812) (lf 945840589646381082) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3539277))) (node (node (node (lf 24740957921293) (lf 7896026197850478526480) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307581975) (lf 7896107282434980642868) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 1126034055449444360) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511255) (lf 7748515309948968140842) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 972878685320454292) (lf 7600896311467144855576) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9224227823600260169882) (lf 801717708143345676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003676356819) (lf 9224281840953506480140) (lf 138003676356819) (lf 138003676356819)) (lf 9445872513900345000124)) (node (node (lf 1319057) (lf 8043681221830785957916) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 141299189956646) (lf 2105529) (lf 2105529)) (node (lf 1056861) (lf 7453250299084138692628) (lf 1056861) (lf 1056861)) (lf 3490079)) (node (node (lf 12819226795) (lf 9150566932148176764958) (lf 12819226795) (lf 12819226795)) (node (lf 130306960629901) (lf 945837291111350280) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 11006165028) (lf 130307497500845) (lf 130307497500845)) (lf 3539287))) (node (node (node (lf 1216014783430770703) (lf 6420178589958019465240) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 9372026953419035902006) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907479) (lf 882782497342144524) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144050111280234678) (lf 137450362978346) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119859250954395) (lf 6346391615862070296604) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685058221) (lf 134151224066062) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 107756703236110) (lf 6241869909) (lf 6241869909)) (lf 1056889)) (node (node (lf 101166882300068) (lf 7379454321087469649950) (lf 101166882300068) (lf 101166882300068)) (node (lf 125358554316997) (lf 17248583748) (lf 125358554316997) (lf 125358554316997)) (node (lf 2105553) (lf 9224317874148572020756) (lf 2105553) (lf 2105553)) (lf 3522861)) (node (node (lf 16174686377) (lf 9150395800859894513704) (lf 16174686377) (lf 16174686377)) (node (lf 14966972619) (lf 1098962979258581000) (lf 14966972619) (lf 14966972619)) (node (lf 139653681889454) (lf 9076680879959936892964) (lf 139653681889454) (lf 139653681889454)) (lf 3457393))) (node (node (node (lf 1220629) (lf 6715371531134182948888) (lf 1220629) (lf 1220629)) (node (lf 33539064487963) (lf 9150548940839411433544) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 9076536751577721241612) (lf 8120901705) (lf 8120901705)) (node (lf 1702429936701104186) (lf 137450899849266) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 121506572230805) (lf 6641584557038233780252) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341855) (lf 1157540562887917588) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 16509747214) (lf 14832803997) (lf 14832803997)) (lf 3383707)) (node (node (lf 128655344107691) (lf 7379508364282998194206) (lf 128655344107691) (lf 128655344107691)) (node (lf 181425459019851) (lf 17249026170) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846266603) (lf 945866977925742614) (lf 16846266603) (lf 16846266603)) (lf 3522881)) (node (node (lf 29140480991253) (lf 7822320299542938452008) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 311304) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 801734195516096550) (lf 16846315731) (lf 16846315731)) (lf 3219847)))) (node (node (node (node (lf 565269) (lf 5829873768000938803216) (lf 565269) (lf 565269)) (node (lf 9002857885867424759956) (lf 7600959373956556062766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 1107993268392067080) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 1062964968028782630) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047977422454807) (lf 8043564126041450856472) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 105015911211163) (lf 1318920) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 9002812825677532119052) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084797) (lf 135254024044626) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 122056529404058) (lf 8043600157037493141532) (lf 122056529404058) (lf 122056529404058)) (node (lf 96718788214909369626001440) (lf 801730904430362660) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 9076536755975767752724) (lf 17114587351) (lf 17114587351)) (lf 3522841)) (node (node (lf 130303739076749) (lf 7527172388865490616350) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 90162369511432) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873069) (lf 93468823470106) (lf 132507057873069) (lf 132507057873069)) (lf 3539279))) (node (node (node (lf 5167751181) (lf 8043618164838932889616) (lf 5167751181) (lf 5167751181)) (node (lf 135802505322675) (lf 7822320307239519846454) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 5682263784414951669772) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204444672243) (lf 9224254835848416624682) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50031738724379) (lf 7896107267041817853976) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 909815644810723340) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356763) (lf 134149814779916) (lf 138003676356763) (lf 138003676356763)) (lf 115457138711704186634616894)) (node (node (lf 125905692598437) (lf 8043708243428550230044) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445588753034933305504) (lf 1318950) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 7231925398996240449556) (lf 1827037) (lf 1827037)) (lf 3457321)) (node (node (lf 7583703085) (lf 7600833269868454576168) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132620) (lf 84664140349448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 7231889378995314442276) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375457))) (node (node (node (lf 44531361898505) (lf 7379409281792660979736) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639157) (lf 7896107285733515526202) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 6567734521552385032204) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 8707746006181656166450) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537051025429) (lf 7379409283991684235292) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 1157515274120101908) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 11945787406) (lf 6241820749) (lf 6241820749)) (lf 2105593)) (node (node (lf 12349472937) (lf 7895963155152276619294) (lf 12349472937) (lf 12349472937)) (node (lf 1761487) (lf 1126007669787672644) (lf 1761487) (lf 1761487)) (node (lf 1990885) (lf 137448886583316) (lf 1990885) (lf 1990885)) (lf 3277107)) (node (node (lf 168228903354419) (lf 7822239234749645635624) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465229) (lf 765702099425329160) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132188794928) (lf 8707773020082839044132) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3178869))) (node (node (node (lf 3556974613) (lf 7600815246673852039192) (lf 3556974613) (lf 3556974613)) (node (lf 67624193450011) (lf 9372062995410194464846) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 882782497342275596) (lf 14564384969) (lf 14564384969)) (node (lf 139105067229371) (lf 9224317900536851087428) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 8117414157133615939732) (lf 7600815248872875294748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325179) (lf 93469293232150) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 81366410772500) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 59926403964941) (lf 6863008537417445982238) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053962173398221003) (lf 76967290437640) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925323) (lf 1098993765584617494) (lf 1925323) (lf 1925323)) (lf 3424585)) (node (node (lf 93089501971846011145191444) (lf 9298059825442386935848) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948497) (lf 137447141064712) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 11408850982) (lf 2007157) (lf 2007157)) (lf 3342715)))) (node (node (node (node (lf 4899086345) (lf 6198817656675055681552) (lf 4899086345) (lf 4899086345)) (node (lf 1499191) (lf 9150485876150976970798) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1126010965704917000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513108) (lf 16778215462) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84628054252200188107210772) (lf 6715425574329711493144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 1157506477490077708) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 7748515293456293724172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 135255768875116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 7600896313666168111132) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 909817295487451172) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 882786895388786708) (lf 17114587295) (lf 17114587295)) (lf 3277083)) (node (node (lf 8707709976289488486540) (lf 8043681222930297585694) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 115454223958024) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091621) (lf 111061009776666) (lf 139104396091621) (lf 139104396091621)) (lf 3277139))) (node (node (node (lf 94568470151309) (lf 6198808653873847435288) (lf 94568470151309) (lf 94568470151309)) (node (lf 135252279746738) (lf 9371846809433940754486) (lf 135252279746738) (lf 135252279746738)) (node (lf 9003002018649834406084) (lf 6567707499954620760076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775308983) (lf 9076707904856236048426) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270064576834289691) (lf 9298059816646293913624) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107765) (lf 9396297740) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 9224479999337111142412) (lf 138003407790235) (lf 138003407790235)) (lf 17114816735)) (node (node (lf 125355869667493) (lf 9150566931048665137180) (lf 125355869667493) (lf 125355869667493)) (node (lf 1459212463857270853) (lf 801734200817762346) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 107762072190996) (lf 1826977) (lf 1826977)) (lf 3244331)) (node (node (lf 11879702701) (lf 7600842277067709333544) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139599) (lf 107756703105032) (lf 44535523139599) (lf 44535523139599)) (node (lf 16174932143) (lf 9224137738959569895460) (lf 16174932143) (lf 16174932143)) (lf 3490145))) (node (node (node (lf 82209907429036952849072136) (lf 7895918115857467949080) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 8043708259921224646714) (lf 12416622761) (lf 12416622761)) (node (lf 16577716439) (lf 738667307253137420) (lf 16577716439) (lf 16577716439)) (node (lf 1153058410315055288) (lf 8707773027779420438578) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51131384569883) (lf 7895918118056491204636) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341807) (lf 1157518572655034388) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 945866977925742606) (lf 6241755165) (lf 6241755165)) (lf 3252619)) (node (node (lf 1342104577880981547) (lf 7379472335485979164702) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12101460473106039078920) (lf 17248698450) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676933) (lf 11006148630) (lf 15906676933) (lf 15906676933)) (lf 3424565)) (node (node (lf 133602945179827) (lf 9371765736944066543656) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965257) (lf 11006148616) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011597390000) (lf 8707809048879858073636) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3424633))) (node (node (node (lf 117110136316053) (lf 9150341748868272947224) (lf 117110136316053) (lf 117110136316053)) (node (lf 67623924883483) (lf 137449759055994) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 7231889365801174908940) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 137452107808836) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044242358287) (lf 6862963500321660567580) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 129753177489430) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 693635709025861652) (lf 6376087583) (lf 6376087583)) (lf 3457297)) (node (node (lf 97318390292645) (lf 9150404802561591132190) (lf 97318390292645) (lf 97318390292645)) (node (lf 128657491869899) (lf 765688905285599240) (lf 128657491869899) (lf 128657491869899)) (node (lf 15772246187) (lf 7453223280784909303834) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 101716973740181) (lf 8043744278822639026216) (lf 101716973740181) (lf 101716973740181)) (node (lf 185823505580115) (lf 1098971775351734280) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727329169461) (lf 909824986230177830) (lf 68727329169461) (lf 68727329169461)) (lf 3441021))))) (node (node (node (node (node (lf 172041) (lf 3383707) (lf 172041) (lf 172041)) (node (lf 134702322573461) (lf 8043618180232095678508) (lf 134702322573461) (lf 134702322573461)) (node (lf 133605361377491) (lf 1062947375842476040) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 13153894438) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116560313417877) (lf 7600833261072361553944) (lf 116560313417877) (lf 116560313417877)) (node (lf 138001394393267) (lf 90170758299656) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 9076563773175485513740) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501002938) (lf 9224317903835385970762) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 52231030431771) (lf 7379481341585722294300) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 1157515274522755098) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 6272631656766815633428) (lf 6375989279) (lf 6375989279)) (lf 3227927)) (node (node (lf 103915460059277) (lf 7822257243650597011486) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 9395339272) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 801725399423041562) (lf 68726792233005) (lf 68726792233005)) (lf 3391821))) (node (node (node (lf 1155085) (lf 6715371526736136437776) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 7822257255745224917044) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 16509747208) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040562678857908) (lf 97867943788586) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118757994471572) (lf 7600878297068635340824) (lf 118757994471572) (lf 118757994471572)) (node (lf 9224227824150620029082) (lf 1157515273583230988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 7748542315054057996300) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 9076897092324469669996) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319071) (lf 9150422815860589019164) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 93469293232166) (lf 2105533) (lf 2105533)) (node (lf 1056863) (lf 1107966880112754708) (lf 1056863) (lf 1056863)) (lf 3440925)) (node (node (lf 34637770743823) (lf 8043735266125826129950) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629957) (lf 81366410756104) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 882795691481808932) (lf 132507057627309) (lf 132507057627309)) (lf 3539285))) (node (node (node (lf 25840603766799) (lf 8043483061248158040088) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 9371900852629469298742) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 9002677717688710758412) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050661371822262) (lf 129753781469226) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 102265185861787) (lf 9150548914451132366872) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107373) (lf 107762944606222) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 180238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105473)) (node (node (lf 1384489) (lf 6641584558137745408030) (lf 1384489) (lf 1384489)) (node (lf 116561924391109) (lf 1062947377252237362) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 111060607123476) (lf 1777873) (lf 1777873)) (lf 3440941)) (node (node (lf 11879686289) (lf 7822230227550390878248) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 882790193923571720) (lf 14027448523) (lf 14027448523)) (node (lf 139654084772014) (lf 7453367401470543560740) (lf 139654084772014) (lf 139654084772014)) (lf 3375473))) (node (node (node (lf 936845490254913676) (lf 9371657641756916432920) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622809) (lf 9298140900131284402234) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 90169349013516) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 129754318340146) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127663781805736230924) (lf 9371657643955939688476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341879) (lf 909815645347594260) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1098993765584617486) (lf 14832853149) (lf 14832853149)) (lf 3482023)) (node (node (lf 129205167038635) (lf 8043564129339985739806) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033081294923) (lf 16510099574) (lf 50033081294923) (lf 50033081294923)) (node (lf 1099008066820014244) (lf 13153894422) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440961)) (node (node (lf 133053390684339) (lf 8043618178033072422952) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948559) (lf 97859890626568) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 137449960325156) (lf 16846348531) (lf 16846348531)) (lf 3162491)))) (node (node (node (node (lf 303117) (lf 3539327) (lf 303117) (lf 303117)) (node (lf 134702322458773) (lf 7379508373079091216430) (lf 134702322458773) (lf 134702322458773)) (node (lf 133055538430163) (lf 13153894408) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104933028021) (lf 13556596774) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447000599) (lf 7379481339386699038744) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 107762944606216) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 7748434228663000907788) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072701) (lf 137452510462026) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 6863008536317934354460) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056829) (lf 90170758316068) (lf 1056829) (lf 1056829)) (node (lf 17114587355) (lf 7748371182666264117268) (lf 17114587355) (lf 17114587355)) (lf 3424537)) (node (node (lf 130304007577741) (lf 9150422816960100646942) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 81365202747400) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788193594314162220) (lf 10335076378) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3359055))) (node (node (node (lf 42333143965709) (lf 9150404794865009737744) (lf 42333143965709) (lf 42333143965709)) (node (lf 65425170161687) (lf 8043681235024925491252) (lf 65425170161687) (lf 65425170161687)) (node (lf 134704470319253) (lf 882782497342078988) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827109511223) (lf 107763548586026) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 8043618169236979400728) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1157522970164740108) (lf 1548349) (lf 1548349)) (node (lf 122610245066907) (lf 115458116829196) (lf 122610245066907) (lf 122610245066907)) (lf 9445872513899808129212)) (node (node (lf 1351717) (lf 9150485866255372320796) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 107762944606246) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 93468420816916) (lf 1056857) (lf 1056857)) (lf 3211559)) (node (node (lf 104465417232554) (lf 9298140884738121613342) (lf 104465417232554) (lf 104465417232554)) (node (lf 8707854109071898132676) (lf 9932275720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1107975676205776932) (lf 139104127393965) (lf 139104127393965)) (lf 3359067))) (node (node (node (lf 1187857) (lf 6641539518842936737816) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 9372062982216054931510) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856315822162) (lf 9395421196) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950812216) (lf 9076861027243566923818) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119859250970779) (lf 6420178592157042720796) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685058205) (lf 725164212334313492) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 311310) (lf 6241869901) (lf 6241869901)) (lf 1056881)) (node (node (lf 101166882300068) (lf 7527028273677414498334) (lf 101166882300068) (lf 101166882300068)) (node (lf 14430101705) (lf 1062957275004371012) (lf 14430101705) (lf 14430101705)) (node (lf 1712289) (lf 129752305074196) (lf 1712289) (lf 1712289)) (lf 3162419)) (node (node (lf 16174686353) (lf 9371756729744811786280) (lf 16174686353) (lf 16174686353)) (node (lf 1695947) (lf 1107970178647539720) (lf 1695947) (lf 1695947)) (node (lf 1974385) (lf 9224254832549881741348) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 1946361877) (lf 6862945483724127797272) (lf 1946361877) (lf 1946361877)) (node (lf 33539064422427) (lf 9372062992111659581512) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973286937) (lf 9224110704167666089996) (lf 5973286937) (lf 5973286937)) (node (lf 1702428837122097210) (lf 111063828348996) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 121506572230797) (lf 6715371533333206204444) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325111) (lf 17248190484) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 16778215438) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 128655344124075) (lf 7896017198347805163550) (lf 128655344124075) (lf 128655344124075)) (node (lf 120410416455883) (lf 1157559260491448428) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726091) (lf 13556596758) (lf 15906726091) (lf 15906726091)) (lf 3547567)) (node (node (lf 64324987412517) (lf 7896107275837910876200) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 129749620146184) (lf 14027432081) (lf 14027432081)) (node (lf 16846315699) (lf 882798990016725030) (lf 16846315699) (lf 16846315699)) (lf 3244411)))) (node (node (node (node (lf 565285) (lf 6715317483540607893520) (lf 565285) (lf 565285)) (node (lf 9002839869819446395028) (lf 7822320302841473335342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 1126007667169984520) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 1126015363751493670) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252047979033067543) (lf 9150368770466037219352) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 138001528610987) (lf 2105352) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072694811) (lf 9076599801972504543244) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732019261) (lf 137453047332946) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 999903581619609754) (lf 9371765730346996776988) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564861) (lf 801730902282879012) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 9224110708565712601108) (lf 14967038111) (lf 14967038111)) (lf 3162395)) (node (node (lf 130304812884109) (lf 7600959365160463040542) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 2550251528) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 97866870046746) (lf 139104127639757) (lf 139104127639757)) (lf 3162451))) (node (node (node (lf 95118293082253) (lf 9150566924451595370512) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465954169010) (lf 7896107283534492270646) (lf 104465954169010) (lf 104465954169010)) (node (lf 121510330671253) (lf 6051198665889813790732) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775538359) (lf 7748542331546732412970) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50031738740763) (lf 8043681219631762702360) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 945844441829752844) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 135249326424076) (lf 138003407855819) (lf 138003407855819)) (lf 14093889002893577273406)) (node (node (lf 125906229469349) (lf 8043735265026314502172) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 2105382) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 7453286327881157722132) (lf 1827033) (lf 1827033)) (lf 3522857)) (node (node (lf 3288670225) (lf 6641611585233067819048) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 90162369576968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 7453250307880231714852) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408225))) (node (node (node (lf 44531361882121) (lf 7526983234382605828120) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639145) (lf 8043681238323460374586) (lf 12416639145) (lf 12416639145)) (node (lf 16577667287) (lf 7231817308207136849932) (lf 16577667287) (lf 16577667287)) (node (lf 136905775554745) (lf 9076680887656518287410) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129237069845) (lf 7526983236581629083676) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091037) (lf 88520618459156) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 945863679390810126) (lf 8389369941) (lf 8389369941)) (lf 2105585)) (node (node (lf 101166882300068) (lf 8043537107742221467678) (lf 101166882300068) (lf 101166882300068)) (node (lf 14362984648) (lf 1157540566511796298) (lf 14362984648) (lf 14362984648)) (node (lf 1990891) (lf 9224480003735157653524) (lf 1990891) (lf 1990891)) (lf 3309875)) (node (node (lf 168229171789875) (lf 7896026211044618059816) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 801730896981164040) (lf 5436465169) (lf 5436465169)) (node (lf 16175177937) (lf 9076707901557701165092) (lf 16175177937) (lf 16175177937)) (lf 3309941))) (node (node (node (lf 46732801155093) (lf 7822176175558769311768) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 88520082333708) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 945832893064986636) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 129755526299716) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8117414157133615939724) (lf 7895963154052764991516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 97867339808790) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 909808493555531796) (lf 6376087639) (lf 6376087639)) (lf 3375377)) (node (node (lf 90671650296583557193433100) (lf 7527091324072197799966) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119860593524939) (lf 693631310173929480) (lf 119860593524939) (lf 119860593524939)) (node (lf 1925291) (lf 15838576662) (lf 1925291) (lf 1925291)) (lf 3457353)) (node (node (lf 93091568025198314593337364) (lf 7822347321140702724136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 882798990016725000) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727597867093) (lf 1062942977795899430) (lf 68727597867093) (lf 68727597867093)) (lf 3375485)))) (node (node (node (node (lf 2751668233) (lf 6862900443329807499280) (lf 2751668233) (lf 2751668233)) (node (lf 31339772796951) (lf 9298059828740921819182) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 14093533192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040563618513076) (lf 1108015258624950310) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84628054252200188107210760) (lf 7379508360984463310872) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109979) (lf 725164211797442572) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439179) (lf 107761535320076) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 137454792163436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270367) (lf 7822257242551085383708) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 17248321572) (lf 2105535) (lf 2105535)) (node (lf 9371950412022486253726) (lf 909808493555662868) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293467)) (node (node (lf 8707709976289488437388) (lf 9150485867354883948574) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 114696) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 115459056353306) (lf 132507057823949) (lf 132507057823949)) (lf 3293523))) (node (node (node (lf 112160656195725) (lf 6420169582758764707864) (lf 112160656195725) (lf 112160656195725)) (node (lf 135252682408119) (lf 9298077847537477845046) (lf 135252682408119) (lf 135252682408119)) (node (lf 8117540287063797563540) (lf 7231790286609372577804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310421719) (lf 9224281857446180896810) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 102815008792731) (lf 9371846792941266337816) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 1098966829160628236) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 738671705165299726) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17114816703)) (node (node (lf 125356406538405) (lf 9298140883638609985564) (lf 125356406538405) (lf 125356406538405)) (node (lf 117111747322053) (lf 882798994110578730) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 8707745989688981749780) (lf 1810649) (lf 1810649)) (lf 3260715)) (node (node (lf 11879702697) (lf 7895990182247599030312) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534031) (lf 180232) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114685647) (lf 7231925407792333471780) (lf 17114685647) (lf 17114685647)) (lf 3514795))) (node (node (node (lf 82209907429036952849055752) (lf 8043492068447412797464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 8043735281518988918842) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101266) (lf 6272631652368769122316) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153058410180837560) (lf 9002920932959310135346) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85835946946058649289785356) (lf 8043492070646436053020) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228341791) (lf 801729254290505748) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 13556596750) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 163830319906859) (lf 8043555122140730982430) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027399365) (lf 1126015366369067090) (lf 14027399365) (lf 14027399365)) (node (lf 15906676901) (lf 107756703236118) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 133603213615283) (lf 7379535391378320605224) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436416017) (lf 1098968476816801800) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 9224317882944665042980) (lf 16577896691) (lf 16577896691)) (lf 3449251))) (node (node (node (lf 117110136348821) (lf 9297915701458217795608) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558541550665770) (lf 88520081375240) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 7453250294686092181516) (lf 14564368537) (lf 14564368537)) (node (lf 138005018534075) (lf 9003074065242245660740) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696870935) (lf 7379472334386467536924) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 141303082745878) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 6272586620770541846548) (lf 6376054863) (lf 6376054863)) (lf 3490065)) (node (node (lf 97318390292621) (lf 9371765731446508404766) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 801717702841434120) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7748371185964799000602) (lf 1941613) (lf 1941613)) (lf 3244363)) (node (node (lf 103915996995749) (lf 9150548923247225389096) (lf 103915996995749) (lf 103915996995749)) (node (lf 185823505596499) (lf 1107978974740693000) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407239156768820) (lf 11945787430) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3473789))))) (node (node (node (node (node (lf 303113) (lf 3408255) (lf 303113) (lf 303113)) (node (lf 101716973625493) (lf 7822320301741961707564) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089990970954121427) (lf 1098976173398310920) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664576181) (lf 1107993268392067110) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087519273109) (lf 6641611576436974796824) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 103916399583387) (lf 10804838408) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278171) (lf 9224137725765430362124) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034554964132026) (lf 129755928952906) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 34636696838159) (lf 8043564128240474112028) (lf 34636696838159) (lf 34636696838159)) (node (lf 1056831) (lf 882794047985975322) (lf 1056831) (lf 1056831)) (node (lf 8523603999) (lf 6567779561946705330196) (lf 8523603999) (lf 8523603999)) (lf 3277079)) (node (node (lf 130303739125901) (lf 7896044219945569435678) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 1098955282677071880) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639378441600868428) (lf 882790193923670042) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3457357))) (node (node (node (lf 1946296333) (lf 9297942718657935556624) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258023) (lf 8043618184630142189620) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785941) (lf 16778215432) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 8707664936990316838954) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320454292) (lf 9371765728147973521432) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9224227824150619963546) (lf 765700456734605324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139035) (lf 111060070252556) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345131228) (lf 9224480056511715786868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319069) (lf 9297996768450533867548) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 141298653020198) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 1125981278890672148) (lf 761945) (lf 761945)) (lf 3473693)) (node (node (lf 34637770711055) (lf 8043744273325080887326) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 801722100888010760) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 909817289648685092) (lf 139104127590605) (lf 139104127590605)) (lf 3359063))) (node (node (node (lf 43432789811215) (lf 6198817661073102192664) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 9371909859828724056118) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470487) (lf 9076464693983683182604) (lf 52232641470487) (lf 52232641470487)) (node (lf 1117028513516011702) (lf 134151828045866) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 119857371906203) (lf 9372062965723380514840) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107357) (lf 1318926) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 882795691481792526) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056895)) (node (node (lf 22542605918217) (lf 6715371534432717832222) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358017413317) (lf 1125997774183022642) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105561) (lf 9224281845351552991252) (lf 2105561) (lf 2105561)) (lf 3457325)) (node (node (lf 16174686381) (lf 7896017203845363302440) (lf 16174686381) (lf 16174686381)) (node (lf 14027448523) (lf 945840589646282760) (lf 14027448523) (lf 14027448523)) (node (lf 131957100495022) (lf 107763145932836) (lf 131957100495022) (lf 131957100495022)) (lf 3408241))) (node (node (node (lf 114361021759633) (lf 6420223625954293252120) (lf 114361021759633) (lf 114361021759633)) (node (lf 9150418326558640242840) (lf 9371927876426256826426) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901717) (lf 8707601870102859120652) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 134152364916786) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86322065875085) (lf 6346436651858344083484) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228243487) (lf 1157536164841340948) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 15838576654) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 102266259734699) (lf 6715425577628246376478) (lf 102266259734699) (lf 102266259734699)) (node (lf 181424653697099) (lf 17248993398) (lf 181424653697099) (lf 181424653697099)) (node (lf 974887) (lf 1098986069003108374) (lf 974887) (lf 974887)) (lf 3473729)) (node (node (lf 133053390700723) (lf 7527172394363048755240) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448465) (lf 107756703236104) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 9076861023945032040484) (lf 16577880275) (lf 16577880275)) (lf 3187075)))) (node (node (node (node (lf 565261) (lf 5829855753602429288464) (lf 565261) (lf 565261)) (node (lf 6936804533563976614036) (lf 8043618181331607306286) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133055538446547) (lf 1062957271447273480) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905641205973) (lf 1126010965704917030) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 47832447049751) (lf 7600842268271616311320) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276699) (lf 111061479538696) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626341195803) (lf 97865930522636) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084845) (lf 9224480033421971603530) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550765582) (lf 7379517370382741323804) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466993) (lf 765702107411333156) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 90169885884436) (lf 14967070879) (lf 14967070879)) (lf 3473689)) (node (node (lf 103915460010125) (lf 9297996769550045495326) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 1476509704) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441399271468) (lf 1107970178647638042) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3408207))) (node (node (node (lf 42334217707533) (lf 9297978747454954586128) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633159703) (lf 7379535399074901999670) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 9395355660) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 8707746001783609655338) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673631771) (lf 7600959361861928157208) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 882794047046451212) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356811) (lf 9224317869750525509644) (lf 138003676356811) (lf 138003676356811)) (lf 9445872510601273245884)) (node (node (lf 3020234789) (lf 9371846795140289593372) (lf 3020234789) (lf 3020234789)) (node (lf 2105521) (lf 111061479538726) (lf 2105521) (lf 2105521)) (node (lf 1056849) (lf 8707628896098669903892) (lf 1056849) (lf 1056849)) (lf 3260711)) (node (node (lf 3288719377) (lf 9371927861033094037534) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 1098959680723648520) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 1125990074983694372) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391835))) (node (node (node (lf 9346855575561) (lf 6715326495137909162008) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 9372080996614564446262) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 6051225687487578062860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259286072) (lf 9224480015829785559082) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1286173) (lf 6641539521041959993372) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 1157509776561881108) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 11408850958) (lf 8389369947) (lf 8389369947)) (lf 2105599)) (node (node (lf 11812544676) (lf 7600815249972386922526) (lf 11812544676) (lf 11812544676)) (node (lf 1695945) (lf 1157554859760517188) (lf 1695945) (lf 1695945)) (node (lf 9445732885817342951584) (lf 134150351650836) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195187)) (node (node (lf 1466419) (lf 7379517376979811090472) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 1125984577425457160) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161132188794928) (lf 7748542328248197529636) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3506545))) (node (node (node (lf 29139004497941) (lf 7379454317788934766616) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 9150548944137946316878) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 765688905285812236) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140467) (lf 115461874925636) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 121506572181645) (lf 6862945485923151052828) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 1157554856539291668) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 1108019656671526926) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 1417261) (lf 8043591150937750011934) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 76966753566728) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726059) (lf 14093533206) (lf 15906726059) (lf 15906726059)) (lf 3178821)) (node (node (lf 64324987412501) (lf 8043681228427855724584) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 134148203528200) (lf 16174948553) (lf 16174948553)) (node (lf 16309182643) (lf 909820588183601190) (lf 16309182643) (lf 16309182643)) (lf 3277179)))) (node (node (node (node (lf 1677860873) (lf 6862891436130552741904) (lf 1677860873) (lf 1677860873)) (node (lf 9002857884217955877012) (lf 7896107279136445759534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 13556596744) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461493) (lf 15838576678) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1252047979033116695) (lf 9297942723055982067736) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001528610971) (lf 725160913262510092) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 9224173754562449391628) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419804) (lf 9224435001823744327762) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 999903581619609754) (lf 7379535384781250838556) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564857) (lf 882795697723179044) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 765693303332323348) (lf 17114587343) (lf 17114587343)) (lf 3195163)) (node (node (lf 6936768500368374268044) (lf 7822320294045380313118) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 97859890429960) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 107762474844186) (lf 139104127639725) (lf 139104127639725)) (lf 3195219))) (node (node (node (lf 112711552868493) (lf 9298140877041540218896) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974287311026) (lf 8043681236124437119030) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 134705007206549) (lf 666609713215078412) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204444672215) (lf 111062083518506) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270046982769180699) (lf 8855337958876459368472) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094074925) (lf 1157540562351046668) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 137448349712396) (lf 120410684874907) (lf 120410684874907)) (lf 14093889002893308837950)) (node (node (lf 125906229502117) (lf 8043744272225569259548) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 134151224066086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 97866467393556) (lf 1827025) (lf 1827025)) (lf 3162411)) (node (node (lf 7583703081) (lf 6715398561528040243240) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898083468) (lf 2550317064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734799) (lf 7748398213060121411620) (lf 17114734799) (lf 17114734799)) (lf 3440993))) (node (node (node (lf 44533509398537) (lf 7600770210677578252312) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639129) (lf 9150485882748046737466) (lf 12416639129) (lf 12416639129)) (node (lf 14967038163) (lf 84671790792716) (lf 14967038163) (lf 14967038163)) (node (lf 1153058410315284696) (lf 7748542335944778924082) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 33537051025421) (lf 7600770212876601507868) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564735) (lf 141297176592404) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 13153894414) (lf 6241820701) (lf 6241820701)) (lf 3187075)) (node (node (lf 1400875) (lf 9150341752166807830558) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 13557309514) (lf 1646665) (lf 1646665)) (node (lf 16242262244) (lf 90162503909398) (lf 16242262244) (lf 16242262244)) (lf 3326259)) (node (node (lf 168229171806259) (lf 8043600163634562908200) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965261) (lf 882795691481792520) (lf 7583965261) (lf 7583965261)) (node (lf 16175177905) (lf 9224281854147646013476) (lf 16175177905) (lf 16175177905)) (lf 3252619))) (node (node (node (lf 99516339658901) (lf 7895963151853741735960) (lf 99516339658901) (lf 99516339658901)) (node (lf 67623924949035) (lf 10805583886) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384921) (lf 9395552268) (lf 14564384921) (lf 14564384921)) (node (lf 140204578857179) (lf 134153572876356) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8117414157133615890572) (lf 8043537106642709839900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292319) (lf 1318934) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 9932292116) (lf 6376087631) (lf 6376087631)) (lf 3408145)) (node (node (lf 90673421238059478307651596) (lf 7896026205547059920926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128656686547147) (lf 738667307118723080) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846250187) (lf 16375513110) (lf 16846250187) (lf 16846250187)) (lf 3539273)) (node (node (lf 93091568025198314593222676) (lf 9150512894450206359592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 11408850952) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 1125993373518610470) (lf 68727597867061) (lf 68727597867061)) (lf 3391869)))) (node (node (node (node (lf 22541666230281) (lf 7379409277394614468624) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772698647) (lf 7379517383576880857140) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400518164) (lf 1062964968028782600) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040563618382004) (lf 1108019656671526950) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 84628054252200188107194376) (lf 7600869289869380583448) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260044443) (lf 1157509776025010188) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139091) (lf 9002893890470824935436) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 135256305746036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 7896044218846057807900) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 1062939680670842916) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 945837291111497748) (lf 778333) (lf 778333)) (lf 3326235)) (node (node (lf 1433647) (lf 9298059819944828796958) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 135247849177096) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 135250265948186) (lf 132507057823917) (lf 132507057823917)) (lf 3342675))) (node (node (node (lf 112161729937549) (lf 6862891440528599253016) (lf 112161729937549) (lf 112161729937549)) (node (lf 135252682399922) (lf 9371864823832450269238) (lf 135252682399922) (lf 135252682399922)) (node (lf 9003002018649834406036) (lf 7453151215494289850380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310421687) (lf 115460130095146) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 120407194837147) (lf 7896134288639582126104) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 1107974028415385612) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 882786895388639246) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17114783967)) (node (node (lf 125356406571173) (lf 9371927859933582409756) (lf 125356406571173) (lf 125356406571173)) (node (lf 125907840344261) (lf 1062942979205726250) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 9002893894868871446548) (lf 1810641) (lf 1810641)) (lf 3309867)) (node (node (lf 11879702673) (lf 6715425583125804515368) (lf 11879702673) (lf 11879702673)) (node (lf 1504253957957607498) (lf 135247849242632) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 17114685615) (lf 7453286336677250744356) (lf 17114685615) (lf 17114685615)) (lf 3539297))) (node (node (node (lf 114910844559501) (lf 8855148807692109463576) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622837) (lf 8043744288718243676218) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 6567779557548658819084) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 115460666966066) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 8855148809891132719132) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8523341883) (lf 1157522970701611028) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 1098989367538040846) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 163831125213227) (lf 9297933719155262193694) (lf 163831125213227) (lf 163831125213227)) (node (lf 14564270277) (lf 17248911468) (lf 14564270277) (lf 14564270277)) (node (lf 16443547845) (lf 311318) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 102266796671155) (lf 7600896320263237877800) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 1107975676205760520) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 129753378816036) (lf 16846332147) (lf 16846332147)) (lf 3473785))) (node (node (node (lf 98966516727957) (lf 9371702677753190219800) (lf 98966516727957) (lf 98966516727957)) (node (lf 94905178124558541550665754) (lf 10804641800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 7748398199865981878284) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 9076861041537218084932) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52228882915351) (lf 8043555121041219354652) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 134151224066070) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 7231817312605183361044) (lf 8523604055) (lf 8523604055)) (lf 3522833)) (node (node (lf 103915460059301) (lf 7379535385880762466334) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 882782497342062600) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 90170288537626) (lf 68727060930637) (lf 68727060930637)) (lf 3260747)) (node (node (lf 103915996995733) (lf 9372062974519473537064) (lf 103915996995733) (lf 103915996995733)) (node (lf 120410953392339) (lf 1125993373518610440) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675405039931916340) (lf 1062947375842476070) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506557))))) (node (node (node (node (node (lf 565257) (lf 3473791) (lf 565257) (lf 565257)) (node (lf 134702591025301) (lf 7896107278036934131756) (lf 134702591025301) (lf 134702591025301)) (node (lf 119861130461395) (lf 1107983372787269640) (lf 119861130461395) (lf 119861130461395)) (node (lf 134706483601589) (lf 1126007667169984550) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650343447) (lf 6715398552731947221016) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393259) (lf 93469293232136) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978075) (lf 7231925394598193938444) (lf 67626206978075) (lf 67626206978075)) (node (lf 9298289549712696230074) (lf 134153975529546) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52228882882575) (lf 6862999529118679597084) (lf 52228882882575) (lf 52228882882575)) (node (lf 499769) (lf 1157532866709061658) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 7231862348601457147924) (lf 14967070935) (lf 14967070935)) (lf 3375385)) (node (node (lf 97318390243469) (lf 8043618172535514284062) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1107962482066030600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441600868396) (lf 909811792090546202) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3490125))) (node (node (node (lf 5167521805) (lf 7527091316375616405520) (lf 5167521805) (lf 5167521805)) (node (lf 65424633258007) (lf 7822320306140008218676) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 1108015258624950280) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523817079) (lf 7453367404769078444074) (lf 8523817079) (lf 8523817079))) (node (node (lf 118759605141657) (lf 7379535382582227583000) (lf 118759605141657) (lf 118759605141657)) (node (lf 9224218816401005428890) (lf 801729253753634828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 9076707888363561631756) (lf 122610245066955) (lf 122610245066955)) (lf 9445872513900345131196)) (node (node (lf 1319065) (lf 9371783744745506291740) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 97867339808806) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 7231889370199221420052) (lf 761937) (lf 761937)) (lf 3490077)) (node (node (lf 11879702699) (lf 8855419026968287068190) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 882786895388639240) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 945846087204519972) (lf 139104127590573) (lf 139104127590573)) (lf 3424599))) (node (node (node (lf 43433863553039) (lf 6346391613663047041048) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 9371927874227233570870) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 9224038646573628030988) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050661371592886) (lf 135251339690026) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 981886983952629915) (lf 6198817663272125448220) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091067) (lf 2105358) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 11006148622) (lf 1810525) (lf 1810525)) (lf 1056893)) (node (node (lf 10920724719606218129416) (lf 6862945487022662680606) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125358554284229) (lf 945863684692525124) (lf 125358554284229) (lf 125358554284229)) (node (lf 1777825) (lf 115458653700116) (lf 1777825) (lf 1777825)) (lf 3506477)) (node (node (lf 11879653521) (lf 8043591156435308150824) (lf 11879653521) (lf 11879653521)) (node (lf 1712335) (lf 10334978056) (lf 1712335) (lf 1712335)) (node (lf 139654084542638) (lf 8707745998485074772004) (lf 139654084542638) (lf 139654084542638)) (lf 3441009))) (node (node (node (lf 936845490254913676) (lf 6641584554839210524696) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1531963) (lf 9150539933640156676168) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 9002749775282748817420) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936701104218) (lf 135251876560946) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 103914386186389) (lf 6420223628153316507676) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 945844442366623764) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 16375513102) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 128654538801323) (lf 6862999530218191224862) (lf 128654538801323) (lf 128654538801323)) (node (lf 181425459003467) (lf 16778535034) (lf 181425459003467) (lf 181425459003467)) (node (lf 1941739) (lf 1107993268392067094) (lf 1941739) (lf 1941739)) (lf 3506497)) (node (node (lf 1482805) (lf 7600959370658021179432) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 115454224154632) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 9224480012531250675748) (lf 16577880243) (lf 16577880243)) (lf 3195259)))) (node (node (node (node (lf 303125) (lf 6715299469142098378768) (lf 303125) (lf 303125)) (node (lf 9002857885867424759972) (lf 7527172397661583638574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1098986069003108360) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 14093533222) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1252030385236410391) (lf 7895990173451506008088) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001528610995) (lf 115459526115336) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694859) (lf 8707664920497642422284) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084829) (lf 129756465823826) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 104464343359642) (lf 7527091322972686172188) (lf 104464343359642) (lf 104464343359642)) (node (lf 1056825) (lf 1157518573728776228) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 8707601874500905631764) (lf 14967038159) (lf 14967038159)) (lf 3490073)) (node (node (lf 130304812884133) (lf 9371783745845017919518) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 84664140283912) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 1125984577425555482) (lf 132507057873101) (lf 132507057873101)) (lf 3457359))) (node (node (node (lf 5167620109) (lf 9371765723749927010320) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669491) (lf 8043618185729653817398) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 666609712141336588) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975031351) (lf 9076680883258471776298) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859676187) (lf 7822320290746845429784) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 882782501436162060) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 129751768203276) (lf 122610245001371) (lf 122610245001371)) (lf 14093889002893577470014)) (node (node (lf 99517413531813) (lf 8043699236229295472668) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 115459526115366) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 9224137730163476873236) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424553)) (node (node (lf 3288702993) (lf 7379472340983537303592) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 1107966880112607240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 6567806592340562624548) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3318163))) (node (node (node (lf 26939175854089) (lf 6862900447727854010392) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 7822320309438543102010) (lf 8120639513) (lf 8120639513)) (node (lf 14564384979) (lf 693631310979350540) (lf 14564384979) (lf 14564384979)) (node (lf 13872528070710125068344) (lf 107764085456946) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 15944730714125) (lf 6862900449926877265948) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 738678859507204116) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 882803388063301646) (lf 6241869853) (lf 6241869853)) (lf 2105597)) (node (node (lf 12349415588) (lf 7822176178857304195102) (lf 12349415588) (lf 12349415588)) (node (lf 1761481) (lf 1098986072023400516) (lf 1761481) (lf 1761481)) (node (lf 1925349) (lf 135249863294996) (lf 1925349) (lf 1925349)) (lf 3227955)) (node (node (lf 32439284441139) (lf 7600878305864728363048) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827023) (lf 90162503909384) (lf 1827023) (lf 1827023)) (node (lf 1657395039200477232) (lf 111061680865316) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3539313))) (node (node (node (lf 46731190542357) (lf 7527028270378879615000) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 9371909873022863589454) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 801717702841647116) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140459) (lf 9076743947946906239044) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8117288054694580748428) (lf 7379454319987958022172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325087) (lf 1125988427461771284) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 738671705165316116) (lf 16980353181) (lf 16980353181)) (lf 3244303)) (node (node (lf 59926403964965) (lf 9297969747952281223198) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314784459) (lf 666609712007053320) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056427) (lf 1062964968028782614) (lf 2056427) (lf 2056427)) (lf 3408201)) (node (node (lf 64324987297813) (lf 9150485872852442087464) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 135247849373704) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056519836713138) (lf 945849385739436070) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309947)))) (node (node (node (node (lf 2751602697) (lf 8043483056850111528976) (lf 2751602697) (lf 2751602697)) (node (lf 9002857885867424645268) (lf 8043681231726390607918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 1098989367538040840) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664330421) (lf 16375513126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13745439023113) (lf 9371729699350954491928) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 666609719321985036) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 7453367388276404027404) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419772) (lf 134156257230956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122058542678175) (lf 7527109337371195686940) (lf 122058542678175) (lf 122058542678175)) (node (lf 1564849) (lf 1157532867380150308) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 801722100888158228) (lf 14966972575) (lf 14966972575)) (lf 3244315)) (node (node (lf 8707709976289488486564) (lf 7896107270340352737310) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629963) (lf 107756703039496) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307900154029) (lf 9076680874462378754074) (lf 130307900154029) (lf 130307900154029)) (lf 3227987))) (node (node (node (lf 112711552966797) (lf 5829873772398985314328) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311026) (lf 9150485880549023481910) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 134704470204565) (lf 6272559594774731063308) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672183) (lf 8707773023381373927466) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270064576834273307) (lf 9150485864056349065240) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094074909) (lf 10805673996) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 9076897039547911536652) (lf 138003407855771) (lf 138003407855771)) (lf 17114816759)) (node (node (lf 98967590600869) (lf 8855419025868775440412) (lf 98967590600869) (lf 98967590600869)) (node (lf 5704884293) (lf 137449758998566) (lf 5704884293) (lf 5704884293)) (node (lf 2105567) (lf 7453367392674450538516) (lf 2105567) (lf 2105567)) (lf 3195179)) (node (node (lf 7583703057) (lf 7379481348182792060968) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 93461307113480) (lf 1695823) (lf 1695823)) (node (lf 17114734767) (lf 93469494558756) (lf 17114734767) (lf 17114734767)) (lf 3473761))) (node (node (node (lf 82209907429036952849072140) (lf 7822131139562495524888) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 8043699252721969889338) (lf 16711622839) (lf 16711622839)) (node (lf 16577650899) (lf 9076491715581447454732) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302812229816) (lf 111062620389426) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237069837) (lf 7822131141761518780444) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341815) (lf 765700457271476244) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 1107993268392067086) (lf 8389369933) (lf 8389369933)) (lf 3219847)) (node (node (lf 32438747504683) (lf 6862963501421172195358) (lf 32438747504683) (lf 32438747504683)) (node (lf 1477229061658452036) (lf 17248632906) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16443613413) (lf 882795691481792534) (lf 16443613413) (lf 16443613413)) (lf 3391797)) (node (node (lf 102816619602099) (lf 9150404808059149271080) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 909817289648668680) (lf 5436448785) (lf 5436448785)) (node (lf 16174948529) (lf 115459727441956) (lf 16174948529) (lf 16174948529)) (lf 3408249))) (node (node (node (lf 117108525703317) (lf 8043537104443686584344) (lf 117108525703317) (lf 117108525703317)) (node (lf 67623924949019) (lf 88520619204628) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 6567806579146423091212) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791643) (lf 135253084520516) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1302559) (lf 9371702679952213475356) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 2105366) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 6051225691885624573972) (lf 8523604059) (lf 8523604059)) (lf 3440913)) (node (node (lf 90673421238059478307602444) (lf 8043600158137004769310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128657491853515) (lf 76968364179464) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846250155) (lf 16509747222) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 101716973740197) (lf 7896161319033439420456) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618231379) (lf 1062942977795899400) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 882803388063301670) (lf 66528305913909) (lf 66528305913909)) (lf 3416479)))) (node (node (node (node (lf 40133852274697) (lf 8043492064049366286352) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307680295) (lf 7896026217641687826484) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 15838576648) (lf 119311307530437) (lf 119311307530437)) (node (lf 9150688575524852891828) (lf 7231925411090868355114) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 119309428007061) (lf 7896017195049270280216) (lf 119309428007061) (lf 119309428007061)) (node (lf 7010609527555859234970) (lf 738678858970333196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439131) (lf 9076680866765797359628) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 137455329034356) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270361) (lf 8043618171436002656284) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 1125990077601628196) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 9932423188) (lf 778329) (lf 778329)) (lf 3375389)) (node (node (lf 26941189349415) (lf 8043699237328807100446) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 81365337014280) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 137449289236506) (lf 139104396091597) (lf 139104396091597)) (lf 3391829))) (node (node (node (lf 112161730035853) (lf 7379400274593406222360) (lf 112161730035853) (lf 112161730035853)) (node (lf 1515577) (lf 7896134305132256542774) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834291348) (lf 7748299120674179547148) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310192311) (lf 8707809052178392956970) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120409073885339) (lf 8043708241229526974488) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 1125988426924900364) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 909808493555515406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114783935)) (node (node (lf 3691372583) (lf 6346436652957855711262) (lf 3691372583) (lf 3691372583)) (node (lf 125908377215173) (lf 1125993376136511530) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105565) (lf 9076680871163843870740) (lf 2105565) (lf 2105565)) (lf 3375405)) (node (node (lf 16174686383) (lf 7379508369780556333096) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623630) (lf 738675003700232200) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114456239) (lf 97867541135396) (lf 17114456239) (lf 17114456239)) (lf 3178861))) (node (node (node (lf 96767761850508) (lf 9150296712871999160344) (lf 96767761850508) (lf 96767761850508)) (node (lf 12416524441) (lf 8855419042361449857082) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 7231862344203410636812) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 8707809056576439468082) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736280084) (lf 9150296715071022415900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 882794047583322132) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 14093533198) (lf 14832853197) (lf 14832853197)) (lf 3416479)) (node (node (lf 163831125229611) (lf 6862972508620426952734) (lf 163831125229611) (lf 163831125229611)) (node (lf 118761216090308) (lf 17248977012) (lf 118761216090308) (lf 118761216090308)) (node (lf 16443547813) (lf 129749620146198) (lf 16443547813) (lf 16443547813)) (lf 3375425)) (node (node (lf 1089973376620331187) (lf 7822257249148155150376) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448525) (lf 1125990074983677960) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 134151425392676) (lf 16443662547) (lf 16443662547)) (lf 3506553))) (node (node (node (lf 116558702772373) (lf 6420241640352802766872) (lf 116558702772373) (lf 116558702772373)) (node (lf 103916399648939) (lf 88520618311688) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 93467883945996) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134042) (lf 9076897070334237114436) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 34636696870927) (lf 9297933718055750565916) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 137449758998550) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 84672327663636) (lf 6376054815) (lf 6376054815)) (lf 3162391)) (node (node (lf 95119232770189) (lf 7527109338470707314718) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688581) (lf 909804095508938760) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 9224110711864247484442) (lf 68727060930605) (lf 68727060930605)) (lf 3293515)) (node (node (lf 99517816152213) (lf 9371765739143089799212) (lf 99517816152213) (lf 99517816152213)) (node (lf 133605092925651) (lf 882803388063301640) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675407238955171892) (lf 1125997771565187110) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p26978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40018121009e036400b801501f21c142fd80cd00a2012c00384fb00921bac37686d50dae1efc38a877901720da41588a970e2700e459c803a89f7001400080030242013c06c8017002a03e438285fb019a012c00384fb05620afc05c87130e321b5436d87bf0efa2c4c01c803b06f60d9c59ccb3902fe06146ee47e78d6e14062b785c089f7001400080030242013c06c8017002a03e438285fb045208741348051000e36f429486e90eb61e2c4008e250a0202e438a87190dae1b6c380877d012213ec1de836709b20e2407187850f961c92280c001000604840278017002a1c1429486e910021e2c3ad821d045236f40e680cd00a2012c13d8705045208b428086670fce1fb436b86db0e021df404884fb077a00ec716c37b06cd140636285010d6938963828229043a389405c87130daa1efc39685869c4b1c1411481cd04f61c14114821d045a1cb42c387bf0daa1bfc3f180910cce13ec6e8c6c50d6914a638f875f0a5136f636384db0622038c3b087c38fee1c82396c6cb0b9e0c443e487cb0ec917ee15d81730e821d1436f86e30ec21c94294c72d04d509a606c80cd01f2005402780510242012c00180070002001429487c3033a011c2fd8223011e1bfc38086d50dae1efc3a6877903aa099c13480b106d22a5c01c803b167205fc0c2816b0ae2374259ccb3903220e6c6d94b399c6e0e547164a979c4a1b1c36585868bf7033400a8121009617ec15f8005000e012c59c8dbd00760dec1b28a970eed3886214840a9c3f02e438c86db0efa0da26dec039007636f40bf8e1f072a38826decdbb072a36f22fdc005000e033459c85fb0006000409f808f0dfe1c0436a86d70f7e1de471287d38fa60d92712c78309b6038c39087250dbe1b8c3e287850b9e0e142c447838b1a161c26c83850b9e1e0c3fb87c4996f1e5c3f5c7d50fd51f0e07c80d9019a1f0a59cc039167237040c28dae967306440bf8e248f87012c00b80150e0a088c3e14b138b1a1f4e1bd803a8f87001401c8e2302fe36fa2fdcb39162616160bf80388a530334025816d007109ae10e82290621036606680f9002a005c02780510242000c0038001000a06843828219044608b42c28529061609ac15b82bf01b2056439a87370e761b5436b86db0f7e1f4437687010e32012404880b9076e13ec22087c30bf61f4c6488c4303c217842f38cb69887310c619820318cd310e10081ff18852abe2af85548fa7012c0018007000a1f4c01c803b155e37741d385a90b2e372469dc5e70aa92abe0c88353155e34ec73e8e7b04062d0e2f381e0955f0cec74b8d4b0416020a2fdc5fb0bfe11841fb852f08961ec4550c8030f491f4e0258007000a1f4c01c47c39542161c1b185cf077a1f0c554c8030f151f4e01d8e6303220e9c6dd45298b0a005c00a80f903421c14116821900060014557826704f202c42948ab915511e6e1fc879b0bfe1b743e94aa9802e00540d0870504520874111804f00a20484001800115520c443af87610dd21b7c3c5872101c6147426c8e508a53005c00a81a10e0a08b410c8003000a14a455cc1dd03ca179c2f58de703fe354a294c017002a06843828229043a088c02781210006000400285291572038c39086df0ec20c4436386cb162606445a1815b0b0e3b2639a8e598fca1efa294c017002a06843828229043a033402780510242012c001800100820dec29480e30e3e1c8437486df0f161d8418885231ca114a61bd81a10e0a08a410e85289923324c5538c911872317464385db086e1584105861f010a194432980a68a53147429483110ebe1ba43c58e518342056c39b873d0dae1b74376877f00920d9c1de4ab9819a012c003800509b2136c5508e511572056c75583669ca300ec1ca839b1ca12ae672c81911b792abe2c28017002a03e40d0870504520874116804f00a20484001800102b21cdc39d86d70f821bb438087190092024405c84fb099e038c38f87210dd21b7c3c587a50ec20ef418884910a56112a550c15b0e6a2a5e36a87bf0b19161600b801501f206843828229043a088c066804f0242000c0038001000a05b415d858501c61c8436f876106222ae45578aa115522a5c2b081ff02792ae602580388f23082c09e458581f2005400b81a10e0a08b410e82290f22024415d80050002048402780510a3a149429484cf09aa136426d83110ebe1d843b286e90dbe1b8c3d287410f9205dc2e7844b0b0a0fe43df87e50f251e4615d800500060004090804f02da0684066805100961bfc38087030daa1b5c36c87bf0e6e1de4377804902be02c43c880e30e421c9436f86e30ec21d1418881770d8e1b2c2c2837b00822ae23c8c51d0a52136418883670ed20ef437387909d8f1d5c3ac86df0dc21d8439183110e5b14a407147058282023c39687c10e093abe36986cf0d9a0cb418d856f1d5e17ac34082990356170a762c1a102bd3b0e1b48ec19d56057a757cec10bc63aba760c56516c93afe07c80b900921c5475ec7e90dd93aee2f485549d731fa43ca477b8faa1dea75bc39506913ac60e98eb107f13ad63d7879a8f331f043cc4eb387f60754758c79b0f5e1d4a757c6d10d9a0ca418d82330c853ab60f581d294e31f043a8462d8c5a29c2755c73d1d531ebc3bf476d8fca1db2753c6d10d9a115c32047398faa1ce2395c7e90e55) (q (ReplayFast.packedGroup 6 0x15842aa85e51916124c2f88c39154e2aac32e80ab0f5a099c158816902d63b1c0be8179030206a40f886a70662043c102896e8f5b02e4335871b0f4b1ebc3f747038be22aac32e83cb06160dd426f838b072612fc3528c8f0a16143434685c90b8225740dc85d88dff09dc3d2452984d6069400b801501b2000429486ff01f215942a9870304461e943828267033a05aa381cc930bc6325237fc0f901b2069413585290f5a005c00a80f9000e0004002870304461e94047870504ce1c040ce80470dae05ac3bc857906d21bfa3d6c015000e000400280b10e061e96111874d811e1c0436b874d03a91c0e62e8c87192a1584333c5770aa914a62b28007000200146428c791906316c27dc5e3089509ae00280010006033406c8017002a03e42b281a50a52199c135804f02421c4c38180470f1a0004003819d002a001437f857902d6099c05c87150dae1c0427d478d86d2387c3bc82670dae07943808219011d1c0e0028001000603342b287030e2715442f38abd188a31a40ff808300fa04ec23d825f014d1bfe63086ff192d1c0e00180010e0a086410e822903ca099c05c871b0dba1fbc33586b5857e36f2294cc37154a320c2948c5a8ccf069407c856501b203340018001000a199c35a46ff8ac21bbe2b985548ccf15940018001000a199c65c8c4718d62afc294c5e70a51199e00b80150aca000c00286668d6b30dc6428aa51906316c2f5852983fe0784041807d045e111623d80a684d706942b280d90006001c000848304d6124c24a844500021bbc65384971945111661b8c7919061c0c63e426b8906069407c856501b200041358491088a00040018017002a159400285290ccf0a642fd8ab9033a086438245299972125c65644459906125c63e426b800a000400385650a521114135819d0bf514a66548cb918d632842b885e7080911166428c7918b631ec2f58575080b15842aa426b81f2005400b8003000200143828219080a0f2c185826a880b32a461e8c610bd607fc0f0430b8af20de2135cc8518f609a62ba8378834b005407c856501b2033400c804f0242012c134826b033a0694023830b080a111400180011c3e0da415887790efa1b5c36d87010fda0244047821d0a5236f4374866710021b1427e86b4888b073400a81210dfe0da2221c445088614ba37fc00300021de43be86d70db61c0438c878c880b120c24884950809148e6da8e211a05101600a85650096001401c803b0a461012375c6d70ef20d92291c17f0bf6376c6f384978bca125a202c007080a38c47178e290bd6125e22b840c880b0dec001800506ca1de436b87010122110424b85eb070a0d042b084051b69125e7208e4d0a4634ba1c2c5eb06c50c2e0ce80cd0156000c00380050e261bfc2bd83850cba00e401d830b092e05fc0bd86eb162e370c2b883cb071e17642e246eb89be0e546e98d090982130c2f384590852102224bc49706de0e541b58e2f1b62349c2e485e7031a07fc35f82a503c513ee09f808e861700e401d830b02fe13ec6e186d98ae21baa27dc3951632374c2b985e702d61554145833d021e2662185c497072a0c2a24bce391b6634a42f3818d03fe078c0f0823105490e160668007000a0e1401c803b09f605fc36c836f072a125c0b544fb89f60dbc1ca836b1c6238bc35b85c88f1b02e404782b104f614a43c1c8030eb51bfe24180cd0006001c00286ff092600e401d878302fe1bbc6e98d091b861c0c6e647838f06389c185c30b0f1715c41bc4783872a38e46948e330e07179c71046ff890603340038005070b00e401d838502fe1b64377c5790dd70f2c1bc46d99baa17ee2b9829902d50e1627d83cb070913ee71c8db31c4e38ec2f3844b8ac20d8e2b7855486170f2c713426b84d60afc18580050002000c090804f01b2005c00a80f90e0a17ec06680510096001c1b180490dd61bb436a86d70f7e1de43e980cd0f061c4a1b1c4fb090603e413480d9019a012c0038005076e0d8c3898491092a005c00a8705045a08640258003000e001401c803b08961b640bf81851bca115c6ec46d98db238bc22b8e288db30e9c71f8d2d1c96148e2f28e20889700ec01c85230da6168c36c436389f60edc13582bf0616133c0588483002e005407c8705045208b410c826901b2033402881210096000c00380050af60d8c3df86d50dfe1f8c04884410896124424a80390076148c36986d987d207142ec44978532372a225c4f5077a1e2c3c6878f0dd21b7c37187b10f5a201c29786b5088619a424b436384d60afc18584fb000a00040018121009e036400b801501f21c142fd844b06c616322c5c6b70c91148e01c803b0a462ae40b081630b89148e2c5852306a5162e71887e71c5d148e19d84071c79112e0028001000604840278017002a1c142fd8051000e1e0a1c2c39506f215d4718426b89f6133c00280010006048402780d9002e005407c87050bf608a410e80cd1b7a14a407186e90e421c943c587a50dbe1b8c3b0878504d61b2c2958523002e005407c8705045a012c0038005070a012437586ef0daa1b643df87030122161c22584910e250e16365852b0a46005c00a80f900a2012c0038001000a0e1454b86d50f7e162c01c803b162605fc0c28b1c96272cec1d38b3c952f1c1411686ff0122112c24883bc870b0d8c1c244fb800a) (ReplayFast.packedGroup 6 0x162642786ff12f9087605380d901f202ac00a80170006063410e8589062a0c9c14f810f1556172e4a3825f109d162610e8187031a03e40558015002e1b7409785890b960284422811105de143443580b110ed1b7610e8187031a029c07c80ab002a005c00180070dba04ec2c485cb0ac202846988d27108a09cc177886a8dbb087406c86dc9557345c1398d148f7f148c1398adb15ba0cc2381c72706221b943b346dd8262000c1b18d248897048c093884e86db2b4c56a8330843b08741b08191019a03e40558019002e012c01d836d062a0c9c102810f00fa020c12f84e5027625242b083e707550db60668017002a006405580f9014e0634225821d030e06440b68405026a0db236ac4eb0d59172e2c4810f066221142a286ec8b13048c093884486db012c066803b06f602c405380d906da1c0c13983671bfe37f43bb877f0daa1b743df873d0b12056c2e5819d0ade1aec2e1470386c637d21b6c36d04e62ca4593833086db2c8c5928330843b05b405380cd01f2012c001800706da1c0c56c803b043a0e545558d3095b334a46998aab84e602e4222815c8e07029c381804b019a00ec00b8015003202ac07c80a7031a112c06c8007072a37dc1398dea8e07005c00a8019015603e4066818d089603646f682731bf1112e2258ad9062a0c9c102810f00fa097c4a3444b853e09ac18a8405025e252437f884486db029c066804b0076112c1b6452985d60a7a1b6c4830322063407c80ab0032005400b8003000e1c0c1b68529072a0e642ba8ae10d0e2abc3564529800e000c2948d3686db063414f826b062a0c6417680a10fa6211402385290262215469b836d0aa9112e02580cd007603640038aab0096033401d80b1090606440c680a70156006400a801708960e641c7857506f22b9456c86870d120c9c19482050d5a145404184310a992b9614f831506360bc4202867f04161ab2225c0d9000e112c7004ad9880a04bc43586ff13b5101603e840501051f4e4b086ff1091029e06c80cd01f2005402580a7007200ec0bd8185030605fc00287d30bd636b23e9c37b0006001c00287d30432023c38086d70ef22b646d28367090612445728d131a16341c568857705321a1c205842708461ab2572cae51b9638846ed4ae58aee0a6434381e30d9e13ac10186ac95b30e546d147d383ca078414582991a262c7c5908ad88e0735041ca8d44843b34a41ca8d26814f087406680f9002a000c00280a70aa2179c2f585ed15ca1c0c6f387d31bb52b966a98d490fa7111c048878d87f63ae4380470383fe01f4041813b0db7097c20244458e3205663e0873a814f087406c80cd01f2005405387030f1a0054025800502b2086404787010dae1cdc3bc87d302da056c6d041598156005c02581e503c2099c13580b90e321b6c39d877d0fa60b041338003000a05b422281591b72340c5868b0f051e2b660fc83308e07029c10e80d9019a03e400a87030f1b011c3c64703802a012c00187030432023c38086d70e2a1cdc3bc80b904ce078c0ff87d302da056c68a47038156005c025800303ca0784133826b03fe07dc05c87190db61cec3be87030fa738b402047038582099c0b68187025e05644a082ed0a4511160dc81c11281029e05380d9019a012c00380050076368c0028702814f087406c80cd01f202ac00c8015002e012c0018007007200ec05384450432023c38086d70e2a02e413381e303fe3462294c3950ac20d8c6a2421d81b214a424887d30439101623d86ec843b14a4248821d008e02c424180d9019a03e40558404957307fc03e452395ae2b6419844058096000c0038005007200ec0b6837b080a2ae42918dea95730d94375ceab02b91016025803b06f600e400a80170006101410c808f0dd61c02202c1e503c209ac202452981b2033402580070a5200ec2f58aab9c1a0e547034a978ab21552294c0d9019a012c0038005007614a46d18703872a3692294c0cd009600e40b6803b0162036407c80ab0032005400b8003000e029c10c808f0e021b5c39b844502ba37aa222c395088a07fc68d44458ac20e5409d870304a601f40418b2d0889029e0f281e10a5209ac0ff812f03ee0e544a4884515be029a382c5eb0aa91c0e1ca8d1a8dff049c053c47f014d10160fb8405025e102c206884508de1bb609380a6843b02c406c80cd01f200540258003000e001401c803b02da08740ac87370dae1bb438080490122023c10c8441076e120c38186ff09221c143e9c5eb0bda384a382c40d03ca07846d384058586061c0ff81f71a922b9c57484048e070e541bc85530aea07846a081ff1b951bfe6d285290bce17ac2f68e8d088e3a0a294c1e503c20b0c0c381ff03ee35145728ae3080b0a3c198421d800e37ac1ca821c84d7048c177810e843b120c0018007000a08742a98ded092234547108dee843b120c10e849104d617ac2f68e4084d715542b08522843b38ec6d98e270bd610120d2c68d0f590366294826b034a000400b801501f21bfc2b28c9301b231dc0038005000603346488573009e048410e819d008e00040038c87000a31742b085550bca322c24980ab02ce05ac0b682670e06387c644421d80021bfc2b28c9318ee001c0028003019a3244382821d04521f4a4b7c3f912bb0d9c3f1c77b0f2d1f4e00080030d6a001c643800518ba))) (q (q (ReplayFast.packedGroup 6 0xadc36a85cb05460a940e6815503e21d6476386e105be1d0c424817302c2211a098c31d062a08fc12d825f04aa2c3c4a3894512860a8c15282b7039a05540f887591d8e1b8416f8743128205cc0b0893e81b3029c06c80f90032005400b804f00a204840258003000e000400287bf0b1221140988c3510a2000c003800108961974066807f163e31c2225c003000e00040028b17089607f41608209109e09dc62e444b95ce211c42880cd0896080c0ff807f15462b9462f452387f202e43cb841b8faa1c5a098c0150f7e03e400c80050002001c001804b0242014400b80a70b12211429183170262054c025812101f21efc2c48b268263012c00a8017108a222418b8153002a212c15b831b06260b5432e80cd0156013c090804b0006001c00080050b0a00e40988d2704f2213c17582a7109a07341208ae88263005400b884502620064428865d01560484001800700022c841a48eb708360e941fa84930986216a590c04b019a005400c885115b200ea444c317162e22240a44b1f86360c5c1898433086e2c7c35482bf10c12c5e066807c8a4700543df801910a2005c422865d019a012c0018007000a148c5938b171a0e2ca45904b17819a2c5c594c2c900712c5e0668b17038200e258bc0cd162e2ca403f4b17962e2c541984b29819a0cec01d4b27908a222606685808a47005400b88450cba012c0018007000a148c03e8d07164200e40c182c31112340a590cacf15a20cc40e081c90082211c42e83a5074e343c3558b208a47161401c81c1031a01f42914b258a760d7a291c65d0156148c152888984f2213a2c4c0cd024e0284376847b08fe22240418949062e162456ac1530b0304bc01c40a781b203e40558015002e000c0038001000a029c2c0831515b60334592884504b22b52592c25b04be316409d856118e12c862bf8860963f10cc19d843710a6136407187250dc61e141c4857b0d5a21842be885d07db0fb42ec4581800a00040038003024201440278017002a006406c80a70f7e160418b80f90b1205444224ae5857610cc19d885309b2038c39286e30e8a05dc2bd85830d5a218256ac07d18692a7e149816a8b130c6406680a10dda117423d847f090211d40418949132e26544cd84d50d9216244ac82bb15c9162618b8313025e317c0cd83470b520d0a2c0c0f90b01112e15d8851089605540b987450dc61c9407184d509b2215c429833b18e116060668889108a21442c488471632160461a82bb10a2033403f8477153e05540b987450dc61c9407184d915aa214a54fc44b0582082458f884e889702ac54f844a963f316c1398c5c953f31b41398c6e8b032c6461a884700fe07fc0fe8aa3153e317c635833106760cfc0e4885310ba16046328b1d8ad216c258cc07d187630cc586c561027916260e0858915ce01f454c8c33152a05f41984ae783820b240978aa3153e0cc22c4c1c101562c3403e8ae7186e30e41398588961b0704164812f03292b9e03e8c4715322a542f583310586078a444c0cd0dda222422e847b08fe120423a8959132e26544cd82bb09aa1b24572c0e30e421c8c36f86e10f661e8422184168dab0adc586441b856e064456c885709aa038c39186e10f42106c2f885f90daa2182555c1270dda15141984891874e065a10ec7db0eb1029e05380cd01f202ac00c8015002e013c0258003000e0004002821d007200ec0bf8891062a2b6c555884510a20964129807d109a34146898d07044e15dc19e8d110bc61552555c12104be2c3c4a3894902c22504023834d12992246066804b007205fc0bd87bf1122054c4224891819a00e40bf817b0dda11fc0a989489113049c57280a08f7f02ac0918889021d087605380f90156005400b804f0242000c0008005043a08fc18a831d15b60a7c2e582b1161e211412c825310962c34426421d843a029c06c80cd01f202ac00c8015002e013c090804b0006001c00080050f7e0c645738889108a214458c8891155600e2448c31301563414681820d04e6212c448884e955702ac097884b11222aac4274891856e0c4c16a82a705d619c44268861048236f2444c0ab111202c44484ae78aa2033405086ed0a6611ec23f8111010625241a38039025e2c4c2ee8dca8f7f03340558adb15ce21144288b19007202ac2c481c10f7e063468282731a052c6603f807d0c0e11dc5898ad500812c4e09782c9041d2b9e066812701422b9401c421d814e033407c80ab002a005c027812100060004002821d15ce0c5418e8adb053e172c587884504b2094c03e884b109a073c6824b0f856208fc12d825f04aa250c4a28b0d839e0b5c574cec703e12b9e10e80a7019a03e40558019002a012c0018007000a2b9c6828d031a26341c13980390b120c4c18b8197152f15a454b4ae7843a029c06680f90032005400b804b000e001401c80ab15d20c4c18b8197161a01fc03e820f0aae2b9a586c6ed08f61204041820f0aae18642ca855495d32b6c57288450382054a573c4370aaa15a46e54ae5824e1bb42a2847b08fe020c4a48add85920704198458995b6112c1618588843b0334025821d007122fe09380a091230c6408882f90a66143428b86ed1122011c45f4adb8246043a56cc47715ab0f9c569c33b06bd222618c811105de0be429985170dda1b7645480471111112e14f844b021e) (ReplayFast.packedGroup 6 0x14dc38a88e78a1a032242ec123022e1464289850d0a6e14c4278812110ba219c41c887d10ee21d415b80db0d8a133c38f8721082e1ba436f88730f561ecc22184990cba199432f886b10f60b1c472c6090d51217609181170a1a14dc56d804b0e2a03223d0c6c50e9b228444d8863114d1c5609180a703820b0c19840a780722c62048c12301ee023c00c8017009e01440908003000e00040028091047e0c54192825b04be09541318adb022e13c4299850d0a26145c28c80a30e2a029c05d80770e9a1e8443189d513a6105c4e847a193c2278c20b89de8e9b271c4e184171389029e00b8715014e032238ac6c50d9227f2053c267011e005400b804f00a204840018001000a029c38a874d01b623dc47988e911d60b8c4ce474d8006001439087230dbe1b843b0875906221e840f882210e991e864e582e313791c5638a88e9056a214c472479f8dc21f6238ac2b7138e27244e284cf08c21c0606e86718a5e1c843fb87b2814f04840538671056e036c39087230dbe1b843b08759062207c411089d905ce26d2338c8f1008e239a053c9b3008e2702048c12301421bb422e85330a76151423d847f090211d4088811705aa0bbc17a82f905fa029c05e80750ce21b5c04886c50d9229aa048c7010992024451481a314651c0651581a314691b5e5338a2714621b240d1467194aa1b245278a5114a6105e2648090814f0b5405389db13de273447782b10d9209140abc70301b5029e041831705aa029c481890d125a24ac48a86c5048a054c09788fb055e055c18881730ec208ae3fb8740814f0c5c18980a701b61c8439187250dbe1b8437187b30f421d140a9812f041608ac26a8417083a1b5c338817702e615ec0ab86ad143217cc50d4671940e19c450446d794a22954338c6c9088508ae5028a4f1426055c0b940a7862e0ac415d82ab14010246279879e811f0484028804f002e005400c80f9014e023c055831515b608ac422826110be001400182591096094c42686c910c602d438a86d70e02024423084410b96214441b8329064e0c7411f804b10ba043c2f885f70bea215c43084e908ee1ab435480f30ce219cc0f0840d053e10e40c2833b0079218e16b81a290bb0484028804f002e005400c80f9014e023c055831515b608ac42282591096214415a82ad108e172c3a1c325062a214c3a1884890a705840d5422b864e0c7411f80ab0006001c002825b04be095413188c7129225144a1895508fe028c03b894f0bee119408782b5055a24fc05a87b90e2a252c36b84d10e0204c4048410f8d9207d43ab86df0ec21f5c188822b0c95023e07c8015000a00040038003024201440278017003202ac053844b021e2114460808e8f730494276803701e51e7e22f83f70a5e105c3c3c7b30e7f1fdc3cf44ef8dca1ee4297408f81f200540028001000e000c0908051009e005c00c80ab014e112c0878837024a211404782cb0e7e03c427684ef0b06214c43088470a2b0af428a473f81f200540028001000e000c0908051009e005c00c80ab014e112c0878837011e0b2c0928851108a01ec42b8583108e1cfc19881bb0fa61d0e023834d10a91cfe36786d10da6218442f885d09a60af42f984650afe10740bb87a10fb61d0a2c1c1c1055704bc0a9408f800a00040038003024201440278017002a006405580f9014e112c0878851108a20dc4258947011e1cfc155831f059e0b4c42388610a2a160c42984ed0f0e215c2fc8153027a15842af8d3c8f0f0cec683843f0abe04f239fc12501e20cc427684ef0382214c430884705721452047c0f9002a0014000800700060484028804f002e006405580a70896043c4258851108a20dc04782ab063e0b3c169884710c2145442983e70b060d7c19e813d02a5160e22e847108fa11dc42c885f10ae09242fb84d30261145626b858302ee0e243a384c78f761e1a047c121009e005407c80a7000a0004003800300a2005c00c80ab0896043c4258947106e04944288845066207040e481bb108e21743e982b50d96011c42a808f0a2a03cc26384e909da13bc42b885310c217e42c181770d3a1d143e587fa8a2b04940768958811f1b2c15a8001000a13c428485150a1e216c431885905ce267404787010dae1c5405a81570cca05cc35988030e7d2676120862f062237444c8c75f1007200c400495987c2153423b8080928f000c00286c30d9a1b3c368886310c2217c15c85f5049207d43ab86df0ec20c4416e82e3016a023c468c7150fd31fa438048c3857209242fa8448821f0014000800700060484028804f002e005400c80ab01f2029c2258123021e044417c851711822194023887091830c5c0a848978c5618bc46141cf9bb612446ea41a3855a09040e78311034607c2444c7f70ead1f5644b804711811efe443804711451c5e44280471139162641d80471081112e09380a10dda1174299853b0a8a11ec23f848108ea04444a48997132a266c46886c900ea25a42fb824901b204c426884d313222674169833101e60b5401b8959056a11260fa831103471d5c3fb876082631b2420e879f0dbe1ecc3eb852f0892192a06cc1c1037625643e982b503ea1d5c3ac86df0dc21d843a18311034605ca053c0f90156005400b804f0242000c0008005014e197406c823f062a0c7456d8131108a0964129884b109a)) (q (ReplayFast.packedGroup 6 0x221444987bf820a1c0615b86c902ad09160238045109108a612f825304b20c9418a823f0242012c67b8c310b0a33e467d81ab0342160441d8885044608a415b8ae88437029c12f825900f9029e048808f0032005400b80510242000c00080a7043621b44a488ef0dda041c22e847b090227a44f784d50d921c0210dc0a70122005400b86ff108a05ce022824481bb21a4046834b10e902ee0dc8198814f02440478019002a013c090804b0006000400280a701761efc428883f00860414445821b10822a646198a9502e60c4c06e4173837605cc198888102fa06aa10dc83f00fa210442a831306360bec17682f3043521560b98ae7110121060dd80390186200617688528fab14242a647d383821f4a2c4c5090e2a16223e9c12f05921c4a3dfc0a70122006400a871f8e2e1c7a1f6c6d307d91c7e38f87ab869a1b723d0c33b09ca0eb2300c841113a22a430088a28eb720dc426884f0c02212a2ecc6d30bb11c7e02380450fa51c5e0dd81508e2b137426f83488e272b4456783308e0707040a846e985f60bb417987148dbb2154021888c8a031d8418840dd85f60bb4179821b0e2902ee46080a70122023c00c8015009e048400180070002001405d8851107e010c44581bb0a0205cc440812f160603720b9c1bb0576036c39286e30e8a05cc0aa81aa8a0301f45658cf7159a33f461885610662110e0c6813c8177029c048808f002a012c00180070002001405d84430a0116261f0835d0a99110e025807f08862a6c54e8c4d041207fc1988c510376313c11982230b0321340218886888716042218b028b03037456c80408a032b2c5668c3115ba00e2221cb07025e0cec02040dd825e2c0456e40bb80fa2b2c67b8acd186200e40e0818d0661029e048808f0032012c00180070002001409380a10dda11ec23f848108ea037405d8317014e020c061828d05d62b5422183470ac2054a221c647190e327c1138a37146618a451c4133880e10242f484c0814f0c5c0a9804b014d02ee376847f08f615142a1853b024e0284048808f0032012c0038001000a02ec0418add0072110c0dd827d018a001c00080050266317c1a383430ab213c61b583b08267001c0008133068e326a221c12701421bb423d808308862aaa05dc6ed08fe11ec2a281270142012c05d40dd809613c406e831705e2030c0a986ed08fe11ec09380a1014f10142c080a681bb1bb423d8545024e028406e808315ba00e42df812701421bb423d808308ea12042a28533018a030c33c82c10d8218942dd85890c8a075c28045898e2614060b382a089e31bb423f847b024e0284025827d03760bec55580dd0106110e16080c284fb09f4023804512c109f64c9804314210376376847f08f6151409380a10177020c56e8039014f31346298133068d02460478019002a005c02780510242000c0038001000a048c048827d047e0c5456d811709e2143428985170a32029c05d80dd10da21f443b887510d61b1416e86650886095c128887910ce18a415686b109332644188444390fa1b1443a841710e6199416e88690c5e218c35888671002097403d86e910f2191c69f87b108c20cec29784cb10dd037629a8329064a0c5412c825304c2231406e81ab0ae605a42e085d90302053206ec1210e2e1efc43186dc814f048c18a81170a32144c286853109e20ca418e8121014e20e443e887710ea1b14267841701ba21cc38f87210dd21b7c3d587b30a5e110c230849910f2197432f88e510f5029e0918315022e146428b850d15b608fc025825904a60984462850104b20c9418a80c910a6029a280c1210faa162438b87bf056e0b8c3818ae884fb024400c8015002e140417c87a110da21940238245869a21c210dc83f1176229c45086c50562036c38f87210dd21b7c3ad87610622091410d88b704fa19743328661116622e430584e10d511e8646085008e2b1e8445d46d59a32159469f460184821b52280c0910246006400a8017009e0144090804b0006001c0028adb022e14c429985370a1a144c28b85190c0202ec38a82cb0662220c436887d10ee21d4438886b0d8a199420b804710e6219403d81b9037e03d401e833b0a023502441c2cb066207240dd85c68e2b048438a886710fa21ac362886310ba21a243fc5e703c51c5643f8715118921fe090815103761c5c36e88630f7e217611981e30bce08ea38ac65b0cb2176c32481e30465180609181170a32144c28685370a6213c4048808f002a005c02881210006001c00087150c0220e443e887710ea1b14267841701ba21cc38f87210dd21b7c3d587b30a5e110c230849910f21974332865f0c2221ac43d82c10d51180600280010006013c00a808f01221c543008adb0246239c08b470382421f542c487bf01b60b8c10d87028c03048c08b85190a2e144c29b853309e2048402582c1066207040dd80390faa1624300885d0576036c38f87250dd21b8c400874502e6055443f87bf03ae08dc15085e30c8121fe17188971ba1217643f80471105180632d86590be2180462182330c911c5609181170a32144c28684f10122023c00a801700a2048400180070002001442e88c50e2a219c41c887910ee21d415b88ea918b1b1436488c491e709d40ea48eb899e036c230867091d31b9c3de4715800a000400380030096024456d8123022e) (ReplayFast.packedGroup 6 0xf742e8423f85721a7203ac24f0492229403a8a208437041c36986cf0ace16b42d786cd0a7e0cbc191821b047e244c01b80f4847f15ec36686d114961b3c52686c30a8a0cbc19481330453093c054c0a91149086e36686d114961b3c52685450a7e17c42f9843d148504ce15f84db0c9e1a743eb81318fee1fd2083c6d30d9e159c2d685af0af61b343688a4b14922934361853f065e0c8c09889d9049a06d40998069043608a432787d70fb21b7c37087f50f8e174429383dd0d3a20bc15f8035020d08a609980690d9a1b44525846d014e229210dc13300d2159c36786cd0da2292c5268329064617c42fa8a2102ae0842099c6cd0da2292c09889d9049a0fd436986cf0ace16b42d78a4d0d86151419783290266290c10d82290c9e17d45108a9303e220bc00e88a500f202a20f8c549065e0cb40f842298d861b3c3668a4d0da2292c1fa813113b209340998a430ace118452283ff0aa9086e36686d3149206d436785670b5a16bc2bd86c30a920cbc19687d90dc21f1c2e883dd105e07c601a8066826717cc23284d30c9e106439f87d68263159c098813282e72c6c0078aea82671b3436986cf0ace16bc194813314422c4c0abc5ed0aa904ce36686d114961b3c52685f516bd04c62ef8554821f1b9c388410781ea244a06ec35f02a628e401089d881b317b40f240a78a8a0cbc19480a4814317ac14d81e481230a6c061408f891e0fe2028c05105660abc47f405191f20af4492404f8ce2038a025c31b0a6e045200cc019002a005c02780510006001c0028091011e028405380d9014e094c06e804b008a041c450821b1159041e083834d069e22f2083c253011a0d34451404b84c2094c12c8325047e0484428884b109a217c36488630b96012c42b84650bee043c15a8801108d012e130885f009611841a78858809713a4130885f04a6213412c884b06520c9418e8315047e048402581070e86211c0d582b5053a043c2f885f50d522182083c4e904a6096418e812501e608a456c810582c200f206ec253014e09142c086dd01ba010c046888b0696223a06ec0a710a209143d540a786520c9418a823f024a048412d825f04aa098c05380dd020e011408289bf139a27bc04686c913d6218c23a89db014601dc4f484650bee043c15a8853135d0416131825504be096c194823f024a11fc0518077020a0f840ab8131069627144fd89f713f21b2423285f70992068a098c08d13aa26f44e889d7099211942fb8130820b0c9418a823f13ea27044e789f30d9211942fb8863021e277415a885313610376131825504be096c1928315047e04944a48943128a255423f86c90146218c03b85cb129e11942fb810f056a214c49f40a7814e252402189b6814f029c092812108fe028c03b80dd008626d4046834b137503761f0815712aa253c4a9834b0d92105c4a840a7814e010c02289b8814f2504023894c8143023c0488019002a005c0288003000e000400280a701420366422817310d90286092812101421bb437f807500ee1174299853b0a8a120423a8949137e27a44f789eb008601142fb86c90492023420b89b713ce04c44e689ed09a6134417989f113ca0b4c1b5833101b206e42df80e5026e08ec1198c670bc21902053c08f024a024400c8015002e013c02881210096000c0038001000a029c06e8851008604140838045111622b40dd8133059607c419882f31142086e0468351116107c636186cf0da222e445b821b00f607c4457421b8da622d436788b906362a6457087d3110200f42bf83a715d904ce0dd812511361ba409983310d861b3c36888b9118622da099c2c505a622e436381330e9907c623285f309a6068e29787870839055e09284e30fa9039e3ab81f481bb00140008007000601440278017002a0064048808f014e1c7a06dc4370101029e092812101421bb437f807500ee1174299853b0a86120423a80a70086041406d81bb02ae04cc06e80e70482092451b413385e62172073c0dd01ce04cc3648a69011a28da0abc2c505da2aaa099c1a30dae0ab451b85f70891039e516808d14a1037650e808d1451036e090827d142628545058a190bee09243648131082e134450b8a0f06d6036407283b1075a15641a340d9826612f2053c6ed08ea120409280a100ee01d437f80cd132e26542258969133617dc07382490d92036420b8aab13320b5405f897d055a1122047c091011e006400a8017009e04840018001014e08fc06d80dd10da2524477825b04c604144df870113dd037611f825904be098444d8851107e1efc45b40db814e08fc048808f002a005c027812100060004002821b01b6211441c8043020a0114432887103e2055c15b886704a203720f8c6c50b7e21f206dc23f0242096c12a826301b60414022834d03e10b7e2b0813a84530c7418a829f054a08862f581e083e327044fa870111e1036e463894312aa251415b86c901b61c8439186df0dc21d843ac8311044207c210dc0a706520c9c1928315047e02440478015009e048400180070002001412c825304be098410d822905be20ec61d8c330ac204f40d58161018e18043ad483b84be094c12c8329064e04840258039007620ec2c281611a0e031c3ad833d0c0301142c4860090770c9418a81aa85bf04842c0883b00860b7c41b884b0e02217a41dc8491076)))) (q (q (ReplayFast.packedGroup 6 0x1144154671896a0de2315c7c10fd9187630e8a6e8c4712541b4461d947e18ac5364613808a011c4b14603823a01bc125809c8c03007c0d7802903e117de30186130aa917460e180628b9f0fc40e580648b970f9c26f854c8b031b2c2e7457d8c2e139c35445458d9e0974305865681eb049407a453f857e1a6a240c55906890ec62988535076111a62b385c888cb048401584d901c5118608e82bb0052038a126c5df0856102a084c24f08da14bc0848098828f09340a3445d8bca3a9a225c3950075112603784d501bd10ee11985e70c8110763dd86fa882f06dc1ee805687ff10dc1a343d98abe1e420b9c4db02e61a743fe83598f761c9a1abc5db0aa90cd62ae855485a70b4c49e89270166238a169c2d3131e02bc532432f86760ed216ac5570b5d0b4e05880ad13590af62b08348856b15841a3427d823e136c036817284931f2c39840df823e037a122c31101361d8c11fc7db0e1508a621d804a84371d8c18841f1823e027402d81b58e161f6c37b41b18f761c3a0b9c2bf01c504ce2fa823e822714bc084c70b0fb61ed2083c6e30df1039e2ac834881bf027403a80e281bb157c09d40a9886e044a053c6e70df901de5b28565166501d639087f70e11019e37187c88097188c2a8861c80671b4c36886cf0d9a1b0c2a2853f149a2924525810714720f64234821b0152012c452811f049e00cc4ff81b10afe17443e386e10e161dc4033809d00ee0d62033c07500461b3402588a5020e28e42a4832f065a007c03340758d9a1b4c524810714720f643688a4b0d9e293401989ff0afe1b0c0d885d10f921b8c3db87650f8e1b8438587c50dbe1d0439080a900ea2dac2fa8a21057a012c452824f023e086c2348329064605dc095821700d201ec04c8109122500ce36686d3149201d43678a4d0066037a03bc33300d210fa019c6cd0da2292c02588a5049e047c0838a3908d21b4c52483d900ee00cc0118037006a244c41781b701ba1bd437b86f90dbe1b8437187210e161d943db8109013500ce03b86cd0da2292c3678a4d006617d4510804b114a093c3698a49020e28e423483d900ea152429f832d06460ed40cd8333025604bc1ac89d90eea06d40a386e70e6500ce36686d11496012c452824f01521b4c5248107147211a41ec80750d9e293436185490a7e2dac327857d0fba28f4371877300ee0d640198333076901de366804b114a041c51c801f03e220ba025c21b0d9a1b445258107147211a403a86cf149a1b0c1968323026605cc053806900f201dc510891305720924327804b0fae066c36f812b01cd05ce10d86cd0da2292c3678a4d0bea288403c80a682671b343698a4900ea1b3c52689ff0afe2d72019c0230d9a1b4c52486d11496041c51c846907b21b0c127864f0fb21b84025811f0dee244c019882f036e016a025c0230d9a1b4c52486d11496041c51c84690d9e29343618133009615f44178035147902a62f8821b0d9a1b4c52486d11496041c51c846900ea1b3c52685490a7e2d742bf857d13fe28f405483b5004600d401b882f1226012c126824f049227644528a21025e01e40b940a98d9a1b4c52486cf149a01d43688a4b020e28e45ae857d147a15fc4ff85f1043611a42a2832f065210dc0548023006a00dc41789130452012a054c6cd0da6292457586cf149a01d45ae857f13fe151429f832f065a0ca4191819b01ea244c054812b0d9a1b4c52486d11496041c51c84690d86093c036864f14421f7409786e313b21cc40da8021028d086e36686d11496041c3678a4d148617cc10d83470aba2d7a10dc6cd148614fc2a480750d9a1b3c52686d31492041c51c8245147a0ed401186d114960cb41948b5d0afe27fc01a8037105e244c10d824d049227641558a20848b15f419a8b4c822715741a441078d9a1b4c52486cf149a041c51e857d00ea14dc197832d06520c8c18d834f022e2aac57d8a4512f6022445241078d9a1b4c524811313b22a4c3678a4d0a8a0ca4083857f13fe07c4417801d0dda2292025c6cf0d9a293415f84db0da629241ee81b702421b4452586c3065e012a10dc6cf0d9a293415f84db0da629241ee81b702421b4452586c3065e17cc232804b8c9e1f5c3ec86df0dc21c8437b87b501c2015c29780ab0202012c4bd4113865a0ca40a841098d9e1b3452686c30a6e0cbc18d84db057e14bc0708311021202ac089897a81bb008c01a882f02420372083c07516b9037e51e857d16b903761ee805a80eb2a4c36686cf149a1b4452580750aae2d7c2f98a430bea28842ac85450a7e10fc03c88a50ab61524196832901b901d62b386cd0da2292c36986cf0a8a14fc29b85ad020e01d4230846508d211b45228a431472229419d8439087601e430d85db08b501d608386d30d9e159c2d6857b0d9a1b445258a4d0d86151429f8537043601a403a85f10be617d45218a21087201e403d833307260cec45289131472047c26d82bf048a1b7c39087f501be1a6c05584bd148e124c24a8b52848b1b343698a4907b21dbc1ab4075843601a42bd86cd0da2292c3698a490d9e29343618549065e0cb403a8913023a136c15f81330d3a0c343fa87fd0dbe1b943e287270ba2038c1ee802300cf019c417407584361b4c36785670b5a16bc2bd86cd0da2292c52486c300ea193c3ec86e10f8e07c44178241836e) (q (ReplayFast.packedGroup 6 0x2ae245cc2a1018522de092812700fd16be2f684088afb0b342cf857d057913ae2d785b1059a13ac35448b58a260442459c46f0a1e0aa2458c6b70c8122be2f581e2915b0b3c07848a984ae196a453c4730cb11f0e23783fd08b508ae130865a81c3136c09887c304561a6c070827902e9229628882f70c7e1b02428c39310a101d603a80988c0b181416685550ade1aaa438c4b306ed217e1d383449073059c17681688fef137c272840a8f9300fc01d81c300c91ef629d80ed084b10943d5c08300fe096c37647758ae20e641ba403380661fda3b3c0330f791b4e01987668d8700cc3d545cb80661f22254c0330951162601987748a9b00cc2e5433180661622154c0330a990a9e0198330842b0a9c18982a88427085418e8212806700cc361855310e11b4645189aa8d9b02bc49246c380661b4c2b885548c5f17b4206462982e2056a30ec2e90d5d15262f186668a6f200c357445d925e267c0568a56887712dc062432d9192256c058895686530ff425e43238aee0a740b4431b8bda078a03bc27902bd00ce5998549065a019403b834d069e0ca418d843b047614dc08b86d1065a0c8c563883916ca187411680330c5e18a4361407796ae1b4c03b845d087611045498b591d5e2da424783fb0f2e1dec1b3800706f61b320e8c22303a11b361a28b4886c7178c1b146478aee217a21dc6d10d9a0ca418d843b0c8d228e53180ad1275228613a862c8da7153c36986cd0b82154436883510c8201da44ece590eed226e24883f8912f1e7c38446eb8dd60d9a449c0e5007d223e46880948daf1b5c024488d930a25c4045884e9117197c4c74887872a0dd2442c17f0271220e31286b086cb3b041b24881830a0eb243ec867029521ee2b388798bb621b243bc5670aa9215e42b85cc90e703e402448718da61b341e585c090df18ac39d486d8aae1552435c56d030a059a433c55b0aa92196754836690c704c438047438e861cf2430c48f07f5217e14e816a90bb0dac25d4859852e05aa42bc067100d21562b4875690a715ac1cd837490a315ac1ba484d84ae1962077c0ef01e60b2c040484989ba1302423c5eb1055210623b846f06a510b62ae842d107f0d741a3483b8bd212dc205483995ee2bd4198482f82621402415c1ff03c520a625b87b2823b04742c04801838206623fbc2c903720cc23fac6890d0213843e247ed956a2acc19847e58bba185c34347dd8ac21f5c0e483450fb70fa42ec47858bd607ec3c2449989321aba3ecc25902a11f5e2b083ed0392071409c47d58e7a1d4c3b247d384e618b23e8c007179d1f2e3e580070006341a3e5cbd500222e823e4c5e90816102422784a88f8f1a2433f82c70d591f1616686ac847b05740ac81d2847308f418a82388f8315943dd8da88f7f109420547bd8bd210a4204840b0686113c1ad84a88f77159437444a9893a12a42a647b98aca380a3dbc5651c1d1ed621384088f6717a4206476781ca1d54062807f01060a2414a81230ecd1ec614d87548f5f0da43f183f8866b15bc19a47ab818a0494075854c8f4f1f8c1b446d78dae1cf2342c24f0dc91a0e34285530d051e9639483108f43004c0028be48f2306840ad478f9d6a3aa4248836707f21e1e1bd840f05791e1614181e28eeb0a243ba477f87d601923bac29506611dce104813c8edb19b42aa43398eda0ce22fec5fd0e971c3c3a54771874a0d223b7c2f5022d1dae5d980071aad1da616886ac8ecf096c19843358bba0cd23b2c27303a605743b1c1e702da04f23b0c56f0ead1d7e27788088ebb08043ac475b82e20e0c2c647598bd60a6c0f147578bba2aba3aac0e501911d4663a874d80022fa23a4c72f0f011d16128823a8e873aa41b4474181ca020a399c5cd023b019c385404f823a013a300c3db0c01042608f810882e704740b946b5823a36f2224c46708911ace08e86b48c07119c301453f8d8e14fa099c6c90265193e364864e8c9b1b2432640e1823a0382071c11d01c51ac636286b08d5f1b1435946978d8a1aba325c6c90c950486363869680b7048402d40578242015a04ec11f0139026608f80988137047c04d46998d8e1a6234ec6c70d391a5636386948d371b1c34d45cd8d961732398c76b0e911ca63dd87288e5f1d743aa471d8eba1c7238dc7af0e351c9e3e5878e8e431f2c3c2471f8f961d1238cc7db0f4d1c463e087188e1f1f943e8452f8f7a14ba385c7b70a5d1c263da852e8e031ecc29746cf8f6214ba188c7670621046e3b283108217046c085405982420162086c11b021915f6367857c8ba304a42e844178242105a120c6cb0481160e12c85828dfb0f9c3d046fb84b22c4a030c12900c1017e094805e80cb04a403240f1824a03c2031c12900c503be09280ee81e7049407941178246045a051c1270145029609380a48d5b1b3c356465b8da2196a32cc6d10cb1195e36886568cab1b4432a41118246044208ac12302291b0636686c08d571b3c35546a98d9e1aa2353c6cf0d4d1a9636786a48b9f04a42e746f9859e1ee2378c7db0e5d1ba60028be88dcf07540ac815c8dcb0c4429788e90ed11b8e3af83108dc30c443b587688c5b07540af815982b21d4230ec62d0da21b3430e46df8f4a1dfa36ec56d030a05a236bc7af0de118be4ba8045105118b636886cd0c5e18b4019462f8c5218bc52046c392f2) (ReplayFast.packedGroup 6 0x18542aa4691824a04a440b81b708da093c36485f1023213fe37087e10c9d052e3ab814a891b04940ef893b0a820c8435586ad0bba15bc344444d8c4e1ac20efc123024a236c16d885b0566077c49c824f024a04a440b81190a960cac2ec8937036e0f7439641df85661b1c091812511b60b6c094881710b601542a383270232152c19581df05a6176432c865b126e18942f881b70d2e201440581310dc21a6412384d312120c16308893283bf1a2c2a38539064e0c640ef86c10cae15bc2ee868683bf048c09288db10b6015431b8911010e1adc57f40558a720494190854106321974355875f0d820c1431886370c6a0154226827704f2216c24680ad114624d4488808d03bd123609185410642197435589ab12ee269404581df95f22bcc578868d03be15cc4ec8afc889b048c0938541064219743558129023204942a5832b130e20c4531891f1156297451786c709b60afc23184ff04860b842ec8a5f036e0f7437240558cba14e418c86c10c4a150419086ab02460464093848709261234325883d0d9a1b1c02a80af109e22344c284630e121c6422640558d8e048c0948119024a233c40a890b123a021c12182e108c6113457c87a915421a4c08786e30d9e015404d464b8246049432543058ebe1504190865d0d56048c09289e9060a192e05980b10cc62382182c65d0a720c6436086250252049449183050c96213c057881507ba0f4c49085b51231192e41e846d049e1504190865d0d561b34363848d090e04a408c81250a960cac27787df0bb2192c34886e513d602bc40a81b7124127ae0948123103606dc4c443058a820c8432e86ab0d9a20f429c83190d8218944f583049247048c092898b015e248a366c123024a1b324f5c129024a213c05782e5102a24041ee85b71241213e094812310360f741e989890b6a260241ec123024a049c41e80af109d0c161818301060a12342438123023204942a5832b08da13bc3ef87cd0bb2192c34685cd131202bc49049e98cba14e418c875f0d8218942a083210d5604a409181190a960cac09385d913da27ac4c3883114c622ac5308a5f0d8e0afc127846d036e0f744f480a7021e1b8407f80fb13df105c067809893d704a4091811904da09c442d80ad135226ac40f89eb134d27b60948119024a049c48f893b1272205c421893704da09c44f5c6c7049e11b40db83dd0dc227a63f087cf0c961a342e649e5927202b44d44897815a136c4d5485b82460494093885b015a210a326c6c9049e11b444b864c8ebf1504190865d0d5604a409181250a960cac16989dd13b620c43af81b713cd1d7e092891f0a820c8432e86ab14c6136c15f8123130e141417486c50232152c195875f0dc2202c6e8862513ca279e2ec8a5e93cb046409388ab025220c42a3832707ba1b94236865914c11d7e09189870a0a0ba409388ab025220c43628547064e0464121824f048e28bc5308a2513c2297c1ee86591392189431c8a5b1ba2297422f875e93c3152c19585d893bf0164083811a8f4b021c12187a50219277609181250cca198436849db8246049432f86cd8d9a26324ecc60f0aa9238e35b864311c6162a456c4e31159275e14081e293ab09fc0f149d184b601e423d80a4939f002c0098388939b138c07949cb8af20dd2475c03711d5272612e86110cb5271e23d8438938b178c2b486888daf1b5c0af49c38ad2177434f868682e305c41c186ea8afb06442ad897b074e16c42be85b29383177c43348bd852e07fc0ee81e30aa6154442c8169027606e4179817d117926fe3a7879703a60fe40f3840f010526f614b88c29377078c12881e491e315b42ad88f0937315d43e348c985d604f446480dc91670f7c2f487f70bd21ecc459840a8827104c1fc49b7851e08c40f249b587f232dc33549b38a9615041d589949363080406e4447888e3aca4d7c3210656065c4cb499d8d1a1e6a4cdc12502460c8418c88b88fdb0c9c190832b06321fb425a8a9a932f04a40928038932b04a4092803a932708fc10d407585fe0c0403a80e293230afc34c498f8bc207824bdc19102790ca626e8507065125e624983fa92eb0c9418e8251027604dc2ad819892d306dc1ee8580836b093c236809b036a016238bc2530e2d2586127864a92b7146408b495989260fe20c3c187031a0a9a4abc69f0d0111ce239865492ab0fbc032494f8736064401e494d82fe05a208ac2fd0a3204524a5c4e10d5525261f38b25076920e60bf8838928f095c15349438abe0d5a41cc16702d220e447749418bb2170a49fc17f03020ed249ec50b0cf21b02497c57905e60bac0b5492d8d061a242ee86ac92570b1c0b4492785ee1b02481c90306e9244e2e0890d8b9206fc2ec49038ac20af41bb834508ee142426e83e1055111c6283847091df05fc442878111de04f247fc8630d3123c60b48167027204f447382c111e123be16088ee91f715cc0b348f7853a0322478c2ed11df06ec15348eb89da03d2474c4e901e9239e09e825902711e060bf888504b204f238ec71d0f010ece27282a8875f0ecc29e83ae91cb190c32488e388e6196a426c57302d111c6238854c8c67095c426865b0c6621b2143c28702d123461c8835d0551232612988c0918f0bd42898116918b145c28c85c8918715e40b448c183820b0c15348bd84a60a9a45dc125024e))) (q (q (ReplayFast.packedGroup 6 0x1764091811d05c6051c41e82b9124611b409288cf099e046420b84ef0f9a26244f5858088d7043c0538696882f051c091811d065f122c27a898107962d5215cc2e3024604740a381250c3a0ae420b84f309ee26140cd82d285c7048c08e854b06561b2c2bf42b98246047409288cf028e20f42a3832708ce118c2358983130a25f40cd82d313c227ac19786590cb6272431c860912ce25c436682b900da091c17186b4865f048c094881b024a233c2a58541004600ac197897e8c3b048c094881b0a960cac2dec3dd0afd105e0a38123024a047446784cf023213bc29787fd021e105a2bfc5d91311105e0a38123024a047446784cf107a01542a38327082e17c432d4417824604a440d8125119e0c842a08991131a1ab4304860b1306259c123857e823b04a40928147015e20544f0892107ba048c08e82d30d8a105c27c883d00aa151c19381190642150435788090c061aac36684cd09de11b449185bd0cb5180e19085410ade24b22dec5f1100a04c44048119024a133434c84ef0572119c4838611123504760928147015e152c195811d0bb2248208ec125028e02bc41e80550a8e0c9c08e892303be242c0438aff0d6e196208ec129024a02bc40a83dd036e1b2c27c883d023211b408e81250642150426689250d5619bc09283210a8213342648925123617dc3564417825204940a380af102a20f4091830305d203fc07d82e505c20b4c480890b0b6e077c490892307ba00540da415385d20b9416985b71419051e0a3854b0656054c4f3424b94b216e4506421d8a0a18720a9c127028e22ac0a98a6108da093c10e8125123e04a44188123130e04641908541065606dc1ee80cf11461aac35685dd0496034c15b82bb01a203545128a0303e2185400e89e3025e199c0cb424b824e22ac09488310246261c07f80fb05ca0b840da8a0d145e06c600e871713c5034e12583dd036e1b9418880d301ae10740d8841701f20262125c1b70495033e0db846d049e0afc067824b8206040407e8311083a06c44f740cf857e136c1ee81b708da093c372852f01fe03ec0538417019e04220a9c21d028e049c4558125025220c4091898700aa151c2de81530496090c12389e3145e28944f081df14be0b4c1ee85050456049c4558125123e048c4c381190be218443058a5b1146135423388fe843b051c2a5832b0d96279a0a9c1470c6e16f40a981271156049448f81291062048c4c380550a8e0c9c08c83110a0206c4098863513c600743018a5b043a196a31ac1470c6e16f40a98129106201544f0863507ba297a31bc123130e049417482e105a6077c51745bd824a051c48f8123130e0c842a082b7057e28942de88a28c6b049c4558125123e048c4c3854702320c4428081b1026208ac10e8a5b09aa119c03786e501fa02621edc1b1083a11ac1ed421d8be2182445184db0d31054e0948831036e278452f414780aa04a40918119024a216c0a980ad0562207c0a3851f0a561494233846308da268c4d289a90296066c1698249091a0874370448d8a8e048c125824712a625b4308822a8493151c193812310161ffc35886250cae17c430486fa8337151c19386350cb1052e091812505ae0b744bb81df05a5051e0918153015a04a440f82b110b601541938119024a0c840a58953003a06cc125848d05a618dc4d386cb07ba1a4416b897703be26a40cd81f100b601a403686f712da1e7c378864f028e17c409582168337092c0d9801d02460494190832b004600a4067832d013a066c386812b0492051a348c24b036600741888691083a1a4a31bc1290246207c08c85b50b6e26844b183d30c260b6453a89de891b216c1258129024602b440f81b3003a0ac408c86c505ba1a443708311019e202c20e805b0a421aba0a5c12302a602b4094881f10b6015408c812506421504246814b0602090c127824712ee26a44b689e1134e0f740ef82d304f6189431c89a509fa1ac440484ef112e16f630586ac84f7151c193865883bf151c19386370cb1052e0a980ad0246015409281df05b20b5c16e896312ee0b4c0a585bd04f614e419383190d8208d42f5868684f71adc5b3414b864e0c842a0832b0d561ab4337814a83bf054c05681290246207c0ef821d836e08720efc153015a123409182b100aa151c08c86e10ffe077c4b6827b135208ac2f8860b112e1bee34c89aa84f7054c056812303be25b442d8129103e046424682b1043608fc4f089a70dc61e0c37087ff0642150413d86ad0c2e15fc4d141df8232054c056848d0562086c11f885b00da077c04e457f80de005404e427b82a60ac4056805502460494190832b112e26ac29f86990bea15fc2f8896d065a1bec09781cd032e055413d43db803e0f6c34bc09d0d27033c02d448d82461b2c10ec9e1134d077e0918153015a152c19581df0d9617644d341df82a6048c056885b0252207c00f899900da0ac42a38119024a152c188835908ca11740ef81f595a6268a0efc4d50002038a0a9c85b064e04a40918119024a0c842a0832b024e236c40b82db03be24ec35685f1091a182c3048909010a24cc156824700e6119c53b869111ea278449b81b7043608740fa812b02a51a4600e81b313260272246c541064204940ef893b0d561ab42ee812311b60b6c42d854b065624e42ec8937091a19bc34882ad1212) (ReplayFast.packedGroup 6 0x13c158850100de046c03381070252048c0a380ad103e01542bd812500ae00a4015832d08ba168c2c0868480df04a40918147009e02b440f82b100aa15ec09283d707ba1174342859f0b4618d4196802901c1013e0a38055064e04a40918119024a0c640938987115620c4068806f01321814364846d019e155c4e1810f05a60ba428280d314be159c0278a590b72283443c8555035a010c2f087a5046a180a027c119028e048c4c381291062049c45580990c0a1b24236806f01a2049402a80cf0aae270c08782d305d2034c52f8505009e15ec1e9804501ae06bc50185a10c6a136c27787fd0d39035e08d86e5020e035c02b40cf824e22ac04c860508da1b2403780d1025220c40918987028e04640678a5f036e0f7406980ff01f60b9417081b5141a06c430140cf8246261c0a3812502a6026430286c900de013c0688129106201542bd8119024a038c37080cf0ffe280c0148abb0082167c31a84db0d39038e09388ab0132181423686c9009e034409488310246261c0a380550af6046409281af035a280c50681f10b4616dc31a8a5705a6136c34e83d70a0a218a04cc547064e196c03ac0550aae19ba037c04f01a204a441881271156048c4c3814700aa15ec08c8125061e090c12782470c06181451281df05a6141403a860b0c2218d452d84db08ce01bc34e81730ffa00a401584ef140611741ee85a314bd01d609388ab049e181412186030a8e22a2027c1271156151c2f8804f0486093c30188a90c09013e02a83210a8217c40278a630d5215a409388ab0a8e01d4034806f14b610fc21e85591d7501d6094883101c6280c0d780d1024e22ac0a3811900ea14ac292846d08c218141ac8637062101d6094883101c6280c09388ab028e151c09181250a961804529807509b2135422e8ad314b501d60948831024e22ac0718a03005206bc2f880d10246261c0a385470232118406f872306b2007411f89e3013208ac07d86050d920c42027c1291062038c5018029035e049c4558123130e051c26d81030c0a11b4127804f00d21acc07d8074809f040c30285f314b617d451281271156093c02781291062038c5018029035e17c4068814700aa15ec2a383270642150410b843f02560cec0bb8a5307b61d1a081c5f10a8e0c9c32d404f8be2151c1938a57056e04a441883d701c6280c01481af0be2034409388ab0246261c0a38547064e0c842a085f50be611b41278a2514b6013c0348217087e04ac1998514809f136c36386b30206013a071c5f101a204a441881271156048c4c3814700aa151c193832103e218d436384db019e0c340d981b713c6297c32d85a30c0a295c2fa846d07ae00ac512812f042e01a4071804f0e4603f411f8098819f07c431a81291062048c4c38055019e297c2d18a5707ae00ac0ab810700ae010c022824a82af04a4418805503e218d40678a5f0b46295c01585910b3a034409388ab0a8e0c9c19085410e4a119413e806900de28941088a5b02ae10f2067c6c7025220c409388ab0246261c0a38547064e046406782b78cb618120f8c0d1025220c409388ab00aa0c842a085a10b2a16ac35485a714be295c01584d903e21c940718069056e01b451242b7864e0c84382821083e304a441883dd036e01542bd80d580ce1732068c14700aa0c1c18482bb01aa0adc06882bf1406289453185a114be1064094883107ba049c455854703e2119c2368a5b1392181220cca03144a04a4418812711560c9c195801d0556278a15cc69d07ae218a087c5390632199c36040738b3e276a029c1470d2620f402a89c30be215ec0948123023204940938815119e198c27c82d30d8a1a54304860b010a246c48384c908ce091c0398aef092a124c57184190ad60ae43d1873f152a043c380805301391a560918125119e0ba427c86cd13b6133434b86948d2701544e185f1028e15ec0918125016202cc33182d30cca13dc16e869311c20acc09086978a6e1fca349c123024e049441b86090c16021446b88cd0d2301cc57741f3824604940a380551386198c16988db05b6216c2f8811904da277413b86090c1624cc484824700e6140444481f28d0b048c0928937015a269a337c27b0ccf176c43b46638a720c6443d86c08c0b051c3028a608c6b051c09181250da118762a3832706421504034806f00da084421e8a228c0b048c09289e48c07051c0918125145e25c4057890a8b7b1adc34445a58ad216943b64581836e17322bfc1b707ba1cca279c46d0d09105e2ab887685c715ac15cc39b06ed051e0918125018e2c2208ec11d0cc619844d6411d9116261a02ac123024a031c5848547064e04a40918119024a0c842a0812700aa051c08e80b3016220dc40889e111ba1b2c1ee82b905c60b4c30182dd0d561abc47088051006133415981310d9e1a6423685f10cb6237a171c2b9024a051c08e80b30252048c058881113c223741ee86cb02320c842a082e312d21f3427784cd0992238446b86ab0d5a19bc2fb42e3824a048c093883708c611b446c819b11bd0ae60928147023a02c405981230642150415c82b3055a238446686ad0c2a181215cc11d028e02cc0588123024a13dc16984f511aa16fc46582d9024e20dc27988d90336237c12781291022278446e83dd036e0464396411d8252048c2a5832b023a206c2de854b0656)) (q (ReplayFast.packedGroup 6 0x33c08082db0a6e1c1a035c123024a051c015805700de236c09488170086241402289310b7e0b4c36280cf020203e448f82db024e210c2a3832702320274056860500d61b8c10d8803047e1ac404d862508ce195c3048932815b11b41278244813b033c092802b0246236c094881700de051c0808057123e0b6c093884300aa0c9c08c832b003a23d404e86050d92093c371821b10061e7c05685690d5e034416940cf824a00ac09188db028e015c48f82db024e210c02a811906421504067406f80ae0494015891f028e048c46d82db024e210c02a81190642150403780cf8cba09b435485f10aae043c16986c503e61814236824f09fd01be092802b123e049c4218129102e01bc00e88f5019e0abc15688fd0b062422067c127024a00ac42180570252205c037801d11ea0274302824f0d92247c09188db05b6015419381190656086c3cf80ad0ad2033c068c66d10f9033e02a8569024a00ac48f812311b60b6c0938843028e0c9c08c831905a6271434485050bd61e9411b8910815b049c092802b108623d404e8605049e11b419085410d5217c4327409d824e0494015884300aa151c11589c30c1618244848933010a1a42037c05700de0494015891f0246236c16d8129102e01542a383270232016420e809d015a181432b806b0a8a270c4848a79055a0c42056c125025200ac40b806f00b2107402b891f0246236c16d812710860154193811906321b2412781b50622021c15782ad122223f448482370b2a169c0ec8554813b0494094802b102e01bc02c86f31006107448f812311b60b6c0938843028e189404e8605036a021c04480fd122224d4358863f05a5027602b81250056247c09188db05b6015408c806b013a0c4415782ad11fa24242ca85a7013218c42aa409d824a00ac48f814700aa048c36586c514f21a1416985690cda16642aa406b824e049401588430486091c488890903be026202bc06f024a00ac48f81470246236c16d8129102e027428e806b00ae0b4c05680d100b21bcc0678803110503460938125108604a400a8816819f027403581250056247c31a82b30d8e048c46d82db024e210c02a857b0a8e0c9c08c86f5083a04c41888121049e17c432b8604815b00ac092812311b604a440b80451262010c482814700ae0b4c04e806b00de247c02a857b0b72087442b868480af0494091802b11b604a440b8057126202b402185bf120902b6015812500ae24c431a809d0246147448f82b30d8e01bc46d82db024e210c094881702321e9448881df0c0a093c08d8311020e1ca402c810d003e0224494834b1269015e092802b0c6a027426989330246051c26b845d0a3a247c15986c700de236c16d8127108604a440b8119008a1e9448881df0c0a093c08d81070e4e016402b801f004624a437e8361077d01ae31a8123024a00ac46d8129102e247c0a380550a720c6432e86610d1e01ac16989310d8201142b3887915910276092802b123e18d415986c700de048c46d82db024e210c0948817028e046404e866105a601ac49880450a061e94279891103be1812035c65d0a720c640918125028e18d4015891f0cc20b4c360862500aa151c193806b0b7621e432d89ec813b0494015891f05661b1c037812311b60b6c0938843028e01542bd8547064e046434d87f30ffa1ffc40186e10486093c12389110c0a24240ef82d30a0a1ac4277862508ce0c1432b406f824a00ac48f812311b60b6c09388430252205c0a380550af6151c08c852d0a4e0f5c1ee83d308ba1a1449885a30b1e167c31a805100d61a6c3ff86e10486093c48886330c0901ae0a38123024a1984027c5b505a500ae0a380550af6048c027885b015a033c068806f060209c40a5860508da00ac31a88970a7e1fe411f80d300d60272069c147009e02b40918129103e216c06780d100de0b644b182d701a625da015c147009e216c05680cf01a201bc0a5860508da048c09282dd05a60b644b182d712ee09bc094881f056201542bd81190b6e1a141ee80d7065a16ac4cf802b09b203843e6841d098e13bc02b8387077616fc4d040e18252048c120881e81af0f7401481750e8e107402d80d3803a1c5c4a940d18252048c0a3804f015a207c02a81250d961b1c34289ab0b3e16844cf8041005629ca067c1290246051c02780ad103e06b40db89630d0a16dc0948123028e013c056881f036e1a1402a8125035e0cb42d1899f0056168444b86350b3a1644158885b0af60c9c1908683023a14fc55f87fd0dba06441ac8b3f08ca09f4139855500d225b45a285e1042d01be0918147009e02b4158885b02320494190854100de147c292846308ce11b44d289a30c0a066c24682d30dc2092432e89dd0c121aa2037c123028e013c056885b00aa15ec092806f0486093c12389770c0a25b40ef82d3013218d444b89dd0a7e1fcc40180cf09fa269431c827a819f1ac4312827a813301542a383210a82151430589c50d5101be0948123028e013c056881f0562216c2a38119024a152c08d86e10a020c4438f872100ce1ffc1ed899900de026406786e509b213540fa845c819f051c02780ad024604a440f82b100aa15ec28e85cd0d0a033c31a869b023a16d42db86131341033e0948123028e013c056881f056201542bd81250b42167c196899f0052273c0bb40998232) (ReplayFast.packedGroup 6 0x142027c3210a82013a029c3210a821974325804f8cc61aa200fc123024a051c01482d3008600ac00e80b1024e02cc41b846d0252204436480550af6046402782ff05b2232c02c801f11c21a6c3fe84ef07ba16dc46e401f80aa010c36481470056007405880b30246049c092883708da013c17f802905a6016402d873104de0c0c09488110af6046400f870b00ce01ac469806d00a60cb2036c02d02e901ae00f857b024604940354059824604941908541099a132c26488e111a6235c2c985a50bee1aa2027c123024a051c021802b003a02c409380b3106e11b409488110d9201542bd804f0f9e016419682af035e016c29384cd09962384469806b8b3e173446e405b8ffe15ec0918119024a14bc34d801f11c1016609281290246204408c80590a5e0f5c1ee88d30b46237202cc123024a0162027c043028e00ac00e80b10246049c09280b3106e093c09488110d92015408c8051065a013c02cc4cd099623842d588d2809f051c092812300560074059811900861b2405881291022049c41b824f00a20cb423680550af6013c47080538b4215fc46e4051855e06bc370404f8086051c015801d0162048c0938125016620dc127846d0252204436480550af60464159869b0dc21ff40db81af09de237419683d70b46234a014c043028e00ac00e80b10246049c09280b3106e093c236812910221b2402a857b0232199427b82dd0052238426682b30d361ff43ff84ef0dc20f5c1ee81af11a623742d1832c8053007416e802b09ee199402181470162048c0938125016620dc127812910221b2402a81190052132c469859f0b56237419681b7055e1262014c055028e00ac00e80b10166007c16e84f70cca010c0918127024a20dc23686c902321b3c401844c803f0494094812310220f5c1ee88d30b3e237200ec02b024604940a38055003e155c4e1801d015e043c16984f70252206c26785f1008620f423686c9023200a41eb84ef0fbe013a014c02b028e00740578123024a015400f85571386043c16984f70252206c2678043107a093c23686c912fe014402985a30b1e0cb415d802901be01b44b384490aaa181c4c14053824604a440d8119131227ac1ee807480a3048c09480151035013e3138960803b04940948815028e00ac41e804f003a015c476404f824604940a38055003e155c4e1810f05a600ac46784f9025220542f88043107a093c23686c90af6046402780511242014c18481af11f2168c2d0891705721b32029c125023220f409488150246233c27c805112420ba403783d7013a01cc48b4051836e0f74037404f824a051c02a801f138600ac41e84cd0992121c24286cd12362d6c30b824d120e01c4577401f824a00ac0a38053015e20f402884cb0992246c00f8055028e00ac02980af024a04a440a804f12420f740db8043107a093c236857b00b203e404d80d50e19007e092801f122d01660948125102a0f740db8059083a1f34120401f8252049440a85470a96007c569891480a304a4092802b028e014c0578815009e248427c8043107a11b4364806b00a9013e09481250056051c02980af102a13e4021883d049e11b436480550af6048c08c80cf009e23b404c852f0e1613bc05387210ffa034447c81af00b6245c2cf80ad0d9a014432f86e505a60b942db890081a3033c092857b064e0cac2d086cd02660aac483405b8252049440a85470a9606bc016805b0712007c199835f122902b6067857b024a168c2cf80510d361b3204cc02b028e014c057812502522054021883d049e1b2402a812307ae0f4c48b89190b4623e42da81af05a60ba404c809c809f01540a3802b015e033c0948125102a13e4021883d049e11b43648123023202b41eb83d3122e24642cf86cd01a2197c02740d1815e04940948815023220f427c80cf015a0f5c48b859f0d9a168c028801d036615ec04e869b01f61fe411f809a819f049426684cb0d9a167c48b40ad803a06cc037c06f0a5e029c02c409d8252049440a857b0232149c1eb89170b46167c02886cd0dc21ffc34d4053824604a440d814700aa049402989eb035e06b4196895f0b4625fc1eb85b70139014e0158123024a233c26781291036010c0a3883d049e1b2402a857b0232014c1698099013a0f5c1ee83d312fe26244c085a30b3e16e419686cd12be0aec34d82e7105d02760a3802b02460494169809909ee233c2678043107a11b436480550af6151c29c832702320c842a08319024e13bc3fe853f0d9a1aa42b489c50d1217ac2f4861d021208dc22d888c81330c842a0865d0d52276a03ac46b0a5d014e0158123024a233c2678043028e20f423686c900aa014c09181291036046403589890b6a213c2db89810d9e257c5548047078101ae2bd81190afd014e0918147065e00aa021c02b028e151c1938123008602bc058898b0cb6010c0a3802b016202bc09180751315010e01581470a8e0c9c02180530cb5010e0918125124602cc46f402b805601ac021406f81f20404089809a80d704940948817036623d402bc32706560542021c123024a00ac46d8127108604a440b891f028e0c9c195805700de03e40218045120a24c42df806b060e0abc15688fd12120264302846d013a026c00e82ab11e90276092802b00de048c46d8129102e010c4828045126216fc48f814705a6))))) (q (q (q (ReplayFast.packedGroup 6 0x11c6238834689af0a8426ac2ef018911c61a48471081511fe03d803e87670d1c1a2846f076504862e482f30465034e1e0856503aa004c00880070796034c0898379090630045ec8c1f1756308c4a181ff0bce30840f185550822099c138812118490f062b8800701c22f1c070800d0022001c23f83cb09aa088c5fa82b317360f0461244d5970605fc068822b178e03945d5447f800e004c00680e106660f2c1bc83750f962dd45df8a83095e11fc07e40dd841603721f0c0e504550dce1f0837280e715d4039427d8aee09f2089c571022511fe07282479082035403f411f81ca047c3a04235848e12bc11a40d588fe03521ccc0e501850b9612d820e848f08d4251824681c3001c5f480e1000e088c5cd835517e9038607084d303aa05fc4cb8099000e004460f8c1517560b641cc8c2083ab001c0068b8281c3001c006857909a62e0c4a6838904ce157c0038be91736308411180f908220ae42b282e50906308c07081d489a7001c0098bd8899f068431641a7834e0a9a266c5dd0ad221b2265c69f0cfd13261ac82d6898f1bb429d80f2898b001c5eb435583421f4a19cc63f0b8107560ea841106a907561e580ab0ae20ce4262879d03aa09cc0038bfc898b0f2c1fc84830f15075639781d50446130e0038bf086ab001c614433987ea0c2c4e5823709060dec1a983f906aa0ce43c94499800e2f7a246c0f904460ae2172c27709260b92245c2870cd5121e2bb8388860b15d418242b38aea0aca242c6c50d8e19a2236c48f07021baa235c57106ad119e2ed86ee865b176c538862b03a60cb43354447844e111a232c5670b65118e0c883d888c3071c032445d800e2f72226c00d000e2de2049c0970125112625e801c887f03e405c441d86ee00741cb82a88833123c13a8ec281f70c642a08321054603ea209c4911c190ffe24783b70f5d0fb60f7899c87bb09e476243db8ade3aea1ebc17d0ee50dce29e853507ce12fc1b943d381d61f221e4c95906b31e5c1ac879c873305fc1ec4387870e0e621e2c17f02790f060d088a0877f12541b343a98aca3a421d0c61f009f013c30d43998ae620e21c4c839070f05fc4cb425d8c42186412e88a685ff15d417f43598e721cbc3b2432d8d160cb2197c27304ee36e2196c1e70c410c461608210849f0e84127430f82de056a186c19d0b890c261b3871d01710ae615c81d4860f12443d38412860b12e41bb43038c2a1a02180c2d10d010bfe11a84ad0942091a11ac379046a0dda174c1ab0b890b9e17981aa85cb03e429142b188a60ac216cc38105b109ae2a8854f04d50b8e3f382710bae0fb2170c533022d09ae088826b00b61a2216ecd590abe35d216dc27502bd0b66248895d05af104444d42d398b600346d842cf859e05a2164c1c50bb10aae155855b0ac239ca15fccc70ac2335215dcdb70ac238aa156c2ad1bbd0ae605c871b0ea50ade0a88136810b10e404242b389720de2158c5510ca21902157c2731b610ab62b08e74855737142ac8ddc850f1cbc3f8427d853205a213dc005001e2e9a138c54f0d6e24343f3426f8aa22752136c039007a13b4078424f87520aa2125c50910910926072807e848f03f415483c306e9091621c88b6848707140e5803c848315442a7828b03ca0bcc0b5423f84fe0b240b4423786f20dd428384df097d08d61e480fc845700e43bf803e843b0b240cb421b84b607d623a86ec83e7033405b41b185960b240d8831f05960b24032803883e3123c4ce41df87d60eaa0e8c68d0cd504ce2a88132836f0bcc01940ed875203b401f41b587561f220d9c0bf035d06c601f83eb007103f61c780fc835f0b1407841ad8a9e045c02d82f90b91066e50f896501122262088c50d022105de0bb896b010e227a0c9c54f0baa17020c0c255014905de046808b1095054e2048153081905d617c811682e7049c092807c82af06f4032415389ba10fa0a7c4e10d49053606184c08297064c0c582a6828f1d2c2ff41338d6e190a098c49106cd038635b80e082431a344da411f88f601f208ec4dd09ca0dda08dcce90aca332a08cc49106d1044e1e2838f06e9043e14c831a80e712cc03988b306f104360388043128e01ba084c1eb03a1041e14b81e282070a74344410182da224a07fc3cb06e9038617185510a9e03841bb40438306010a07ec399055103ee25f801c81c706f401c40e1873226e206fc8410871035e37686ff01ab11d41a940d38796214a068c17b034e059a067c11f0c9902ce2af88c881630bb447740af86b62342056c5df0f69007e161801e814f094c4ba409d8aba0ffa04dc14f064a053204cc18111e101d628387c280e715d443840718bc6162a037c5e3116101b62f6882a8053156c014406b859e23aa033c55b12f5016e17e895a80b3156442f405585e224f2029c57902d501462b08344809f0b4427386aa808715dc1434041862e0c94119402d898a14c4261402b837206aa014c1910271007e33e816305410076091812500aa15ec0a3802b003a02c4059802905a6014c00f851d0a4213d446a802d11c20acc34d87fb00ce04940948123102216d42c088dc805b048c092814700520b4c015801d016602c402a8053003e122c290851d0086049c41b824f02522044364857b0232013c2b4866d0b4a155446985a7065a01040168ab1070e230c3c48aa504de) (q (ReplayFast.packedGroup 6 0x8402680c304ce15042a58025076a015c24184b501f604bc57a8447029a09142cb88791579053620080fa805f04d401080ab005e03ea02bc3ff0041013609a80250a9615042ba856b0af20dbc0a683b480432bd45848135158a00941d6839b156e03e42a381290246152c093835f1522013440e880d0042015c40c43ad804a03ec097854b0a82265c1da41958b2203ea09ac02501f615042a58591075903ee012854b0a82065407d8129024a16d42d040fb826a120c00e8321063212cc556859901f512ce012839b135e12cc5a088bb0b5512ce09a8483003a0c8418c81cd01f703ec14f4195832a0eb209ac593155a16045a380250252049456184b3160a12d409a8038896702ac2c98aad004a2bd407c85a515be06542c98aad004a0e6c5a58581168e2bd40948123024a0c842a0812700fe10ac5a786ad151600642db882109661a345a845b98bda10ac10186208b03164c0128aad0b0206564cb8135826a06522c0c581155916de5618af50252048c58280f90032207a2c0c129024a16042dac585162a00145454581804a0e6c1fa89af0b0216ae56f85a580062a2a2d0caad0b27000454540258b2600340128995155a1666004800b15be22ec58a40ff8ae203fa114c01d0a72048c0928541045100be00687ec804b009401780070b2229ea017c00d004b2bd41938129024a0c645a082331656088c01d8aad005e209c012890e805f04a4092802f004e204a2c9c9950b262ab22cbc00d0016002458a83d915bd164e0038a7a8b2316444ca40fb8246049407d80c48b2304bc4cb44b5896a0ffa2c7ca9100022ada2c5c5eb053207922bfc29901b103ee25a84b901f511260ca899687ff048c09280c486db0494093842900fd09162a38541048903ee4cd853901f5006e2f1853e802f12ec06240158252049c00b8823002a21a200bc129024e006c00b880e86d70dec3754195832a0dac190832b089206641b683ff136615841c245378e5605021b5c36d07fe0dac2f4856f0a6d11261b683ff032a11241b585e90a7d11260ca836d0a8a0ffe29c83210a820c642bf436d8b1606540b685470a7204a409181250642152c1958319005611245968b2306da066401d858f0d850db618c88bb06420cac193836d0a72156c2b38595070a34ec2f685e10d822cdc5978b3508d210541ff44498b1616440ca88bb0bce16542248ad700062a1a224c449032a164c546800315c516562b3886688930c8419584488b2705b40948123024a0c84195856106c621dc0cc803b029a163e061837b0906099c375458b8b160c6401581950a960cac2c7856f0b260d8c35b855b1281164e59885918aca2d8a2c7c5390642150418c82a1097600721b5c5390642150418c836a8b17048c0928321063210ec45c457f854a130400e45458bd614fe2b488668a6f0654190832b10ce15540cc8561136511264d98198883b1d0c0ad4195883a0cac190899503291076097832b0642065c0ca83a7151604bc1958321032e06541d380051629100e29c8123024a150406280c3053a12ea1b5c29f089104be09783330a96150449f800700262a0a09ac54b0a8222041d540858a8e04942a081270bc2076c2f68084825f0c841958135033216a40ca832702a204ec19985470a960d7c2a083ad0b2e16ac097836b06f20c9c190886706a6100c2c0841d04210dae091812506420c641b5801d018a219c0ed829e883b151c29c83531a76116a097c32b064206540cc8333025e26c442a89c10a8e14e409181250642152c2a0831905421074114c0c3097d04be2a383270a8204bc1ab81731382196411444018022003454a4135826a15120a6c01d0a8e14e409183210a960c6429b4135829a064419989b30a7e162c0928127117605cc03f857f026a10042aa458b866615142c0c547024a1504093817300fe082c21c4545800e004453f453f8a8e14e409183210a960c641b785750a7d05360a683210656065c1cd8b54829b0ccc2a5854106c20eac1d681850b2e16a42aa83610a8a14e409181250642150418c857f0b0217a4150814c8b0314e409181250a8212f425d867b018515fe2a3853902460c842a58319003a1b0c14f45458a8e14e409183210a96150418c85eb0bda12ec29fc01d0a6f1b0c152452f8a5a1dc441f82a88a5b10bc21982a88a4b098438142f185e20a92051c47b0145029629280a489cf1a9c356849d09ce147a295c659114e11e4204452784b613e2292c47508f61022031c1c700c51486108820d0bbe157c30c44eb850622ba21ec56102710b2e0bf816484fb13a421e407b83ae147c03d80c881eb0b2c07a41f584aa07d2137c5670baa13aa0dbc25104fa06dc2fd423f8a9e08fc137422f845e07e40f041a980fa020427480f2833717840f1417782ee066a0d3c1a9034d073e0e78d7f1af6123c6bc41cf839e12542498dcc8827104c7098d89092a3822209c4130926123c6c344138826363a28fc5ed081514762bc81668a0b07dc11784f88a0303e46af44ff81b21d1418d40958f1a0252167c2cf018513f606182f503c905f60be81fb02d2153c09e44f98bda078227bc2f915b513d62f386ee84030a2c14c86c08167178410081e10166078a279c5df0812157423844ef8bbe102a26dc03b07ca1f2226cc5b10b5a0b4427386a880e301bc454807088df137423785070551) (ReplayFast.packedGroup 6 0x12c12b86390a5514a616081d70a5111d623a86128c63060c426425984a6096427c406187d60182316c55104aa096c0f0436b807200ec0b6836a84e315442a787c680e31574138854300e1189e1d283428c4300145dc461f8aca372230ec4911d7d0de62b089d106f2081437f834689b7136c04143398936049a0dec33906a506e60dc81bd04d917ee0f1818116850be618b82f88b970f2c2e5451184a608ea052c5ed014911be130846e821b03440864263886e098a27ec28d09f907262fd81c88807004c201447189be11c20bec27f02f913be16384ee8393137c0e4408988ee0222068c57301a109961098264816f09cc05b815e8a1f143c28885c881e30c7c078461b8aca308a1f1c3e30b91186611184ce8c2f2fd40d08b9a8c2b114c0934265813609920a4c1490f650a7e1768589053d05165d581451a19184e26f8507024d184622b8352828f051c0e9460f885217b4059460b881a12ac093457f8afe06dc08744b5852e216425a816889b7136c2044609896e20ec3ac829b0ade1f92303c20308560202058c55b0dba02c443546058702048a301c00717690f3629a85710799018e026806307de0d12300c0e500710b5634f82d4828b051468f45fb8a6614ec42e43cd879a244a2fcc2f5024913be339894a826704cc1b14221908e07fc0c08220899717742b484ca8787109c277408587860212292c20b07b20374292861e8bef07f427545f381ca01f2206c40d081617c622a8423024d176619f83528ba315840ff818103c10fb620a83ec8b9b00ec456803c8b9715c41a9808906e90ece2ef86730765144e289808a8b7b154420445bb897a0dd21d6c3cf07590f961f2815685cf080c4c741bf8ade1f9c2e481bf05cd16de0ff887e8b6b088c3e945b186ce1b7c0e845ab8a0e1302224c2eb05ea030a17cc44905f2030a2d3cb99171a2e540708b8e8b4b1d3c0e945a184ea08f22ccc5670ab60e6c0c8894f0b9e16c22cbc00700222eaa2c9c381091e048a2c8c591002200340038b6e8b2316445d3800118751646004800316f9163e0088007175100ce2f580328a4f179422b8152839314241ef812683030bac09e813b04a60722052c0a508f60604293458986260c7c0d540338532078c01981e488a3179420584090936114409342638bc2157430f809d0102098c37f4053837606ac18a81508067094402988c3125e00ca2c0c6b70ade1f9c48985d70fb515d612f81508a9b239c0d388fa8a97031404580c88a8f03943aa808b018915061f783528a73171417d85c08a5f169c340452d863e0c9410744f3897223da278c429107503be077807e89b7086c03f44bd81ca136a181c5510a9e075c18141338442183c09944b583c626ec01941078bd602840db8106896706f44aa44a98d6e15bc2e142a385460854176816685a31a9c168892a85f70bec360408d8bbe10ac204408b85de045a044c4e507ce049a026c3eb0099021e045808710ea02344344087810e02244e9408b92a22114045894488e30f7c278446f8cb6026c0a881c107b1112616082ed0249111e2f3887687f329c43cc862b03a60fe42fc866a86ef107c093412986ea04a41bb41958ae20e540ca42a7884e0a9a201c007001a2dd2200cbe317da07ac5e743ff844e088c5f743b387fa18821d6c3c7024d0c262488273061107be22a8126816f1cf438d80b683d30eb40f481ef1cc90eb66a681eb1a690e2e62f838118c10de612d88be86db10a4059407b896e028403d8758869b0a5c0f242cf850a0b3a198c33117a62f6c0f68ba086630cc460281ef17490cc60f581e917590cae2f1856f0b79092e204824b08190c9e18e825903510c860d086d681670c842044015802a02ca190c01508e1069e00a81a6863300541d942ff802a14b2154c0150a5d0a9e00a84f2836f00540db424f802a11ba11ac0150469091600a824e8467005417f4073802a01ca07ec01501f9043600a810c829700540a54229802a22f20c3c015030d026600a80988393005446040b1802a02c2057c015015d065600a8902806700540194173802a1d9a0a6c0150b95052600a84a8826b00542c4412f802a1532094c0150661049e00a82a8824b00541534123882225ba07dc015010a0dd41bc833b08de0d4a042c38b06e9015e1c9855910a20d341a2404d806a1742023c189039210f2017c55d06ad00962ec85c68043079c586401d891e0d9a00ac02f0b1e03ec4cb808500420494094844b0a7215041b68057097a00740b080470a72150401081250252163c22580fb00ae0db425e801d02460094193832b0292013400a4123864e0c6411981d702e5011e29c854100420494094858f089612f400e826715ea048c5468a8f150203e42488963103e011c70f404d825e03ec2c789970a72150401081250252112c02b836d097a00740b1899515ea088c09388b702e60d04026412f804a2c2c0028a84824f00945888005151103ee012858f004226541d389ae810b0094560800514f9015e010836d080501360ed8554805f00940178a83001e29fa017c025064e0c841958319000a000c38940258b1e00840928129089616142244021804a03ec09789970a82152c01283b5026a048c0928021005e12d40488229009a151c093814d010a15542ab843900fd00be0ca805701f600bc122800d154d09160918125026a))) (q (q (ReplayFast.packedGroup 6 0xe4a025c11d03aa055402a83cb0ae203fc26f81f506a60dcc1f384af08ee0ed409382e9082e155c43d847d0bc207a411c85d50b46167c097804b06260c543ec8139041a01fc05e808683eb164404481d5079603fc039857102aa137c28382e9023a0fd402a8237040607d404042378882137c2418571046e0e34127808104160dc211bc3b507f60fa4186411d81120fd402a83cb0ae204740ecc237037b0f2c2b8837310a20dd4049839107250486004800b00022e8208ec48302aa02241fa83cb0ae212bc251837505d20e4c06f859100fe02fc05e83cb01120fd41c980df0ae20554174808103aa015408e834f129206f42aa8121010e160c13787d88243094422d81d9024106f62bd859b0a5611442e240879936358c0de808688b718f449341bd828606f2228c15500a606f61b8800103fe156c60982f717fd04761e5808907ea0e4c06f857102aa0ba404081d500aa0d4c2208451023a049c22d83e90b8a17040de819d0c76079466a83fb88a60fec3cb873909363284643806b18e1126e00086291819114e6248001177111460ea808907ea01542b8854308a60ed40f4859b0aaa17bc0ff837087fb159466b4393879615c404280af024e0d4c229839306710ba606a86ed024e0c5419283e905d1035e04180d700fd0f36006800716d90dce04483f500aa0f2c2b8835306e61e2c1ba84df075309a425f4397842e078219ec1e5058207820fac3cb0ae20dd402a85e10336080c56c81e106a607d411b80bf00f904466b78e9519c2384472f806b1c7d00ce1e5857106ea137c088833300aa12fc42c817500650ce602a83cb0ae207a41f482328113022408882fb800e306a134c5330a0e0d7c1a9422d8752383a0f4c055079615c42e285c109de0bea088c33300aa0f2c2b88671045a1b64253849b06ea04442a180d508a208cc42980ef0b2104be36081ab0b9104461e5878b094e15c41ba805503d204bc1f486110a7102261e58571011204441348d62845b0f2c420878b094e0ff42e541e9894e0ce2088cd6d0113022408880ff072639b208ec3970459044608e80570ae20f2c338885300aa1e2c1ba84a7093604441c68451024e113c06a83530b5e1024077847d047215442ef83cd0b9217042ea85a30b3e0cf40d58099042607a219ec5af06260c5419e43cd8b5e08e417d86c10b8a0c4c18a85a30b3e0cf6290813d03d305dc0f48dc4823b0f2c2b888410f160dd408e84a7045b0e340934089811208b2134c0850f160dd4253849b015e049c227835281130f2c2b8837500aa0f2c2b8826906a60f9c3c584a701121144119c233122509a602a83cb0ae2115c22a844f0f16184c1f48538845b0f2c3c580ff00aa0f2c2b884df045a12bc7368085015e049c489835308a608ce17d86c10b8a0c5c3ed406b84ea1862019c4af09be01541e58571137a00cc27a8859052e0bec06185c100d603941f483b4845b03fc26f80fb80aa12fc049c50b0799015631f83cb046615c41ba809300a901ce5cb800118550156116805500e6000c6064073879615c41ba8269094212b40398511024e08b402a80fb110e20fc004852a845b0f2c13484a1095a01cc2b883750a22049c07d863f045a015c41f833d0c860d4a116c63f046634e2049c8530726164202ac3cb04d212b42b88375046615ec325858100aa11041a980af012600443dc40938006024a02ac3cb0ae20dd42bd85810c9608cc02a800300122e1c1ca80938b2e304202ac64b0022015432583cb04d2128425680730ae20dd4288812701f6024c41f85610aca003c6aa409380062ee202ac64b0c4a15ec1e580730ae20dd413484ad0a22120c489867500aa19341fd87950fd208b4049856517d108b610c8227045a07946fd464d80e61eda325c57b079609a4256857106ea08cc31f864306a602bc2c086d48c870f2c13484a1095a01cc2b883750a22049c11984530ae2244c33a85550daa221c2b086430aca2ebc0028d108c8734040058c348c7f08cc2cb46379a9e159468f45118a860fa41f387e708b60d4a119c3cb0ae208cc1ba437186e2002c0008bd486e3317c0028b7c84670f2c1b8885307960acc11980d706e203ec03f86f90ae2144418a83250c6e06ac31cc7db0b8918de1e58269022615c446186791225169e6b385651ab516862d08be28a230f2c159823301ae0dc407d807f0df209a40398395022615c448985810d7619e433a823b118607942768511000e169c2d08637177a2ec41128bb68c6f0f0460d45a1976a2f9c0708bc08a23001c603856517c513b63dc8e7686e30f2c11980d7056603ec13484a101dd035e12d80d684670f2c119831d01f6035c04040fb879621042b880fa84670f2c2b88233108203ee039826901f60dd408e84ad0872172c22d84cd0b0108ce1e582b30ae2020404180d5046603cc4e684ed06e113be1e5850b0f15066e101819a85ef04e409d816d03ce168206cc54f0bd60a3c06c831b05ee0c0c3fa4033896a00cc25f4477823a11dc09342018aa2249c10081e489d7144409b440b8aa20d560f181e509fe09441898216844b08941aa42578aa2102c2ab81e309de095a273c5eb0ade1a1a166c4e7059a13aa131c20304c518d60fe89d68a5732bc2ac8c9b002614aa319ccb30aca31d2295c5510a9e32bc4338c62896b15442a782410969095e2f6840909f2) (ReplayFast.packedGroup 6 0xf9e0ff840702fe06a20a6c5651d3101be1ed85e908ae01ba025c1ef08ae0534025826884af095c0cd82e70c0e0a3412a823a87bf11542a380e506a201d406b434383162552127c5651bc105362f28457092e10240f7849f083e0cfc182411d849e0eac1f383df06a5024e1c285ed0a3e0534049811d0a7e102a166c5ed068614fc16642698c5e16bc0a984dd083e0eb20a9c5ed0c5e16bc1a984dd09562104093835b02a507be1fd826881d310a418680e9107e02240f7825c879715841ed40218ea61cf413a815d03a605b401042cd8eba12dc14d82cd09cd08362b0820c858f14c41e540e98a7603a212bc257058d024e147809283730c7c0dc442b8bce17ea17cc31505f10c9e12f832685a711dc16940bd8b2e02f2201c41f0be10dc6201837085ab15a416a41b389c606ca117c5e7045d01c60958070884b157c29244078ae60fde25a85548797127c1e5851e81d303a421243e3824e127c20383cb89d2152a0dac535036903ae29880eb093e152a128c5eb0a71081e0018bd282b3081c37f4109853a105a038c005173601c4128858b000a159461184f3066a2eec60f8109184101c60388417037e166c19185aa821304240ac849c86470a7419186468767039425b88290876144c3aa425184a2001460043238eaa0ecc1cc425180e2105c3ac80a104a20a6c2f5858b064615bc19a87f50d761adc11d43b3896205d21b9c39909621dba180c56f0bc61adc18080aa868712dc304875901420a6c03d84e704a2085c35082cc849b15945ce4173849a023412b819b04060eca038c0710b56162c2148173029a0e7c0df4329885205cc1cf814c861f115c1e54305875a1842037c40900de0dca171c56f0d6e0f8c25442938aca35da139c5e9085501c60388105800a2e6a038c3050ade01c42c583350aca04c435b84f3037e010c0558293021a0d443f385810b92173c08241bf800a002c5c14131800a308a096c0f904460fdc05540b7834e2a7c09240ab8d6e178c2b7832b0d02138435640718b0604b4002800f006614dc05b807117ea06842da8bba80e30d8c27986b70ade02ac711830f1d5204c408c837b076e17241718071053e0d0c194832a816f12442dc85bd034209cc05b8ec5019a06fc25045bd8aca391a2dcc5651ccd14de00280131c9e2fcc0d085b51ac506fe39c89be825b06dc2be86b70ade17ac2c184910b1600bc2cd81a10b5608bc4728219037e0edc08c841d0ef204b429b45ab800a167e0078baa8b3700145fa458b800a004c6054583800a00cc60a457d800a186a2b8c5651d110c3e0d0873d061d14e63fa81e289e7178c54b43238bd62a5a182c005183500de18284f3006e0c8a290cdc7001a3192288c12116ea000c61944ef98b600045e844bf800231a21fbc267057101fe20783f700fd03c63e480f100c909ee009827a861f0c3c73144ad8bd626da253c5651d39128669a8cc11a5608946a7449d83420c3a24dc2730c3111f635b81be88ef004c0058c78858f16e4126819b08ee0b1c4a544778b72093404686a30b5510ae24e87be84af080c215825688b70574228c86f03a111160688124884f0e9c07344179afa00145e343fb854e115c2f284970812107c42483f58a160ce21e5c5e706e616ba11fc0d1047e0904092426988ae179424b824b081209a4424406f8c1a01ba0dbc1b70b150f0e2f6830d085238843fb85af08aa13020fac55910ed02b621380ad078607d42d543c18aca36721dac5e1082d06de2f58299036e078a1d4c5670af90e4e2b085db086e14921c8c5e70ba216da1c6c31d08090dde285867710910c6e0ff818189f2060418d43758abe0e22038c55900e10dce35b806f08f20ce21b6c5e908110d2e16082a0868f1f8c04743398c8222a4324431985e6171a188c27703a50c36188830d085211541a1834906b60d2c2a8840d024e138c06b4311885216f41a442698a6a09a20a4c4230be20524305824b06a50c3620f835d06850ba62a7834484df1584442425d849e101c20484ab0aa2022441f8126812f305404b8d42849f137c2728406846f18bc2d784ab06ed055e1f58156841b2c34473831083eb15742ef825d09c20f0a0f4ce8b1d0a1a3474341d9873e01420dec4230c4d04a62118770823b036427f8093878e15bc33c82990b8217242eb81aa81130d6c1a3408788b2185203fc1f3010501de13c8077088a10fa025c5e506d900ce019804b079601fc04c8853080501560088d1e806701fc1e5804b0616024c01980551396137c04483f5097e0ce404383330ae200340038597023a250c06f80d701ca2dec1e08b76823b004c0038bcf07822f4a06acbcf0aca2f72043c07f010e034e006800716e1021e03f83cb0ae2021c02a804b0796272c089830b09be01fc199808907ea0ea2025c57100fe012c0448007176e034c5f0407f81120fd402a83cb0ae201fc0ec86d880ff0f2c2b8878b06ea12bc251839300fe02be64d8001181501fe1e58571046a210406a82490f1612bc2518375072603fa025c3cb0ae2012c443807f046a210406a8249015e03fe69c80fb8006302a05eccbd00062e5a057c3cb0ae2021e11a884101aa09242cb40858b2e358a03fc3cb00961e2c3ba885301120fd407d404b87961e2c1e58571023a012c042855d00fe141c18c80af06e901fe38a83cb0ae20d4c0de8129095e)) (q (ReplayFast.packedGroup 6 0x1b402e8561025202cc20f83ad011a100c11b80ac811b0d6c0ec405d86c201b4007808d054e17b402e804b016a024c1468281052e09a416380bd089e11541a8834f024e0c941cf82e9025d024e007806d054e0d84046805d009602d42f6809b0dde024c2d7824b0bb1024e00785ed00da0a9c1b0808d00ba012c05a809b0dde15cc0fa845506a20d3c10089130b8206f41cf85cf035e00ea02ec5ed03ea02341538385059a01bc06c80930afe13fc211841f067e0d040d78283029200fc02e803a819b071c11540bd84760e5a04dc09b05d608ec18e82a4816b17b41aa40ad801e16bc31784dd06c201b40468353067603c42e6405d80ba065a04dc1e1067a085c18a82a4811b17b41948429061a38841e185af04920e7c23a406d80da165c07f406d801e17b43de808d015a0c6c0ff806d04b2153c0f0810f04ce0a3c03d823b08ee18b4015808100fa108406683ad0b9219e431784410236078410c809b052602d41e0409b8c06026c05ac0f9111e02d2046c00f06c2115c122808d061e07ba056c00f0f7a17b41b080e9015a02f420385730dde08fc31681f903c2020421083ad01de115445281270b82174c2b140ef875a18bc1a984c10a6a0d7a05ec3fd017a004c07540bd801e182405683fd0f7a17b405e860d0c320684250841701ca0f7c27e84db0c5e13fc21084830956099c1d683e30a820daa075c56508b903a60b98256810b175c074400f810a01bc007409b9b0a001c5e0400f810a06cc04d800f019603ac001800916f503ae5d280011871003e04281b30652026c1e5800f174a0014682400f801e081a04dc0850366026c07585fb019617c2075c1b3010a0f2c04281b301360ca4075800f00062eca075ccef00e233c204dc0850366026c26180cb8bd209cc27884291c420db426d80ef089e273418e86ec814714440908005001e2dba04dc1b3010a0f2c04281b3065208e42f481f507b60cd40a2809b107612dc41480eb083e028c19f8341081a09c41a8847304ca016c0658135048601741f9409b8c0e105c13580f901350516111822707fe00146d5409b8426026c4a28965028a000c19841b3836618ec2cb85651822000c69f41b38366093430541b38366177c2b285b483670f941d981b3010a086c2d38e03044a1594717849b1b2d089624387b907cd086e1f283b3036602142f485cb0c2603e410d822704720974112851f19360d8400085950dde0ebc606826b070625ca1f2c3e50813001c30d43e5800e2fa21d9c0850766086c2b2825c83670214056c0ad07f903561db8e1e817b18843b540ad815a01c430f40ad8026001c06a408586c202b41828085017a189c039408588120d840568305093e184431e808503660f94035863a8c7b165c5ff80031a6118462cb8c13000635021f2c59717e6000c69341b3892e164422b8361016205fc08e803f007a06cc0b284b307ca184231dc59717ca000c68c449f86c202b40f780ad06c20c1412281d5015d10261b080ad0c760c160f784570bca125c204849f0956107c1f1835b060918ee31d827b84f61f2a31dc371015a0d84313c24503dd18666e58005182509162f284570812108424b836101ca12ac1f18245097a00ec1f78610848b179422b84090842091408e461581ca12f4449803b0c2205ec4aa461388760004629451f834a000463c425d8a3e09745f245138a26004c0038bd28c1b2fcc0028db08a2736ec0028bfe87fb1e8428940ad815a046a1e6cccf000e2e52126c3fd000e0932039c3cd00e5182e5c98007199118263048b9100262e5a304c005000e3312303c6071722003c5c54607800a000c65d40ad815a0a4c0568d5c8c07180c6ad45fb800600245b845f1973e000461745cb81a6114a03bc1a100ed02b605685b90b95177e7298007180d175e003800d16f5172e0568dfa8b6b2f8c0038df68b1730040008c8c8afb2f8c0008c6e81d32ffc0008c86815b02b407484eb8aca3a820efc1df182600345c441df8002001c65040e9815a088c275806b057203a40ef85610aca0e1c72341df86c215f42b28c1117962fec0ef85968afb000c00385651c5e365c69f81df816205fc075889303be1802074c0ad04460ae4275858b0ac2159461180010afa03a462b458b8aca086a21dcbc3001a2dca10dc21b182200345c3421b8002001c64f41a596f200345f940ad9c3213ac21d875107520d842c58bef1c36000c691821b1b1a02b407c8277092a069470e458b844e0ae42c585ab80062fa22c5cd8b0436347a2c1c57d170e00245d7457d8002000c62244c389862eac29bc0091705130e0008003188110ee21d84c31c0d147e0038536887713ac21d8bef000e381221dc2270572147c2c08be506c2165c11c8bc10f7a0f7c2be808d03221da45f68beb023a10ea2c0cbe50a6f00345bb451f800e000c28f8d1906c214dc13a86e702da36142bec3df1126180408e83eb0a73118401445379b0a37ac292c0e501a205fc115451f800e09760008c70843710a418687410492086c12e445d88ba3722289c7d11b4513ae27084e78afa093a271cc6b00022f7a270c6e91b51128624a8076857303e413b8495057111de0ff84eb03c110ee1c0868d1475102e09d870302790fee0ff806d017e10121f3c5611ced096618d85ed03fe01b40f082eb04760c7412c862d026e0f9c15285f3014d) (ReplayFast.packedGroup 6 0xe440ff8015027a0b7c0b681430aca056c39b872b028208640ee82671d3a08b4275848f043502562b780948153003c06f40a38a7a02f204bc61300df0ccc03740898416036a03dc02f0b3600bc0b7849d0016001439e8eb5184a306c0d0848f011e107420783b701ae2e0c5dd80e50942105a017c02f198d01862a3804b8a6206d2017c00f1bae00bc6d440458ab2085a021c48f08320d9c047886107760ee4268845f066e068a017c1f5008a010c2b9802f049d01160198dcf0086011419a827b0096010c02283350a2604c40a2833506e21dac11185dd0ade15542b284cf08ba099c35b82b1012e0cac1cc83ad096206b2025c043008a177419a856f0aaa073402580610342093c35b8133060611f445783b704ce01ec76140619b620044681404b8086011419a819b05ce099c14d8417092204c40d087c11d86080422e40458426053c0198043001e028c20b81cf005a02dc10a81150152012c1bd8061023a13bc2718309065e068420c80451061012e00780330086028c016855d015210dc2168089074a0aa41d6824f0bb6021c35e804b0a3502de0cd82e704060bac152831d01dd028e05180b7023a13bc1b884e304ea1594762855d086e123c06c832d0e7502de04e876b0a2607bc07340a380660ed40cd82e70406098c133808301460b4c290848f1d8a05c439e838b10c9020e07285f304aa101202cc059074e039401d83431125010e0198043010613146e14043810609ec041804306e102562f186b706c614bc18040438302020c07a81b70646105c248851301d6010c06880b7062a04343b5844101f2088c04a40f5810604b413d808301d6060408c808301ea051620b8491022b144c3b580e1055e123207ac36301ca045411581450b3a16a407a4145828a0c0208cc119025b020c1b84119810609ec0c080830142105c07585f7070a1adc256822f024a158c0c985d5076e12a408c819d0ed61de475e88728143028414d83730f61020e0418212823b054c5e94083829e06bc0c080830646105c2488043036e00f41278d59025a36fa041c11d049e060420b833306c6020c15d8d59093636fa041c6b709e6178c248856f045e094447282670a5211f41db83c7079e046417f877d01061c440f9411d8302093c072856f09e61adc08e821d8536094210dc4511d8906060c081f4837b06f427a41f59b8a001c5ec41ef80d604c20c0c14f035e003c10981f506c200fc2b982d1049e378c0c08ddf1bba356434681d9082e00b403a80f91b7e26ac2f388b5009507660f781d90252103c21989b504ce1d540ac839883eb053c10d824f1bc636dc6318d591bbe06840358dbf0bce07d46ee868d0c523b243ad421b849e378c6db8d591bbe068403584a11b7e105c2f3822f01ca07d42028ddd03ce07c420780d7079e12f40e48546842f0e8c2198348807f15b401f42138066373a103c1a105b501ee2b7802f0d6e120c24884cb0656105c133829b1b5e36ec03d8dc084030edc23e41ef850a18c2084c48309220424195403f8ab20e9c36e8185069200fc2d984e9058a1aa20ecc5e707ed02de2bb80b6837b08bc11f41b381f21eb20d7cbd90002318a0c0cde3091e373a0b9c50d022d056628684ba82a7000462e414f97b2000c686414986c6308a0a2c289032d04d60e3860082632f440038db0825f13543aa412984920b943a0409d886e02743a081590491048625d853d09be1f22080c37b0201047608a83e1032e08741c64115864a14b4202410f89163ab203fc95900fe25e207ac4bd0fcd03ce2f188e281e312e415980c50a2e152a065c3a7019503be162840481d30a1c47940e78932372a01ec3a700b2061443584b30079036625f8bdc819710dc07340c7872a039425e844b0f92221c1f782e8817b0e941e940bb8f7604c205ac005014902b619283e0814b003c60d409b801e383a04bc4a50655024e2fe81d280f70e040d0836480eb088c15c406f800e10ea007c033001d012e08a8adb05ea1922007c07b0096003c037830501363a22037c0750796012e0078d6b001e01d4025806f012e15c42f2859508ae39ac049811d0b2e003c30a80b2812f01bc0258075001e02d42f68595015a115c282849703de16bc00a83fb029e0294293815308f2190471a85bf034207a404b8894816b01bc025800f1cae38d40358e8a80df012c007806f0ae102ce003800d16fd02b600785708147372c0068c6a8137003c2b28e0a812700cc0f7407b801e336a03ac033001e373c019800f00db001460a405d80663a2a025ce0b001f0d8400785ed00ba01b4153807b0ac20e1418d80b30302012c21180f5012609a422a80750a95024e02e806d001e17b40fa836100f615843778385030207ec153804b013602cc20f8423075a1554049862f06a60ddc3eb85c6813702ec029843c8127107c21183ad0bda15843778385069e100c02883e901260bc415282ed0b8d024e2f681e509fe229418c407b86c2003c02e806d00f6028c153804b0bda07d43078429061a38841e1854f0b5e136c23883b104660fa405f85c1114a079203dc06d00ba032c051406d80ba003c1b0806d00f6164412c8505092e0fec0f7407b80da01740078785012601ec41d84b710520a6c05088e9118e031a049c06d001e01742c887850bda07fc13981e1021e03cc053840480db0dc402ec00f0bda)))) (q (q (q (ReplayFast.packedGroup 6 0x3212030c279092a1baa018c031021618cc0068060810b042c02e40618062042c08740318062010e01f8084806300c4021800d000e2e12021c0310086018400d803f082202cc0ef805f84ea123c04783f90f3a1cec397805f05b5010e01f80b4806300c401f8e4e806300fc0188c9d0002303a018c01b007e040c0188c97193232840218c2a8063006c01f80311ce2334c0358d60806300fc0868275022a123c1fc877d0e760074018815c822b0004604410d807e006c73c4103807e38aa06dc4c7080903560e08199063a054200dc00f0036211c14c826703fe1d642f581e101aa08b46cd8e3d1ada043466f401b81aa006c72e40d581aa036c14c884681b700cc06a8577003600fc06d85510ab6157c7278e630b72395c732860505b21adc24181031b25036e00d80da81ab006c06a8115006607fc3ac8007178e00542f5853f03fe07843ac884704ce02f40038565182a046474c82d91d390466248847d076e185c76140bd9c8a390c6c882d9017904560038c00821b11f407c83b70641035600d803f021a159472785eb03fe211c11081e10eb2099c1f38d950922358c66a847d01f20352086c03f006639aa085c1ff0855006e00d803f01c70bec7364061801a001c5c0401b821601842bb80e30036043405883750646129c0a682d907810436085806103aa038a00dc0e30256006c2a481d5064604340038bc6821b038424882dd0c0a35ca071c577007e02bc4a6832304ce33546b18d9509221232030c10b01c60434204801b007e001c60f80610ec23082030c01b06c2181416c8483178e0394030410d83aa038e08680e3021f00fc27640e3839a00fc00d8d631c5633542b787610d6e038c11181a10b860b8c3e985cf059218046ca410d807e02ba085c033020b00fc7358007182903de0598e6a81eb061c09c40e38b1202ac14f82ed01ca00ac07181aa81df0d6444d40b5800e069201fc03f00e202d401740db86c616e206cc42f107d02d601f8561016a023415480470ade0f3c065c6b9122502d605a86330002186a023c561074e064401488e7163a011c0a840b589f600fa043c427074e064423f8066810317ac06f405784920de43a04041877e1d24188403f801e00fc02b8099007e015c2b0838702560104036ccaf0002307a01fc033005e01b402b802f007e01de2ae8467017500fe01780b5005e02ec017805700ee00fc0df407780ee015c2b9802f00f630942478c21183e3004346810f04ee105c0ec81be80ef00bc02b807709cd01ee002802e80ef06f40df40578102036403b805700f501de01780b5005e01ec03b80cb0ab2159c1ab80da80ef00bc0df807b005e01dc0778045084e10bc2b38559074e13642e98127081e01646cc8e8b0926021a077c045084e10bc2b38559074e13642e98127081e0164077848f010f00b443b83cf082e17bc13c86bd010e148c07b851a81df0014612407780f601dc2ac84470b7903ae39c83dc80ef01ec03b802f0ab2111c06dc00b0c6501de03d8559088e08b402c8559088e105c02e8293023613ac248807680f701ec040c12b0082020203dc03300f503662cd802e80f700bc03d8005183d01ee017806d005e01ec08240818066036404083a901b603ac077858b00d630b40008b9a81df2eec0008c4a8103036c1d4808101d731fc0008bf481030e44040822c81bf07fc06f40818ac207fc09e816d05be0e44205825304be07740408267081e057439e8eb5011e017206dc3a901b5036604480d91d363a3c7218e631d0a3a5c672804384ea123c1fc873b040d0106021802f011200cc02040df8ba2078a020c0df02362e6c0208001185903a60e8878f0fdd039e7548eb506ce1e1c04740df99be15ec06c8ceb19b633446668ce71986123c13a822301d2074202fc13f11e5010e02f802f008615842b28e470dde02242f78561045207fc16f83c5064e102a044c3d901ba02240e0857481b315840ff813d05be102c0e0825304be0c5418e819903ba17cc152405f805e017c06c8041006630540008ca481b3010c05ec0331c69017e01783930ac215ec05e83d70d4e036402f804101a332ac0008c1a80bf01041c9805f016f30840008cb080bf017c06f40418ac20e44442808d07120f1415487d90aa614cc22c804108de191202fc68d091e15841eb805f07060d9c3bb8e5901a2163202fc561070e0f5c5c18c4b044601d400c8c55016e0c94102805f05be094c41640df8ac20e441c3858a81b31584612838701b103460b6854c817b00bc021802f0af60e4c2b08bf5000202f463f40b7834e15cc2a6816b02f20a4409240498ac20e1a021c0430092017601985708093010c1c8839300ba189405b804900663a02024c1a104ea057c39d8a7100d605542b0857b03a622840f382f7043e04f4205816d03820c740248199032a3a1a05bc0331cad01260d0815f0e7618ac39a8e590e6e3af4346821b0cd216342c38489092637441ea880710121c9c39483bd02160122021c1a100d202dc06885b90aca13ac16d827500421cec7548eb50c5608b42428b61091e086c02140d7891e09d410d40d1816e035c0688e5d00d635b2068c0d707260344247827500d6086c6ba40d781ae036e61280d9800232d206bc3930ac215ec05e40d18ac20e4c2bd858b017b02341548533079e116435e83390aa6244a05bc1a10ac2) (ReplayFast.packedGroup 6 0xc40048ba8815f004404b406f8036165c0374073802233fa037c01b00e601842b980af0aca006c2b08d3b0b0501860bf817d00c2153c25a824102ce02140dc806e80c305f40bf83890f0222142a9806104da071c092828b05960bcc0f240d3852e0d344dd85f8814b0a5c0644073806601ca004c03100122e02039c0730036165a039c073003603fa039c073003634ac051c00317e901ce00a8072812f15946a7407380e6006c6a1807f80063052039c09701a201cc00d8d51012e03440678073891e0ea400d856500fe2eac6a78d4b19ea35343468073014a33fa039c5e70752158400d80a300e610ac66086a503ee068400c8043030e049409c81bb038e209203fc0030ac2186c6108c1f082a01fc0f840d18036130a059c0b31755033e0018c248173000c29b40b380023102052c27901d1025e00780a50036000c6a3407f83ce10aa03ac715097501ce0fd89d680df07dc0924061896a0a5c0be8781069a0b2c05982f30249011e02383a8808708c435f88e48063000c0008c3e803b0d1c00e401b801e00c403080430a9e00c400d803f00fe02bc00d80310086153c03f81d4808700c41c380d1007e010c7278031070e00fc03780330172114c00d803f012e01cc03a81de817330240008c9680df00c401f8525015d010e0188387008600c41c380b900de038406940b9806214940ea407f82fe25340208525054501860ff8085045201842a881e303c209fc0d4825500fd01860ff808504520f5c030807e816705e409c81bb02c902161e2817f0a9e154409b81670e2e078203fc0db0351018610283270275013e299850707e900c6019803080830c7c18e8209016500c601880150082397401f801b00620104736804f07b201fc0c8855f016a05b47478e811d260e0413a81190dd604546cd404f9c7a010601883d900fe06442af80b502da082c00d803f0aca02e40208e571cd2393c731838108da018413380851b2501062b280b900360f640c8816d0082013c067827508da001c60f40cf800e3092027c01b01ba0f64105855f007e013c2764041841603742af801b00ba3a2c2ed8041084a1b6c2f940b987b2064410580dd0abe006c723804f8bb6102c2128261009d02163a0810d073210d40ac407f806203741ec855f00fe08b42ed887701a901fe03f80310abe00fc04280b9091e07542768e4f1936176c13a817110ee39ca05cc01b007e077a042c03f089a38aa03fc03f01ed010613a8d990faa0d6438d807e8063006c01880410aa202140ff81e103c60bac04982a5063e0c74059c18d056d024e0ff80e50be618b4202407f80fe3662042c03f01c6021400d80410ab600c401f81050166024c09780071841024e74d8e9f05b204b46cf8209012502ce082808500360104095803f055a0aac73c8e4f091e09d410d82be81271d042f9847b08721374272810d031a224a042c0411c7a006c2ad8e350206046c7244041806202cc0878041021608b400d81ff00ce04f40b6810b010a024c2b28ea51d460e04676801d1d561e42049c1ff00ce042c2b28093091e18140038c268127006c2754041821e047407580411cc2338c0358d70808303ac72e80b3021e03bc075811d006202d400d81110322019c01488e70082039408688930c0203b40e481c70976049428582f908d1010601880b3021e047407580ef0222019c2b2801b005a08546cd81e704ea1f5424a80410e363aa41be837f066e02e43118a5b0126140c03c80cf1155044613a80b500360464091810d090604441c085b08247001c5e241198faa12547548367000e0e0460e40ef81d6043c08e8e5519b201ac6b440eb823a043c01880b3023203ac0774101891e09d40e98eb102461d4a077c0ef000e3012077c48f04ea001c0778bc901ca26fc39c877b02ba040400e40ef81de1f54091c3371d520072075c48f025e0644075889306f6048a075c41100be00fc6c9841100be0b5c3cb80eb079904be208805f091e18140038c02823302cc087811d006204bc03381e70232396c13a81d30e9e1ce47628cdc8233019c0f3801b0822395c05a827507920464758412f816604bc0038c16825f395c0598411021e047401880b5003609d41e48d99021a120c0f489b4823b047400d8e92823b043c0598031003604740988e691d3e06444738029016a13246cf80e5112618041bd81c702460494241812e8263043c01880b3023a006c74f801b1cd202d400d84c91d3604b63028483021a001c5e6411d8036001c60c410f9c7a043c05980311c6a046c0c8806703ce3914247841102461e6c1bd868b08c9046e247811b000e2fe208dc605000e2fda08ccd99022b120c086410f80363922086c0e509ae1d5205ac209088502ce0188023025600fc05a8103021a02cc03381e703fe393c0478e6c816704342b280b5020600c401f80b303fe042c09e8e6f1cfa39fc0b6848f08b6099c13c81dd0106365a059c10d020600fc05a8031004604ac7368e4f011e1d8c24782750dce0574111873b021e3592047c48f04ea074c11e87530e9e3aa439c87eb003a0da416d866b07a2067c28a4031803600c404780b3001a14ac6558cb5091e1814658408f807e006c018808f016a39b401f8c9b003604ac01f8e791cea0aac1c1868d003a22743ad410f84ea0fe205ac03f1cd5023e7158e3d1c6a00342958c810b26)) (q (ReplayFast.packedGroup 6 0x137c29a838f0975009607280370076009401c81910062005c014818d021a137c1d580e5006e00ec0188017005200e40c6810d095e03f400781c9048d00de02580370052005c018804109be0fac01285390755012e07280370062005c014804d07b20094007806f041204341b781c90b32024418b82f90c7100de0148031001e005c44980a5031a0434032853d0a6a044c25d4029804a039401b804b0a76150c3e4854b09720eac0c88029019a1802025c037004a003c07287ab0a96137421c820b01ba17cc12f8404806f009400780e50a6214cc25880c50a2e1eac159843908c6012a012c561016a009401b853309621d5414a80850be608140c38125026a03d201bc0e5006e0bfc02b4037873e00ec1f78050804b031c01880170ac202d40868087001e026403a82a10a6a1424285831705da0092018c00f01ca00dc018809f0866016c1cc80c5053a12ec29a80a10062027c21b8017001e016c1cc829d01ca03142418267081e016401f8037005e382c70b808b06f60d9c3bb877d0ef61c3c31580a303d626fc2ff8e110d1a384a051cdfd03a237fa045c0e500b6031401b8031013e10cc0078399053a12ec29a87c880b700c401b800f01ca0c8c04c808b0a6a016c050c58508c209ba02dc037001e00c419180990116145c142805b013e10dc00b80a1015a083c03c85f28143003c01b83230132058c050409f8062005c124874104b6027c37f8079013a0ad40c18128813f09243a0825b07320a141488444806300dc00780e5013e06141918030813f00dc07286011126025c04f83ab02ae21aa04fc53b09ca1eaa01bc0e5006e1d54062830b05de145c08b40378af212bc01b80c102ea05aa01bc399052215e416784a3006e003c051851d02f604942dd80c7046a072404f8249086202a2051c39902c218040ab8892814305842e440978c020fac4494091854201c2041c56b073616ea00bc0170066008c705407f8e82271c2f9407981ca08ac376831705c1005e03f808306c2024404b80170eb202641408079032e0f8203cc361012201e402c80a2812700e4448803a8123020c00b85f301ca17b427c863509fa09540924083802e0c94072840480f3020c00bc36101ca07e40fe80a100f213f400b812480f317ac0ed8098802f0c5c050836101ca01e429981170a6614ec048801680f3024c03c80ab81ca1eaa050c09300f203942f684da8127024c1248429004601fc1fe409384920d84049809703fa07e403f80e5086613940518893014a13f40a58196812709242078203015610e402c807f005e008c1018e1703ce0284049800517cd024e049800503e22fc2055c02300fe092421783fc814b039401d81c31125020e04181e0814717ac2f0809903b60a343a085f308f610e4298853d09ba045c361409981ca1d541cc850d097614ec26e87aa812f03940838297014a0e6428684bb09ba137c12487411126096c0fe817b01a604942a982f910b10106020810c812b04a40d88740812700145f5408580d61bb2030c06103fe0212047c68d14c501fe07281ff012604ec2f9813d04be061c146844903b901c60648173018501be07287410be611ec21c85310946152a036c3631a4501ae12d825f0275017e04a8168803701c400d405d8ed21f1458640218042123c073404f809e01d2018c04b0242151a011c01b000a004c605803f0b3d006e017800980360d8402e801b0012157c235401b804601bc004855f0036199c04b402380de006c6a1802300de0342011c06b0012157c1c3806b006201bc004855f003602f400d8d2b00fe0ccc0118009003604ac04b8d5100da017a03fc00f0036351a035c06f00d500c6018801b1a6a01be03f800f001201bc2668099017202c4023806703ce000c04740998012157c01886670b71023e60d8bf5184a0404605406f817200242af83870172008c05580a30aca003c00180090abe04ac60d8c230292017c612801100db079c047405f8bb6157c09e840b0ca60e82004c00900be006c036804900dd01b6004806b803602ca004c03300fe004402f8009003600c407d817f0ac22c3410687810c620842004c0b700be026400480fb0aca017c00d85610a92160a004c06b001207b420a80cf03e201b2004c00f0036002202fc0330036017c69580a300bf017c05780d1803601ba057c01101f501be2cb8d3880d700c400d806f1a69017e068856100be003c035836300b901ae018801b015e34cc65f8d4500d633ca057c0310752395c7408e8703d23a2c0f6841504ea051a02fc56101a2006c007805f015e02f61b18096815f15842b280030291017e01880470036017c69a8cc11a8e35346a880d71a95017e05580af0006308402f8c24815f000c60d40ab806201be0018c0080bf105402f40318062151403740738ac201ca018c033006101ce58682df08160c74400403180de06dc00a806f001e04ac06a854f0aca00c472382bb1c7a1adc10e80bc806303542b0801b006239ac0088d42806303542b0854f003602ac05780d50a9e01bc007801b0b1e00c46a68d4b0d6e0b6410e8cfe8063006c007806f0b1e1e142f580db0062078423e83b7060e01ca06dc06f00621d62055c06f0f0a17ac00784ed1cda1adc05580311ac6087413381e108fa33546ca83b703421872018c1f7006103561c2806e806302ac0eb80f28013) (ReplayFast.packedGroup 5 0x23401982a91c1614c41e7805d006238640168413004200440ff80df05be154c3ee80530b89004600282150022298c3468dfc806315bc06540299c5600fc6f8401184ea09e46c1400b80622dda002c011005e00140208e17007a00a470c868d002200bc0198e0b0136123c1f68d5d0016332c2bd800f17462ddc00b8417005a15cc07c81b305a2099c01b89aa8053026c0208d5d0066382c6658011005e06dc05d81090052099c14e8417087e001420d8be308021692020c0411c06004403b802e807b38540208e03002200bc01e8038808300442694039800a002c5bb4011807204ac008403b800231ca01cc0490ea100de27b816a806b31d400b8d8a8063005c5d1401b862a006a015c0091c1500467018011000e1602008c02f001e018400385a1002e00445d140298ae6017a012c8350bea20ca00fc55906b60e741a2401b8bce010a00bc035004a007c00d8097112618040188017006e137c093850d07320d2c18b8064804b006c0128017023e00a41248431005500a601c8399003600a408f4039803e006c08f8031002e0d2c18b83e0806f007c01880170eaa0b04086401f8036025c00f84b1004a005c01b82ff013a025201bc01b1126009400f84b9012e137c2588127023e005c1d584cd005714b41f0401f81ca031401a8755052a006c00f802b004a00c400d889300b200d404b801705fe10dc28c85170a5a06ac3ed85c6806b006c04b86010be6047c03283250dd9007e07280c50036007c015c2490053096c03c401f8eaa0a5414480e5018a006c04b88930c02009400b84e5003e049410781cb08620b5409383ab0a2e0aca00fc0ad003700c400b801b0626007c3aa82950219007e012803100360c4c18b8197003e1434284850b07320bb401485a30b8d00a600f85350075007e00f853b09ba02aa00fc01f004a00c400d8313062e065c01b82950ad20e6417e8059005217744ab4029862a0c4c012800f002e083c03f401f804a00c400d8313062e020c0cb401b8062005c072807105860a840788041006a0dec0078025002e039403882c300620a8400d8267005605b47058039090603142a58517003e024c0e28028803f039400b800f006205b4038826705860a8400d804106f6382c01c84830a9614cc29880c50a32007c1d5818b099610e43694041803e00ee07287c8803f003c012801701ca01c416180310542006c133816d0a7a14d42a1854b0906007c33984b91c1600e41bd803b014a0fc41f781970b5a12043d58557087100e61b386eb0ef637a44df8dee806f00c4007801709760432014c56f0b890096018800f002e03940148037007200ec0c6810d004a))) (q (q (ReplayFast.packedGroup 4 0x9f2008c00d00120dec2b08011000e0e146fd4011801e002470b802b045a38640008637082a0072006c00d005e0024701400d805e0004004805480170024707400780460016000863b09c216ac00785610002001468a8d1d0066382c0108e1906c618da000c001001200bc009801080030034000801100d2003c003800b0b41000600083fd001e383c00b85b704ce042c2ad80151c2e0044208801f199600cc705849105b21404291401f801a00d200bc00f001a005470b81ff002218cc116801700ce00cc7058e1505b2362a006c00d0023008c7018001806600c4017803f1c160044002802d0666158404480d91c2e00040148391010207fc06f86330caa386416f8b0d00e6102c2a9848f02da018c0c48045003e063c18a80a7064e01ac0d586a9024e077403e8d5d0a1e231413380bf02ee1bac0138024800300fc00880010e9a18ca000c03f1c160044016857d000a00dc5f0800118d900de2b0802106c63862018c011007e00e2016c00f007e2f9c007803f0076004601f8be900f61584018836300620e4401f80891c2e011c2b080b5002e38643538195001e001410a8e0b005a104c00880371b0237cc13b808e806f003c13a802114c61a347084011801e104c0168005002237a2018c00f007e022470b80470ac2005c0028df1045a) (ReplayFast.packedGroup 2 0x38640e3848f0d1a0064027883480070034003802f0012004470b80050ac2011c0058033005610540018beb17c60d8c2158e1903ce07c2008c00d005e002400a8089000e2f8c0018d168017003c005802e800b00bc0198009002200546fd8009000900460068011001e002415e805106b60d743a887c90002)) (q (ReplayFast.packedGroup 1 0x243a8800f001a001c000802f0012004470b8ccb000a1584023800b006600ac31280031a2e2e8c69085e7085607dc0fd801b00da1a9c09280f51aba) (ReplayFast.packedGroup 0 0x1186e9005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26978 : (runProg 6 (evenMask 217) (s26978,get4 s26978 0) p26978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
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
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h52 h57 h67 h99 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s26978 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3880,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1342,Z5454,Z1342,Z1342⟩,⟨Z2115,(R (R (R Z6833 u52 52) u68 68) u116 116),Z2115,Z2115⟩,⟨Z2976,(R Z7589 u83 83),Z2976,Z2976⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4956,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1498,(R Z5970 u68 68),Z1498,Z1498⟩,⟨(R u112 Z2287 112),Z6979,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3153,(R (R Z7797 u52 52) u116 116),Z3153,Z3153⟩⟩,⟨⟨Z739,Z5104,Z739,Z739⟩,⟨(R u32 Z1628 32),Z6294,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),(R Z7202 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3424⟩,⟨⟨Z1128,Z5260,Z1128,Z1128⟩,⟨Z1930,(R Z6724 u68 68),Z1930,Z1930⟩,⟨Z2750,(R Z7411 u83 83),Z2750,Z2750⟩,Z3670⟩⟩,⟨⟨⟨Z161,Z4782,Z161,Z161⟩,⟨Z1372,Z5597,Z1372,Z1372⟩,⟨Z2166,(R (R (R Z6871 u52 52) u68 68) u116 116),Z2166,Z2166⟩,⟨Z2997,Z7635,Z2997,Z2997⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z4992,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1514,Z6047,Z1514,Z1514⟩,⟨Z2329,Z7000,Z2329,Z2329⟩,⟨Z3193,(R (R Z7842 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5144,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z6400,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),(R Z7222 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3452⟩,⟨⟨Z1160,Z5287,Z1160,Z1160⟩,⟨Z1966,(R Z6750 u68 68),Z1966,Z1966⟩,⟨Z2775,(R Z7489 u83 83),Z2775,Z2775⟩,Z3710⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4913,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1414 32),Z5684,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,(R (R Z6911 u52 52) u116 116),Z2189,Z2189⟩,⟨(R Z3046 u115 115),Z7672,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z660,Z5035,Z660,Z660⟩,⟨(R u96 Z1546 96),(R Z6114 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2345,(R (R (R Z7047 u52 52) u71 71) u116 116),Z2345,Z2345⟩,Z3260⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5194,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1755,Z6494,Z1755,Z1755⟩,⟨(R u112 Z2480 112),Z7256,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3528⟩,⟨⟨(R u96 Z1238 96),Z5344,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2002 u35 35) u55 55),(R (R Z6780 u68 68) u83 83),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7517,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z4935,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u96 Z1457 96),Z5744,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z6951,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,Z7715,Z3109,Z3109⟩⟩,⟨⟨Z695,Z5071,Z695,Z695⟩,⟨(R u32 Z1578 32),Z6196,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z7153 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3333⟩,⟨⟨Z1070,Z5225,Z1070,Z1070⟩,⟨Z1871,(R (R Z6665 u52 52) u116 116),Z1871,Z1871⟩,⟨(R u113 Z2558 113),(R Z7355 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3615⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5367,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),(R (R Z6806 u68 68) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2928 113),(R (R Z7555 u52 52) u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3885,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1350,Z5470,Z1350,Z1350⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6840 u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2984,(R Z7605 u83 83),Z2984,Z2984⟩⟩,⟨⟨Z519,Z4968,Z519,Z519⟩,⟨Z1502,(R Z5986 u68 68),Z1502,Z1502⟩,⟨Z2307,Z6984,Z2307,Z2307⟩,⟨Z3157,(R (R Z7806 u52 52) u116 116),Z3157,Z3157⟩⟩,⟨⟨Z743,Z5122,Z743,Z743⟩,⟨(R u32 Z1633 32),(R (R Z6326 u52 52) u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z7207,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3433⟩,⟨⟨Z1134,Z5264,Z1134,Z1134⟩,⟨Z1950,(R Z6730 u68 68),Z1950,Z1950⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7416 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3679⟩⟩,⟨⟨⟨Z261,Z4843,Z261,Z261⟩,⟨Z1377,Z5611,Z1377,Z1377⟩,⟨Z2171,(R Z6882 u68 68),Z2171,Z2171⟩,⟨Z3005,Z7645,Z3005,Z3005⟩⟩,⟨⟨(R Z617 u68 68),Z5004,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1518,Z6059,Z1518,Z1518⟩,⟨Z2333,Z7015,Z2333,Z2333⟩,Z3207⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5152,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),(R Z6408 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2463 48),Z7230,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3465⟩,⟨⟨(R u119 Z1189 119),Z5304,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1970,(R Z6757 u68 68),Z1970,Z1970⟩,⟨Z2779,(R (R (R Z7495 u52 52) u83 83) u116 116),Z2779,Z2779⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4923,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z5704,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2208,(R Z6922 u75 75),Z2208,Z2208⟩,⟨(R Z3051 u115 115),(R (R Z7677 u52 52) u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5058,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),(R Z6158 u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R (R Z7097 u71 71) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5198,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6548 u52 52) u116 116),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),Z7277,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3534⟩,⟨⟨(R u96 Z1245 96),Z5349,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u99 Z2014 99),(R Z6790 u68 68),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7529,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3829⟩⟩,⟨⟨⟨Z459,Z4940,Z459,Z459⟩,⟨Z1472,Z5776,Z1472,Z1472⟩,⟨(R u48 Z2259 48),Z6957,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7722 u52 52) u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z704,Z5075,Z704,Z704⟩,⟨(R u32 Z1582 32),Z6208,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7161 u52 52) u71 71) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3341⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5237,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6672 u52 52) u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),(R Z7370 u75 75),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3619⟩,⟨⟨Z1315,Z5375,Z1315,Z1315⟩,⟨(R u112 Z2070 112),(R (R (R (R Z6812 u52 52) u68 68) u83 83) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R Z7567 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4751,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1356,Z5543,Z1356,Z1356⟩,⟨Z2144,(R Z6846 u68 68),Z2144,Z2144⟩,⟨Z2988,(R Z7613 u83 83),Z2988,Z2988⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4974,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1506,(R (R (R Z6006 u52 52) u68 68) u116 116),Z1506,Z1506⟩,⟨Z2313,Z6989,Z2313,Z2313⟩,⟨Z3165,(R (R Z7821 u52 52) u116 116),Z3165,Z3165⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5133,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1642 32),Z6358,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),Z7213,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3439⟩,⟨⟨Z1140,Z5268,Z1140,Z1140⟩,⟨Z1955,(R (R Z6734 u68 68) u71 71),Z1955,Z1955⟩,⟨Z2764,(R (R Z7428 u52 52) u116 116),Z2764,Z2764⟩,Z3688⟩⟩,⟨⟨⟨(R u2 Z266 2),Z4854,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨Z1399,Z5665,Z1399,Z1399⟩,⟨Z2178,Z6902,Z2178,Z2178⟩,⟨Z3026,Z7651,Z3026,Z3026⟩⟩,⟨⟨Z628,Z5015,Z628,Z628⟩,⟨(R u32 Z1522 32),Z6070,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2337,(R (R Z7024 u52 52) u116 116),Z2337,Z2337⟩,Z3234⟩,⟨⟨Z922,Z5167,Z922,Z922⟩,⟨(R u96 Z1658 96),(R (R (R Z6426 u52 52) u83 83) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z7238,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3512⟩,⟨⟨(R u32 Z1216 32),Z5319,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1974,(R (R Z6764 u68 68) u75 75),Z1974,Z1974⟩,⟨Z2783,Z7502,Z2783,Z2783⟩,Z3758⟩⟩,⟨⟨⟨Z360,Z4927,Z360,Z360⟩,⟨(R u96 Z1440 96),Z5711,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,Z6935,Z2218,Z2218⟩,⟨Z3081,Z7692,Z3081,Z3081⟩⟩,⟨⟨Z677,Z5063,Z677,Z677⟩,⟨(R u96 Z1560 96),Z6180,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7122 u52 52) u71 71) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u116 116),Z5202,(R (R (R Z1040 u68 68) u83 83) u116 116),(R (R (R Z1040 u68 68) u83 83) u116 116)⟩,⟨(R u99 (R u67 Z1809 67) 99),Z6566,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u113 Z2508 113),(R (R Z7282 u52 52) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3559⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5356,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),(R Z6794 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2866 u52 52),Z7541,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3842⟩⟩,⟨⟨⟨(R u2 Z473 2),Z4944,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1482,Z5836,Z1482,Z1482⟩,⟨(R u112 Z2273 112),(R Z6961 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3138,Z7753,Z3138,Z3138⟩⟩,⟨⟨Z720,Z5080,Z720,Z720⟩,⟨(R u96 Z1602 96),(R Z6246 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,(R (R Z7175 u75 75) u83 83),Z2401,Z2401⟩,Z3388⟩,⟨⟨Z1105,Z5247,Z1105,Z1105⟩,⟨(R Z1918 u97 97),(R (R Z6715 u68 68) u75 75),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7380 u75 75),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3654⟩,⟨⟨Z1328,Z5380,Z1328,Z1328⟩,⟨(R u112 Z2076 112),(R (R Z6817 u68 68) u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,(R (R (R Z7572 u52 52) u83 83) u116 116),Z2946,Z2946⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4768,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1360,Z5548,Z1360,Z1360⟩,⟨Z2159,(R Z6862 u68 68),Z2159,Z2159⟩,⟨Z2993,(R (R (R Z7622 u52 52) u83 83) u116 116),Z2993,Z2993⟩⟩,⟨⟨Z588,Z4979,Z588,Z588⟩,⟨Z1510,Z6036,Z1510,Z1510⟩,⟨Z2318,Z6994,Z2318,Z2318⟩,⟨Z3181,(R (R Z7835 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z777,Z5140,Z777,Z777⟩,⟨(R u96 Z1646 96),Z6370,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R Z7217 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3446⟩,⟨⟨Z1145,Z5272,Z1145,Z1145⟩,⟨Z1959,(R (R Z6741 u68 68) u71 71),Z1959,Z1959⟩,⟨Z2771,(R (R Z7462 u52 52) u116 116),Z2771,Z2771⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4905,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1410 u75 75) u83 83),Z5671,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2183,Z6906,Z2183,Z2183⟩,⟨Z3035,Z7665,Z3035,Z3035⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5019,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),(R (R Z6079 u52 52) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,Z7036,Z2341,Z2341⟩,(R u119 Z3251 119)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5184,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6451,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z7251 u52 52) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3521⟩,⟨⟨(R u96 Z1229 96),Z5332,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1981,(R (R Z6769 u68 68) u75 75),Z1981,Z1981⟩,⟨(R u119 Z2823 119),Z7511,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3762⟩⟩,⟨⟨⟨Z378,Z4931,Z378,Z378⟩,⟨(R u96 Z1450 96),Z5727,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 Z2232 99),(R Z6946 u83 83),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3103 u116 116),Z7707,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z681,Z5067,Z681,Z681⟩,⟨(R u32 Z1574 32),Z6188,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R Z7145 u71 71),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3322⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5212,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1844 u52 52),(R (R Z6632 u52 52) u116 116),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2554 113),(R (R (R Z7314 u52 52) u75 75) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3566⟩,⟨⟨Z1284,Z5362,Z1284,Z1284⟩,⟨(R u48 Z2047 48),(R (R (R Z6800 u52 52) u68 68) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2892 u116 116),Z7547,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨Z501,Z4949,Z501,Z501⟩,⟨Z1486,Z5951,Z1486,Z1486⟩,⟨(R u112 Z2280 112),Z6972,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,(R (R Z7758 u52 52) u116 116),Z3147,Z3147⟩⟩,⟨⟨Z735,Z5091,Z735,Z735⟩,⟨(R u96 Z1606 96),(R Z6274 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z7189 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3395⟩,⟨⟨Z1122,Z5255,Z1122,Z1122⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6719 u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2726 113),Z7403,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3663⟩,⟨⟨Z1336,Z5403,Z1336,Z1336⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6826 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2965,(R Z7580 u83 83),Z2965,Z2965⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3881,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1343,Z5459,Z1343,Z1343⟩,⟨Z2121,(R Z6834 u68 68),Z2121,Z2121⟩,⟨Z2978,(R (R (R Z7591 u52 52) u83 83) u116 116),Z2978,Z2978⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4958,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1499,(R Z5974 u68 68),Z1499,Z1499⟩,⟨Z2295,Z6980,Z2295,Z2295⟩,⟨Z3154,Z7802,Z3154,Z3154⟩⟩,⟨⟨Z740,Z5105,Z740,Z740⟩,⟨(R u32 Z1629 32),Z6296,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z7203,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3425⟩,⟨⟨Z1129,Z5261,Z1129,Z1129⟩,⟨Z1934,(R (R (R Z6725 u52 52) u68 68) u116 116),Z1934,Z1934⟩,⟨Z2754,(R Z7412 u83 83),Z2754,Z2754⟩,Z3672⟩⟩,⟨⟨⟨Z247,Z4787,Z247,Z247⟩,⟨Z1374,Z5601,Z1374,Z1374⟩,⟨Z2167,(R (R (R Z6872 u52 52) u68 68) u116 116),Z2167,Z2167⟩,⟨Z2998,(R (R Z7637 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z4994,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1515,Z6048,Z1515,Z1515⟩,⟨Z2330,Z7009,Z2330,Z2330⟩,⟨Z3201,Z7846,Z3201,Z3201⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5145,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),(R Z6402 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2459 48),(R Z7225 u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3454⟩,⟨⟨Z1162,Z5293,Z1162,Z1162⟩,⟨Z1967,(R (R Z6751 u68 68) u83 83),Z1967,Z1967⟩,⟨Z2776,(R Z7491 u83 83),Z2776,Z2776⟩,Z3715⟩⟩,⟨⟨⟨Z308,Z4916,Z308,Z308⟩,⟨(R u32 Z1419 32),Z5692,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,Z6914,Z2193,Z2193⟩,⟨(R Z3047 u115 115),(R (R Z7673 u52 52) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5044,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),(R Z6130 u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2346,(R (R (R (R Z7062 u52 52) u71 71) u75 75) u116 116),Z2346,Z2346⟩,Z3264⟩,⟨⟨Z989,Z5195,Z989,Z989⟩,⟨(R (R Z1760 u66 66) u97 97),Z6515,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z7266 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3530⟩,⟨⟨(R u96 Z1241 96),Z5345,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u99 Z2004 99),(R Z6783 u68 68),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7523,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3826⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4936,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1458 96),Z5745,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R (R Z6953 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R (R Z7718 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z697,Z5072,Z697,Z697⟩,⟨(R u32 Z1579 32),Z6202,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R Z7155 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3335⟩,⟨⟨Z1077,Z5230,Z1077,Z1077⟩,⟨Z1873,(R (R Z6666 u52 52) u116 116),Z1873,Z1873⟩,⟨(R Z2574 u116 116),(R (R (R Z7356 u52 52) u75 75) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3616⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5368,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z6807 u68 68) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),(R (R Z7556 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3886,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1353,Z5511,Z1353,Z1353⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z6842 u52 52) u68 68) u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2985,(R (R (R Z7606 u52 52) u83 83) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z522,Z4969,Z522,Z522⟩,⟨Z1503,(R Z5990 u68 68),Z1503,Z1503⟩,⟨Z2310,Z6985,Z2310,Z2310⟩,⟨Z3158,(R (R Z7807 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z747,Z5127,Z747,Z747⟩,⟨(R u32 Z1635 32),(R Z6350 u83 83),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2430 112),Z7208,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3434⟩,⟨⟨Z1137,Z5265,Z1137,Z1137⟩,⟨Z1951,(R (R Z6731 u68 68) u71 71),Z1951,Z1951⟩,⟨(R Z2758 u53 53),(R (R (R Z7417 u52 52) u83 83) u116 116),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3680⟩⟩,⟨⟨⟨Z262,Z4846,Z262,Z262⟩,⟨Z1379,Z5612,Z1379,Z1379⟩,⟨Z2172,(R Z6891 u71 71),Z2172,Z2172⟩,⟨Z3006,(R (R Z7646 u52 52) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z618,Z5007,Z618,Z618⟩,⟨Z1519,Z6060,Z1519,Z1519⟩,⟨Z2334,(R (R Z7016 u52 52) u116 116),Z2334,Z2334⟩,Z3208⟩,⟨⟨Z883,Z5154,Z883,Z883⟩,⟨(R u96 Z1655 96),(R Z6410 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),(R (R Z7232 u52 52) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3500⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z5305,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1971,(R (R (R Z6758 u52 52) u68 68) u116 116),Z1971,Z1971⟩,⟨Z2780,(R Z7499 u83 83),Z2780,Z2780⟩,Z3733⟩⟩,⟨⟨⟨Z353,Z4924,Z353,Z353⟩,⟨(R u32 Z1430 32),Z5706,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2210 u35 35),(R (R (R Z6926 u52 52) u75 75) u116 116),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3075,Z7680,Z3075,Z3075⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5059,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z6174,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R (R (R (R Z7101 u52 52) u71 71) u83 83) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5199,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u99 Z1796 99),Z6550,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2485 112),(R (R Z7278 u52 52) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3553⟩,⟨⟨(R u96 Z1247 96),Z5351,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 (R u99 Z2015 99) 119),(R Z6791 u68 68),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨Z2840,Z7530,Z2840,Z2840⟩,Z3830⟩⟩,⟨⟨⟨(R u2 Z470 2),Z4941,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1474,Z5787,Z1474,Z1474⟩,⟨(R u48 Z2260 48),Z6958,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7742 u52 52) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z706,Z5076,Z706,Z706⟩,⟨(R u96 Z1599 96),(R (R Z6212 u52 52) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7162 u52 52) u71 71) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3382⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5241,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1899,Z6680,Z1899,Z1899⟩,⟨(R u113 Z2713 113),(R (R (R Z7371 u52 52) u75 75) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3620⟩,⟨⟨Z1316,Z5376,Z1316,Z1316⟩,⟨(R u112 Z2071 112),(R (R Z6813 u68 68) u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2937 113),(R Z7568 u83 83),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4756,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1357,Z5544,Z1357,Z1357⟩,⟨Z2145,(R Z6847 u68 68),Z2145,Z2145⟩,⟨Z2989,(R Z7617 u83 83),Z2989,Z2989⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4976,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1507,(R (R (R Z6008 u52 52) u68 68) u116 116),Z1507,Z1507⟩,⟨Z2314,Z6990,Z2314,Z2314⟩,⟨Z3167,(R (R Z7822 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨(R Z773 u75 75),Z5137,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1643 96),Z6359,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z7214,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3441⟩,⟨⟨Z1141,Z5269,Z1141,Z1141⟩,⟨Z1956,(R (R (R Z6735 u68 68) u71 71) u83 83),Z1956,Z1956⟩,⟨Z2768,(R (R Z7438 u52 52) u116 116),Z2768,Z2768⟩,Z3697⟩⟩,⟨⟨⟨Z287,Z4895,Z287,Z287⟩,⟨(R (R Z1407 u75 75) u83 83),Z5666,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2180,Z6903,Z2180,Z2180⟩,⟨Z3029,Z7660,Z3029,Z3029⟩⟩,⟨⟨Z634,Z5016,Z634,Z634⟩,⟨(R u32 Z1523 32),Z6074,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,(R (R Z7025 u52 52) u116 116),Z2338,Z2338⟩,(R Z3235 u55 55)⟩,⟨⟨Z924,Z5173,Z924,Z924⟩,⟨Z1712,(R (R (R Z6428 u52 52) u83 83) u116 116),Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7240,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3515⟩,⟨⟨(R u32 Z1218 32),Z5327,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1975,(R (R Z6765 u68 68) u75 75),Z1975,Z1975⟩,⟨Z2785,Z7504,Z2785,Z2785⟩,Z3759⟩⟩,⟨⟨⟨Z366,Z4928,Z366,Z366⟩,⟨(R u96 Z1444 96),Z5712,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2223 99),Z6936,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3082,Z7695,Z3082,Z3082⟩⟩,⟨⟨Z678,Z5064,Z678,Z678⟩,⟨(R u96 Z1561 96),(R Z6182 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z7130 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z5203,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6604,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u113 Z2515 113),Z7292,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3560⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5357,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R Z6795 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2869 119),Z7544,(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3848⟩⟩,⟨⟨⟨Z475,Z4945,Z475,Z475⟩,⟨Z1483,Z5879,Z1483,Z1483⟩,⟨(R u112 Z2274 112),(R Z6964 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R (R Z7754 u52 52) u116 116),Z3141,Z3141⟩⟩,⟨⟨Z721,Z5082,Z721,Z721⟩,⟨(R u96 Z1603 96),(R Z6250 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z7180 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3392⟩,⟨⟨Z1116,Z5249,Z1116,Z1116⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6716 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R (R Z7383 u52 52) u75 75) u116 116),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3656⟩,⟨⟨Z1330,Z5390,Z1330,Z1330⟩,⟨Z2079,(R Z6819 u68 68),Z2079,Z2079⟩,⟨Z2958,(R Z7573 u83 83),Z2958,Z2958⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z4773,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨Z1363,Z5549,Z1363,Z1363⟩,⟨Z2161,(R (R (R Z6863 u52 52) u68 68) u116 116),Z2161,Z2161⟩,⟨Z2994,(R Z7625 u83 83),Z2994,Z2994⟩⟩,⟨⟨Z590,Z4981,Z590,Z590⟩,⟨Z1511,Z6042,Z1511,Z1511⟩,⟨Z2326,(R (R Z6995 u52 52) u116 116),Z2326,Z2326⟩,⟨Z3182,(R (R Z7836 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5141,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),(R (R Z6380 u52 52) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2453,(R Z7219 u83 83),Z2453,Z2453⟩,Z3447⟩,⟨⟨Z1147,Z5274,Z1147,Z1147⟩,⟨Z1960,(R (R (R (R Z6742 u52 52) u68 68) u71 71) u116 116),Z1960,Z1960⟩,⟨Z2772,(R (R Z7468 u52 52) u116 116),Z2772,Z2772⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4907,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5678,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2184,Z6907,Z2184,Z2184⟩,⟨Z3037,Z7666,Z3037,Z3037⟩⟩,⟨⟨Z647,Z5020,Z647,Z647⟩,⟨(R u32 Z1533 32),Z6090,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,(R Z7039 u71 71),Z2342,Z2342⟩,(R u119 Z3252 119)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5185,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1749,Z6455,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z7252,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3522⟩,⟨⟨(R u96 Z1232 96),Z5334,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1992,(R (R (R (R Z6773 u52 52) u68 68) u75 75) u116 116),Z1992,Z1992⟩,⟨(R u119 Z2827 119),Z7512,(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3763⟩⟩,⟨⟨⟨Z379,Z4932,Z379,Z379⟩,⟨(R u96 Z1451 96),Z5733,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2238 u75 75),Z6947,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3104 u116 116),Z7709,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z692,Z5068,Z692,Z692⟩,⟨(R u32 Z1575 32),Z6190,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7146 u52 52) u71 71) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3324⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5217,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u99 Z1845 99),Z6650,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2555 113),(R (R Z7322 u75 75) u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩,⟨⟨Z1287,Z5363,Z1287,Z1287⟩,⟨(R u48 Z2048 48),(R Z6803 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),Z7551,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3861⟩⟩,⟨⟨⟨Z504,Z4950,Z504,Z504⟩,⟨Z1488,(R Z5954 u68 68),Z1488,Z1488⟩,⟨(R u112 Z2281 112),Z6974,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3150,Z7760,Z3150,Z3150⟩⟩,⟨⟨Z736,Z5092,Z736,Z736⟩,⟨(R u96 Z1607 96),(R Z6276 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z7190,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3397⟩,⟨⟨Z1124,Z5257,Z1124,Z1124⟩,⟨Z1924,(R Z6720 u68 68),Z1924,Z1924⟩,⟨Z2734,Z7404,Z2734,Z2734⟩,Z3665⟩,⟨⟨Z1338,Z5405,Z1338,Z1338⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6827 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7582 u52 52) u83 83) u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3882,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1347,Z5466,Z1347,Z1347⟩,⟨(R Z2130 u97 97),(R Z6836 u68 68),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2979,(R Z7595 u83 83),Z2979,Z2979⟩⟩,⟨⟨(R Z511 u66 66),Z4966,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1500,(R (R Z5978 u68 68) u83 83),Z1500,Z1500⟩,⟨Z2302,Z6981,Z2302,Z2302⟩,⟨Z3155,(R (R Z7803 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z741,Z5110,Z741,Z741⟩,⟨(R u32 Z1631 32),Z6310,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2411 48),Z7204,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3427⟩,⟨⟨Z1131,Z5262,Z1131,Z1131⟩,⟨Z1946,(R Z6728 u68 68),Z1946,Z1946⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7413 u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4824,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1375,Z5603,Z1375,Z1375⟩,⟨Z2169,(R (R (R Z6873 u52 52) u68 68) u116 116),Z2169,Z2169⟩,⟨Z2999,Z7638,Z2999,Z2999⟩⟩,⟨⟨(R Z614 u75 75),Z5001,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1516,Z6054,Z1516,Z1516⟩,⟨Z2331,(R (R Z7010 u52 52) u116 116),Z2331,Z2331⟩,⟨Z3205,Z7852,Z3205,Z3205⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5146,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6404 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R Z7226 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3455⟩,⟨⟨Z1165,Z5298,Z1165,Z1165⟩,⟨Z1968,(R Z6753 u68 68),Z1968,Z1968⟩,⟨Z2777,(R Z7493 u83 83),Z2777,Z2777⟩,Z3716⟩⟩,⟨⟨⟨Z309,Z4921,Z309,Z309⟩,⟨(R u32 Z1420 32),Z5697,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2202,Z6915,Z2202,Z2202⟩,⟨(R Z3049 u115 115),(R (R Z7675 u52 52) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5055,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),(R (R (R Z6146 u52 52) u71 71) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2347,(R Z7085 u71 71),Z2347,Z2347⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z992,Z5196,Z992,Z992⟩,⟨(R (R Z1761 u66 66) u97 97),Z6530,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),Z7271,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3531⟩,⟨⟨(R u96 Z1242 96),Z5346,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2006 119),(R Z6786 u68 68),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7525 u52 52) u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z4938,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨Z1463,Z5746,Z1463,Z1463⟩,⟨(R u48 Z2254 48),Z6954,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R (R Z7720 u52 52) u116 116),Z3121,Z3121⟩⟩,⟨⟨Z702,Z5073,Z702,Z702⟩,⟨(R u32 Z1580 32),Z6204,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z7158 u52 52) u71 71) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3337⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5235,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6668 u52 52) u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7359 u75 75),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3617⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5373,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),(R (R Z6808 u68 68) u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),Z7559,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4734,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1354,Z5537,Z1354,Z1354⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6843 u68 68),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2986,(R Z7611 u83 83),Z2986,Z2986⟩⟩,⟨⟨Z531,Z4971,Z531,Z531⟩,⟨Z1504,(R Z5998 u68 68),Z1504,Z1504⟩,⟨Z2311,(R (R Z6986 u52 52) u116 116),Z2311,Z2311⟩,⟨Z3163,Z7817,Z3163,Z3163⟩⟩,⟨⟨Z749,Z5128,Z749,Z749⟩,⟨(R u32 Z1636 32),Z6354,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R (R Z7209 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3436⟩,⟨⟨Z1138,Z5266,Z1138,Z1138⟩,⟨Z1953,(R (R (R Z6732 u68 68) u71 71) u75 75),Z1953,Z1953⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7421 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3682⟩⟩,⟨⟨⟨Z263,Z4847,Z263,Z263⟩,⟨Z1380,Z5653,Z1380,Z1380⟩,⟨Z2176,(R (R (R Z6895 u52 52) u71 71) u116 116),Z2176,Z2176⟩,⟨Z3009,Z7647,Z3009,Z3009⟩⟩,⟨⟨Z621,Z5013,Z621,Z621⟩,⟨(R u32 Z1520 32),Z6062,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2335,Z7021,Z2335,Z2335⟩,Z3210⟩,⟨⟨(R u2 Z895 2),Z5156,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u96 Z1656 96),(R Z6418 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2468 48),Z7233,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3503⟩,⟨⟨(R u32 Z1209 32),Z5306,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1972,(R Z6761 u68 68),Z1972,Z1972⟩,⟨Z2781,(R Z7500 u83 83),Z2781,Z2781⟩,Z3735⟩⟩,⟨⟨⟨Z354,Z4925,Z354,Z354⟩,⟨(R u32 Z1431 32),Z5707,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2212,Z6932,Z2212,Z2212⟩,⟨(R Z3077 u52 52),Z7687,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z671,Z5060,Z671,Z671⟩,⟨(R u96 Z1558 96),Z6176,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7112 u52 52) u71 71) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R (R Z1038 u68 68) u83 83) u116 116),Z5200,(R (R (R Z1038 u68 68) u83 83) u116 116),(R (R (R Z1038 u68 68) u83 83) u116 116)⟩,⟨(R u99 (R u67 Z1798 67) 99),Z6552,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u112 Z2487 112),(R (R Z7280 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3555⟩,⟨⟨Z1254,Z5353,Z1254,Z1254⟩,⟨(R u119 Z2017 119),(R Z6792 u68 68),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2864 u55 55),Z7539,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3831⟩⟩,⟨⟨⟨Z471,Z4942,Z471,Z471⟩,⟨Z1476,Z5825,Z1476,Z1476⟩,⟨(R u48 Z2261 48),(R Z6959 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3132,(R (R Z7748 u52 52) u116 116),Z3132,Z3132⟩⟩,⟨⟨Z715,Z5077,Z715,Z715⟩,⟨(R u96 Z1600 96),Z6216,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z7170 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3384⟩,⟨⟨Z1095,Z5242,Z1095,Z1095⟩,⟨Z1900,(R (R Z6713 u68 68) u71 71),Z1900,Z1900⟩,⟨(R u113 Z2714 113),(R (R (R Z7377 u52 52) u75 75) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3632⟩,⟨⟨Z1317,Z5377,Z1317,Z1317⟩,⟨(R u112 Z2073 112),(R (R Z6815 u68 68) u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2939 113),(R Z7570 u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4757,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1358,Z5545,Z1358,Z1358⟩,⟨Z2146,(R (R (R Z6857 u52 52) u68 68) u116 116),Z2146,Z2146⟩,⟨Z2990,(R (R (R Z7618 u52 52) u83 83) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4977,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1508,Z6034,Z1508,Z1508⟩,⟨Z2315,Z6991,Z2315,Z2315⟩,⟨Z3179,Z7826,Z3179,Z3179⟩⟩,⟨⟨(R Z774 u71 71),Z5138,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1644 96),Z6362,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R Z7215 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3443⟩,⟨⟨Z1142,Z5270,Z1142,Z1142⟩,⟨Z1957,(R (R Z6737 u68 68) u71 71),Z1957,Z1957⟩,⟨Z2769,(R (R Z7447 u52 52) u116 116),Z2769,Z2769⟩,Z3699⟩⟩,⟨⟨⟨Z289,Z4896,Z289,Z289⟩,⟨(R Z1408 u83 83),Z5667,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2181,(R Z6904 u83 83),Z2181,Z2181⟩,⟨Z3031,(R (R Z7661 u52 52) u116 116),Z3031,Z3031⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5017,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z6076,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2339,(R (R Z7026 u52 52) u116 116),Z2339,Z2339⟩,(R Z3236 u55 55)⟩,⟨⟨Z927,Z5178,Z927,Z927⟩,⟨Z1723,(R Z6438 u83 83),Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R (R Z7242 u52 52) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3517⟩,⟨⟨(R u32 Z1219 32),Z5328,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1976,(R (R (R Z6766 u68 68) u75 75) u83 83),Z1976,Z1976⟩,⟨(R u119 Z2821 119),Z7505,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3760⟩⟩,⟨⟨⟨Z372,Z4929,Z372,Z372⟩,⟨(R u96 Z1445 96),Z5714,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 Z2226 99),(R (R Z6940 u52 52) u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z3099 u116 116),Z7705,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z679,Z5065,Z679,Z679⟩,⟨Z1572,(R Z6184 u83 83),Z1572,Z1572⟩,⟨(R u48 Z2361 48),(R (R (R Z7131 u52 52) u71 71) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3318⟩,⟨⟨Z1042,Z5205,Z1042,Z1042⟩,⟨Z1818,(R (R Z6606 u52 52) u116 116),Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7307 u75 75) u83 83),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3561⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5358,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),(R Z6796 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2870 119),Z7545,(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3854⟩⟩,⟨⟨⟨Z497,Z4946,Z497,Z497⟩,⟨Z1484,(R Z5883 u71 71),Z1484,Z1484⟩,⟨(R u112 Z2275 112),(R (R (R Z6965 u52 52) u83 83) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3143,(R (R Z7756 u52 52) u116 116),Z3143,Z3143⟩⟩,⟨⟨Z723,Z5083,Z723,Z723⟩,⟨(R u96 Z1604 96),(R (R (R Z6270 u52 52) u75 75) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7182 u52 52) u75 75) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3393⟩,⟨⟨Z1119,Z5252,Z1119,Z1119⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6717 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),(R (R (R Z7385 u52 52) u75 75) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3660⟩,⟨⟨Z1333,Z5394,Z1333,Z1333⟩,⟨Z2083,(R (R (R Z6823 u52 52) u68 68) u116 116),Z2083,Z2083⟩,⟨Z2959,(R Z7577 u83 83),Z2959,Z2959⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z158,Z4774,Z158,Z158⟩,⟨Z1368,Z5588,Z1368,Z1368⟩,⟨Z2162,(R Z6864 u68 68),Z2162,Z2162⟩,⟨Z2995,(R Z7630 u83 83),Z2995,Z2995⟩⟩,⟨⟨Z591,Z4983,Z591,Z591⟩,⟨Z1512,Z6044,Z1512,Z1512⟩,⟨Z2327,Z6998,Z2327,Z2327⟩,⟨Z3184,(R (R Z7840 u52 52) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5142,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z6383,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),(R Z7220 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3449⟩,⟨⟨Z1148,Z5275,Z1148,Z1148⟩,⟨Z1962,(R (R Z6746 u68 68) u71 71),Z1962,Z1962⟩,⟨Z2773,(R (R Z7477 u52 52) u116 116),Z2773,Z2773⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4910,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1412 u75 75) u83 83),Z5679,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨Z2185,Z6909,Z2185,Z2185⟩,⟨Z3038,(R (R Z7667 u52 52) u116 116),Z3038,Z3038⟩⟩,⟨⟨Z648,Z5030,Z648,Z648⟩,⟨(R u32 Z1534 32),Z6094,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,(R Z7043 u71 71),Z2343,Z2343⟩,(R u119 Z3254 119)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5186,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1750,Z6475,Z1750,Z1750⟩,⟨(R u112 Z2478 112),Z7254,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3524⟩,⟨⟨(R u96 Z1235 96),Z5340,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z1998 u35 35) u55 55),(R (R Z6777 u68 68) u75 75),(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨(R u119 Z2828 119),Z7514,(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3764⟩⟩,⟨⟨⟨Z395,Z4933,Z395,Z395⟩,⟨(R u96 Z1452 96),Z5738,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z6948,Z2242,Z2242⟩,⟨Z3105,(R (R Z7712 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z693,Z5069,Z693,Z693⟩,⟨(R u32 Z1576 32),Z6192,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R Z7149 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3326⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5220,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u99 Z1846 99),(R (R Z6656 u52 52) u116 116),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7326 u52 52) u75 75) u83 83) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3613⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5365,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),(R Z6804 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),(R (R Z7552 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z4951,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1489,(R (R Z5958 u68 68) u71 71),Z1489,Z1489⟩,⟨(R u112 Z2285 112),Z6975,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,Z7761,Z3151,Z3151⟩⟩,⟨⟨Z737,Z5097,Z737,Z737⟩,⟨(R u96 Z1608 96),(R Z6282 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),Z7192,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3399⟩,⟨⟨Z1126,Z5258,Z1126,Z1126⟩,⟨Z1925,(R Z6721 u68 68),Z1925,Z1925⟩,⟨Z2748,(R (R Z7405 u52 52) u116 116),Z2748,Z2748⟩,Z3666⟩,⟨⟨Z1339,Z5416,Z1339,Z1339⟩,⟨Z2110,(R Z6828 u68 68),Z2110,Z2110⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7583 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3884,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1349,Z5467,Z1349,Z1349⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6837 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2982,(R Z7596 u83 83),Z2982,Z2982⟩⟩,⟨⟨Z518,Z4967,Z518,Z518⟩,⟨Z1501,(R Z5982 u68 68),Z1501,Z1501⟩,⟨Z2305,Z6982,Z2305,Z2305⟩,⟨Z3156,(R (R Z7805 u52 52) u116 116),Z3156,Z3156⟩⟩,⟨⟨Z742,Z5116,Z742,Z742⟩,⟨(R u32 Z1632 32),Z6312,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),Z7205,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3432⟩,⟨⟨Z1133,Z5263,Z1133,Z1133⟩,⟨Z1948,(R Z6729 u68 68),Z1948,Z1948⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7415 u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4840,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨Z1376,Z5610,Z1376,Z1376⟩,⟨Z2170,(R Z6876 u68 68),Z2170,Z2170⟩,⟨(R u51 Z3004 51),Z7644,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5002,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1517,Z6058,Z1517,Z1517⟩,⟨Z2332,Z7014,Z2332,Z2332⟩,Z3206⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5147,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),(R Z6406 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z7228,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3456⟩,⟨⟨(R u119 Z1178 119),Z5303,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1969,(R Z6754 u68 68),Z1969,Z1969⟩,⟨Z2778,(R Z7494 u83 83),Z2778,Z2778⟩,Z3719⟩⟩,⟨⟨⟨Z310,Z4922,Z310,Z310⟩,⟨(R u32 Z1425 32),Z5701,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2205,Z6916,Z2205,Z2205⟩,⟨(R Z3050 u115 115),(R (R Z7676 u52 52) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z668 u69 69),Z5057,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1549 96),(R (R (R Z6148 u52 52) u71 71) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,(R (R (R Z7089 u52 52) u71 71) u116 116),Z2348,Z2348⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z1015 u52 52),Z5197,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6542,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z7272 u52 52) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3533⟩,⟨⟨(R u96 Z1244 96),Z5347,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 (R u99 Z2009 99) 119),(R (R (R Z6787 u52 52) u68 68) u116 116),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7526,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3828⟩⟩,⟨⟨⟨(R Z405 u68 68),Z4939,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1466,Z5771,Z1466,Z1466⟩,⟨(R u48 Z2255 48),Z6956,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7721 u52 52) u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z703,Z5074,Z703,Z703⟩,⟨(R u32 Z1581 32),Z6206,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7160 u52 52) u71 71) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3339⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5236,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6670 u52 52) u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7360 u75 75),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3618⟩,⟨⟨Z1307,Z5374,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R (R Z6811 u68 68) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2934 113),Z7566,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3867⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4739,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1355,Z5542,Z1355,Z1355⟩,⟨Z2136,(R Z6845 u68 68),Z2136,Z2136⟩,⟨Z2987,(R (R (R Z7612 u52 52) u83 83) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4973,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1505,(R Z6002 u68 68),Z1505,Z1505⟩,⟨Z2312,Z6987,Z2312,Z2312⟩,⟨Z3164,(R (R Z7818 u52 52) u116 116),Z3164,Z3164⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5129,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u32 Z1638 32),Z6356,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),Z7210,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3437⟩,⟨⟨Z1139,Z5267,Z1139,Z1139⟩,⟨Z1954,(R (R Z6733 u68 68) u71 71),Z1954,Z1954⟩,⟨Z2763,(R Z7422 u83 83),Z2763,Z2763⟩,Z3684⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4848,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1390,Z5658,Z1390,Z1390⟩,⟨Z2177,(R Z6901 u75 75),Z2177,Z2177⟩,⟨Z3018,Z7650,Z3018,Z3018⟩⟩,⟨⟨Z622,Z5014,Z622,Z622⟩,⟨(R u32 Z1521 32),Z6063,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2336,(R (R Z7022 u52 52) u116 116),Z2336,Z2336⟩,(R Z3233 u55 55)⟩,⟨⟨Z920,Z5160,Z920,Z920⟩,⟨(R u96 Z1657 96),(R Z6422 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),Z7237,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3510⟩,⟨⟨(R u32 Z1215 32),Z5317,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1973,(R Z6762 u68 68),Z1973,Z1973⟩,⟨Z2782,Z7501,Z2782,Z2782⟩,Z3756⟩⟩,⟨⟨⟨Z359,Z4926,Z359,Z359⟩,⟨(R u32 Z1432 32),Z5710,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2217 99),(R Z6933 u83 83),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3078 u52 52),(R (R Z7691 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z676,Z5062,Z676,Z676⟩,⟨(R u96 Z1559 96),Z6178,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R Z7118 u71 71),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u116 116),Z5201,(R (R (R Z1039 u68 68) u83 83) u116 116),(R (R (R Z1039 u68 68) u83 83) u116 116)⟩,⟨(R u99 (R u67 Z1800 67) 99),Z6558,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u113 Z2507 113),(R (R Z7281 u52 52) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3557⟩,⟨⟨Z1255,Z5355,Z1255,Z1255⟩,⟨(R u119 (R u99 Z2020 99) 119),(R (R Z6793 u68 68) u83 83),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z7540 u52 52) u116 116),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3832⟩⟩,⟨⟨⟨Z472,Z4943,Z472,Z472⟩,⟨Z1480,Z5827,Z1480,Z1480⟩,⟨(R u112 Z2269 112),(R Z6960 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3133,Z7752,Z3133,Z3133⟩⟩,⟨⟨Z719,Z5078,Z719,Z719⟩,⟨(R u96 Z1601 96),Z6230,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z7174 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3385⟩,⟨⟨Z1102,Z5245,Z1102,Z1102⟩,⟨Z1905,(R Z6714 u68 68),Z1905,Z1905⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7378 u75 75),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3653⟩,⟨⟨Z1327,Z5379,Z1327,Z1327⟩,⟨(R u112 Z2074 112),(R (R Z6816 u68 68) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2942,(R Z7571 u83 83),Z2942,Z2942⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4763,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1359,Z5546,Z1359,Z1359⟩,⟨Z2158,(R Z6860 u68 68),Z2158,Z2158⟩,⟨Z2991,(R (R (R Z7620 u52 52) u83 83) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z567,Z4978,Z567,Z567⟩,⟨Z1509,Z6035,Z1509,Z1509⟩,⟨Z2316,Z6993,Z2316,Z2316⟩,⟨Z3180,(R (R Z7834 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5139,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1645 96),Z6364,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z7216 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3445⟩,⟨⟨Z1143,Z5271,Z1143,Z1143⟩,⟨Z1958,(R (R Z6738 u68 68) u71 71),Z1958,Z1958⟩,⟨Z2770,Z7451,Z2770,Z2770⟩,Z3701⟩⟩,⟨⟨⟨Z293,Z4904,Z293,Z293⟩,⟨(R Z1409 u75 75),Z5669,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2182,Z6905,Z2182,Z2182⟩,⟨Z3032,Z7662,Z3032,Z3032⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5018,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),(R (R Z6078 u52 52) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,Z7034,Z2340,Z2340⟩,(R u119 Z3248 119)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5183,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u2 Z1730 2),(R Z6446 u83 83),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2475 112),Z7249,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3519⟩,⟨⟨(R u32 Z1221 32),Z5330,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,(R (R Z6767 u68 68) u75 75),Z1977,Z1977⟩,⟨(R u119 Z2822 119),(R (R Z7506 u52 52) u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3761⟩⟩,⟨⟨⟨Z377,Z4930,Z377,Z377⟩,⟨(R u96 Z1446 96),Z5720,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2229 99),Z6944,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3101,(R (R Z7706 u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z680,Z5066,Z680,Z680⟩,⟨(R u32 Z1573 32),Z6186,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R Z7135 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3320⟩,⟨⟨Z1044,Z5211,Z1044,Z1044⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R Z6608 u52 52) u116 116),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u113 Z2553 113),(R Z7310 u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩,⟨⟨Z1281,Z5360,Z1281,Z1281⟩,⟨(R u48 Z2045 48),(R Z6798 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2876 119),(R (R Z7546 u52 52) u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3859⟩⟩,⟨⟨⟨Z498,Z4947,Z498,Z498⟩,⟨Z1485,Z5887,Z1485,Z1485⟩,⟨(R u112 Z2279 112),Z6971,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3145,(R (R Z7757 u52 52) u116 116),Z3145,Z3145⟩⟩,⟨⟨Z724,Z5087,Z724,Z724⟩,⟨(R u96 Z1605 96),(R (R (R Z6272 u52 52) u75 75) u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),Z7188,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3394⟩,⟨⟨Z1121,Z5253,Z1121,Z1121⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6718 u68 68) u83 83),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2725 113),(R (R (R Z7386 u52 52) u75 75) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3661⟩,⟨⟨Z1335,Z5397,Z1335,Z1335⟩,⟨Z2084,(R Z6824 u68 68),Z2084,Z2084⟩,⟨Z2962,(R Z7578 u83 83),Z2962,Z2962⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z159,Z4779,Z159,Z159⟩,⟨Z1371,Z5592,Z1371,Z1371⟩,⟨Z2164,(R (R (R Z6869 u52 52) u68 68) u116 116),Z2164,Z2164⟩,⟨Z2996,Z7633,Z2996,Z2996⟩⟩,⟨⟨Z607,Z4985,Z607,Z607⟩,⟨Z1513,Z6046,Z1513,Z1513⟩,⟨Z2328,Z6999,Z2328,Z2328⟩,⟨Z3189,(R (R Z7841 u52 52) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5143,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z6398,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7221 u52 52) u83 83) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3451⟩,⟨⟨Z1149,Z5280,Z1149,Z1149⟩,⟨Z1963,(R (R Z6748 u68 68) u75 75),Z1963,Z1963⟩,⟨Z2774,(R (R Z7478 u52 52) u116 116),Z2774,Z2774⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4911,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1413,Z5681,Z1413,Z1413⟩,⟨Z2188,Z6910,Z2188,Z2188⟩,⟨Z3044,Z7668,Z3044,Z3044⟩⟩,⟨⟨Z654,Z5031,Z654,Z654⟩,⟨(R u32 Z1535 32),Z6098,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,(R Z7045 u71 71),Z2344,Z2344⟩,(R u119 Z3255 119)⟩,⟨⟨(R u51 Z954 51),Z5193,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1752,Z6490,Z1752,Z1752⟩,⟨(R u112 Z2479 112),Z7255,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3527⟩,⟨⟨(R u96 Z1236 96),Z5342,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1999 u35 35),(R Z6779 u68 68),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u119 Z2833 119),(R (R Z7516 u52 52) u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z4934,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u96 Z1456 96),Z5743,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6949,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,Z7713,Z3108,Z3108⟩⟩,⟨⟨Z694,Z5070,Z694,Z694⟩,⟨(R u32 Z1577 32),Z6194,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7152 u52 52) u71 71) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3331⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5224,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1870 u68 68) u116 116),(R (R Z6664 u52 52) u116 116),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u113 Z2557 113),(R (R Z7327 u75 75) u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3614⟩,⟨⟨(R Z1302 u81 81),Z5366,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2058 112),(R Z6805 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),(R (R Z7554 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z4952,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1497,(R Z5962 u68 68),Z1497,Z1497⟩,⟨(R u112 Z2286 112),(R (R Z6976 u52 52) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3152,Z7766,Z3152,Z3152⟩⟩,⟨⟨Z738,Z5100,Z738,Z738⟩,⟨(R u32 Z1627 32),(R Z6290 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),(R (R Z7196 u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3422⟩,⟨⟨Z1127,Z5259,Z1127,Z1127⟩,⟨Z1929,(R Z6723 u68 68),Z1929,Z1929⟩,⟨Z2749,Z7410,Z2749,Z2749⟩,Z3668⟩,⟨⟨Z1341,Z5453,Z1341,Z1341⟩,⟨Z2112,(R Z6829 u68 68),Z2112,Z2112⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7587 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26978 ok26978)
