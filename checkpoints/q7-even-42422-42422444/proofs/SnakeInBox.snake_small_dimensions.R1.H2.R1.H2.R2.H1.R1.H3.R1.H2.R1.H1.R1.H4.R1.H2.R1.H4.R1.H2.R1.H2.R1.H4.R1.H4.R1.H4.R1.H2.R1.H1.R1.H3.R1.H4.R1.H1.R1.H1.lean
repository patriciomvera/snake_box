import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s33955 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 7895909104260166680592) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 891801246032773128) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 11006148628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856700463)) (node (node (lf 7674638256168252833928) (lf 9371927857734559154200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 130852689133590) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907479) (lf 9224416962136467374116) (lf 65427317907479) (lf 65427317907479)) (lf 136905775440055)) (node (node (lf 270353) (lf 6862963501421172195358) (lf 270353) (lf 270353)) (node (lf 12819292335) (lf 13557309514) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 137454523727976) (lf 8523604059) (lf 8523604059)) (lf 69827243663423)) (node (node (lf 32438747504683) (lf 7527172394363048755240) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874249) (lf 9395404812) (lf 57729796874249) (lf 57729796874249)) (lf 65978214719560) (lf 3440961))) (node (node (node (lf 24740957921293) (lf 7379481334988652527632) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 765700456734605324) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 11140382742) (lf 131405666967751) (lf 131405666967751)) (lf 140203773452463)) (node (node (lf 47282624118807) (lf 9371657643955939688476) (lf 47282624118807) (lf 47282624118807)) (node (lf 67624059232283) (lf 135250735710234) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 8781532978078582079530) (lf 14564384969) (lf 14564384969)) (lf 66528306077753)) (node (node (lf 125356406538405) (lf 6862999530218191224862) (lf 125356406538405) (lf 125356406538405)) (node (lf 1564861) (lf 16510099574) (lf 1564861) (lf 1564861)) (lf 17114587295) (lf 9445881518900173848766)) (node (node (lf 59926672416811) (lf 8855364992568851546158) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595131529) (lf 9396191244) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579048063144) (lf 3539291))) (node (node (node (lf 1171471) (lf 8043483061248158040088) (lf 1171471) (lf 1171471)) (node (lf 1499317) (lf 765700456868823054) (lf 1499317) (lf 1499317)) (node (lf 8781650092016033906830) (lf 950294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192107185)) (node (node (lf 49481915793435) (lf 6862999529118679597084) (lf 49481915793435) (lf 49481915793435)) (node (lf 4094124061) (lf 11141128230) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844770185290) (lf 111063828348996) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 8255135803)) (node (node (lf 31338833174565) (lf 7896044219945569435678) (lf 31338833174565) (lf 31338833174565)) (node (lf 5637734469) (lf 137449758998644) (lf 5637734469) (lf 5637734469)) (lf 2105565) (lf 3490065)) (node (node (lf 130303739125925) (lf 8043681238323460374586) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314800843) (lf 9224110705267177717774) (lf 129207314800843) (lf 129207314800843)) (lf 1941613) (lf 3391859))) (node (node (node (lf 1187857) (lf 7895990173451506008088) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 270356) (lf 65425170161687) (lf 65425170161687)) (node (lf 1744981) (lf 16778215450) (lf 1744981) (lf 1744981)) (lf 8389566517)) (node (node (lf 34636696870935) (lf 8043699236229295472668) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 141298653626410) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 13288505414) (lf 8389369933) (lf 8389369933)) (lf 68727732019261)) (node (node (lf 128105521160359) (lf 8855392005370522796062) (lf 128105521160359) (lf 128105521160359)) (node (lf 127007486189767) (lf 108860778528776) (lf 127007486189767) (lf 127007486189767)) (lf 1062977070777794724) (lf 3424553)) (node (node (lf 1433647) (lf 9150666041026793046100) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 108861181181966) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091597) (lf 3539325)))) (node (node (node (node (lf 40134926082057) (lf 6346391609265000529936) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105872015) (lf 9127862280) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534087) (lf 13153894420) (lf 52232104534087) (lf 52232104534087)) (lf 61580100878382)) (node (node (lf 46732801187861) (lf 6641539521041959993372) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 90170758299674) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 93469628776486) (lf 135804653068487) (lf 135804653068487)) (lf 140204310192311)) (node (node (lf 1319057) (lf 8855211861385427648542) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 1107996569813041226) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 137454792163436) (lf 8523604047) (lf 8523604047)) (lf 115457138711704186097745982)) (node (node (lf 3892690987) (lf 8855419032465845207080) (lf 3892690987) (lf 3892690987)) (node (lf 114912455614661) (lf 90169349013516) (lf 114912455614661) (lf 114912455614661)) (lf 132506789404873) (lf 3547567))) (node (node (node (lf 24191134990349) (lf 7822257235954015617040) (lf 24191134990349) (lf 24191134990349)) (node (lf 7583703057) (lf 10805673996) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 1107978974740693014) (lf 113813078204559) (lf 113813078204559)) (lf 9372026984762366017710)) (node (node (lf 84628054252200188107210772) (lf 9297915703657241051164) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11585104751533025091626) (lf 891802896977936420) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885013) (lf 9076707904856236048426) (lf 16711885013) (lf 16711885013)) (lf 136905775456473)) (node (node (lf 29689901285415) (lf 8855247890182446678046) (lf 29689901285415) (lf 29689901285415)) (node (lf 2105535) (lf 1062977066213671016) (lf 2105535) (lf 2105535)) (lf 761945) (lf 1056881)) (node (node (lf 59927477723179) (lf 8043735274921919152174) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560226109437932765320) (lf 9076842996352382992396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150666052578913616040) (lf 3473761))) (node (node (node (lf 43433863667727) (lf 6862900447727854010392) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 10805690382) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 11006148634) (lf 5436416017) (lf 5436416017)) (lf 9445818464107210014896)) (node (node (lf 33537051025429) (lf 7379535384781250838556) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107765) (lf 1125991177113255974) (lf 8389107765) (lf 8389107765)) (node (lf 122060556427466) (lf 130855037943876) (lf 122060556427466) (lf 122060556427466)) (lf 140204578791611)) (node (node (lf 57727112241161) (lf 9297996769550045495326) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276964864197) (lf 9126969352) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1712289) (lf 3424537)) (node (node (lf 130304007577765) (lf 8043744288718243676218) (lf 130304007577765) (lf 130304007577765)) (node (lf 128657491853515) (lf 7453250295785603809294) (lf 128657491853515) (lf 128657491853515)) (lf 68726792233005) (lf 3408249))) (node (node (node (lf 44533509398537) (lf 8043591147639215128600) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577405111) (lf 135250735710228) (lf 16577405111) (lf 16577405111)) (node (lf 64327672045637) (lf 93469494558756) (lf 64327672045637) (lf 64327672045637)) (lf 68727329169461)) (node (node (lf 52231030431771) (lf 8855392004271011168284) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 13153894433) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 127556905664586) (lf 14832853197) (lf 14832853197)) (lf 114852675792889672658288700)) (node (node (lf 101716168319113) (lf 8855419026968287068190) (lf 101716168319113) (lf 101716168319113)) (node (lf 126457663258823) (lf 129751499767816) (lf 126457663258823) (lf 126457663258823)) (lf 15638257831) (lf 3391789)) (node (node (lf 61026049810447) (lf 10805583894) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 8781559984283183562766) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590573) (lf 3473791)))) (node (node (node (node (lf 39585103151113) (lf 7895918111459421437968) (lf 39585103151113) (lf 39585103151113)) (node (lf 7010555477762724118670) (lf 88519813791752) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556239) (lf 15570108436) (lf 61028197556239) (lf 61028197556239)) (lf 132507192058031)) (node (node (lf 46182978256917) (lf 7526983236581629083676) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416622761) (lf 270362) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101254) (lf 111061815083046) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1144050661371592886)) (node (node (lf 3489988645) (lf 7379481342685233922078) (lf 3489988645) (lf 3489988645)) (node (lf 516153) (lf 15839010924) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 16509747316) (lf 14967070927) (lf 14967070927)) (lf 140204578824415)) (node (node (lf 129205167055019) (lf 8043591159733843034158) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614601) (lf 7305793435686459179020) (lf 114912455614601) (lf 114912455614601)) (lf 136904835899593) (lf 3490125))) (node (node (node (lf 112710479126669) (lf 8043681215233716191248) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 1071945231396356108) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491847) (lf 1062957271447273494) (lf 131406606491847) (lf 131406606491847)) (lf 9372022478413690945710)) (node (node (lf 118757994471560) (lf 7895981168451274506268) (lf 118757994471560) (lf 118757994471560)) (node (lf 138001394393259) (lf 1044925284308811812) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711884953) (lf 11409457194) (lf 16711884953) (lf 16711884953)) (lf 1153058409375531192)) (node (node (lf 100617059377319) (lf 8043600158137004769310) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 1126027460996972648) (lf 1515697) (lf 1515697)) (lf 106390194915959185433296928) (lf 2105585)) (node (node (lf 59926403915789) (lf 8043744285419708792884) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9529622542) (lf 1663051) (lf 1663051)) (lf 15906726059) (lf 3375473))) (node (node (node (lf 42884040736783) (lf 8855148807692109463576) (lf 42884040736783) (lf 42884040736783)) (node (lf 64324987297813) (lf 1071945231530573838) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948559) (lf 13153894426) (lf 16174948559) (lf 16174948559)) (lf 974965)) (node (node (lf 85837127663781805736280076) (lf 7896044218846057807900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 11408850977) (lf 12685107381) (lf 12685107381)) (node (lf 137453853434058) (lf 8781713136357328388164) (lf 137453853434058) (lf 137453853434058)) (lf 1144052860663316666)) (node (node (lf 89464347826477860678565896) (lf 8043681222930297585694) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125358554316997) (lf 91268592222216) (lf 125358554316997) (lf 125358554316997)) (lf 1925351) (lf 3375389)) (node (node (lf 130303739076749) (lf 9371927876426256826426) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458688581) (lf 765690009763528718) (lf 51132458688581) (lf 51132458688581)) (lf 68177036410924) (lf 3506553))) (node (node (node (lf 82209907429036952849055752) (lf 9150404799263056248856) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 108862456250390) (lf 16577388711) (lf 16577388711)) (node (lf 14765719765) (lf 111061680865316) (lf 14765719765) (lf 14765719765)) (lf 69827109511223)) (node (node (lf 104464343359630) (lf 9298140883638609985564) (lf 104464343359630) (lf 104464343359630)) (node (lf 4228309023) (lf 1126007669787672644) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 135253487173706) (lf 16980353237) (lf 16980353237)) (lf 139105067180221)) (node (node (lf 128105521160329) (lf 9298239963929923944478) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 137448081276936) (lf 44535120453701) (lf 44535120453701)) (lf 16577781959) (lf 3506479)) (node (node (lf 97318524510375) (lf 725156514947497992) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 9530408974) (lf 130306155323533) (lf 130306155323533)) (lf 9298240007368016167084) (lf 6862873421732043227152)))) (node (node (node (node (lf 109962438246537) (lf 6862963493724590800912) (lf 109962438246537) (lf 109962438246537)) (node (lf 8781505959783715618958) (lf 88520081457164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 16509747220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773485263)) (node (node (lf 47832447049751) (lf 8043492070646436053020) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 127554154201114) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 11141021734) (lf 5973385241) (lf 5973385241)) (lf 66528440393833)) (node (node (lf 125906229469349) (lf 8043564129339985739806) (lf 125906229469349) (lf 125906229469349)) (node (lf 499761) (lf 17248927854) (lf 499761) (lf 499761)) (node (lf 17114587351) (lf 9224444021117626990696) (lf 17114587351) (lf 17114587351)) (lf 9445881521099734106334)) (node (node (lf 128655344107691) (lf 8043618181331607306286) (lf 128655344107691) (lf 128655344107691)) (node (lf 128107132035269) (lf 111060070252556) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803241) (lf 3359063))) (node (node (node (lf 112160656195725) (lf 9298113855443775946768) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879653521) (lf 88520215658510) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 1044946171204288534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 111225898279995991998988336)) (node (node (lf 50031738724379) (lf 6715398554930970476572) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845856939) (lf 891803996489564198) (lf 16845856939) (lf 16845856939)) (node (lf 67626206978075) (lf 9076861027243566923818) (lf 67626206978075) (lf 67626206978075)) (lf 69827377979451)) (node (node (lf 126455515512999) (lf 7379535385880762466334) (lf 126455515512999) (lf 126455515512999)) (node (lf 9445588753034933305504) (lf 141303217029230) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2105567) (lf 3547567)) (node (node (lf 97318390292621) (lf 7896107283534492270646) (lf 97318390292621) (lf 97318390292621)) (node (lf 6040436811) (lf 6272631653468280750094) (lf 6040436811) (lf 6040436811)) (lf 16846250187) (lf 3482023))) (node (node (node (lf 113260302041231) (lf 7895963151853741735960) (lf 113260302041231) (lf 113260302041231)) (node (lf 1499191) (lf 10804740116) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 15838576666) (lf 14027432081) (lf 14027432081)) (lf 8389599349)) (node (node (lf 120958896832669) (lf 9297996768450533867548) (lf 120958896832669) (lf 120958896832669)) (node (lf 12685058221) (lf 1044928582843695146) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 909835984165224518) (lf 8389369947) (lf 8389369947)) (lf 68727732084845)) (node (node (lf 128104447402149) (lf 8855364983772758523934) (lf 128104447402149) (lf 128104447402149)) (node (lf 5235081287) (lf 7305793433487435923464) (lf 5235081287) (lf 5235081287)) (lf 15638241445) (lf 3490077)) (node (node (lf 8707655931444491223180) (lf 8855392030659290234956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 8781532962685419290638) (lf 59928551710733) (lf 59928551710733)) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 114908697059465) (lf 7896134288639582126104) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655849) (lf 1056790) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 11006804004) (lf 1761367) (lf 1761367)) (lf 69826975031351)) (node (node (lf 1318945) (lf 7379454321087469649950) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 1062958374515998790) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 129757942218856) (lf 16980353181) (lf 16980353181)) (lf 9445872513899808129212)) (node (node (lf 8560118005452542083208) (lf 7379481348182792060968) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 6051171644292049518604) (lf 57729259986953) (lf 57729259986953)) (lf 1908841) (lf 3506491)) (node (node (lf 131403519221927) (lf 88519813054472) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 9224443971639603740686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007367613317292) (lf 6346382602065745772560))))) (node (node (node (node (node (lf 22541666230281) (lf 8043483056850111528976) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105904783) (lf 909815644542287880) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898083468) (lf 11140382740) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826438094895)) (node (node (lf 29139004497941) (lf 6198817663272125448220) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 10805477398) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 9224434976534976888868) (lf 65426780905495) (lf 65426780905495)) (lf 136905775308983)) (node (node (lf 1319071) (lf 7527046288075924013086) (lf 1319071) (lf 1319071)) (node (lf 12819292319) (lf 1044946175029739594) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 130857722298476) (lf 6376087583) (lf 6376087583)) (lf 115457138711704186634747998)) (node (node (lf 31888924573739) (lf 7896107275837910876200) (lf 31888924573739) (lf 31888924573739)) (node (lf 57730333745161) (lf 9395421196) (lf 57730333745161) (lf 57730333745161)) (lf 65978214719528) (lf 3473729))) (node (node (node (lf 42333143965709) (lf 7527055287578597376016) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702993) (lf 891801246301208588) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 882798990016725014) (lf 114912858267791) (lf 114912858267791)) (lf 131407143362735)) (node (node (lf 1253401) (lf 6862945485923151052828) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 137449758998554) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 108863060230186) (lf 16711885015) (lf 16711885015)) (lf 113643749955258445950812216)) (node (node (lf 125356406571173) (lf 7822230222052832739358) (lf 125356406571173) (lf 125356406571173)) (node (lf 1564857) (lf 17248993398) (lf 1564857) (lf 1564857)) (lf 778333) (lf 1056895)) (node (node (lf 33538124898341) (lf 9150512897748741242926) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668906121) (lf 135249326424076) (lf 128107668906121) (lf 128107668906121)) (lf 8855486620552901755048) (lf 3375457))) (node (node (node (lf 25840603766799) (lf 6198817661073102192664) (lf 25840603766799) (lf 25840603766799)) (node (lf 1532085) (lf 891801246435426318) (lf 1532085) (lf 1532085)) (node (lf 5436465229) (lf 16509747222) (lf 5436465229) (lf 5436465229)) (lf 132507192074417)) (node (node (lf 49481915809819) (lf 8043591149838238384156) (lf 49481915809819) (lf 49481915809819)) (node (lf 8389107771) (lf 17248337958) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 8781560013969997512772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140204713140459)) (node (node (lf 22542605918217) (lf 8043618172535514284062) (lf 22542605918217) (lf 22542605918217)) (node (lf 5637767237) (lf 76974940848136) (lf 5637767237) (lf 5637767237)) (lf 1810593) (lf 3522833)) (node (node (lf 103915460059277) (lf 8043699252721969889338) (lf 103915460059277) (lf 103915460059277)) (node (lf 1053962173398221003) (lf 7231871352502177021966) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 68727060930637) (lf 3424627))) (node (node (node (lf 9346855575561) (lf 8043564126041450856472) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 1318932) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 1126029657402867738) (lf 64327403610181) (lf 64327403610181)) (lf 7852433461)) (node (node (lf 52228882915351) (lf 8855355975473992138780) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091037) (lf 1107978977626996778) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 135253218738246) (lf 6241755165) (lf 6241755165)) (lf 68727329366109)) (node (node (lf 128104447402121) (lf 8043744273325080887326) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023109831) (lf 111059801817096) (lf 127008023109831) (lf 127008023109831)) (lf 16040927463) (lf 3457321)) (node (node (lf 26941189316623) (lf 88519813898248) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 8560181040999756775438) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091565) (lf 3359103)))) (node (node (node (node (lf 21991843299337) (lf 6862900443329807499280) (lf 21991843299337) (lf 21991843299337)) (node (lf 131404458746023) (lf 1044923633363648520) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556295) (lf 909835981346619412) (lf 61028197556295) (lf 61028197556295)) (lf 567515133149560878)) (node (node (lf 28589181566997) (lf 6715326497336932417564) (lf 28589181566997) (lf 28589181566997)) (node (lf 12416639145) (lf 93469293232154) (lf 12416639145) (lf 12416639145)) (node (lf 122060287959238) (lf 107763280150566) (lf 122060287959238) (lf 122060287959238)) (lf 135805189939383)) (node (node (lf 1351717) (lf 9297933719155262193694) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 1126010968322555978) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 15972860014) (lf 6375989279) (lf 6375989279)) (lf 140204578889967)) (node (node (lf 102816082665643) (lf 7822230229749414133804) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 9224110704167666089996) (lf 119310502125765) (lf 119310502125765)) (lf 132506789404841) (lf 3424585))) (node (node (node (lf 41783321034765) (lf 8043618164838932889616) (lf 41783321034765) (lf 41783321034765)) (node (lf 11879702701) (lf 9396297740) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491851) (lf 891820483057057814) (lf 131406606491851) (lf 131406606491851)) (lf 8855513644349823500462)) (node (node (lf 84628054252200188107210760) (lf 6641602571436743295004) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11585104751533025091610) (lf 11006148641) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368537) (lf 127554758180906) (lf 14564368537) (lf 14564368537)) (lf 1153058410315186360)) (node (node (lf 3087335463) (lf 6863008537417445982238) (lf 3087335463) (lf 3087335463)) (node (lf 1548473) (lf 1071984265468428392) (lf 1548473) (lf 1548473)) (lf 761937) (lf 2105599)) (node (node (lf 59926403964941) (lf 7896026217641687826484) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 8781713105571002810380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 3490145))) (node (node (node (lf 25290780835855) (lf 7379409281792660979736) (lf 25290780835855) (lf 25290780835855)) (node (lf 31339638464533) (lf 9530515470) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965201) (lf 11140382746) (lf 7583965201) (lf 7583965201)) (lf 9445818464107209818288)) (node (node (lf 51129237069845) (lf 7527109337371195686940) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094009373) (lf 882798996258062378) (lf 4094009373) (lf 4094009373)) (node (lf 137453853442267) (lf 13154287684) (lf 137453853442267) (lf 137453853442267)) (lf 140204578660539)) (node (node (lf 57727112224777) (lf 9371783745845017919518) (lf 57727112224777) (lf 57727112224777)) (node (lf 116561924391109) (lf 9126985736) (lf 116561924391109) (lf 116561924391109)) (lf 9445732885817342951584) (lf 3473689)) (node (node (lf 130304007577741) (lf 8855419042361449857082) (lf 130304007577741) (lf 130304007577741)) (node (lf 128657491869899) (lf 93468018163726) (lf 128657491869899) (lf 128657491869899)) (lf 68177238007884) (lf 3424633))) (node (node (node (lf 82208726765350394861289480) (lf 7379517368183718068248) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802102669479) (lf 90170758299670) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045589) (lf 9224137738959569895460) (lf 64327672045589) (lf 64327672045589)) (lf 2023543)) (node (node (lf 86441664369572614550798358) (lf 8043744272225569259548) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 13154656324) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 129755928952906) (lf 16980353243) (lf 16980353243)) (lf 114852675792889672121417788)) (node (node (lf 128105521160357) (lf 9150566932148176764958) (lf 128105521160357) (lf 128105521160357)) (node (lf 126458200129735) (lf 130851011411976) (lf 126458200129735) (lf 126458200129735)) (lf 16577847527) (lf 3506477)) (node (node (lf 34637770711055) (lf 93469293944874) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849485) (lf 127552879132686) (lf 121509793849485) (lf 121509793849485)) (lf 130307497500845) (lf 3506559)))) (node (node (node (node (lf 110512261177481) (lf 8043492064049366286352) (lf 110512261177481) (lf 110512261177481)) (node (lf 8781505959783715651750) (lf 1107974028146950152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197523471) (lf 15838576660) (lf 61028197523471) (lf 61028197523471)) (lf 140203907735759)) (node (node (lf 30238650343447) (lf 7600770212876601507868) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 1318938) (lf 12416622745) (lf 12416622745)) (node (lf 135254830145734) (lf 127554489745446) (lf 135254830145734) (lf 135254830145734)) (lf 1117028512710705334)) (node (node (lf 3490021413) (lf 7600842271570151194654) (lf 3490021413) (lf 3490021413)) (node (lf 516145) (lf 15838748780) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 16778215540) (lf 17114587355) (lf 17114587355)) (lf 140204578824383)) (node (node (lf 102266259734699) (lf 7600878309163263246382) (lf 102266259734699) (lf 102266259734699)) (node (lf 128107668906183) (lf 107761535320076) (lf 128107668906183) (lf 128107668906183)) (lf 136904835899561) (lf 3539277))) (node (node (node (lf 112711552868493) (lf 7600977371862391160848) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 88520082227212) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 909835981346619414) (lf 122609439662223) (lf 122609439662223)) (lf 1974385)) (node (node (lf 118759605141657) (lf 8043555121041219354652) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819325099) (lf 1071946882073083940) (lf 12819325099) (lf 12819325099)) (node (lf 9150562459341049888920) (lf 135251339690026) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2056315)) (node (node (lf 127005338443943) (lf 8855256897381701435422) (lf 127005338443943) (lf 127005338443943)) (node (lf 1515681) (lf 1071986464491683948) (lf 1515681) (lf 1515681)) (lf 1827037) (lf 3449251)) (node (node (lf 90673421238059478307651596) (lf 9150566944242804670516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 50033081294923) (lf 882783596853772302) (lf 50033081294923) (lf 50033081294923)) (lf 16846282987) (lf 3408241))) (node (node (node (lf 113810124972175) (lf 9371657641756916432920) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622757) (lf 88520216444942) (lf 12416622757) (lf 12416622757)) (node (lf 14027448465) (lf 13288128538) (lf 14027448465) (lf 14027448465)) (lf 1007733)) (node (node (lf 85837127663781805736230924) (lf 8043618171436002656284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 11409825834) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 111063962566726) (lf 1810525) (lf 1810525)) (lf 1135045110511911098)) (node (node (lf 97318121824421) (lf 7600977379558972555294) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 8781397851398063046664) (lf 1630279) (lf 1630279)) (lf 15705358564) (lf 3391773)) (node (node (lf 130304812884109) (lf 8855365006862502707272) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710789) (lf 7305793436785970806798) (lf 59928551710789) (lf 59928551710789)) (lf 132507057873101) (lf 3539321))) (node (node (node (lf 79724190736521) (lf 9371765728147973521432) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 111061479538710) (lf 135802505322663) (lf 135802505322663)) (node (lf 14497259716) (lf 127554355527716) (lf 14497259716) (lf 14497259716)) (lf 66528440148023)) (node (node (lf 122056529404046) (lf 9371927859933582409756) (lf 122056529404046) (lf 122056529404046)) (node (lf 4228243487) (lf 909835987185123398) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 137452510462026) (lf 14832803997) (lf 14832803997)) (lf 139105067049149)) (node (node (lf 6789194545579406164104) (lf 9372026940224896368670) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259987013) (lf 8781713103371979554824) (lf 57729259987013) (lf 57729259987013)) (lf 16577781927) (lf 3359031)) (node (node (lf 97318524510351) (lf 725157614459142152) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629957) (lf 135249460641806) (lf 130306960629957) (lf 130306960629957)) (lf 8855504637150434525356) (lf 7895891089861657165840)))) (node (node (node (node (lf 109962438312073) (lf 7527046280379342618640) (lf 109962438312073) (lf 109962438312073)) (node (lf 8781505959233624260750) (lf 88520081489932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300615) (lf 16778215444) (lf 114912858300615) (lf 114912858300615)) (lf 140203773485231)) (node (node (lf 29688827412503) (lf 8855148809891132719132) (lf 29688827412503) (lf 29688827412503)) (node (lf 16711622809) (lf 129753177489434) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 135251071254566) (lf 5973286937) (lf 5973286937)) (lf 66528440393817)) (node (node (lf 125906229502117) (lf 8855220868584682405918) (lf 125906229502117) (lf 125906229502117)) (node (lf 466993) (lf 1319028) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 9224444023316650246252) (lf 14967038111) (lf 14967038111)) (lf 9445881521099734106302)) (node (node (lf 128655344124075) (lf 7600959373956556062766) (lf 128655344124075) (lf 128655344124075)) (node (lf 114912455598217) (lf 127552744914956) (lf 114912455598217) (lf 114912455598217)) (lf 132506789159081) (lf 3424599))) (node (node (node (lf 112161729937549) (lf 5829873772398985314328) (lf 112161729937549) (lf 112161729937549)) (node (lf 16174686377) (lf 88520215707662) (lf 16174686377) (lf 16174686377)) (node (lf 8781587041621250719886) (lf 15570108438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 111225898279995991730552880)) (node (node (lf 50031738740763) (lf 6862972507520915324956) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004373065261226) (lf 909818394999078950) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 52232909840411) (lf 7453376426261984362564) (lf 52232909840411) (lf 52232909840411)) (lf 68727731871803)) (node (node (lf 126456052383911) (lf 7527109338470707314718) (lf 126456052383911) (lf 126456052383911)) (node (lf 1613893) (lf 1108016361022341230) (lf 1613893) (lf 1613893)) (lf 1826977) (lf 3375377)) (node (node (lf 130304007577771) (lf 8855401025763917086774) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416455883) (lf 7453223274187839537166) (lf 120410416455883) (lf 120410416455883)) (lf 16846250155) (lf 3506545))) (node (node (node (lf 113261375783055) (lf 6641602569237720039448) (lf 113261375783055) (lf 113261375783055)) (node (lf 31339772698647) (lf 90170758299668) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 15972810778) (lf 16174948553) (lf 16174948553)) (lf 8121131093)) (node (node (lf 990895282853224588) (lf 9371783744745506291740) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058205) (lf 1062942981353209898) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 127556637229126) (lf 6241869853) (lf 6241869853)) (lf 68727732084829)) (node (node (lf 97318121824393) (lf 9150512888952648220702) (lf 97318121824393) (lf 97318121824393)) (node (lf 5771952199) (lf 7453367386077380771848) (lf 5771952199) (lf 5771952199)) (lf 15906676933) (lf 3359007)) (node (node (lf 8707709976289488486540) (lf 9298113888429124780108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 882783600075374606) (lf 59928551661581) (lf 59928551661581)) (lf 130307900154029) (lf 3441021))) (node (node (node (lf 97316510998665) (lf 8043744270026546003992) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 127554154201110) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 135250937036836) (lf 48934106488855) (lf 48934106488855)) (lf 140204444672231)) (node (node (lf 270367) (lf 7822176178857304195102) (lf 270367) (lf 270367)) (node (lf 12819325103) (lf 1071965573770756166) (lf 12819325103) (lf 12819325103)) (node (lf 9298154428528259072156) (lf 130857453863016) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1153060608667254972)) (node (node (lf 8560118009301034123400) (lf 7379517376979811090472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57730333745221) (lf 6272532573176966791180) (lf 57730333745221) (lf 57730333745221)) (lf 66528037642313) (lf 3522875)) (node (node (lf 131403519221903) (lf 738678858701897736) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 180244) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 40133852274697) (lf 9297861653864642740240) (lf 40133852274697) (lf 40133852274697)) (node (lf 131404458746027) (lf 9127075848) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 11408850964) (lf 1695823) (lf 1695823)) (lf 69276749652046)) (node (node (lf 46731190542357) (lf 6346391615862070296604) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639529) (lf 135250735710230) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822102) (lf 9224443983734231646244) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 140204310323415)) (node (node (lf 1319069) (lf 7895981169550786134046) (lf 1319069) (lf 1319069)) (node (lf 17114325175) (lf 1071967772794011722) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 15838642284) (lf 8523604055) (lf 8523604055)) (lf 115457138711704186634747966)) (node (node (lf 3087368235) (lf 8855337967672552390696) (lf 3087368235) (lf 3087368235)) (node (lf 99135754527527676485877768) (lf 1044912086343401484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 61579698176040) (lf 3506497))) (node (node (node (lf 42334217707533) (lf 7600842263873569800208) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703085) (lf 909815644810723340) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 909820588183601174) (lf 122609439695047) (lf 122609439695047)) (lf 140203773255855)) (node (node (lf 13745439023113) (lf 7379454319987958022172) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624193450011) (lf 747687708901818404) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384921) (lf 111062083518506) (lf 14564384921) (lf 14564384921)) (lf 113643749955258445145505848)) (node (node (lf 1368103) (lf 7896017198347805163550) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 16778535034) (lf 1564849) (lf 1564849)) (lf 778329) (lf 1056893)) (node (node (lf 24741897609229) (lf 9298086850338686091310) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 137448349712396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150634525732254580904) (lf 3408225))) (node (node (node (lf 43432789811215) (lf 6420178589958019465240) (lf 43432789811215) (lf 43432789811215)) (node (lf 1532087) (lf 909815644944941070) (lf 1532087) (lf 1532087)) (node (lf 5436465169) (lf 16778215446) (lf 5436465169) (lf 5436465169)) (lf 132507191877809)) (node (node (lf 1286173) (lf 6863008536317934354460) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1044926383820439590) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 127556503011396) (lf 138003542139083) (lf 138003542139083)) (lf 140204713140411)) (node (node (lf 57727112241189) (lf 8855274911780210950174) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 7231763262812585050120) (lf 117111747322053) (lf 117111747322053)) (lf 1777873) (lf 3375385)) (node (node (lf 130303739125901) (lf 8043708259921224646714) (lf 130303739125901) (lf 130303739125901)) (node (lf 119860593524939) (lf 91268994875406) (lf 119860593524939) (lf 119860593524939)) (lf 68727060930605) (lf 3539315))) (node (node (node (lf 26939175854089) (lf 6715425574329711493144) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544570728470) (lf 1056788) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 48933972254741) (lf 1126030756914511898) (lf 48933972254741) (lf 48933972254741)) (lf 68727597867093)) (node (node (lf 34636696870927) (lf 8043708243428550230044) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298010295745849426076) (lf 1157560355573907498) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369885) (lf 137452242026566) (lf 8389369885) (lf 8389369885)) (lf 68727329366077)) (node (node (lf 97318121808009) (lf 8855401012569777553438) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035945575865450695) (lf 8781559980984648679432) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16577798375) (lf 3506473)) (node (node (lf 25841409253391) (lf 88520082333708) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 111060204470286) (lf 121509793849541) (lf 121509793849541)) (lf 132507057627309) (lf 3383707)))) (node (node (node (node (lf 39584029343753) (lf 7379409277394614468624) (lf 39584029343753) (lf 39584029343753)) (node (lf 131403384938639) (lf 1062938031873163272) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 13288128532) (lf 43435743043599) (lf 43435743043599)) (lf 69276682272814)) (node (node (lf 46181367611413) (lf 6862900449926877265948) (lf 46181367611413) (lf 46181367611413)) (node (lf 12416639129) (lf 108862456250394) (lf 12416639129) (lf 12416639129)) (node (lf 135254830153943) (lf 8781532975879558823974) (lf 135254830153943) (lf 135254830153943)) (lf 1144050661371723990)) (node (node (lf 29140078370853) (lf 6715398556030482104350) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371806279240076607646) (lf 15570575464) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 135255903092846) (lf 8523603999) (lf 8523603999)) (lf 140204578889951)) (node (node (lf 129204361732267) (lf 8043618180232095678508) (lf 129204361732267) (lf 129204361732267)) (node (lf 128106595147973) (lf 91268860657676) (lf 128106595147973) (lf 128106595147973)) (lf 128108608430249) (lf 3490121))) (node (node (node (lf 41784394776589) (lf 7600959357463881646096) (lf 41784394776589) (lf 41784394776589)) (node (lf 11879702697) (lf 17248124940) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 909834881834975254) (lf 122609439694991) (lf 122609439694991)) (lf 9372026984762365821102)) (node (node (lf 84628054252200188107194376) (lf 6862963500321660567580) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107371) (lf 11007172644) (lf 12685107371) (lf 12685107371)) (node (lf 16711885001) (lf 129753781469226) (lf 16711885001) (lf 16711885001)) (lf 1153058410315055288)) (node (node (lf 3624206375) (lf 7379517371482252951582) (lf 3624206375) (lf 3624206375)) (node (lf 1548465) (lf 127554154299496) (lf 1548465) (lf 1548465)) (lf 1056857) (lf 2105597)) (node (node (lf 59926672416805) (lf 8043618184630142189620) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 1062926485658894348) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846266603) (lf 3514795))) (node (node (node (lf 42882966880271) (lf 7895918115857467949080) (lf 42882966880271) (lf 42882966880271)) (node (lf 33538661720085) (lf 1044923633766301710) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 11408850970) (lf 14027448525) (lf 14027448525)) (lf 9445818464106941382832)) (node (node (lf 33537051025421) (lf 7600896313666168111132) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107757) (lf 891806195512819754) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051466) (lf 135253084520516) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 1144052860663447770)) (node (node (lf 57727649128457) (lf 7600959365160463040542) (lf 57727649128457) (lf 57727649128457)) (node (lf 125358017413317) (lf 9127018504) (lf 125358017413317) (lf 125358017413317)) (lf 1892581) (lf 3490073)) (node (node (lf 103915460010125) (lf 9150566947541339553850) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 8560054940210190172174) (lf 1679437) (lf 1679437)) (lf 68177238007852) (lf 3449251))) (node (node (node (lf 82209907429036952849072140) (lf 7896026202248525037592) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292327) (lf 91270269943830) (lf 12819292327) (lf 12819292327)) (node (lf 64327135043605) (lf 107763145932836) (lf 64327135043605) (lf 64327135043605)) (lf 8523817079)) (node (node (lf 86441664369572614550798350) (lf 8855419025868775440412) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341883) (lf 13154394180) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 130855440597066) (lf 14832853149) (lf 14832853149)) (lf 114852675792886373586534460)) (node (node (lf 128104447385737) (lf 9298140884738121613342) (lf 128104447385737) (lf 128104447385737)) (node (lf 126458200178887) (lf 9127755784) (lf 126458200178887) (lf 126458200178887)) (lf 16040911047) (lf 3522861)) (node (node (lf 61026049777679) (lf 10805583988) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 129751902421006) (lf 130305886871693) (lf 130305886871693)) (lf 139104127393965) (lf 3539327)))) (node (node (node (node (lf 92369178460297) (lf 9297870661063897497616) (lf 92369178460297) (lf 92369178460297)) (node (lf 8781442908838841073806) (lf 1125988426656464904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61029271330831) (lf 15972810772) (lf 61029271330831) (lf 61029271330831)) (lf 140203907735727)) (node (node (lf 47830836387863) (lf 7822131141761518780444) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 1056794) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 129753513033766) (lf 5973401625) (lf 5973401625)) (lf 1144050110474928310)) (node (node (lf 99517413531813) (lf 7822203200455068467230) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056831) (lf 15973228654) (lf 1056831) (lf 1056831)) (node (lf 14967070879) (lf 137455463252086) (lf 14967070879) (lf 14967070879)) (lf 140204310388959)) (node (node (lf 1053944579064430763) (lf 7896026214343152943150) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 119310502125705) (lf 8781532961585907662860) (lf 119310502125705) (lf 119310502125705)) (lf 128108474212521) (lf 3359055))) (node (node (node (lf 112711552966797) (lf 9150512881256066826256) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 1107974028415385612) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 13288128534) (lf 131405532684431) (lf 131405532684431)) (lf 62129856946281)) (node (node (lf 32437673631771) (lf 8855211860285916020764) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 765703206922960934) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 137450362978346) (lf 1794139) (lf 1794139)) (lf 8523849851)) (node (node (lf 127005875364007) (lf 9150404802561591132190) (lf 127005875364007) (lf 127005875364007)) (node (lf 1450145) (lf 129753177555052) (lf 1450145) (lf 1450145)) (lf 1827033) (lf 3482023)) (node (node (lf 90673421238059478307602444) (lf 9298140896832749518900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5235114059) (lf 9529638926) (lf 5235114059) (lf 5235114059)) (lf 16040943819) (lf 3441009))) (node (node (node (lf 113811198713999) (lf 6715371531134182948888) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058213) (lf 1107974028549603342) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 13556596762) (lf 14027432137) (lf 14027432137)) (lf 1007735)) (node (node (lf 103364831715468) (lf 8855274910680699322396) (lf 103364831715468) (lf 103364831715468)) (node (lf 12685107357) (lf 11409563690) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 8560199086184591867974) (lf 6241869909) (lf 6241869909)) (lf 1144052309766652090)) (node (node (lf 101716168335525) (lf 8043699237328807100446) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834058006599) (lf 7231889363602151653384) (lf 47834058006599) (lf 47834058006599)) (lf 15906709733) (lf 3440925)) (node (node (lf 6936768500368374268044) (lf 9371873840927309676616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 7453367389375915655182) (lf 42336231399437) (lf 42336231399437)) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 97316511015053) (lf 8043618169236979400728) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107989974287311014) (lf 270358) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14765695172) (lf 129753378816036) (lf 14765695172) (lf 14765695172)) (lf 8523800663)) (node (node (lf 122058542678175) (lf 6715371534432717832222) (lf 122058542678175) (lf 122058542678175)) (node (lf 8523341871) (lf 13288874054) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 8781695125257353756746) (lf 16980353229) (lf 16980353229)) (lf 1153060609606910140)) (node (node (lf 8560118009301034123428) (lf 9372080983420424912926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 40136939708425) (lf 9076861008551869251592) (lf 40136939708425) (lf 40136939708425)) (lf 15503777959) (lf 3359035)) (node (node (lf 131403519221931) (lf 88519813005320) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886822541) (lf 137448483930126) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368015970476) (lf 9297843639466133225488)))) (node (node (node (node (lf 900812294652559497) (lf 8043555114444149587984) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719405) (lf 738678858970333196) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 213014) (lf 131405666967755) (lf 131405666967755)) (lf 131407411798191)) (node (node (lf 47281013456919) (lf 9150296715071022415900) (lf 47281013456919) (lf 47281013456919)) (node (lf 1531963) (lf 130852689133594) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 137450094542886) (lf 8120901657) (lf 8120901657)) (lf 66528440393785)) (node (node (lf 98967590600869) (lf 9297942726354516951070) (lf 98967590600869) (lf 98967590600869)) (node (lf 1056817) (lf 1056884) (lf 1056817) (lf 1056817)) (lf 17114587343) (lf 9445881521099733975230)) (node (node (lf 1417261) (lf 8855337970971087274030) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 129751768203276) (lf 128107668906181) (lf 128107668906181)) (lf 136904835670185) (lf 3539287))) (node (node (node (lf 112161730035853) (lf 6346382606463792283672) (lf 112161730035853) (lf 112161730035853)) (node (lf 16174686353) (lf 738678859104550926) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 15838576662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 111225898279994892218925104)) (node (node (lf 31887850700827) (lf 7600842270470639566876) (lf 31887850700827) (lf 31887850700827)) (node (lf 4094124085) (lf 11140382753) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195803) (lf 108864805060676) (lf 67626341195803) (lf 67626341195803)) (lf 8523833403)) (node (node (lf 126456052433063) (lf 7600896314765679738910) (lf 126456052433063) (lf 126456052433063)) (node (lf 46734412161093) (lf 1157560360137310318) (lf 46734412161093) (lf 46734412161093)) (lf 1810649) (lf 3440913)) (node (node (lf 103915460059301) (lf 9150548930943806783542) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206509478091) (lf 90169483231246) (lf 129206509478091) (lf 129206509478091)) (lf 15772246187) (lf 3539313))) (node (node (node (lf 927837191354318991) (lf 7822194189957278826520) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424767508503) (lf 108862456250388) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 950298) (lf 14027399313) (lf 14027399313)) (lf 8121131061)) (node (node (lf 1302559) (lf 8043681221830785957916) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 1071950180607967274) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 129755660517446) (lf 8389369941) (lf 8389369941)) (lf 68727732084797)) (node (node (lf 128104984289447) (lf 9298086841542593069086) (lf 128104984289447) (lf 128104984289447)) (node (lf 5772001351) (lf 107761266884616) (lf 5772001351) (lf 5772001351)) (lf 15906676901) (lf 3408159)) (node (node (lf 8707709974640019669132) (lf 8855401038958056620110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 9224254820455253835790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091621) (lf 3473789))) (node (node (node (lf 7674638256168252850316) (lf 8855401009271242670104) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 141302814277654) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254295) (lf 137449960325156) (lf 65426915254295) (lf 65426915254295)) (lf 140204444672215)) (node (node (lf 270365) (lf 7895963155152276619294) (lf 270365) (lf 270365)) (node (lf 12819325087) (lf 1107994370789785670) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 15570206824) (lf 6376087639) (lf 6376087639)) (lf 2089087)) (node (node (lf 8560118009301034107016) (lf 7896026211044618059816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 48933166948361) (lf 78074720927756) (lf 48933166948361) (lf 48933166948361)) (lf 66528037642281) (lf 3375425)) (node (node (lf 105015105904807) (lf 747686057956655112) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707800064226900869260) (lf 213012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826572574799) (lf 7600761199080276983824))))) (node (node (node (node (node (lf 40134926016521) (lf 6198817656675055681552) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971407) (lf 10805641224) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 891820483057057812) (lf 44535523139655) (lf 44535523139655)) (lf 69276749652014)) (node (node (lf 46732801155093) (lf 6420178592157042720796) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 137449758998550) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 7231889380094826070054) (lf 135804250415303) (lf 135804250415303)) (lf 140204310323383)) (node (node (lf 1319065) (lf 8043555122140730982430) (lf 1319065) (lf 1319065)) (node (lf 12819226783) (lf 111061479882826) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 135255768875116) (lf 6376054815) (lf 6376054815)) (lf 115457138711704186634616894)) (node (node (lf 3892674603) (lf 9298059825442386935848) (lf 3892674603) (lf 3892674603)) (node (lf 99135754527527676485861384) (lf 9395453964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 65977744687144) (lf 3522881))) (node (node (node (lf 42334217805837) (lf 8855220860888101011472) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670225) (lf 9395511308) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 11408850966) (lf 131405532717255) (lf 131405532717255)) (lf 9372026984762366017742)) (node (node (lf 84626873552489231146975240) (lf 8043537106642709839900) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924883483) (lf 765702107411333156) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368585) (lf 8781559999676346351658) (lf 14564368585) (lf 14564368585)) (lf 113643749955257345633878072)) (node (node (lf 30239724216359) (lf 8043591150937750011934) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564833) (lf 17249026170) (lf 1564833) (lf 1564833)) (lf 778321) (lf 1056889)) (node (node (lf 59926403964965) (lf 9371873826633658515502) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 8781695091172493295628) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9150666052579047833768) (lf 3440993))) (node (node (node (lf 43433863553039) (lf 6641539518842936737816) (lf 43433863553039) (lf 43433863553039)) (node (lf 12483739828) (lf 9529729038) (lf 12483739828) (lf 12483739828)) (node (lf 5436448785) (lf 1126029657402867734) (lf 5436448785) (lf 5436448785)) (lf 9445818464107210014928)) (node (node (lf 15944730714125) (lf 8043600157037493141532) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 1071947981584711718) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 129755526299716) (lf 138003676356811) (lf 138003676356811)) (lf 139105067032763)) (node (node (lf 57727649128487) (lf 9150422816960100646942) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840344261) (lf 78074452492296) (lf 125907840344261) (lf 125907840344261)) (lf 1777825) (lf 3408153)) (node (node (lf 97318390243469) (lf 8043735281518988918842) (lf 97318390243469) (lf 97318390243469)) (node (lf 128656686547147) (lf 7231889366900686536718) (lf 128656686547147) (lf 128656686547147)) (lf 62129722466349) (lf 3375481))) (node (node (node (lf 26939175837705) (lf 7896017195049270280216) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639143) (lf 127554154201108) (lf 12416639143) (lf 12416639143)) (node (lf 64327403610133) (lf 91270471270436) (lf 64327403610133) (lf 64327403610133)) (lf 68727597867061)) (node (node (lf 52228882915343) (lf 8043735265026314502172) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341815) (lf 909834887673495620) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 8781695123058330501190) (lf 14832853205) (lf 14832853205)) (lf 114852675792889672658419772)) (node (node (lf 128104984289445) (lf 9371909846634584522782) (lf 128104984289445) (lf 128104984289445)) (node (lf 117661570236615) (lf 127552476479496) (lf 117661570236615) (lf 117661570236615)) (lf 15638257863) (lf 3522857)) (node (node (lf 61026049810471) (lf 88520216551438) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 8560199055398266290190) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590605) (lf 3441023)))) (node (node (node (node (lf 39585103085577) (lf 7526983229984559317008) (lf 39585103085577) (lf 39585103085577)) (node (lf 131404458745999) (lf 1071945231127920648) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104534031) (lf 13556596756) (lf 52232104534031) (lf 52232104534031)) (lf 132507192090799)) (node (node (lf 46182978224149) (lf 7379409283991684235292) (lf 46182978224149) (lf 46182978224149)) (node (lf 16711622839) (lf 111061479538714) (lf 16711622839) (lf 16711622839)) (node (lf 135254427492550) (lf 108862791794726) (lf 135254427492550) (lf 135254427492550)) (lf 1144050661371723958)) (node (node (lf 2953117733) (lf 6862972508620426952734) (lf 2953117733) (lf 2953117733)) (node (lf 516157) (lf 15838576673) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 137454926381166) (lf 14967070935) (lf 14967070935)) (lf 140204578889919)) (node (node (lf 129205167038635) (lf 8855401020266358947884) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 93467883945996) (lf 110514274869385) (lf 110514274869385)) (lf 132506789388489) (lf 3457357))) (node (node (node (lf 41784394874893) (lf 7896107262643771342864) (lf 41784394874893) (lf 41784394874893)) (node (lf 11879702673) (lf 1044923633632083980) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717199) (lf 13153894422) (lf 131405532717199) (lf 131405532717199)) (lf 9372026984762097385646)) (node (node (lf 101165808427144) (lf 7822194192156302082076) (lf 101165808427144) (lf 101165808427144)) (node (lf 16845873339) (lf 11006910500) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 130853293113386) (lf 14564270233) (lf 14564270233)) (lf 9445854497302006923448)) (node (node (lf 3624255527) (lf 7822239229252087496734) (lf 3624255527) (lf 3624255527)) (node (lf 1548449) (lf 1108013062487457896) (lf 1548449) (lf 1548449)) (lf 1056849) (lf 2105593)) (node (node (lf 59927477723173) (lf 8043735278220454035508) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 9224434963340837355532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091) (lf 3539297))) (node (node (node (lf 42884040622095) (lf 8043492068447412797464) (lf 42884040622095) (lf 42884040622095)) (node (lf 64325524299813) (lf 1062938032275816462) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 891820483057057818) (lf 14027448521) (lf 14027448521)) (lf 9445818463007429755056)) (node (node (lf 51129237069837) (lf 7822257242551085383708) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 909820594022334506) (lf 8389107741) (lf 8389107741)) (node (lf 137453719216330) (lf 137452107808836) (lf 137453719216330) (lf 137453719216330)) (lf 1144052860663447738)) (node (node (lf 89464347826477860678582280) (lf 7896107270340352737310) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125358554284229) (lf 90169080578056) (lf 125358554284229) (lf 125358554284229)) (lf 1925349) (lf 3522841)) (node (node (lf 130304812884133) (lf 9298140900131284402234) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921925) (lf 8707628892800135020558) (lf 44535388921925) (lf 44535388921925)) (lf 61579966644268) (lf 3473785))) (node (node (node (lf 82209907429036952849072136) (lf 8855256894083166552088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577454263) (lf 107762944606230) (lf 16577454263) (lf 16577454263)) (node (lf 120960776315076) (lf 108862657576996) (lf 120960776315076) (lf 120960776315076)) (lf 69827109511255)) (node (node (lf 86441664369572614550765582) (lf 9150566931048665137180) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309039) (lf 107762944999492) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 13556940874) (lf 14832804045) (lf 14832804045)) (lf 139105067180253)) (node (node (lf 128104984289417) (lf 9371927861033094037534) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 135249057988616) (lf 1646665) (lf 1646665)) (lf 16040911015) (lf 3359023)) (node (node (lf 91277957943850287122137102) (lf 137449759055994) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 130851414065166) (lf 130306155323589) (lf 130306155323589)) (lf 9298240007368016167116) (lf 5756068777307456864272)))) (node (node (node (node (lf 109961364504713) (lf 7379454313390888255504) (lf 109961364504713) (lf 109961364504713)) (node (lf 8781505959783715651726) (lf 725157614727577612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100948774286038799349235726) (lf 950292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507191861423)) (node (node (lf 47832447000599) (lf 7895918118056491204636) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416524441) (lf 2105370) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 130853024677926) (lf 8120901717) (lf 8120901717)) (lf 2039929)) (node (node (lf 125905692598437) (lf 7895990176750040891422) (lf 125905692598437) (lf 125905692598437)) (node (lf 499769) (lf 15972966510) (lf 499769) (lf 499769)) (node (lf 14967038159) (lf 9076861061328427384936) (lf 14967038159) (lf 14967038159)) (lf 140204310388927)) (node (node (lf 128654538801323) (lf 9371765740242601426990) (lf 128654538801323) (lf 128654538801323)) (node (lf 128106595147913) (lf 108861046964236) (lf 128106595147913) (lf 128106595147913)) (lf 136905372803273) (lf 3457359))) (node (node (node (lf 94568470151309) (lf 9298086833846011674640) (lf 94568470151309) (lf 94568470151309)) (node (lf 16174686381) (lf 1125988426924900364) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297862) (lf 13556596758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129722695761)) (node (node (lf 50029859676187) (lf 9297933718055750565916) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610987) (lf 1157518573862993958) (lf 138001528610987) (lf 138001528610987)) (node (lf 51133398212635) (lf 9076843012845057409066) (lf 51133398212635) (lf 51133398212635)) (lf 69827377979483)) (node (node (lf 100067236446375) (lf 9371765731446508404766) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105521) (lf 1126029660020228204) (lf 2105521) (lf 2105521)) (lf 1827025) (lf 3514795)) (node (node (lf 97318390292645) (lf 8043618185729653817398) (lf 97318390292645) (lf 97318390292645)) (node (lf 6040420427) (lf 9529671694) (lf 6040420427) (lf 6040420427)) (lf 16040943787) (lf 3457393))) (node (node (node (lf 95668115996815) (lf 7379454317788934766616) (lf 95668115996815) (lf 95668115996815)) (node (lf 103366442524836) (lf 1125988427059118094) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948557) (lf 15570108442) (lf 16174948557) (lf 16174948557)) (lf 203417839386740)) (node (node (lf 120957017759884) (lf 9150422815860589019164) (lf 120957017759884) (lf 120957017759884)) (node (lf 16980091067) (lf 17248370730) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 8781560015069509140550) (lf 6241869901) (lf 6241869901)) (lf 2072701)) (node (node (lf 92919941079177) (lf 8043708244528061857822) (lf 92919941079177) (lf 92919941079177)) (node (lf 47284235075655) (lf 93467615510536) (lf 47284235075655) (lf 47284235075655)) (lf 15638241477) (lf 3473693)) (node (node (lf 8707709976289488486564) (lf 9372026963314640552008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59929625469003) (lf 107761669537806) (lf 59929625469003) (lf 59929625469003)) (lf 139104127639757) (lf 3391869))) (node (node (node (lf 97316511015049) (lf 7896107267041817853976) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655861) (lf 1318934) (lf 3825655861) (lf 3825655861)) (node (lf 120960776315076) (lf 130852890460196) (lf 120960776315076) (lf 120960776315076)) (lf 7986667575)) (node (node (lf 999903581619609742) (lf 6862945487022662680606) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341855) (lf 1044943976006484038) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 9076843030437243453514) (lf 14832738461) (lf 14832738461)) (lf 1153060609606779068)) (node (node (lf 8560081976655523119240) (lf 7379472340983537303592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874311) (lf 9224443968341068857352) (lf 57729796874311) (lf 57729796874311)) (lf 9076870068535266164902) (lf 3391803)) (node (node (lf 97318524477583) (lf 88519813021704) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 8781695092272004923406) (lf 130306960629901) (lf 130306960629901)) (lf 9298226494919463764140) (lf 5829873768000938803216)))) (node (node (node (node (lf 1155085) (lf 9297933711458680799248) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 1157515273583230988) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 11006148630) (lf 114912858300559) (lf 114912858300559)) (lf 140203773452495)) (node (node (lf 47282624069655) (lf 9297870667660967264284) (lf 47282624069655) (lf 47282624069655)) (node (lf 33539064422427) (lf 10805477402) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 107763548586026) (lf 14564384981) (lf 14564384981)) (lf 66528440295481)) (node (node (lf 125355869667493) (lf 6715425577628246376478) (lf 125355869667493) (lf 125355869667493)) (node (lf 96718788214909369626001440) (lf 2105460) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14966972575) (lf 9445881521099197104318)) (node (node (lf 26941055131685) (lf 7600977388355065577518) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 130851279847436) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052579048063176) (lf 3359067))) (node (node (node (lf 918828892453732493) (lf 6862891440528599253016) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550856885) (lf 747686058359308302) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092566125265038) (lf 15972810774) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192107241)) (node (node (lf 49480036745243) (lf 8043564128240474112028) (lf 49480036745243) (lf 49480036745243)) (node (lf 4094124077) (lf 11141390374) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 891820486144081988) (lf 67626072629275) (lf 67626072629275)) (lf 69827243499579)) (node (node (lf 1384489) (lf 7822257243650597011486) (lf 1384489) (lf 1384489)) (node (lf 5100863557) (lf 1126030759531855982) (lf 5100863557) (lf 5100863557)) (lf 1810641) (lf 3457297)) (node (node (lf 95119232770189) (lf 9371909859828724056118) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314784459) (lf 8707601871202370748430) (lf 129207314784459) (lf 129207314784459)) (lf 9224444023324234301610) (lf 3359091))) (node (node (node (lf 113261375897743) (lf 7600842268271616311320) (lf 113261375897743) (lf 113261375897743)) (node (lf 34638307581975) (lf 111061479538708) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948497) (lf 16509747226) (lf 16174948497) (lf 16174948497)) (lf 8389566549)) (node (node (lf 17044242358287) (lf 7822338307344378200092) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992669) (lf 93469293838378) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 130855172161606) (lf 6241820701) (lf 6241820701)) (lf 68727732019293)) (node (node (lf 101716168335497) (lf 8043735266125826129950) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393167559) (lf 7453376393276635529224) (lf 118211393167559) (lf 118211393167559)) (lf 15369543845) (lf 3490079)) (node (node (lf 8707709976289488437388) (lf 8043744303011894837332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 7453376396575170412558) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057823917) (lf 3506557))) (node (node (node (lf 7674638256168252850312) (lf 9371909843336049639448) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 129753177489430) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 9076843009546522525732) (lf 52232641372183) (lf 52232641372183)) (lf 140204444672183)) (node (node (lf 270361) (lf 8043537107742221467678) (lf 270361) (lf 270361)) (node (lf 17114325179) (lf 1126008769299300422) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 135255500439656) (lf 6376087631) (lf 6376087631)) (lf 69827243729007)) (node (node (lf 1400875) (lf 8043618178033072422952) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 8707502790911056789516) (lf 57729259970569) (lf 57729259970569)) (lf 62129453998121) (lf 3408193)) (node (node (lf 96218744414351) (lf 765700456466169864) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 127550328356884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826572574767) (lf 7822122127965194256400))))))
set_option maxRecDepth 524288 in
private def p33955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42403f407d821201f206bc10501ad035608280d481eb040c07a464d8e621932325c7310c95192639886488c8f1cc432340b1820e02c2059c10701651bee39686fa8d631cbc35847218e561c82357c72f0d5d1ab639786ac8d571cbc35540f7820603da38fc72b0e3d1c76395871c8e371cac38d47198e561c6237cc72d0df11bde39686f68deb1cb437a47cb820e38023b0c7cd0ec11e1e18f85310f961e1a71cc4f707f11df618f82ab0eea1df271bc77d063d38d618f87890f0d11062b6843506d910ee039803a8437110429b843a842b0854192821a9c6706742e64e3181be255a3b7c7e50edd38be0ff805e9c5b16c40e281989c5707fc09e49d1822e065a4c4c5fd13a1256e31a8988906b256c02188349c5305140874e27829204b2712c263025d388e25f83b89c43031c05e4e1f89060d7270ec2a7031119d633a860c9c3711e41ae4e19833a061270bc54d06991ad635a89ce904f17f44138045123538560d5818693ab0dcc19f483382ae047a411c8231066012440749d3808a011c48c499b933627542ff89d2905b24444164e1381be0142708c0fd010a0a0c0564e0f800a088c0108dce9c1b37b41fd4e0b846a01f21d5c5130e410ea61d485450755382622a84e90a9518ee394863a89e313c437b40db820a036a6cdc18b1b35381e11a81da9c0b0ce412981d49c070b3c37547438aae1d0a700c28d1bdd37fe2ad834c9bfb156c1a84dfb8a6614dc1ff4df98942145c227854a9bef0cc41918df58aea15b410c4dc78a62371c0774df38202008c27180d29be303f4165802101a51cfe143849d0a621cfc0544def894a02ca6f6c34b069e156c1ff4deb83fe066a142c28502a137a61f480389bcf021426f85f88e831eb43a04de18452112c03648f3871e0d323acc7ad0eb1236e2de85529143378447988db017622826f0cde1129602dc4e84de5868a100a6a0cd410c79378e1c780189bc302e405a896e9bbf0a9c0c347d7859e139437487d70d4537762ac8ddb8aca154a6ecc55f06a1375e2af834e9bab03fc27280831b953486397872b1a411d8e3dc87628bf303fc2fc47498f9a1d223c0c781063d374e2ac85529ba3047c09f812a9b9f03fc05680711b9b1d243e6873c8ee71f943b9474d8f5a1d326e5c2cf01a536e63338db89b9314c403687350f51371e3ad87a29b8b14c439fc7490f9a1e9a39ac7350e7d1d6e3f2875a8bf302b42fc80d29b8700e40ef47b780c2003a3a9c21903351d0e1d0834c8e731ce43a145f98ea61f643a345f58e6a1eda2d4c5f90a9e17d22d3c5a90a9a169a6dfcdbf070d370608582569b7f0cec23b47678e721d9a6dec16d023d36ee114844b0c7936e616486ec9b6f0b3c27286a70dda1f5e3e4874f8fb21f5a317c7390e9d18b631785510c5936d62b586269b6715b41b64db1814a00426d7c251022536b6395851d0a9536ae2cc86b0916f36ac16182bf116d36ae45682cd11b1366622a8d989b17362c06945e78bce154a6d4c11504ad36962988da50e0d369e2768da29b4b1f8c3d14da385b603626bec72f1af9368616a80d9820a03626cfc10505aa0be419c4d9d8abe04826cdc22b03b536661a283a69b2f0794095494d889e14446c7894d0a960eec6cac4a706a1193e398845b0c9d14e629c853b0671364e1a284ef07f516362c685950aa53646398864e9b1f139c27483508eff1dfc18f4d8d8c6a18224a6c44f1b1a152a488c94d008e0114488494d929a010c4cd4d878ad204f23bccd87063d1cde3ac82ab0e6e1de2079c10301e536361c584388f971ce43d747338e661f2a6c5c5310ea61f643d247698fb21da26c4c5b50aa51eae39b87ab0a61172616684e10b9206d41ef876b0f231eb43c84d878efa1f8e3f287e29b0b155c1a74d8383fa066a6c0c2b504da091a6bfc5750aa535f62ce86b09af716b42f94a1f8abe048a50eca1f143a0ce26bcc5b907f111be1a2846e9aef16ec2a94d758ad2154a6b9c5550aa502be08380ae81e3040c0784d71868a0eba6b7c5ad0aa5210e081810710852ade55a8ab7067135b62d98d589ad71b4c6b4c72d09ea1bea6b3c575027935961a385529ac7045c09c4d618ade154a6afc57506d9357608182fd01e1356e2d98d549ab315b42a94d578b6e35562b585529aa707846a44d518abe154a6a7c5bd07953536385856b0d2935262dd8d488eeb1f943ba4d4b8b6a0f2a6a4c2b90335351e2d985529a8b1f643a94d438e5218ec6a0c31f0f6e1ee43c14d2b83a2048a56bc7250e5217323ccc47b098214c43cf87e50f451e560df80368a831f943cc43378fca1e52194c1250e621cb439585410a720cdc1948ad70b661b3436782b91a56189c3148211085e132269fc1e5031134f6238834e9a572b5c2b58d2a96330dbc1ac4ae184b204ba56bcae10e5a1cac367829d05722c646938ad69a770fa41a84d39833a044a31bc0c70181160631b85809a6f079c0c24d3583da04ba59ec37306b12ce6063809095cb01cc02d4ae18e5a1cac2dc8ae10da2150429c84c895c316ec14e85510e561cbc122868f15c2349c59e8b3895c31544395872f0d1e2b945704d3384c604b2698c1b107b234be063802e9a5b0f4c1a14ae58ca22b9259ec651167934ae58f8651164534a6205835c9a4f079c0c44d2588da0d0a691c40b077134861388d1f8ae61a3a68ec13102e9) (ReplayFast.packedGroup 6 0xd027b1c139026e15447b0c2f903353d7e0a981b7027215440cb4f5d8212041c7ae49f5818e27d27aec15700293d6e08481031eb307fc02b4f57879a0d0a43cc36f00391fce0848103020e21e43f9804510993d5616e85e109e2376227ac5f10be60b7427a86f69ea7114430b82310c993d462ba83689e9f115c3264f4d88b6191a7a5c51b01e53d262b5870b0d193d1e1e983b49e8b0bf428a80f48ce70d6c339812c9e8701cc21d80391e830b7c06c4f3f8c4e01543144681851e3a4c35886811ae53cf63418e929e7717141124d7d853235f279cc4e50e9e35143b486eb01a20a9c0d942818502199c3514225844a18e279bc519060a1a2438e4f358b7a066c0cb82d3046a077a350c3e70d4112c625884a50d213cce25880b28b133ccc30785530b121844326460f8baa183c3254f338bbe163c6c84f3187ea0d32797c19705f60662796c5630c7e18aa795c03d007208d403f4e4b80a2392c0504d738b5a35ca763c16104d604ea194c3291d8d38261948e089bf30ca46fc47d986521f624a6c3291299367e1948d9e8a970ca42a5433986520ce2794c64d0c8e08c40ddc1bb032d19e633c860c9e4f0f34792c405078d3c8e789896c9e4302dc46c4f1f82ae04ea78ec4290795369628682f71b493c6e28682f70f0d241e4708955016a270a480c885120e02e44804f1980e6005a78bc0d11b761cd43ab4f15834e043a47ac8f512fa025442a4f13939e02d44784f1188e20d2a787c16304253c3639987849e17250449580971091252e35b894a9e130fa41e34f07802a165400b4f058dca1e1a781c1bf023d3c0633687069dff19ac3834efd8f560bd43f587069df7055c00d4ef9822a075a77bc14502553bd612881109a4307141fd4b278b56154a591c19d021d2c7e2d8855286530ca458f4ac388523b9a194c6510ca62c9c1948b231a422b0a779c14502593bc60f6812a9ddf16c40e281969ddb1d3c3c1493390de02544994eeb82ae04e2774c66302253b9e2d783ed078d3b9632e81108e0315742a946a18b5e0f1a07ec22908960b3c27280fd0fbe1eec37586ed0c7218f43508701063d3b8e31287209dc3153c2a8839306d6128c2cf4edf8462192a76ec215042e08b409d4edb86de168a76cc05f00b23b5e11780809dab090408e4e4d83c23932769c3af0a6e1232768c40b07693b3e09f811c94fb147421b4a7b94fa29ec19c4ea78e9e1dfa11bc55902da0e5c753811f06d208dc7424ecd8ac6154a731c19d1cc53b2e11981da9d9303d402f4ec785b208ac19c4ec58ada0da2761c6d50d9e13ac74a4a2d945a28a419c4a97952e2a4c19c4ec1895602ca75fc2370c953ac62b48eb09d7b0de41ac4ebb8dca13643c34eb980f20ffa75bc259048d3ad622883689d67146c2464eb182b204e23bcc7790e113abe148817a9d5b11646f74eab886a0da4327862a9d5311b46964ea78ab205b41cb85a29d4b0dbc23c836a9d470e846c24ea183c20622728ce51067d3a7e0f08e128843108473e4e9d84b2397274dc6d30d9e0c141d54e998daa1b3416b86fa9d2f13541a14e9585ba1bea749c28f0d593a462068dcb9b960d62747c1e1025d3a3601c822b05be075a745c557071a0d32728c36f1ca13a261b7834c9d0f322c0f28bd69d0b11443254e838c6a16120aec15d02713a061c7834e9cff0a1c3c34e7d87120da273dc567071a0da273cc143021d39de0f481849cdf159c7374e758ebe0c7a739c40501ba017a738c1e5025d39be1c6836a9cdb0a6425186ac9cd7155c2a94e6984920a741234e6783ca0612732c37906b5398e09f811e9cc3096409f813a9cbf10341da4e5d814a027a72dc45900fd396638886268f931f243a786e89caf15bc0fc8153027139561e9833e9ca7069c7274e519bce0da2727c14b021d393612c813c9c9711e4202836c9c93083409c4e4785c21bea722c13d1c8707840c24e4183c204f271fc13f003538f61b7840506d138ee230834a9c23018c0164e0f830a382e09f81e10271381616981da9c071eac3f54e0183560f642e84de7880a0ed26e5c3b506de36e61e6834c9b6f0e3c00b4dab87b20ed26c5c40d06b9209e31c87e58bea1e8a3ccc4fd0f311f6616c8e048faf03f46c547cd8892383a3e2c603104d1f0e39287d68e7f03fc39f47c18e4a36da3dfc4991bcd1ee624c8e108f5f1c9470147ad8e4e36e23c4c0fd1b951cbe3978daa8d4f1c9c35346a58e4e1a92068c0fd01a1034e07e80d28e0f1c8c38347098e461c22381c7230e051c16391870480d7040403546a38e4e1a8a373c7250dcd01c6080807080db0404036463d8e5218f2056c0ff015902a607f80a8814f03fc05340ab81fe02aa374c7250dd11bb639286ec8dd71c9437546398e5218e23bdc7890ef51db63c4876c8f1b1eb43c6475f8f5a1d7a3cbc7b90f2d1e3e3dc878e8f4b1f343d2479b8f9a1e6a3c5c7cd0f151e9e3ec87a68eef1f643bb47a98fca1ea23cfc7e50f3d195e3e286568f531efc32b47a78f82195a3d2c7c30cad14c63d785308f471ea429847858f4e14c23c1c7a50a611cb63d18530863f1e1418f472b8f060c7a075c0fb01d503b607d80ec80df040403740ef81f603ba1d5c72b075513c639684f09bdf04247054de1820e37ba6cdc2d31b3536ee0808de09b331ca46dd4d93894e3662398c4551b250206084808080ff)) (q (ReplayFast.packedGroup 6 0x2dc46a42a18d6614ec19386b50e3e17ec38e866b0a860cbc37c8109020603e42a48335020e1b7c6c890850542250c41589cf10ea27344e58725059e0a1c24e822908961f3c39c862f1c6a03940708b359b76031c05442a18212040c07c82a1054a213c05a896b12da204c59a8968a10b042407c8105020e234c47888ef1006210447682a1054a2cd63928287093a08a42258e350f9f1f4c3de86a30db218e236fc6b30a760c9c35a871d0cd61c7c2a1832f0df2040c0828579210a0a8415286df0f9e22e647780b512d51f3e427866b021203e40828727050e127435287c70f9e1f4c3b985f51c6a2cd47869089016a142c28380e31006239447582650442189434488b8a11317ec08481031026373411089690c2a246259ac5fb0212040c59a80b51026373422289690c26255a59ac5fb021204144018dcd088a23b430988e48dbf150c19786b30df2040c082908711e21b6c36f8b34a10f02d4272896c909f040c0828107109e02d44204f0d8e4e0a1c24e8f0d0d4942162fd8109020603e40828107128620ac4e788d310ea273439284e5050e127435287cf0fa217d46e689cb0c26271428584450f55420e2a483350b32364235ac103020a1ad4450508180de1cd439546b58a860cbc35986f920fe41f435a4e75812609ec73a80eea0ff040c08286bf0d723c8a83ec103020a1adc790cf211291370e0848105065e0cd46e1507b951e286c1ec8a9a8b2709c42b7870b0d1e04ec14c856f04e21c2c3478d4d09461ac42d985930aa541e61f48f0907923f9c4a6834ca0ef02241a15075896a0f2a839c3090c4208642b98720a0e308ac0ef506f89da3d02836c51f01ea0c84191830305fa41ae12b8246a0d30ab40cc5067834a043a7e5d0571f9541960ff8138a0c707a43044497892e199435150618a3603d282fc5bd078d0a5614a86b0a0bb0f9c1e4505b8b6e081c0cd50599b663824762505786d6113c1b650558b5a1b52829c3c9089a0f2a7aac1d10aba34ac1fa85f31eaa17da828c38f06d5413e10181f3067141361f483c49d3316e474c504b8b76066c36a8203040e1c82824c551078e188c0cd50478d4214441e450458aca39aa821c567071a155c2d150418a92150c1fc9022a07f084c02b4db58362043a4dfc2711d3526ee3858db492cf15bc100862a92cb0424083801690fb040c08389bb12ca024c43e487f8206041c4df8967012621fa81ec5490a8639ac2a98555080540ee084810300b140e642b809511f140de5038379161940d60848107002940ce0848103040e10bc02e50318212040c817c42900b140b61b78016a057295c3298a52a0532a8c3298a9ea04f1b6454f50258212041401b50238212041401c502193ee050c5354b0b9616194c583501f959a0dd44ff501d8212040c02b501b8e921e0280cc2cf0dd1405e09d85470a7615cc2ba8490a02b0d040438110a0270424083813f000600744f85011810a0d02807c37f06e62802806c2af0d9d402e146813a9f7f114c7df429196ba2d9c1b98b6085130a44144813aa01311b4803c37f068140161cb8368a007005400d845d1bdd077655d826314e507660ec832d03b940062aa8ecc9fff0cc41958289024204742ae81da9ffb006c00a84a108ba152a7fdc41316793736114844b0c75124e143849d01563734037448f892614d42474ff980860bcc0774ff7879e0f443c24ff5851608b4098817a9fe70a1c3514e1787d2385a7f8c4a7093e0daa7f7c6950d1e121c3584fed8a6614fc21e41cf839e072419c41c7838e073419c4305860a1464344872089e30b742784feb8b5e1c027f4c5750412015c181813c9fcf10a41e34fe586be37e41a684ef1bad3f8e1b6862b0c5a16cc79b4eb59f223ad43264fe18c9e3ad46c84fdf8aea3d441b684a1075d3f761188f531f223d42724c56f1c913f6e2b985529fb316d421783c69faf15a409d4fd589f203627e9c4510c8d3f4609d830105120ca27e7c1bf03313f3637a86fb0a6613ac39086d49f970ebc1b540f78616148407b4fc983fa0ce27e0c1bf1f813f1e0e0855d0be53f162ac8fc38aca35da7e0c19703323cbc7cc4fbf845e015403e4fbd837e07042014fbb8b7a3ee618482ff033512a625684a91bad3d862de83011ec13dfe1848f7e9f3b157c2de8f970246047c0cc82d11f393ede16b81989f6b16f47d5cfab078d3ece3138fb18c623ebe1188d909f5b143c2a584a1093e375a6fccdf90a2e375c24f854a9f57157c6ec83c9069a129c28884e7089e152a7d4c5bd078e353c7d3c36906da38262878e089f4b18d42e74fa3838215742fb4f99837e3c0c7c98f9902453e860f081969f3706640cb811f02463e5c1688f9a9f330b447cc4f9f8b6e065a7cec5bd1ed2065c7cdc2fb1f3308b419c4f9782460a4408f4f9582d204827c9c1bf1e060a440914f9188b619327c7c1571f113e362b7820d02793e2e277854a9f13047c16c81208803056408f43fd880214fc1fe4f878d1e1a5425186b09f0b147438f4f8386ea0cfa7c0c2990b2605f27bfc51d1dc53df60ff85b70ade3dbe7b78dea9ef7066c16981969ef307c411d81389eef058c09c4e09894238227bac28f0d610ac615881989ee70f941c5854a9ee315d40cd8f6f8272065c17c828b1ecd3db620883b89ed7147c29086309ed316f40cc4f6784660b4c19c4f6588da) (ReplayFast.packedGroup 6 0x263400f81de91e309946bc89e70a1223c26bcc1031286041417b82f1114219fc4db49e7820a0994469810312860cbc2a182cf12d71bec78948f1820e21d408288d3021220ac2a380f9063e23bc6be89c091df1d343a0849b0dc51426084882b044e08a44bf9083139509960348109020603e4082884f04ca02d416088130a1214942968495093612744b1895112d61b7433e88a10ec61f1c71a8227045223fc37389688f8f151c08182831afa23fa3b1c54706661fb43a5c7070cd61ab233ec547066619f435646dd8206041417382ed12621ad633f88a08a13040c13280b50212204c160884f00d20ccc07c8105065e142447f8003044e0a0c35a88a10f8e25a4394844b092e0b9c498867f12d615f436e8dcf00e2020c39e89270ec2370414246dd8506089c0018103020a0cbc19a801f0042031c48080ad03be1d2c08587630509125e141822700060c7c24b87410db91f1e0848103102603e42a483350c96184c307895700ba246422289d305d2279c84046b5909e0a0c0848103016a204c1138003058203e42a483350e460bb424b8e35063e031c3f6874100e2149c225870912d217ec32545098206099405a81091026213c03480f9020a0cbc2a186b50a120c4413d8287126225ac8418969089619fc450879d0cd61a0c4b185050e0e1fac3d586fb210d1e762a38e928cff151c33f8e928a13099405a810300d2041428482e905ce0bb448c8931114204c43cd896d0ee6186c3ce87c38a760c9c369871c8f3b040c335867f12d619643e147738a760cd419387728f370cbc2a186fa8ee71c7c10987058b761b4a307c549066a1854325450984ca02d435a81090206204c03480f9020a0cbc2a48543066a1c1411182210452240448c89690c1e192c37385fb0c2e18544a8895711421b5422485090df21c248438e028e0b099405a86b50212040c40982c1109e151c07c8781063e1d243a086e312a21c146be896a8e0b099405a8103109e042440980f90d6a0b043c08749063e1d0437189510dce25a471b87751c6a1f8419785430df6099416080b500d2040c082832f066a421c4b687af0dd2199c2e28927120204540eb82a982fe0aa2373c549066a166c6c846e3800a1124370c0ad0dbb031c03846b582061ca43938969210625aa2a0c5b90aa50996082832f0a86099437d88f0892f000c113901b015911be00083ac84cb040c082889905d60424401884f0a921b5c161826511de0a1c24e846f0da2125c2bc85410446088411488b3117e23b430a8ebe8a831274143872501f238d43e986590d4d125e36b8287093a11bc3688725020a0424401853b01f2152419a83271b2223b4114844b1c6a1f4c24b86a51a8619ac2fd8720892f1f8408283350a92364447686d70da201a408185430af6237424b86e70dd6199427088e7120e0d146bc86d2892f041419a85491b2223b42bd88dd0fc21f4c08180690b86241c24b86590dd1125e24e85470a7604142a48543064e1b8c26e8ff311ce19ac1a2872107f20e942138d4a88df1c9408281091006040c44c80690a7603e42a48335064e2cdc237871d1142143424b85791b2223b411486350ef1125e0818105113214343928109100603e424b88ed0452112c71a87870fa61b8c35344978206041444c850d0e4a042440180f90a920cd432585fb0e121f9c3f587ed0e6638d435382210dc622fc3d58617088a2392237c725020a04244018069020603e42a4866b08de15e435287c70fa61f8c71a8223044208a445988bf11da3afc30a85fb0e0a2282237c66b00d22cdc39281050212200c2a3810301f215242a183351b222cc447682290af6170c71a88dd120e1f4c24b846f11cd099636b884f0a8e0ccc13286d10d6201a40828109100612e450a8005000623742ce88a68973042408389650b3a0052242c01d00062852132c6d70a760c9c13287210e3a0a862d986d284cb0b0c3928103020a226417581091006213c03480f90a920cd4335867f118e024c13d8a870e16192c47682291c6e1dcc13240698a7604141978543064e1acc37c86b50e3a0a8433f867d00d215044278485016a3c4c47584b9118d12160818543065e1acc37c896d1262258c04b84848a83040c2a1832f0d661be44a189cf139226dc25cc099090b29fc36c8a8280d31acc29d83270e3a19ac38f8543065e1be408180f9020e12e425e83150dbe3c843928069016e1f3c7858941092a1e143cd848480d31c94081810901f2041444687fb118a2344049827b05e212542428a7f0f3a1504370862f1c6e1cb403480aa862b040c08286dc85431ad42a1832f0d661be4081810505420c5436ec0bb01721aec44f43158d6614ec193871d0cd61c7c084810521120c5436e87cf016e1fec225844511aa184c46646dd8dbe12741438543065e1acc37c8f210e4a12f425c810901f204142a483351e1a1eac2bc87d11b221a8c36e8787107e02dc3fd822911a920fe0848103101608a44a243158a860cbc35986f91e421b7c29d83270e3e17ec38e866b107e0c52844c103020a251c05b88d69e43040c0828f20907f042408287cf016e0bcc3fd88bb0896185446a47cf8212040c405844b088a2514309893c8dbf040c0828107107e02dc424431586260c4418a84bd0972040c07c81050a920cd424e8f0d0f5615e43e887bb1b221a8c36c8639128a))) (q (q (ReplayFast.packedGroup 6 0xccc2a483350d3a186430f8945107e19a431d86e30afa24e447b86e10f1300040be8d51075d1b8631787390dc11e0613284b92112040c082812900d20cbc2a18335097613fc49e869d128a1e043c486190c4a187c3e186f9166e2cc479085c5033615f4480855311ee045c0eb47c982060d7c21389390af62c0a3e1c32f0a861d823c4c53b065e150c19387718e3e1dc458047818252040c13284ff127a1a7441f84fd12821b7c25c9089093a0a1c084880b020a223429d832f0a92150c19385790cd21c8438f866b0d4a1f44477893906be29f43b8c5b90ec31bec36946698af204a441f8103128a099436f84b9211212741438105111a136c084880b00d217ec2b1879b1b9a3c843dd87b3059e1d043a787c90f5e199433385c30b8a24fc490893b0cd2240234ec549066a184c32544b9890a040c0948265020a1a743b084b909fa14044a0867d114112160818129065e150c39284848ec3040c094810504ca1b7c03485470666126424a849b127e250449c867d11421d6c3588509107e040c4a2867d0d3a0424405853b0a920cd419381070af2167447b8003050601c439e87410ec21eec0a7863b024a17ec2ff85fd121e24f4109835f086e16f436a801514291d6e08181091016041444685490a86007c0118de5127514262a483350a111a7608181091016152419a844b0892251449c85098b2e364225cc26502060414094888d09b6042440586df01f2152419a87ab0f0614c43ef87651a8a1ce431784b9128a3644841859711ee24e411382830dc512e61328103020a04a444684db0212202c36f80690a8e0ccc19785490a8618cc11484b90df61ac43568f210af215943d785c30b8a24ec4808509127e19a4490827f1baa1b8c00f8de5127119a6081810910160ccc1978669003e01c40018257022a23da334c32f0a92150c19a81df0806156408a83450b451426081810910160414446832f066a021433487891242007c0ef810b022a23dc001828302a112e60818105111a0cbc2a19019090b1bec4a44129865e150c37d869d0212041413280b70ff6121446a844b0452040c28488a10e4604a428186df00d203e479086d109b22cdc59f8635166212e48448287093a1e1c3d586e50fa21a9a25cc109020a1fec25c8a15000a000c464859d11451a76084810504ca02dc3fd848511aa112c11481030a12228439181290a061b7c0348547066603e419785430bf61c243f487eb0bea18ec2bc869b0df23c8426c87ab093a1ac4844469b8b661b52242c103020a142445087230252042413280b70ff6140c36f80690a920cd4083864b1b2217ec2bc879b0e123c8436887e70fd61fb426c8b370e661a6c84490830b2e1214451469b821204143fd80f9050e127435387ab0dca111471a88cd0442185c45d4509825204240828265016e1fec28180690a8e0ccc08180f90a920cd428488d50c96183c309879b1176233402e87c31e4208840218445149e295c392870b14aa1ab452990890d361a7478245098252041413280b70dbe01a42a383330a121e043ad90890cfe23140498a870e161ab23adc5fb0212041405b87fb1176010c22582290e52140c36f80f9093a1f0c3d5872d0ee21eec3ad81ef0c763fe42be809302591e0613280b7020a04a429d832f0a860c9c3c045098252099405b853b020a0cbc2a183270a121e06390871f0cd62344844878104ca1b7c24e82870212041405b87fb089608a439481290a0603e41978543066a3c343c3857d11461bec79086d3116e0b242dd8ef9118123460848105016e1fec22582290e52140c36f80f9065e150c33f867d118a2344049827b14fe125437d8a831d763c82284c109020a02dc3fd844b0e52140c36f80f90bf6189446680450f861424844867f0cfa23144688093092a371a284c49d0a111f0e082832f0a861e0626c86fb11b1142608481050ff6112c11487290a8e03e42a487ab0e5a14c43dd83370e7218ec20c806f0af215ec1a98001075a2322094c109020a099405b87fb0dbe01a4081831305ee039407082f305e2228445d88c50c1e19fc46a90890896124c00188a30f3604c409487731592186c38587c284cb040c0828265128623c44e5850905ee0bcc450860f13311426082826511a6040c4a18549066a23c44e5864b0f363c4c16784e50bf6041c43a8509139a12741438781021220ac03480f912d6228428687090fd61fb43d58e35088a08844e28617133125ae2a483350c9604244158103128603e4307861313322714110850b088a1e1a3e4c7c90d4d23c6083826510ea14244e68781020a234c084882b0206250c07c832f0a861cfc4b540e981d2112c1148787063e032c06787410e9a36ec06f80a881d308a4074473f8452127414382cf0e7e03a607480e701c60c7c3a0874d16691cfe16784e5089608a424e82870f0e14c407280e10e7236ec063873e8a131e04132810710ea041446981091056040c4a180690a8e0ccc07c832f0a861424141827b12fe26dc841867f1396228422586fb0d5a35f4789866b1382139424d8da48f0309940818943020a0cbc2a1872512d514261328d7913ce14240838875020a234c084882b0206250c0348547066603e41978543066a0c7c3bf87810e8223bc3a78761138223c44bf80030df61ac478985790b2e13943d781511396042c22585c500e2) (ReplayFast.packedGroup 6 0x10140848103090a183c02e8a3b0f362054023891c8253017409444858a860cbc08183578df625c2140c40500d21b5c1328a9d0da616e41408a8e84cb1b5c15040fd80d2040c08281090a920cd444688990fee03f444d864b0f36227c35d8aa30da2183c309826481fb040c0828899111a01a454d80fd153a1e6c44f86bb0b862a8c36985b9151e0a161da84050503104481d8a3a84ff078402b40fd820a040c07e879b113d0996443805d112604a60238a3a81fb040c0828899111a01a436b86bb05422a8a034c5470666042408180f9020a0cbc2a1810700d2099407e80bb017220ec3fb812911361ca4114844b050a09fc2fd828111421a6c17686f90e12227c3f487e309b217d4396863b093a15e4358889c850309fc2fd8285020a099407e80bb0212040c05c87f70252226c225872901f20cbc2a184b9050237343dd83570f550a0613280fd017602e425c827f050a041408481030fee04a444d844b04521ca4083883b00d2151c19980f9065e150c19a8579090a19ac38586f9166e227c26c82c30b8a1e143d589010e661ac444e82870afa0a0418f888311120b9c08a888b04e205d2242c579090a041408185470a760ccc1978543064e1c7435785b3113a15ec2be888f1106142432c835789b20d5a32cc4b90bf6041408481030fee112c114872901f20cbc2a187a30e6a17d4038863906ae3cec2e1802e8a13151c1998549066a1e2224cc74f0dd51216082810902061fdc2a383330ac615b42b7856b0c42187c357888700ba224c44e804714aa290c5268a3f0af615f4339427f89321544142810504ca03f405d8109020602e43fb81291136112c1148729020e20ec034854706660cbc2a186fb04fe227c36988a109b20b0c59b8b3f05da18d42428b31093a1594356889c89330a14082826501fa02ec084810301721fdc094889b089608a43948107107601a419785490a861bec44f84d9058609fc45086d105da2cdc59f85c30bfa18d444888931662121424c849b093a2254447889d068a16441fc83bd0aa512160818107020a20ec2a380f90e5a1e1c3f1827b050e1c1c445889d0cd63a4a13fc10504ca03f405d8103017209fc4448543065e1bec44f82c309b20a1408487f70252226c22582290e52041c41d80690a7603e42a48335064e1c7c25c86d30f061e8c2dc85bb0e9e1cd437585c30b8a224448083ff03ae007c08a80710006220a13fc0fd0206099405d80b9020a150c19786fb113e0b0c26c828502121fdc094889b089608a43948107107614ec07c832704fe1214390866b09721e143c3873305ce0a04445867f113912e60828103020e20ec24a849d112e19f444e448584ca03f405d8103020a02e42a1832f0df6227c03486d10cc22d02142c265020a040c29d832f0a860c9c28084bb11421dc4082826501fa02e405d8103065e150c14282c306af1bec44f428581fa099405d80b90206041428088a109fe224c312888705d218642fd8107107613f444b867d113a0a1c08487f70252226c225822900d203e46a1857b111e0d7c3e1835715fd04a613280fd017202ec08181050a920cd432581290a0213fc4508613112504a613280fd017602e42428129020604142a483350c9636443cd889f05861364392857902121fdc083883b00d2151c19980f90f561e143ef87650f161ba4142888f000a0e1c19d84b9113a420c356801d142a1c2c36844b9820604142a385430cca11dc44a4285820604142a483351b221e6c44f857902121fdc083883b06660cbc28486e7113a220c3338003044e0a146e08888890b040c08381051076126c24e888f0a122272094c0fd0206099405d80b9020a152419a864b0f36227c16187250bf604243fb8107107601a407c8527088a1124449888f0d3a185c28488a1110e22741768221050e1de207ec26500d2042408180f9020a0cbc2a48543066a1b7c094888d1016121425c9089050e03f4293844b088a251449e864b0d3a185c37d85fb1142243c79082f504420b3c3bc40fd84ca1b7c25c9089093a0a1c2428103020a04a444684db0212202c03480f90a920cd432c88a10a021eac29887eb0e7218bc07e864b0bf61c2418986e30dc224e400186e711ed03f613286df0972422424e80f902060414094888d09b6121432c88a10a021eac3ef87d10fd60a1c034832f0a8619a407e85fb0d361c2438186f9061e1a643748f208cd319b435240fd82060424094880b04ca1b7c082888d0972422424e848509b603e432c88a10a0225143d58069065e150c37d8103020a228479086d101fa18d459f465984ca1b7c25c9089093a0a1c2428103020a04a444684db0a7603e41978543064e1e043d587d10cd21c8433586a30df619647904669890a099436f84b92112127408181050252223426d80f90f0214c431787390f561f4414381091016152419a87e7127a19a46c8860f0af21e6c48786a71e42088402386650dc601b449f875b127119a608181290fce24f42fd848504ca1b7c25c9089093a041444684db01f21e04298862f0e721cb419b87ab0f760a1c084880b0a8e0ccc2a48335128a20fc334863b0dc61b842be8939000223dc0be83af075a157c1a9856d0832011c487861b0aa51f9e2fd848504ca1b7c25c9089093a040c0828129111a136c07c87810a6218bc39c87ab0f760a1c084880b0a8e)) (q (ReplayFast.packedGroup 6 0xb1c084882b0d76263411180c9020e21d41ab80f9015214b4294849d1be219643ac8d79063d02a6034832f0a8606d44e786f70b5a042441586bb131a0084111810710ea0d5c2a38103020a15243e689c1015214ac27184df1b9e241c4e3800100060d144bf858d075d02a6084882b020e21d435d898d0f9a270401082230192040c4a183570a8e03e46f885f90eaa1d64001874912fe02a46be80e10cb21c9c18f41b58dd2196433289c70cce26b40838875050e1724084882b0d762634010822301920d5c03485c10a8e0ccc197854304ae11dc0858345036a2704477876a8dd3042441586bb131a088c06989cb0e4a0324083887506ae151c19980f90d6235e4397859712fe270414188ef063d1726084882b0d76263411180d31396008408388750a8e0ccc08289c3007e172432c86b10e5e165c809897e8b93042441584470d76263401082230a8e0ccc19785430cce19944d689c704ae11dc085833b0b911aee084882b0a8e0ccc19780cd0d360c5c113822912fe272c39786590cce36a44d64317819a1a6c27281091056040c4a180690b8214ec2a480d3139617944e1844700460c5c39a878f00da0f740208043008a0ec44cc89c50c2e10f218bc109105601a4066869b01a6272c2f289c30192041c43a85470a861d5c6f982c7810a11c44e340d389ca1c9406481091056041c43a810312860d5c03485c10a8e0ccc07c81050e7e112c32c86b11af215e46cc87bb0f7a17d43a08e350d7609ec4bf86111afa19fc4e088a1093614343d140cd81920424415810710ea01a42f185ed1396270c01184e3019a1d5c0698085138e150c2a38470819b0424415844b045201a42e0853b0a921cd43c785f51b760f7431c804108220ec42fd843d138903261ab8069062e0c6416580cd058e0324167898d135a273c2f189cb0dd20424415844b020e21d403485c10a8e01c46e78741093a1eec32c863d0af20a52374c98d00d217644d681091056041c43a8333066a0004001800512fe270408a858d02f91b9e114844b1a811b0e08281091006234c1ab8069044608a445985e30d451b0622587e51b311a8e081810511da02d44b44009820604141ab853b064e1c74450854706661abc42780690212041c31f85990b2e007436086a30006002441846c18206041445380b511fd1aee001828300e2033471a46a3942a284c37f8a0e8d3b16ac6aa465986ae19644e6469b86ae040c0828f228cdb0bb4383419583820652334c0b5118519660818105117118461ab8103020a26dc49580b71189183e1d280168bcf01a42d686d30daa14ec19385c30ae617162b787208b8716b42f344c38b5a4002242c5631cd50d5e199832f066a0c9c54b42aba0021ac2150c5ab20010a162178d4a84ff0ccc1978271048e1c0412b4265866a0c9c108856f042d06062a48335064e18443268569042504a6114863881fb08a4225882681db127473f40eb8b5e0fb41e440d1833a00da034c12900d20f34811406981a201a45518543065e1be40c08069020a2a6c2a381090a86041c54f86d9100a1fd452c8471010a20e2068c0d10b721f0a068c0d100d20edc54740d1830201a40688109020a1fec08387f10a8e150c52c808508e220a2068c0fd0d6604a400f818100d20414084810705d6034414287ee81a303f428186b30252007c0c0806901d603b426d82c101a2130c3cf875081db0bac28186b304ca09fc0848105065e150c07640eb83020a8413280ea81db13640764265821204141978543058603b637d880481d70a8407e850301fa0bac359806901d61d743bb82aa81d70604034810501fa151c29d810901da03ac2848095153a099440042a181fa0bac3598129003e01a4142c4db05821cdc06842658d361c2c2464129830201a40948a8b1536042419785490a860cd450d81db035609941ff907b103509960828069030204a419a832f03b62a6c5458a1b0356042440c881d04ca1acc3fc82c109b603f428182eb076209fe26187a10ef60aaa132c109065e150c37c8aa30d76207a0c0c10500d22a6c0948a8b021206040ce81ab006e286a0c0c069025203f4545826503020612132ca8b1476010c0c241818212040c13f41298a8601a419786fb153e1c143298aa281fb150c19786fb01fa0d5c1608265025201a454d82a1153a1b4c2dc85bb151e2a2c0c084850b860a12284c4110769121629d810902060cbc2a4833512da205448584db03b6007c78b8041082210f44ae4181858204240818335064e17140c081ab12da205448e84db1e2e010410b42a1854209921abc32f0a861bec13282a101fa040c4a184db0212202c1ab8265025201a454d85490a862a743e185b90d862a3c4a482cf0b8624ec1da83ff0822007c78b435784ca1e6c368428185021aec35c896e8503252c4a1426580d22a8c54d9027020601a45518543065e1be44b686c1129104a6034810302120cbc2a48543066a099437c8aa30502192c1ab896d1292205435f89750c1e184c32c812912390d5e13280691546409c54d4281928a25a435d897084cb12141408103065e150c284826506ae196608186130f362572284c485050201a454e86fd0c09121614080690daa16e45478109020a0ed41e6803920f50a0603481030a920cd419384050502121434d86d50c962a742dd89730c06246c81d8216890b) (q (ReplayFast.packedGroup 6 0x1a6c16187250206226417581071082151c19980f90e820c7c14381818d5a1962077c0ed0da2040c0828357019203a4004889901be2a1a076c10502060d5c34d80c909c2241c00488990212200c29d832701da23940778043117e18943b985e70e3d03be004810501da239434d80c909ba239c081835709c2241c29188d305861c9405a889905d6041c4208109100603e473a88c70cfe1964143872b063e1cd43af806f01de0004002809511ba23ac1af8d9281db0414004869b01921374473810306ae1384483852311a60b0c39280b511320bac08388410212200c07c80451cea231c33f8659050e1cac39a879700de01b40008005003e23743988d9307620d4c20b40e98d36040c08280091132042440188d306ae14ec19386b3054e1ae436d80a91142239438f804514a62b7c103805c8193041400488d30d360b0c39280b502062264175810710820424401835701f2032435c88a101522394022850b1cea03b4463867f0cb102a6359853b064e040c08283570d36002446986b911421c74335871f0bf601a42a383330152186415590848193041400488d305861c94081889905d6041c420835700d217042a3833301f21bac3ea87e10fc638d413d8287118e196433f88a10a1a1d2a05ac1050012234c081889905d6041c420810910060d5c03485c10a8e03e4297852b088e112c22289070d4623942f285e10d3622dc05486eb0fc238d4141827b050e229c46386590b323dd2054c3570a76040c08283270d661ae4035c8a10c261c7a004c35700d2170408481030152213c05a8813019203a40048311054a0ba436e8659093a060434d90870f5e1f6c3ee87e10e921cd40da80ad0dc202ac06384451c2601aa0dac357015202d408181091026213c06480e900120c4403485c1054a0604843869b0f5e1f7c47789510fba17d4174891905ce24c4000800311fe3fd42bc859b1b321a8a0c0c3570152213c05a80c901d2002436e8659093a040c08282ed11420ba448c82e712620a8c0848813058201a42e0853b01f215240c086a3089606d448085ed0bd2255401184e3058e1eec3a087910f5601b41ee840f00820ec44ab862508790b1e08481031026112c29d8335064e18f4094857d0bf623fc140c71f0e4204c43438d77042506d6225802103661dac3b487410f6601c431e8001000615e47fa88fe8303040c08488130a7604142a48335064e17842ee86150bc6255401f864d0e3e1c8401185651aee2882074c10902060d5c05480b5102601a408287290e4a1a8c4b685e10bc6255401f802313c90326084810306ae02a405a881300d214ec082832704460884114890112321a8c2ea85e30192034e30a86d30e3d0326084810306ae02a405a881304521a8c0348105044624042f289550046178c34d85df0baa088448c86d1050228dc71681810aa500260818357015202d4160884f01f2041419785430012149424a849d0936258c32c89510cfa1f1c4508e350ec61acc37b907e8013040c1ab80a9016a213c03485c1020a032413d82871262196433f88a1019e1a6c84386d120fe1ebc3ef87d50fc6002428289630d061e72004c10902060d5c05480b5102603e43d5844b0e0e1a8c3358008819f01a419785430197415437b40c98212040c1ab80a9016a204c160884f00d217042a380f9020a15243958e350efe0c7c3c785f50fc235143a688ef12a2033c24b80c901a61e1c84384e30196137c48380ad12be178400083450d460ebc2bc86e681a70d5c05480b5020623fc4a8810910260b0403485c10a920cd429180d30c721a8c2cd864d01d21a6c37582810c2618544e9895681d304240818357015202d4409884f00d2170408285e30bc224044aa80211be240441ef40d38a4601040818357015202d4084881300d2170429d81050a920c9c2fd841512ae10f421f83b10b5e0d7c1b089630a0a228438f86d30b86255401183dc819303e405482c10efe033c71a87e10e5617d439a810902060d5c05a881300d2170429d8105064e032403685230042008c48089070bda179434d86a30dd604a435982810bf61c7a067c10902060d5c05480b510260b0403485c1020a111c22589070d4617842f2869b1202008479c40c98e561e1c39a80cf00d902a60838875036a196424e872701a60324084882b0206250c1ab806901f20cbc2a180a913961cfc114844b01d2273c07280e105e60bc437b8493133218442d68001000600144bf89c10b1a3fd2054c10312860d5c034853b020a152419a832701520bdc17988a113321854326871f019b1c842b28d728153041c43a81b50cb2127439380d301520324084882b00d2170407c81050a920cd416385790c9a033471a83170fc226340108a33007e178434d84e50dd903360838875036a196424e872701520324084882b0206250c1ab80690b8203e40828223044226344cc80cd0bca185434d89c31142139437684470a1a3bb2163c7270b821f0435389cf0fa6178c71a8223131906d606980a901920424415810710ea0d5c03485c10a8e0ccc07c8d7913da1ac42bc86e713961cbc2cb897f003a000c50840d3820e21d4143865904f61844141897f063601a42a38333065e150c397868113961bdc069869a8153041c43a80690a8e0cbc2a181b5139e1bdc054827b050e184434086588153150c08388750a8e) (ReplayFast.packedGroup 6 0x111c06580a90c2a1932053c0090206041444684db0212202c03283570dbe0a1c24e872700d2170407c80a7114214040648939019e039c06584470896111449d8945127a17942f08f5312023c8448782cb0dd60bd475340cb86ae002408181051142039c280888d09b6019436f849d0e4e01a42e080f9065e150c3d587df0f5e032c79040e7865e150c35986f720f9033e0818109101603e42bc859b019d032600284490dc214c2053c0090206041444684db0212202c03283570dbe0a1c24e872700d2170407c80a7019215e405480cf8d822512054c53b064e02a2064c103020a2234084880b0a8e03e42a483350192251432680b50bf61f3c30a893d0e5a14c448783370e7218bc370804708321b8c0008353075a24e2064c5c10a760ccc07c8335064e112c07e85310bf61b84390871f000216b40bd817d0ae61c02053c10306ae002436f806500d2170429d83270a4e12ec27f84fd127a250405380b5128a0324390871f16021a142d680ef0da503260818105111a04244058287093a151c2a485fb0f9204a43dd87bd11de1b842378938816b152419a86130c99029e08185270b8214ec1938579014e18f44a280a98c7e162c6b9871e814f15e408184bd020a223426d86df050e12742e0853b065e150c19387b30f6a1d3c39987af0d4a3c8433586f709861c82032c00906ae01a42e085470666042408180f9020a041c03280b709b602e44058849128e02a46be86b10e5e24e42bc80a7128a20fc24d87291b321eec47787ab04f6140435a8610815300241ab8065016e040c05c88f706ae002403280b9020e040c05b88490212202c0018227128e01a42e085470666041435686b10aca029c0548071003e008401189011276176c81e40a98206042440583330a8e1ac40538579020e212400182270a861cf43a087490f161eec3dc863d127e25142cb8939093636fa053c44b089225142cb893880cb00241ab80690b82151c1998109020a02d4358806501521b7c3fd80a70192112c22488d50b2e2322064c109020a1fec4518003044e032403740a7821204143fd88a30006089c1418103111a0ccc2a386b10af2170407c832f01be039406788d50e52366437387bb0f7a1d343b380a702a2042c12682571181033e08481070b2e00744fb40c9821204143fd88a30006089c081888d0a060ccc2a386b10af203e42a181070e7a1d0439c878b0f7618f446a8597003a23244f1849b070e14c419d84d508ee233a054c3330a8e00243588579015219ac1ab80690212040c082832f020e02ec3fb883b0192220c14182270006033c44d85970c7e00744478a0f1422126c22480e70eca05440a7810b021a01bc39e8749015a094412b8888821b04940818105066a0c9c02081ed0432221a073c1050212040c3fb8449020e20ec24d853b0a921d043c6806f070a01041a98413087e224a067c103020e04141ab8009017620ec08487f70006089c14180690b8203e4394844b1b321ec43dd87bd0fc61d043b3807102a2033c25c88a10d7e19b2067c74d05061eac05684d709aa2ce4086802e80cb0d5c00480b50666151c358857900d217040328d7d01ce042408180f9020a1b7c3fd888d11aa232428187290896366424d80050f761e343d580cf070d039e199854700121ac42bc835700d21704084810301f2041408380bb0fee20ec44d888f0e52112c6cc849b000a1eec2fa878d070e03243d180cf89ae3a5a064c00906ae040c082850109fa228433e8896816b040c082908901762272054c54706661ab2032c54706660414032872f11ad019600483570a8e0ccc081810501761cbc44e400986ae151c1998109020a00244698803016a089c11488a70d460194397865880cb01a400480b506ae04144698109100608a43518065044622cc2ef85d5044e229c11088bf0636040c44c810710820ccc193849d015202ac0498095118e23ac09882750d16154a054c009016a1b0c34d81050212200c11188b300d20d5c46982290d46179447084e1088e0c6418e81031132170407c87470e921d3c3c286eb0a1602a4472406781be039c6e280aa80cb04140848803044e229c11088bf044622cc08388410666152419a8001000a019c03288dd0b3605f40bd864d03a2083450b40b580d2041400480c9016a010408188990212200c02188bf008a239406781818a76152419a83270c4a41cc38f843d01df170c2d683c8816b03241978543016a1acc37b40b5820e041400488410192042440180b50006229c00288dd000201a42a383330a920cd407485ad0b1a03b61d6817b02fa15d438040e9865e150c37b40b58a8e0ccc0748181020a04240048803016a040c44c81071082151c29d8493012a123447540e9820a04240048803016a01bc39d87e30e82234c081889905d6041c42083570cd603a432c84930126025407188c711d61c1c34488a081d30324082800911a6040c44c82eb00d203e407480ef063e0afc45985d90bd203b406740ef820a0024469835700d2040c394872313de1a8c45085ad0bba03b633d855281d3041c0828009108209ec463867f019d032605a81050012234c1ab810311320bac08488030d36032429184e109ba241c47380e901da228436880ef054a01bc39d81b50fc63bfa152c107020a21040848803000a237419f834515e106d6082800911a6))))) (q (q (q (ReplayFast.packedGroup 6 0x111c22588911136174c069406780d2019439383570012011405c80bb0206041c082883b093a01bc187806b11420b9c44582e9110e032405a876d05460c4c08487f70b8214ec07c8335064e019c3d185f50156224406589010bc617a444d80fd015217ec1408882819700940d940ab80ce170408181050bc2175c2f680ab113503260818105065e150c26c84d7113e224406486210b861bda064c53b064e1c7c39086870b8502ae082810902061fdc19a8327015218e444185fb02620664109406f820604141ab806b1142019400480450172041c05d883b050e127408487f70e4e01a42e085470a7603e42a4832700de1ef40558901057e088c05a852b09b2135c26a889f112222542f0889b0dce18e42bc857b0bf6223c38f8721068a170c2b883a4816b1f842e0810301f2041429886eb00ce227a055c1050212040c3fb80f9015614c4223844b1122179444d40ab82060414055406f80ca0d5c00480450172040c0838105017620ec14381090fee1c9c03480f9014e240403780ab89b2135c44f85ed112101be1ab81050206002402280bb01f2019439380b902121fdc083883b050e029c480806b1142127403485c10a760ccc19a832700de227c03387a30bea17642f185e9113608a407e86c101521e1c2fd857911060af43908889022a154c2b98174814f0afc1118e3480df01941ab8009008a02e40818107020a02ec41d8287093a04243fb872700d2170407c82c30dd638d43ef822904461eac44d8901088e1794448406b80ca0d5c00480450172040c0838105017620ec143849d02121fdc39380690b8203e435f850105da01ac44f84d905861bac3ef87e10f5638d4223844b0446224444d85e5120101ae02282ed0012140435f806506ae02e40818107020a02ec41d828702121fdc39380690b82151c07c854900d6135c26a8891112a17842f6889b120208a415f86e71c6a15e42bd87ed111e1c2438383450bfa19bc1d2889306be225a035c06906ae002402280b90176019c17685010d7e01940818107020a20ec24e872701f21cb43f18f0080cf041408481030fee111c22588910bc2226a022c06506ae002436f8287093a1c9c034810901f204140538503016e1fec03588d50452112c02288ad00ce032c26c84d71e4217b44654067820a00241ab80a7016e011445681090ff601ac46a850300ca1b7c24e872700d217042a3833301f2152419a80010006001445188c900ce3c842ec85ed1196135c360857901d9019e0048357014e02dc08286df02121fec00188a300020114456806b11aa112c114850300ca0a1c24e872700d2170419980f9066a13643608531016a15e471a817d059204544604045821204140048357014e02dc3fd86df00d2019c26c84d709aa3c8446588cf0bae011400180ab1145011603483570012019c26c8f21014e02dc08284d71196175c19785430dee135446781090ff601ac46a80650b8201bc0208043008a22ec46681810da902ae08288cb02121fec00280ab0b1a2322037c109020a1fec22582290a8e150c03787410f7636642bd8477068a2322055c109020a1fec2a38549000200146b888c880cf0424082800906ae029c05b87fb00d6235422582290a06019436f8287093a1c9c03485c10a8e0ccc07c832f0a92150c19a80cd01fa1b0429888a30bf615e42bd8739119202ac79086f70b5a019c00080ec80cf019c03740b580ca0d5c00486df093a042408280a7016e1fec03588d508961c9c28180f90a621ce403485c10d8215e414380cd114608a407282f305e201bc45d861100023fd2055c065093a03e400485030e4e1eac3ef828706ae01a42e0853b0206041419382cd0dd63c6c359871f114101ae084810500120d5c05380b70ff6140c03286df050e127439380690b8214ec08180f9064e033c03588a3015614c43d187ab0e721e3c3ef80e1115a088c06488cb0bc202d479088b70d661adc3c388a105e61c7c30a88ba81c3033c08285c106660cbc2f18f210f5a36a446040c9821204143fd85470a92088c012807107be0004002833b1192166c1d740b5819e170408285e50bc222dc3758f20815700241ab80a7016e041403588a302121fec03286df050e1c9c0348103088e111422488cb119a23242f2859b115a02d411188a105ee039c064406b80d20d5c00480b7019e042408287fb0a06019436f8287093a1c9c29d810301f20c9c0668447088a232c46685e11e4202ac35986b700d502ae05b810502121fec07c86df0a06033c06684471196178479085e5116e000c11385c101921bac07087db0e9202aa067c10509b2135c79085e11195033600182270197019c298873900dd032608481050ff6170407c852b088e232c2f285e1116e3c8471a87e10dd5029e032835700121b7c14380690a8e042408181050a86202c44680a711ee000c06488a10196039c223844b127625142f285e112021b441658021146e1efc1fa8477127d032608180a711ee0424405806500120d5c034853b064e0324223844b0f9e24ec4a2871f0ba6178436940c98dbe040c084880b0006089c082888d09b60a1c24e87270b8214ec07c832f0a860c9c37087e10f7a14c425e84ff0f5e24f479086f70152251405a8613019902a62be8d98814f040c084880b06ae01a40828549066a029c41f82230442240448785e51276) (ReplayFast.packedGroup 6 0x31bc2a78c790ca631f40b78c730bb231b478483e9080a0f242628f431d7a2d3a340cd5318d1176619d85d882df31e4600854f0aae31b4236816f1eae0f1a33dc2b91a92080c0cc80f5006601620b7cc790aae31b4637865118f62ab4202842f20da0d641b78375169e01cc78c80570032043414b850302c605bc13783390386084a2ecc56106e63b9c20283588ba70eec2628f4289b309c409e444780e62b9402c8307860e03d20e9cbbd03a62f5c2ab855b0d062fac0888113028a111c5e285e30ba5074e0e98be108320d041a1837309b2187a2e3c2711c8916861b9810f13aa171c2c243e38a9a08042d0833784ce04f20e9c54d066e174c14481d307c6095c33d85608ba715345f886530ca22fd45f982711b02164c123813b027a0ae41168216866f2ef42a7833704862fc4329865117ea2fcc2e98bd71e12156c06785d91d861444385843e8ba710642e94337977a0cdc2ab8bc50d062fac0a28110866f2ef42398bd708321a048128bf117c21a0c3298651092e262c5fa8bf317d60cdc2aa84468d072fc41288bb08d0306745de8bf10cfb36bc5d8467b87d20b6c16c803c8cdb080409e403581b200d4336467381b200c4336c4ed079119a605780b3095e00620e1c54f038641a219bc54f05723524123833703720c0410c46678a6614f42454659806e00ec27b80d8837306e40cc4539867214e431ec5470915142e1a0834306de0f342858f508c730fdc2a541d381d60fb40e944518446058c09c813b02a21142317c44b0a96106c1e3462787a6394230fcbed07a62f9230cc44d07f1185e15682d9033118561e583c70a1e13a42654613884a112a308c0371cb600f22fec397003517e60d381128beb069c72245e788561c722f1c54f0a9a090c144819905b2095a0e9cda7051200f40e982568bbb0b641688f6887c70a2412b8241065a0b6c16c813b007a00dc0b183e300fd17662a783c90da60fac74a45d7849234e47b445d38492153c0898343033a0f341e485c99b4e00f22e1c1990b8636841fc803c8b8706646d0803d08b200da2d0c54f0a9a143410081f5027a066c17c833888970f8c225459986ea0d6a2cbc1630275162e1f183c708a600e47a0803a8b130be42c440b7816e162c44480b9124d162e05d8668816f23044d680b71241162617d8d668af714fc7f68fde85af16a401e82d71fa914be17d813c8a5b1c2c366452b82be04ea294c9ab123e025443245278a2a03ca291c523124a024c43345238132025c423445186be148c1af85a708a2185c325452586121c7a291c2310b4d14361008f7a8397074c0e5833882c3153c2a680fd032e04e409e81611ec23d9a285cf530b51141676f85a68a071534349868f094a1464245450182c6006a27fc427079641641e344fd85321ac2271c22f043113860f38ef689bf050c00844dd854e349a26dc1e7179513662aa8bea89a32b8412344cf89ce13bc1e444c38a26189a25ec37306b512e60ce8fa0893b10141114475872e0daa239c4750a7a11ca24bc3730681111e2238bca892b0a740f0819a8927096434a446f86ea0d02069c1c301a5112e1f5854a88933da40e183390a72150c2658008888f069c5f644459c120f2a20ccbb108da2fc220bcee70ac1103e2028ee68803069c6d743df879a0f221eec0911b5e0e1e062819d00790e161e6834586de0cfa19bc54f03ea066c7b48247040a070c19b431f8a9e1c2c15c86cf1ed238b418f433784d20ce20fac1b903ea065a18fc6d509d6391a18ec0ff1ce90c6e39486c08633040437343178ae23fba18ac2310b110c4e07d8da4846f159c11b40e98aba03a2053c101014d09fe2b9827e862315b47f1430f8abe3f9217bc2fb1f310bd61c48f7285e73dc46b342ed89361f32070c56301c1033e22680ce85d70a2c7ff42cd87ce411a165c1fd1ec50b260f88f5e832b16c40ca4129889604a20bcc5af20b905de0bc833102ed0b1e2db8966858716cc4dd42bf8b563cb215ec28d01650ac67be8f8c8557159476342a58ab2100214dc1ab03090a1e1848ee2850716f41e440a98aba02a2034c2ff00d10a0618190608447159c80241b58aba34aa0d9c57506d506062568d7c82a3128c79e414f8ab63cc2086c29b1e6503f62de819a81df157c1a640ed8ce6161a074c1c10245039e09d813d02aa054c7e440e5852e02ca070c63f0b41034e2dd82b0819f14fc2a2844f1e210336156904e8197134429984ce8193120c1ad40b586560cb468e40ab84560842054c1d1023d01be5f18bf708162f9a035c5510a9a0f841a6844f078d01a636585130e3d019e37d8d730ded019629d83270aca158c39040458ae61a4a004c53b0206041419380690b820d5c0048045017202ec03588a100de019c291852709fe224c032889f05861bac3ee85f501521c7c2d686d28153041408481030fee17ec309812911350196081810506ae01ac4508009008a02ec05c806900de019c27f889309fa225c05484bb0a4e148c032810710760a1c08487f70e4e170407c80e90b5a170c2a988910bd2240401f8025144a0f747b4879314420a8c05340a98a760c9c30f86850e4101be19785430d661bdc18a4067820604141ab806b1142019400480450172041c05d883b093a04243fb872700d2170429d80f9064e01bc18782e705d2222c44380c900ce227c37587df0f56)) (q (ReplayFast.packedGroup 6 0x19ce2ad8c7480db1ce40364345868a005a30cc3c7006a114c03f8f2b065a19ca01ac03b00720b7c01a42259b8640920e9c07307921b7c7a140b583a605bc05a82250aae31bc6068b6119c207cc66d45d382960442203c3cd0d3508966378c0d186a2d846708cbd01b302942e940b581b202d41a3416f83a60364361834702de08946208bfb16963bd4360814b0dfd08960b786e10a9e186437c84090816101c11285570ab61a0c60b8c1102960de477285868d071a9c67e872519f636bc655819d0d0508963818c1714c229946048375067e0d041e983d108c6304c3d585550f7630440a58e4f044a1612381c7031992332c77a813f0286392464547038e5a1a9c39946198dc22d245b6861908162dac77a813f1c922d440a28b670aaa155c5b48ea916b91b866778c0f0dc22d8a0b7cc711802307c63c816f169e02942058c770d8231b42ab8c7306f2004409f81491c92319a1a3c4470a6614dc29a8f430d0a0d1c1d2855507f11a1603986848d87101406c854f016a05bc30c87030df2310460e8bfb1dea36bc711814b033a311461d81fb0aaa1cb436146f98df219ec60485571d7a304237cc54f0d4e1be42ab855b19fa315c3928cab1c4636bc3978d008df31a9c37c87338aaa33f43608cc48df302942b086f918ba174c62846f98af2153c711872d19961b0c37c87319b5e1cbe0ce81fa8e5b0dd41a08e550e4f11b4682470399de303c370cc370d8233042ab86a719d11b061ba8f648c33153c5a48b6d16c62d347118daf16e206740fd8b57034e0ed45b483cd0ab60f742368b5c83f70ae40cc416f83f62d3a05ad06d01b205bc2ad80b483f70d641ba837918da155c63941f382963bd20b7c07300ae05bc30c844d03e6155c1a38f1900320a5c11681750166083429a843683e707ec2b0416f80e6015c0f98207019e05bc21b8f430a6a0d1c342cf1901cb039400c40b58aaa036403980570d0a17ac1fb8659006e0cac16d8da1048e02d4237468580e610ec7a1853d0a7e150c0b783a5041e3c6400c8297039507ee03980570c3211341fc853d02de13dc0fd803703ae0cac0598f068c3301cc746843a83e701cc02b820702de18647a1416f8a6614fc21b40d98a9e05bc06c8c0d186a07cc78483cb197a1afc5b080a519c2174e128846d011d11be334801483e703640f98ca302de153c2378cbd0aae156c1f48cdb19ba0f2438185d31ca62d82237cce1181a11b4237819d034e33742aa83ed19b610ec8038b6088df36bc60644498caa338a0f9c42f083e07cc06c86c1082f33943298ce081b305bc06c846f0a9e0f2c35f83c7079a3b9c7848417089230243618cca889311247c18b4888933494224446f82de036423784050d0a156c2aa80eb181230bc6658cc50ca60d643538ccf0ba60a42342c16f01b211bc2a7868518263014604855707d21c0c60883c90ba6394c5a4468582de0364202842f0e5a1c9c237854f0d861a142b083c90e06174c37087251dea36bc0a5872b834e2da2392c40119f11c0e1e4842d083e1c0a370cc2719561b842e986a716ad1b8632987248d87155c6638401193d17660d38dde88df1014237855501d61b0c2e985d906b20dd45b346c388de03ac2aa842d080a1b8403986c30da2194c6208cfd0d4e2db2237c42f080a1cb42378c13180a2fec0d38d3706ba300c24186a3183111be202842f0e5a1c9c2a7846f07920f3469247279882387c393446f885e1cac20285d308de194470f8c4088df1cb4202872708de19ec5b447278e4e3442237c46d080211bc5ab472d9a1630546818401195d1cae21787250caa1c9436585030ca61c9e6828cb1034e1a8c69b8c988e4b32d46848d130802306a361cb710cf70dd41ac40d982de153c06c86c31e120f2c1e3867b07d6132c28a8e2f00be016464581e100e62d74384c14302551c1e32a8ccc8d87107c21781f3085a153c36086c30af21a142b083c90e07132c370853d099e01cc1d6834a8d87107c21781f30d82036437c86550d851bfe61d8557185d1b0e06c841f085e07cc36086f90a9e1bfc34286c307911bfe2ab865319951be666785571a0103662a7854d01b20f2c1e3867b07d6185426585150a2601640198199048a1a5437346ed828a052c5a846e38dc63402373c6e70dd319543288d128dcf140c68a46e38caa33fa370c3bb09961b7e27680388dbb01840398b6706ea1b6e052800c81b3107c21781f3067615842bc80d883e7153c2aa83ed038a38b479482d681b30364836833b0ac219540f946d18ca6305a0f9c6b3085a153c36183c9079a194c58d844b03e611267c18b6c83e701cc1d180570032080c0f98171019a1122365c6531a151b0e359842f085a153c2a683bb0996199c276803900aa066c12280690d2a140e3298d1081b3140c2aa83ed01d6340426280d88a0741b420286c11a26194428146c18a9e034c15c8d490332015401a8039077635aa281cd131a2a2c9460d846d06b211bc1b78b711e3201cc086850300ae09a40e1904e8d7f01cc223851500b11aee11783388cf70f1c33d83ca8d7309c4715457f8b9e15fc08746b784e21a4a35ac54f0a9a1c2c7d882c28d4f0de4352c14b1b611a8e2a685c68d370674345c06100751a161f483ed0ac10f7612883dc81b3034c6a480d900aa00e220bc54f1e12105a33dc4c70cf51a0e103819682df) (ReplayFast.packedGroup 6 0x32b43bb8c048f071f6c3d787df00560fac2ad87b90e8e1e0c12887770e661f8664a86e117d91e0e0b087db0f5e1f7c01583eb0ab61ee43a3810b0f82300c11286530f051f3679a805720da016a1f5c02b0f5e1f6c3ef8c9f18123144128873317ae1d1c3e6402b8f5e1f6c3ef854f0a9a332c2ad8c5d196234140d88c1700561d1c241810f1932344409f83ea8fbf1f7c2ad85570f9233e40d88daf18211f7e3e48cc50aaa30243bb8cc68fb71ebc0b087da8fbb147c07a47db8f9e2e1c5c78ba1170209443998b7d0dc22e340a28ef48fab101470d47d38362044a3e8ccab0aae327a3e7cb9b0aae2e4a3e6c6e119151f26665855719f91f1e1b7801a8f5f05842a787550f5e194c3ac8ba5171e07ec5c087c3833a36ba3d7c1611742305c62e80c70f5e33f23e0c7b518091efe67e85551a091ef60b08ba08eb3153c3a687590aaa315c3b88c108eb31ee43ac877188da1e423accc1307b606c419f8771005a043c1b787588f7331643bb8bfc8f6b2ec43708c028f632fc464c86e119611ebe2aa8d0507b606c401747ad896a41c417087048f431c2c36a479d828a419a015c0c706ba10141e583c7096a0f3431b802f017e00ac14e819d01ba037c030819900b22f4230bc1e120e204bc30b8eb68f3706ac6974797834a36ba3c8c25116711e2e1ed83428eef06c46d7477381aa0b5416f81988e77153c2a6873a844b153c2a682248e7708046b181968b17383c83344e387b62752112c2010a1a065c09c823303bd05860b0855f09c6153c784840507d2156c112858b0e7600d4030804d01be307c5fd840118791cee01a87911881162e62e8c4917fa100462c422582c2157c271854f1e1210141f4858b044a00d43c88c26844b05842af855709c6162c2a78f0907d20f24288804106a6033c21f873b0ee610142ad822507c61e2c3a386530ca21dda3c5c0350f22307a3b9ccab18e6304461d82510e651cee658877318f21b763a38cfc8b1705842ab854f1e120fa41e485110abe138c0208353019e10fc2ad822518ae312462683e30e8e312a1f5c2710275058636e81610a9e153464f8ccb0e7615742ac86530ca2333c666878b053a0abc12282430312061c0f0819d027a0fac08e865919163a1c2c582391a4e3644664870b1e7d1e2e2ae8cc70ab233142a7854d0f1604641208ec302761bf43858c8b199218d40f386068f172bac123825904de09c41348c8b038e3b3c096473b8dba058464f8c2f18a2302466583530a9e02d463680df04a2044c0d38cc707da1cec7734789894e12ac78c46dd8f161e242ac87550a9e33f45f58c1108da30ec1a183cd0dba00d23c9c3731ec91e2e27187898f1615640b087890a9e1d342a78c1108da0d0c61d8c57079a037c1e3873b806a101439d478b82c21e242a7878b0e9a153c3c7846d06860f341e383dd006a101460f8c490f23018406f804c8f1f15346008c110aaa304c0d3878d9cce043c0c28e0b18051e2e634876d18091e262a68cb10eaa33f42ac855518f234140d387859cce043c0c28e0b19311dee35f83ca87bf153c06180bd096a0f7c83b40d181a2012a3bcc3cb0ecf07843aec4051c251d463a68cfc8e67153c3b180df080a044c1e5819d096a066414e80c286ab104c0b4c1ed1c25034603080c501a105860b08ccb02d2153c0df81fb063f194c667416982c231b46658c0904a234e40b08c5106a6153c0cb819907d6078405a8da1006e018402580df185d05860b481610ab2153c0df83eb063e065c0f08fcf1e5e15346d0879501ce090c3708073023a04fc0958c93180640245a8431f8ab233f41b9854f1f9e06fc6d08703007907d60f08d4918f905a62a781f502c206fc7e79025032e3cbc1f58207055a090c6d08339023a05a4308416182c20c7c2a78c4909c630043a88c1f08da037c1a18733079a0d543b3431f98f215643aa8cfc82c30c7c08583530eba15840b7816102160d4c0b7854f0ca61dec3c1846d04a236bc39787788f0730545fd8c1b08261e0674f8d488ef7194c2a78bfd0e6231820b0cd0b1636317462084131c2607840f6816119311dc61a18f8308da2d223aec55507da3b9c2ebc1c51c5a3bbc7a982d6863f11cc08584e300821dc43ae846d04a2194c3288779063e352415c8c5f188608142eb80df01e2248a3bccc61188a1d443b183550e651dde64d831f19391d7608584e30082153c62e8c410ee61d4406f836f06ea2db43ae81e1032e066c0ce829d048a3574089810f017a049c044892e8ee72c6c1f18c988ee3305c5318bfb17fa0f8c06f8c030ea20dbc1ba8b490eba07846a4865318351db6236876b86861da61e683dc8ecf1cec01a47658c6a418a3b1c54f022612e4709475f879a27523aec12b0eb7012c3acc13f00c200623abc1a71c1e043a3aac3730ea3153c3a7c33f079a3c941ac474d86e60d6479389d48e97104c1ae4749834e399a1f5c3eb079213b401e44e386a602d2073c1bf204a0914156865901ce138a3a3c1450a9e1d0608784b91ded1cfe0f08e248d871b0c1e5473d84721a0a39dc06100991bfe20286fe8e6f01cc00a47338a9e0d0c793835c8e5b09c478f4703879a0cfa13dc249022102b604e80a104f602b237fc0511c9a028237cc54f0a9a3eca370cf5b0dbf153c2a681ff1ede38aa361d05b040e1a6e7a2805e8d0704e409e828b02f9))) (q (q (ReplayFast.packedGroup 6 0x15746638ae915da042c3de8c0908e60dc45eb86510ca6333466787e71992164c645800d00da2d741a387e507fa0f640638b3911be198406b84f913b501b61bc80a502920042006c40702de157c08587bd005633042ae8cc70ca6333c2a7865f001a0f6470085d10e5e327a006c16f0abe101c604810b0f7a119c235837117ae2ba45768559198a157466387e5068e2d74052837906b6196c23f8011001a1604298814d00d90d1e0b7855f0ab215740158353068d0dc60b7855f080e31445768559198a1574663802b06e233021a3c34708c61a1422783a488c714f42a283f91e85101e0b785590aba042c2038c130f8e1e4c67c4407880e06bc203846307a605bc0858d250eb1118e20383d302de15644ea8c10880f05bc2ac802b181e33bc3c98ce8835b0524095416f82de06b460087c718ea19cc2368555092e31ca0b7c1ad02de2fec61e855b0aaa31046178793187505be0d6854d080e0fac231816f0ab615546628ef5027e0514645813b04e20f5e3288ccc82df06b420383d708c60fac2a68cc718b2155c0b78ef5027e051464a813b04e211a63288d0688c7304c2ad8c08880f0f5c0d68353080e118c1b9833f07aa0d641a0840d08da1fba231c7bf08da10242aa8c570f220d0c3b48b9a881311b462c879106861da45ce440787ae06b41a98c130aaa30444ea837307aa0d642318b8087af06b401583d719d6303c2ad8cef0f2633021ebc02b09bd06b60d68c1f035a0d4c2a783d7080e300423487bd081202d43f283d9018e194c63e802f033a06ac0fd8c688813101c1eb81ad08122abc1b84469881206bc1eb4409835a30041eb8c730eb2155c7548c6c880f06b462443d7835a00ac63843778c923d3411e823b003106be1e989d4835b00ac1a981ad035e30dc5fd8c4106ee02d43bb8b8286ef0944206811303620d641da8b8306de0f3471d83dc835f06b42ab833b0b820d4c2a7837707ae05bc0d78d31080e02d45d087b90ca636bc5c7872f1749101e20680df06e20ed40268a2b080e2b5a0d7ca65035a305c2e0833b0aae0ddc1eb816f06a60dc405a8b8107b206c42e88661022505be1a987df19fa30443e782510e4a05bc0d78caa87af0ddc0d685570b8200ac1a98cef19d2303c12885f9194a0f5c05a87d317310f5e01587630e8e104c3f5437797fa317412885f9189a153c0898653033a07ec6304371881a037c30b8d8b06b20ed4026847f08f60ddc1bc83d707b2040411080710e7214c20d6c1ad185e31041b883d31a4a2fea1b8c02b186d06b62e081ad06e210242b085790fa210046044463881a05ba204c371035a15343e48c9f034e043c0c2813f028a078409c8c8a86e306b41b883d30fe20d0c2368ee9034e30121b8c1ad00561fb46528401181d06b62e083530e621eb42b08579035a1f7c6288c090f9e09440b781af881a1d8a0d6c5c10f5a15842bc873107a606b46928bfc835b0f4c2a78343067e11b423484631dd2197c1b883b51da206740d881af035a172c20481990e5218ec14e87d70f7602f407d87aa8f5b1cc42e087f50f9231443a38c8b0dc21eb45eb47f9881a0ee23fac7310fe30d4c1e98c5d076a305c2068d310fdf02d45d047318fda194c015854f19e61cc460747ed805633ba3f5cced1602089464846738ce631b23f3c40b06ba11fc23d83b9096e18d41ac8d8d0c0a0ddc77e47db879a10ea322c2c30d6a191432747ad8a9e153420680df076a013402883cd00c207840cb819b1ef604f409c823303be0a2c6cf80388eab01cc2374617881a384a293c5271aba03dc36a43e38a9a3de4324422587c6089226fcce90aaa33aa0b0c0a509bd00ae0b0802b0eaa1f9430b854f0f5a15742af8cc703560a6c0f08c09185e3144063802f00520f3403083c9096a02fc06e80df00ae2f5a3d6c54f183e31b4600855b1892031c63a81ab053600bc01481e1079a01841e483c7096a41b405f805701be2ef23aac7ad0fb600ac3aa87eb0ab2155463a87e718011fae639855d19f230443f3c3db1a491eb60158161171215643d646178c2e15642af87e719561d5464f47e78c2e157c3ed802b02c2153c3f387e5181230bc62880c70ef22f5c3708c8b0ca6333c6a482b903f6078408d84d08ef3037c05e829d017e066c25a87788fcf185c2ac855d0fce1d5467c47e78fce0f6c30b85590fb61d543f4c34308da30423f3c6170ab205843d6c7551735185e3ed802b02c2153c6348c010fce31b42ad87ad0fc6194c63e8d490572185c0fd47ad805630042a7816118922e2406387e718da156c60f87db01be194c05e8c7d053a35240fd87ad017d1f9e0b0802b17121f6c2368755068631cc1ed855518e91f965c9855f17111f8e6348c670dc22ef23edc02b0eb21d543de47c798f2157468247bd98f2157c665475998f2156467e475198d21564655402b805605843a887590f7a06943c187df04a2419c09f81450a9a300c72181388f7b2e4c2ad87b9973a10045c047598ea205843ac8b8108da1b041288ef5011e0d045a187af827e028c3e347518ea205845d087df0056419c0a2813f0a9a0fac14d81e1027232623a8c02b0a9e1ef40d287830ea2155468283db182e41dc0174783834a044a1f5cd050ab6332a015c3eb00561e0c3ac8c2f0ab62fec3bb8c3c8f0700ac62043eb805605845c1402b8fb600ac1f5855b0f06) (ReplayFast.packedGroup 6 0x1cb41c8c65119c50af62368494811f15340478733104e0e4415e87f11ca20f341ea846308da102477a83dd0aaa05145cd44638e660af404788270a9a39441ea83cd0fe20e445d88c131702155460881451c5204440ce86630876401c5a442bd8722023c40f82bd0ee21f040d28c030d460b5e3288c18857b1b7c2318391057a300c6448b8d080232542aa8c930d4a2d4469283cd0f8610ea15ec6df08c60e4404788270a9a0af45c08b8f145211b43ab8b9d0aaa2e6c3528b430ca2194c5d18ba504e21a8c09d813d033a057c0ad82090a161bc419c42bd8dbe023c41383910a9a0af43ab863904a211b44188343079a102416b882b0f6319445b742d78aaa119c085854d05ad18e62a6808f104e0af43ab86df0722304c2aa8c110c720f343eb8b490f0b401c0a58663022118e62a68733011e394441343f187e218e215ec6df08c60e4404788270a9a2b4c6028785195a155465586a516ae01cc15e8fe91a4a04ec1e6815f039610ea3c2c733011e1fc441346df903e0e4404788031761118e1c8808f104e042c3da825108da118c59c86df0dc22e3441c882b16a11b7e2a78bc514922df417985e303fa07c40e1865306722fd4133858b8572091a231ca93176e1b7c6254391811e1ccc413854d0f0a0e445f887f119621efc60b86a5028a38a47289067033a0f345d0843b16d90e46399808f104e0ec419d854d17e220a464c87b10f7e305c35283910b162e821c8c39116da01cc15e87d70bd60fdc01b8da31b42091a1c8c54d16d2118c15e83911c8920a63c28c990a9a1d5c65847858e66023c413854d0f0a1d1c31387be904f042c00680b518a630345cb877119c11e362368b388e67023c1ef87330fd61e34236879110061d8c432480388da1e443b58b7c8b87153c2a68199032e170c156853d0a7e19640398055075e0da23c6c733011e1fba3c2c17f0f611cce04783df001a20fa1efc00d18a6209c5db408f903e037c1ef878d0e66094423687911b5e3bd41a18341011e067409f836f014602943c788028e6721041ef8733103e037c2a68cb10c260f545d0878f033a1e123c6c3df0e66207c06f88410a9a301430983d517021e3c0ce878c8f1f0f3441443df903e0f7c3c7825108da1e4477a83430682023c09f83cd06de028c05283dd1007006c5a1478f8e66207c420810b0a9e303c6028a630f1e13fc60a81e91c263bdc202834718050f7e60b880307be33ba400c1a703090f7e40f88410a9e15341ef81451002049c709840510170da41c283c69007305c677881f01be21042a6884f07bf207c06f88410a9a044412483df053a091c12c809b01423a9480a4733903e037c420854d10921ccc3f88803033a36bc0878c13027e15543278c110e8e300a399c849103e1ccc405846d0f2221961a1876917311cce40f8849181e1ccc331849488cb300c6078a6308c9212640f80df1082153442487f110061efc0ce8747021e213e09f864f1931212640f8c17101633ba40fcbfd103e3172423c249048d21060068c53107f3034670800d08da1e441a18769172d20e6085833b00e634941e6803b1e86071429e8561072e1a12418c54d057a391469287db833a1f6a415c0a5011d162e0d2858a905300ec01e8061018a01341d980be904f1d8c62a481f88da09440898343079a02441ee8027170d20762368c0490372b4c65284ff195d0af60398fe9103604c400c8015072a0af240dc07315ca015c21980f48d4b0dfc3524819880a20560f48e1290270dfc6d8480b8a9e1ccc24a80890ef120160f481889007037c2a78199032e0a740f080c31c260ecc309464f827604e412c864e900300342a687bf19c220043138cee90030034670854d0ec62fc406f8e4b03da028423c836d084e342a3fdc4330846152a3dcc48908660db2392c41119bd11963928346872306740d28b9d0d0a01cc21d83910f710dee1bd846506811fd6675876317d900ae5e5802b19491fc61e9861286e30dc462d47ef99de1fb63b18bf08fd7303c3b18bb08fcf146c02c47df89d6132216bc2710d4604ec6b3819d03ee3f740be82d70512091a3ebc54d00e610ec7a18fe9033a150c0e582671c891f4e38783168f9f1224218836c8f771044709460b8dfa182a3dcce39006d13466a4819d03c2044c12484d08f5b0d0c3d5c3cd1e4a384a24ac54f01be0d0c1e683c9078e12d420280c3092a384a3b3c2e10d9d1d8e2a7854d02991cf60f68d8c81cf153c2a681bf1f9e065c79780e681a3037c73381e501a202fa2bfc57f067d1ce60d38e768e63069c714462f8b02172e2e584c7098a18ba392c76705e5114622884748d8710d41068e490d861cf402d46c3886a0834724805b0cbf004c1b4464f83c2392a31dc40500a1184e2a68e508b970f2c30983c88b03121c1ca836a8a6315642a7854d084e13fc26f8369064e0cd4818864f042218aa0a6cfe7085240c40a6402ba06200aa26fc42709fe15247ae8fde88d7109c27f83c70a86152408281090f2a100a233c441041a3e3421a828100bd0d1e1e58347078d101e21786c286e3153c2a6842709fe0dc41b6853b0a8e19ac24643718a9e153421384ff06da152455086b50c290d1e1dd8f511c12357a0b7c48706d505367d383ca80573f9c2148f51088a357a006c16f0abe00342038c2e801b00ac0b7855f080e33046288559198a)) (q (ReplayFast.packedGroup 6 0x1e2c5cb81bf03f6194c672408f801a00ac0478c6e806b1014223402b811e00d4600855d182600ac3f88c0e8057029c01580350676023c600876317621564608855d1826153c2a68c0514c611ac7d480d1182900d6053802b011e153401a8c691892024411287f108da31d41a183410aaa0f341ea836f1712175c1b44091955a153c2a68c7107be3ea427f840502d231da01ac0a7011e153c19d855d0ab200d43e38c59195a11b404883b10a160d0c0df8fcf079a170c01e829d17da031406f80bc8123029c65687f5092a33aa01ac091006a1fc462a403581223174236878b170e1d8c5db8c5d08da15642ae80a70056153c1a183cd078e00d42028061009e07b41b840918fe2029c015808f0a9e15340488cb119de1d643f78b1b09fe3ea468580d1880a1cf2048c33b08e611b406880a7005615640e9846d0a9e15341a183cd07b60d041b7836b200e1944073809104b21f2c097812d03c204fc0cd801b16ad074e5f5876319d1039e2a6846d014e0d041b7836b06d2401c32980e70ec6184c2438cf081cf2f2c15c8bf48123153c1238249023602440cc80c5007a2e3a068c0a70056153c2a6804101be0d041b7836906d6101423c8f4b1c2602840f0812703da23ec4e8881a814f029c068800d18190346053808f1802029c5fe855d1826039c0bf854f0a9a0cec3f88c0f0a621d8c60a8bb103d239dc778861f01be067409f8405009604741e5836906da0f1c30a80611b4e131422a80370805029e047800d014e31bc2ae80a7001a337400680a719c211b469680e70ab2029c006854f067633846698cdb08da0d0c1a0900718a60f341ed8291078e2e5c0e984050c3e2f82053c46901ce153472883d501a2029c047822518ea2e24236855506823124639836f06fe0da41b58b4f080a194430f8c7b177a121c342446981a2039c053808f0a9e31c43e383df08da07941a187ab1891034607380a7011e1fc42a78c7107be0794624829b1c262e24202907501a1029e23480e70a9a39441ea80a70ab215746828cf918b22e742368341200e0dbc5b4865106d20dac6838405090e187c3428bec88d3029c2ae80e70a9a34143fa8c5908da187c71e8340814f039c3f8855908d21fbc58e8c5d03ca34fc73380df1ce238940958e1d0546012c32b8279014d11a607387f10a9a11b41a18341079a0f6c1b78369080a11a40f28e670c3e013c0ce868b170d11a62a6836f06d210141b5854f0ca6194423484870c7210a4309837f19d118e65fa8be516fa29242e5461f83ca384a309c42916c61a145cc44698a9e33fc6788b2109fe1d8c686876517e50b5616a80d488130dac0c08692857b0dfc19f40e7811e102407382bd18ce15743f88c9488cb1be435a851909190af62a684650aba156415e87f119f2304c236900716d21cb4234446588ca0ec4047854f0a9a2ab45de86130fe231d42aa8c730d86187c2369007169e19443298c7b18fa09c43dc813b027a056c0af82091fba0ce415786f1048e1b4c19484c909d216a230fc08f1801184e0478c7889bf19247a6823d02b60062232c54d08ca15743f8861318b20f5406f8b9d0c9e045c3c74465811e15346008c4901be1fc43e3846d06820dbc1b5836908f21bfa20cc78f1739039e015817f0812023c19d854f01ce319c6488c990aba1d8c2988bc5192e07a4601846d0f5a312a073c02b0812023c19d854d01ce0f7c3f5855d0ab21fd43f7847308da11946748be5200e10645b18ced0e5a055c775863519e204ec7ee869904ce1aac4f044658ab215343b18beb200e2d1c396865117e5039e047854f0a9a039c232855909be33a462a8c0f01be11b4803864f02ae2d8a26fc5590aba0cec2a784df0d46101430f8c59102a340a30fc33b0d4610142a7855909be15742a6861f01be18e43b286628d4715642a7854d06da0da41e38347094211547ae83ae8cc7305423690070c9e055c5b5463999f62c340f4875d068d187e2a783711526315c31a8347080a418a232caad18e2312427f8347103231da1efcc710ec62ef2073c08f0a9e1f1c3ac8b1b19de13fc1a38d0b080a1d92015c08f00560f7c0738c670aba32547548c0288c71b644b640e787be023c2a680e718d21d44602846d0ca232cc396900716ad10662ac855d0a9e153472b820d1d55039e1ef802b07621024047833b0a9a1b8423984630fc610642ae85590e760b240738fe10fc2187c5f58bef07fa18d44ec44638a9e1b8404784630aba1cec073846508da142e3f8834307aa2e72232c7f11825118e5568c4905e6078410087bb18ed0f7e0158409057b023c112c7f10f8d00ae20482250056300c6488c89189611b43b18495178900ae19d8473057a15642ae8409011e153c1ef8751194a2b4c0158cad180a31343b184df068e11b406f8caf084a106c31a80f30c8e25821efc5590aba0cec23984090a9e1b8439d80e707c61dcc23184190fc22df43f58beb07be2fbc063863511d1118e2a7840908c611b42328ceb0f162e62232c49518b21e2c5c3446388ca2ff215ec08f180231a43f18c71057a3122112c409011e153c2a687c70eb232c464c82250e762c6c6778d0b1f52118c1794225811e1f1c2e08c9919621d64204854f0a9a2ab463882251f520bcc63b8463880a07846c64409801a323c006808f18de33842ac8cdb0a9a3034236900716c2) (q (ReplayFast.packedGroup 6 0x1156148802b0aa616e42da88db02d20cec2bf8c8904e211543d5457f82d2069c2bf86530b8e32622bfc169052200ac2a985b9034e171c64e429182d21efc14885510ada15d42b885670afe32446788ce9028a34cc61b457f87a615fc40f8827076e12fc4188cab19fe18bc6804831828a1d04414c12d04c632ca413cc3b184e05143b28b2303f5207e0d3881b9a6e38a467d457f87a6326c6498655193a206c64481fb033a15fa40dc3d3034e15fa148c1690056189c40d8c910522069c69b8e291cce33b46748be5086a39e41118b629037189c01582910eae05a240ccd4903c23bda3dfc1690f7e315460e86270ae2159c62f8c571017098c77947bf989615d43df480382862d9a3a0c1450e811fd60f388008fe332bc3f7c5d91a1d1eae13887aa8fd70a9c69f47e18a321c7a3d5c13b1ace04fc11682170ef304442c488468ee7037c05040c381be030a22acd67027610a43dc820906d203d438f902f0d1e004c2ce845489e713cc795445586d23f7c29f85370a9211541a383c50b72132a2fecf5d0fc1170e10085b705e511168188429088a3f9a1efc1bf02450b9e2dd819a82d30f7c0b485510ada15d42b8856719f631cc6498c57182230ec67f802b05ce33a43f88b0d00563f045cd80c70ef21eac5f542e78056170a0b4c3df005605a42fe87ef0ee60b9c3f58bfe8ee71dcc61d42e78fde0b9c2fe816907be30444018c0300560cec75881590fae078408f8327066a150c2a490311492384c10b8fbd080a417a3f7c16918011dce6108a630fad17f60b48bfd05ce05a401585411836200c60a87ef09ba3012173c1690c4e303a086c16d072e04342fe4237897e0eda0b4c2e702d208dc4018c3e85cf05a41ef802b05ce08dc0b4802b0a8230743f78c2709ba3112173cc1f18762064610423782d2189c61b416987be00ac0b482e70ee61fd411b8819011f023c2da8c96846f0f7c17381690ee61fd42e0802b100608dc5b580a50a82316c687880b195e0a9c70e81871a7e07840ce8bef023e10a409f805b00c2002a405c2e70fde1dca401c4270b6a202a3faccfb161a13fa3b9c7730056154c2d9862704491dce3138cec85cf0f7c0b4802b0fea0b9c3f58c5705cf0b9c01585410ee6200c40cc159027609040904803993a194c64c477380560b9c2a08d0111b632ac1538773031207a45f547f587be05a4173802b0fde0dc401585410c911fc61b88caa8fdf00ac46d47eb95261f5c62547bf8c4e3152173c02b05ce189c6748b010fae3242173c02b0c4e0dc4148c29119490686679865519e105a60b487bf034105a6624802b02d2319c0d0855311b616e463486990c3231f20d4cea11acd06863138c70821b04342d24169955e2ab455583df18e6189c63881691f520da41b6822318d20dbc23c8b4f1a6e349c1a08e5d03a606840d482e7054e11b412d87e39c6a195a0b4c405085205a45de47e19f1e3bac0ab883302760484115830105120ce23ebceb102b204847e8811e8f830a2419445c384c60f4c2e183b50c0204ba3dfcaad09fe31da3dacfc1037e4092188c435041a0c447c647ad83fe0bca3d5c5c100560cec21490311fce353c7e083cd09d20cfc201836f0a6e151424683668ee70cec214836906da0dbc250833f06820f341ed846d1fce0f142dc850f099614fc1d786bf1741172e2dc85ca8edb06fc7c9812304860954827819289ff16d427f45cf8da2306a1efc3df0ada15c42c583df0ae2173c373476598861b7e32a8c448b9f0f7c2b885750b9e1b7c01583710ebb326c3a8c65119311cf6621873b8ca2310236fcc1f18f6074c63345cf87be15c42ba86df0b9e1cce659872d8ca232c22e7c6350ae2154415c81fb1f9e067437f83db0b9d1bfe5d1865117411b7e60f8c6918f6319c317c73f1a910f7e1ef802b0aa616d42dc862f0d971b2c687462f87be00ac2a985b90c5e1b9a35ac6551a211a8e62f865518c11a6663d868b8caa31f2327ccb30caa32d2317c3df0056154c2dc88db0c5e193c34585310c9e18d401585530b721a64329861919311a6664e872d04e22dc409d837f027e1612345c02b06e1198e1b78e828c9f00ac2a985b911b6192665a86398ca632c2317cc6918fa31241538d2718ce186613886159ace175e0f08e1c87bf0f7c60786270ae2121e60c8651182d0f7e1ef84870c4e15c42b6858b0c4e15c42ba86350bad184e62e865118bd175e1e9802b0bae194462085c31931175e1e9834308da34422e1c2630b9e398c096458b9a1a1944685453198c2142e3298c5c892b31143298c40890f0f7c1e98c1f090e15442b685750ae231dc6338c7b0c6a195463e81d30b9e1cbc63444878c4e0f7e63883df0ae211aa1efc3df08d733c4234c65119dd0f7e01583df19da356c11243df80560a44652837119221cb41388b6302760dfc09f8e8286e3079c69b819d1ba10a466bb822599e6194c67741d383ce3892073c411102902462b88d76805700340158c3500562fec01580911839029e138858a812300ac053809081a3051477840a7988211b41288b390eda2e0a048c02b17f602440158c1f0aba30f2048c02b188211b401586530ca202440158c4518860d0c0158a770ec6153c2a683cd07b62e0c3178618812334b461b408f957e13fc64b402b8056029c0068ca3011e1574015800d0a9e303466e8ce108da) (ReplayFast.packedGroup 6 0x5ea474c3bf065e0cd4024819d079a0ccc0848103064e01645038a491c2228b2456c53b0a86132a2e2c53b064e3f6c2e2482d8ae2154a1dfc3cd06890126474804903a206741df482180120cbc19382ba877f0efc55f8a491cce2b4a1dfc33b2082042408183bf085e01621dfc10902060cd4193903e84cb2afc5698d271629012619d88e903a241041e68f5d009240c457a8f83140d012602488e903a20cec82083bf04ca00ac2a9404991d20cec0e89041077e01242ba8139022e35fa024c8e90676074482083bf00560122406d00f14160dd457b43bf865e0c9c1df85b905760022024c54911d207440248d61115901262a4833b0a8e3d741d3853b064e358421f80490aa615a42b98721121e20345268a0b15ee104c1ba882c901b152419d8547074e403c31a899b133a180c4eb40498a9214ec21f833b0a8e0e9c084810315f6283c5288375122220b44108049101920b608481031059243e2a4853b087e0cec2a383a7149e283457c8b3306ea104c4cd48e9921e0f34197833503ae0fb42ed85eb0bca23a2487c33b079a15242a183b107f2176c2f58919121d248629d81090206152402b8059041a10da48ec4b5053a002248ccd7f076214ec2a485530ade10dc81d8b150a122922487c5430a920cec1d883fb07f217942f585db038a07440ce83cd0a760c9c48c891d0156243c6ac8438921f0cec2a38549057e18ac2b683a512ca243c48fc187053a002425a83b6923b0424081805912370f346f349198212040c19a83270426015c0ce891b068a246248dcab30a1228f248cc9190a12283c73c8ac6923327cc73c8a3e921f407c19f490b920e2bec2848a42920f397c7688a5091d323a41a2c109020e0d12474c8e91afe280c7c18af291d3280c199833502e60cfc1b7837f06ea2c0c4748af2909315644244901846605ea47fc4a903020e3414a8d9c91f70bfc15d48f7852e3782478c4ef08e123be0aa825311db04842a6813a91d7145c24648e98ace168a473c57304e2239609d822d027923860ad81f70271237e68f88a709460a5237bc5591b790b7616e86f691bb334c67284bf18a523662ae811e8bdf15342a885ee8bd317a437d46bb86021aea27bc23503a9117e2af811e8063116401884f707fd08f622f823c91af06fc0c948d5836e234e0b2811e91a3052469948cf83ce04aa320c5ab0c8213d2294c5670aa5148e2918528919b2edc5f284bf17e9232e2dd86d491933144463cccf097e3302462c5b70ade3de431448c39892230663e84bf18e122fe2b98575091d22ee2de82b31b0522e664e8c4b097e324245bc5b11f4522ce2de81968be315742f848ad8bca3afa453c2710ae61a52451cc8b180611b464c48a19b1e132a44fc48f091a12841b447dd837a09540cc854f024513e602b87dd00b5036e27c80da913b147c02980f2847b08f403e489b8ada10c472c428f9e92356c6a6828f0aae1ac2296c5b30a592266273849f0a1e152a44bd0531b5a0f2a44ac34f069a127c7c5488f87d20d32446cca103da321a445c1e503d2325a444c4790d2912e60a18e79097204aa394c1a51ccd18e606f804a863b0bc418e445b8ada18e218dc10106350c663948318862b116c18a43138e460c4a228c57508a11cbe2d7872e821b159c08640ff8ae603fa35cc5730d7105a62ae81688b0315c42c0466d8ade19b2286c5b70a19221e2dd81fa81c3155407042cd8b5e0b3223ac56708e90ac67ad82b0910701cc00c486780e6110421a805915ca146c18347df8fbe1b3a432c23b1fc11eb67ad87ac8e2b0784173402d884e3b12003c0070059130e2a7854d084e353c82f84e90986132c22b87150df1213e2138db28faf15643eb45978ad2165a424c16d0241211e214836c8d4b1a943a848418b5a3f6a41fc5bb0f691d461ac8751025520e612c81369063098c73848278ae635da40fc1591fad03fe1398209027903ee07d80ff0135206e2d2823b0c95202e25a80ea880f16f420347d78ad21f5a261c3bb0986132a3f8c56511b51f3e13d82468b9303ac1f681d10b9206d23dfc5190e310ebe22e83ae8f5718fc2d14751827e3b6a397c1c51c5a03ac1f686c70bed1b0e0f28bee8d4b18cc30446398d8618fc188457f8a76151c2468fca8a07037c7254455899200220b4c5b102d1004e0e880a9002600ea148c5710f9d05a60e08f9a811f11542b8808f0caa140a047c4550ae2023c2b3857502d21d946808d1510163272047c4550ace15c42ba8169011e0a442bf86510c72098c096814519f918e60b484550aea15c42b3808f0ea215fe64d8cff103232ca285c2191ec2211c0894291811e11542b385750aa205a46108c3b184e1cbc714408f88aa159c2b68169034e206c0b484550aea159c28581a702fe1544148810b0b820cec6258c93011e300c35286350e722d445e284291fce1dec1e58b8d03b213a406b80c70806115c45a450b82d2069c22a85670aea30847148c3a88ab0a4401585530b7216d446d816908aa193c285864f034e1a8c69b87f08a1711540b4850b0caa1d5c64d450b82d20a4401585530b721d5c64e4455852200ac46d84550c720a4401588db0aa616e465a845582d2069c2858ddf02d211540d38e67052200ac2a985b90b6a34dc7148bf91a3210a41118e7916ed142e285845500560a440b481a70aa616e42da8d3718c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94429143a78212243a001c00320620c7615c81288453070446c4003940e04240818f590b760ccc082832f0a920cd419388230ffa0e9c33f8a6d000605ec53d85df06f20524540864d102e22944c2863514fe08a4535879503822864010897684530cd41938333065e19fc0018a7b0212040c7ac881914d9000e08481031eb219fc53689e90b761ff41d38823140e0104199832f0a92150c19a8107208a15942d38fc514de35cc81081731506019c1ba8a7f102e215c47c897b130e1b941fc90330c7a192c00189850a0e08a418e43f994fe29bc2a4854314e60fe41e989808cff1ff44118a070cfe20bc1ba85bb208a2baa417c823206e19fe2dd87fd074e208c503810902063d64199832f0a860cd433f817b0c7a10e415c8887000620bc1df81c10df61b3c3438835801a154a417c103020e40e2001c109020e20bc43b8003130520962f486ce8bbf16ec2a48335040e1c2c7cf8d5b0ad618a42ef8d908cff16ec3fe83a70a8e14ec2d3848b087118f629d863c8b4f1ff42b285bb074e04240818f5906660cbc2a48543066a0ae482d8fc51ae605cc033864b0d9e19fc2d343a78a8e15241d69045074d1ff641187fd057e29da411ca0714e204240818f59157235240f0812b1c4a05240a18afd15ee3f1455446238a760424081854900b2188c02b47fd8212040c3f9c35d0f67101402c46eb879a03ba34fc5b70909188e10384368bcb2a3452e80c7144517562b18d46877f17541df8ac480cb01946e941dd8f8a07722eac14302922ac22bfc8ab107a021c45744e587ce37fa26cc5691cd512660a18110868b0e346c242cf87aa34920ebcb0714be3494573404383ae010c16785730a9e17520ebc1d7059e356c1a241d7866a0c9c29d854903ae10dc81d821700860b3c22ac57309b1075e02182cf0ae6075c19982710276045c08a81590aa6091c1a286c9062d10e60818107087221ac425809910ed10e621c89b9012a24b221cc0970126253a167c53b0a8e010c246834503ae0424082832f066a0b3c2ba8d5f0e0210140ed8039079a0ed40f142cf859e248402142cf83ae010c7ae85470a7615241678575091a357c21e84391a8e0d1221cc55f0ab215fa167ca7703ae010c2a3853b0922152421c8f5d15ea281c53182bf014a1fcc52442bf89062c820f5c87110da19bc43941e39612194458341dd83ca2b72094c53b0a861152021c0430212040c02b885f00b2187431185d481f3025c04c8844808714ec02185430992067400480ab853a061a021c1dd0a76152421c83270156217c0eb8333021204141978335159e2adc5668a410932010c3d98acd081a042408181e303d60cbc19a81db1442157407c882307aa2b2c58c834c81f30afc56c85ab0b82041408487fd13d6151c29d8333020603e419385ed0bca20dc316862b059e13942b5871d0d5e2b8c35988350dd61a7c7534043893210342fd853b020604141978335064e010c449882503b628842e085ab0046254c2f685e512ba18b4315812912b1209608481050f6512662068109020a12643d9c039079a397a24cc109104a041445e85fb0a760cbc19a832703b628842e085ab0046267c2f685e5134a18b431589a102530b3c272856b02521c743d986b30931217e0ee81d70a760ccc0848105065e152419a8327086e084c81d88ff03a2217c5678add156e2b345208a21122207b445e88250046397a42fc1d711fe074429d854903ba10dc81d8335064e084c0ce8109020a217c485890715f62b1c5288a31081a0794489490792160cd41938213021204144888907147e285c0f38913917a008c41249078f8a061247fc32f066a076c084810500720f3429d854903ba10dc81d819d11fe242c56748ff91fe2bec5828e5f14a123fe42f8509120e290a42fcabb1cce29120eec10902060cd419381dd0ce240fa0eec1d7065e0cd442f81db068a07740ce90410abe35b456e8a511cce2b1a42fc1d7068a07740ce810902060cd419387010ada084c56e8ac71cce015c52846718212040c21a8058899b133400441dd833a077419a83270bf6084c084810300ae290469b8a3e83bb0cd40eb8547065e150c0ee8571068a19c4004885f04b217542a785ad0d92076c820868f11fe34f2380c5ad0e0117560eb832f066a1c042a981db0abe41020eec5490bf6075c19a81dd0c9a3afc2b385d50e01217e3e2812f157d19c629d854309910776193853b0bf61c843e28549008210f419a82130a8e0ccc081810704ea077442f8913134e264c0498a850ce21ab44d147c586660cbc19a832712310776199832704ea042408184110f8a2c240ee8996923307a40f68ab69223102c2088a42921f041c00b858d002920ee529846d147120860f28ef683af075c19a832f204607521a2c53b0a86133441041d7809206741e6832f066a075c0ea83f515ce247c5654049879a15242a1833b00923ef40ce83451076281c5568e79157d20ee0ce8109020604140838f59140e2ab45318a4914ee2a4c05280df022641dc41d48e986660cbc19a8327147a2a245358a5b143a037c71046cd9486030c53845eb8a92150c69083f88b8b0ae400443bf8296052455240658a7615242b38563087d012619d832f0a92150c19a804903b607541fd85db0bd617b41df88e907760024199832f066a0c9c15d82430a821b3409080650b8a) (ReplayFast.packedGroup 6 0x1b2426c86b080930cbc19380490b4e0a7415d81d70aa6236c0c8901d10122a4a0ebc049064e0cbc2d382bb1aae15c42b29029064e0cbc15d853b0a86132c0eb41fb800e0ccc0848105065e0cd41938b011bd228b20ebcaf5161a2c5459281dd1602353c2028ebd06b2075c50341dd8816388a0eac56b1b11012600385570a8e0ccc358855b0abe153429d8109065e0c9c08388ad00120a7415d82450d1e1a4c38f848b0ce219b46db84c3157e0124812819d03aa2a243fe8a3c83ab001c2ab8e29165a36bc5334049957e001c2af88e903aa1d1c02441d594361ff450b4049800e155c199855f066a05d419785430ab61bec0828b2d16522cc454c8a0b14ce1b641df80c71151009e1478427091500960d281b115b5007e3588690800f009400f8007004e0fb42d780490ace40f20acc5670a8e14ec19983350d5a12342d28475036605ca024c049004a007c01383ed000e40c40ac8a2f149a00840638a6682b30124012801f004e0fb4003903115d60f3415e81d506de25944f889f313ea0082024c109020e01241b189f88093001c575801f079a0af454c8567004a009c1f685af2079009e57585430a92007c0fd8402800f007c57580490a92150c00390250805001e00f8aeb0092001c2ae8027023d022e052808a804f001c00f831d15d60f3409f802714020af457b81dd02b20fec57e402795d6007c0248547021215240838026800f0c741ab8109020e2aa40038439087e005c199833503ba05f221fc43906ae0c740038aeb003e0f340848107003a280415e81dd15ed10e61ab831d000e151c2a481dd0749001e5758025003e0fb42d783cd0212041c57e843f027e001c55c833f028611da003c025003e0fb42d78afd087e04fc5758a23079a10e456681a5206a2804003833e88ef21e4500443f94460fec21c9067159910e6012801f15d6012429d8109020615247b481971eb2080414e86cd087e41d21fdca771a662ae218ec109020e0c741b1d02d03a90c7657581d506ea281a103c5550b5e376a0eec0250b5e159400f83ed2079075e1b7896483ab2bac381801e80cb090c09140258a92150c00f802507f5009e37b860e804b40942f580428047245c0498860803f007c5754021804e29da00fc023004a0c740eb8a7706ae037c01086230b720f1c19a832f003e07540ed855d0a8229dc06f80410b72151c29d8333021215241938107080a0194709804d00c60d8c0ee843f074a15bc6ad82750872005c40641dd8212041c2138d7f06c2081c0ee87c5003a2d4a1b1c333065e0cd419383630a710c760128623004616e40848103066a0c9c08383c7080a29248188fd915ea0d641b7837506e6281c586801d1e1e015a012c62300460a0c82f8003096a10145248a7706660cbc19a8327004a2a5a0ebc31d06660cbc19a8327145900960618e13053a1c52011c025104600940eb83d5151d0086010802283af00940eb8a5884ff078414e818883af00946928a9e804b188c2e281d7000609fc1ea802507aa29dc081810501be22440638a6284ff29dc52f8a45018e009e06f80bd123a177a012c83b068500860848103020a00944488021101d00960848103020a009c01287f683af010c2e287b30a8e150c23b8109020a297c58381d7018e11b413f87fe8f670f545318d251635171608481050b8a010c01f8a288b8b188c00187b314ee0c7450b80c3096a17123d9c29d02511b962b48d728c47188c40b86e50a46408c53b8109020628dc51284bf0186285c3d98e228dcb205c3728823863a286a40bca930a461b9440b8823046e2c92411c5231615205e1ea8b0a901340ac3feca7716022c943cac4bf0185148e29d832f0a860c9c2d384cb0a451b96578865315dd008e0848103020a240c4428023101119fe2ae869c8c7b0cbc19382bb0b4d188e14e85a68bd316ac6ac45df81be02fa2d3c8ad0011148e14182ba8a0f04fc0f0812a874f08047cf4365834a061218ec1fb20450c562db8d58850f1e541ff427f804a22ba0fdc049204904661b78dd6822f21c404a89bc80cf0424082832f066a156c6f481de805b000c19a83271a9237d46a4802d110e0c5415c8003066a0c9c0338219022e213c09441178a8e14ec1af82c30919019e6bb8d49110e0ae42dd832f0a860804033811704e217a474d4117848e405c08c85e280cf35246bb80670572221c2dd8d5f0a8e14ec199832f0a861ac435b82871049019e6a482b9005a000c2dd832f0a86159c2c6831d022e019c0fd813b040226fa0fdc335064e213c10c402d80060cd4193802d0ace07ec0d983651a920c74213821883f700b42b381178b76150c1978d7700ce156400185470a760cd419382b91a921b3c246870b0d1208642f18246805b16ec2a3853b065e0cd401681b30aea0ae4443848d04fe09c409d83a703be15d47ae8333066a05f42dd8d77022e07ea1d3c3330212041419a879512ca05f2016c003066a0c9c6a482190572002429d8543005a1322103c33302120cd4083801702f5000e0848107000640ec283820706c2005a103c5070a9a0424081800300ae081c2a48335074e19340f0903b080a3d642dd85470666041c81a8623027e05d400b83a50a462c440e083e70be5148e0958ac71b1a2b12283cd77074e000c08481031eb20ccc19a8107002a05d408b8886874f000c2dd83a687f3)) (q (ReplayFast.packedGroup 6 0xed224dc23f1d35011e023812a892315d409d44779ea206cc2268128889735dc626443f86e610fa220c9d5067e10fe1bf8b608873052c2d04047808e003a021c36d20ae010a201c30b0805109e38585b30c510cbe2dc832e865b0c84196821685f31bd41708fb681130be408b40858476166c7c840838106216c042898a81070224041885c8807148407a42df88760b7c01c43fb978a222c64442d185a20bec01343f18a5e045a001c575027204ec6ce845f0602000a1dfc6a10ab605e402e84e4877b39b42d143999a760aec826436380ba0f221abc3e901250d1e1318483013d0d162b185550f550ce6244836c866b084c02f433398da31e42368c00865f13141e44329903a327a193c5751abe415c288802c863b031c2ef430f8a420c2c0afc5bb0b6e1c7a0adc15b02be009a17bc5b30f410bd62268399069907ee28b834d089a0b020c5c1fb0316197c02c42f38b720532001c0030f810bb600186ba8583000c44a42bf8006225a15dc00311310aa600183f0851f000c3eb42878006170a0b4c00302d10996001876c8423000c1a341fb80061fea0f5c0030b95078e001844a83af000c27f41cb8006072a0e7c00320f1033600180cc838f000c0e341a98006073a0c5c0031ff905ce001904e82b3000c704412980060c3a08bc0031ecd04260018fac820f000c17b4105800637e2081c0031f3903e60018fb4815b000c17a409780060bca049c0031f55019e001832880cb000c3ec405d80062532021c0031b5900b6001854a804f000c19c402587c20f1a011c00306ce22641e5402187ce37f2004c5970a020a3476040078a9a0d841a640058ab62c9a001c0251642000c32a86511681000e5498025000629dc0848103005a0afc3f94003804a151c29d80230922000c0038105021237a45248009004e29dc06f85b9000e04140848de907621acc241802106ba0d6c3b9840504ba09841e586a1096a030c00280c703f50016160810302122044083884d000a126c53b832f066a0bb405689050e8a076c3ba82a88013001c0828109000637a40128a3514aa29a406380208007008c57a802514ee0afc29d85430992002414e81e30212040c1ae84051b162924001805d1d422b4a016c02315e9009e0118a8d0bca00845214023800e009c021855f004600b2021c027000e157c011855300860192011c023020e001c0848db7004a151c29d83330a920cd419385750ace15b413a817b0c9a024c0949031091a08640334093800e009c2af8333020e04246db8575066a159c0bd82430241019e08b8066804700942a3853b091a008a021c551065e0c9c0c782bb0a82010a011c259000e009c2af832f064e008c2ba8d67005a024c15d81910aa5024e003855f057215040218064805b14ec2a18009099215042d34023804615b41998107000e04246db8335012605ec04b4023800e009c2af8333020e04246db833504b2024c0bd811f004a14ec2a48543064e1c8432680f90352019c2ff802304260864016818b2062133204bc007004e157c08f85470a86154c1b6809708e2376204bc109020a15242a183bd0bb60a1c0214093800e151c2a184710689009e0838007021236dc01285470a760ccc19a848d004e05cc0ac8097012629da013c0270a76151c012848d020e001c0848db70206152419a8f590aea06cc6af8e6f0d06080421e85bd005a359429141598a76151c2468107000e04246db8333066a0c9c13a817303d6025e04b8557071a056204bc3bf141627ec0a289fc804f14ec2a38025091a041c00381091b6e29dc1998549066a0c9c31e802704ea05cc0eb85b31ada11042b684850ab608446c8862b080a025c0f583bf13f227cc4ff861f13f907ae53b8103020e23d204bc335066605cc53b802303d6024e0498099012e210a0f5c127077e27f2049ca770206041c42c809311f9075e199832704ea001c29d83350e42084c0eb904300ce045c0d480f90bfe008a08bc54706661abc193853b0e4229dc08b887f132a26f44be85ff0afa2caa08bc54706661abc193853b0e42040c08b890d126e24d42ff866f1675045e2a383330d5e29dc0838095022e07ac42a857d165d019e53b8103020e019c499887c83af152419a864b0c9a01262b38d72804729dc08181070092008a07cca7701f22b1a0d4ca770206041c43f8099012e214a07cc2631675019e53b8103020e21f404c809710a1012653b8103020e03e2013c53b0a8e00942468107000e04246db8543066a0c9c2ba8e6f0d06009c00484c92062213c10b4027804a14ec2a3848d020e001c0848db70aea0cd4737833302fa091409d4025952601242a3853b0a860094264800903ae0a7415c8ad303520992012c049000e29dc199810902060cd408383b10b7207ec8228b0d004a36dc2b89031140e1504524855f01be018c556817d0296201a012c049000e16e48228027162a29dc19a832715ea00947ed8067157e084c1aa901d1491009619a8333064e0cbc29c80070b7241140138b150a8e15342af855b0d622ab458886b7157e1fd40124027800e151c29d85491ab61c2c2ad80270df1019e2dc8335064e000c15c8752804b001c08281091bd2157c0338887000e156c2af8ad914422ad455380251c51075e003832f0a86356c296855b0df506a613881d70352122a0ebc271000e151c1998045114e) (ReplayFast.packedGroup 6 0x1ef4636855d198e046c64f8651063e3334336859503562e4c1d78405086a33240f38d8c8b2b0ec469b81870b420a74148411b80561ab4328831f199a221c6a482b9023605cc13482468b2300ac282c71b0ab231b438d8555005630246658251198e17e464f8113033a221c18f43af86d20db4381844709420eba281c58d0ec600ac660448d8a9a17d2228c02b17ad0e4e015854d1c26140c2028263054a0da43228ccc860b00ac0068e13080a104465e802b05030564660422f832e08bc32c4151827e36d2025c02b0e361564636804b0ea600ac664808900561c6c66582510aaa331c2fc87d08097012c0158c508097012c05bc02b185d012e38d8559005631b42a6804b03c204e409f87530056021e77a8cca80971c6c2aa802b0a9a012c0438bd70dc2327c2fa8cc6810f1c6c02585fb005602dc5eb871b0b1a10cc2118087005a0e4c0d981510501021e38d855508a21d4c3b18267015e09b413883030482153429e852d091a165409c81f7010e00ac138824504ce009c18288c901961f241288869012a249a182c54f0609021e3a9802b0a9e09c4122826708e6009c04383058de63a6a043c8c9019621ec4d8808713bd0a0621184330ec6155412087530056153c1af87cb060a09c41228473091a14f426486d511920a044d48863010e2642140c1310a0902de38d85550b1a114412c8753005615341b4836d02b2164423c82810cca02dc02f46659cba2d1205bc3010bf60c14120802b03ee1f243a98251050200ac2a7854d04e209141338473113e009c28780b70daa0b8c464866513691636015800d1979012e3a9802b001a153406f8e13080a012c030858d02760964281809b014602947838b588b1b00ac006854f0a9a04fc2c68ef506d232fa3a9c02b18110a462a782908ccb26cc33289ae8e8b01cc2d382fd00ad1c7606f891485230a4438587df05ed1c6e0158cc48e2b33146648d8d198d05662a683690a9e15341b683cb02b20f1a381c36d0fce0c1a37cc5bd1a9e38bc7a28dea8dd70524778459f9036167a311c6eb0c462f0a375c88d03ca07a464646cd811e32b2362c379029203b2181c30301e91aee5be81a5177909ae0fb826b0935139e17380d302e50c9e2738ff1064d1ade2ba84ffa0a20e3c2bf84ff06d115fe0678e7c8087010c34a4501837a1402041c0830afd008e21480228d6b09c446f44f189e2287a042c55f010910862b684208d6316cc44d46af83e22312356c2ad0fb904362ac810c811315bc0444671886a3b12226c4e9089919be2b48f768cdb15c43dc45198d2614643474085829e0fd40e880a9036a02146bd84f08ccf15341b588f7002d168e7ee857c89e3117c2af8dfd01de13c42d485f70b560212174c5a301dd093e0d3810f0226061c0c2827d043e093c174877c85eb159c17a45ff80be016419b85ff1dad197e34a868f0cce117428d84a30059113e2de8f08866f113c76c40898cda08041d385b702720cdc044819a8c9702946d88e61013d08be10a822f1e5e08622f2c5e5034a069c5bf463d8a2e1464318462b834a06c45e746298e163e1a311cbd903ce2f1a27bc6f109ed183e0a188ce8bff11641a645eb86120bec36745138da6144c367406785f6019a139cc011822052c5a4410589d2143c01640f981f20f841f28109020a353a135c27304d6009a2f2cb7903562efa2efc3e70ab6365427245db89fe0daa2e5c7431d460e8437b884902da00cc2e2c01d05263b02009c14f07ea004a2e1c37502cb102c1ac411d804e071c0b2811c820f157471681071ddd169e03984f88b4b0dcc74145a38b6208a40428fc68b43157c0158cc88afb15d409c454b84c634d22a4c0ad06a10bd61c682f48a8f0dbc375430780b20c1c02d453998822fec2368c2e841f083c02f4329865232c222ec5370a8a122a20dc3e10059009620d802480771a4c34782ff0fc100e601c906f00750ce62b88338889f113c22e80588a5f107c1e342f58aae0dac1b482f50aae13fa296c36b11d60da222bc4570581126e2b980ff11ca009a169c4131b1901161388044857f09c409e81f91f0d084e35a8d1283f3084c15f83090a4607e401382d305a20abc091855f00560a9618f8cca842714b4109854d0266047a109c52d0612148c109871f0fc21c6c29a86b7054a1ac2109c2bf0612084c29686c90d8a08b4473813b0936047215fc3090a460afc296852f04aa009c11685388a87104c40a453b984e185c65245398482047c2a688e48a5f091c0988ed4857f0c2429181f9004e095415f824702623b540e382e10a710afe184852303f2009c12a861b041a18942b7824704e204c479b8ed50e3a357c0e385330a6a144c15f8d9d1f1220d401588dd0a5d14e630d820d0c4a15bc3858711048e1b4c41a889f026212d46a38d5f1b3a00ac297cb91180e313c615831d17a514b618485230456009c17081a9038e366c033824704e204c41d5871b1f12153c3694213855e0ae401382130a47099c47744af84a6019a1ccc36d1cfa0e62031c063009912ae25784ab0a8a14f470641bb8b6206ea290c2fb022d1136288844d005914060db8fb9004d12b625686ac89ff145c160449f8aae11d475188f30446127c277851705ea00b2266c36f1b6100261d080091d45109e2b584268233157c091811f049204fc4158db108c20462261c41107aa))) (q (q (ReplayFast.packedGroup 6 0x56463b8bbd080a36340f081e903da31a404b8c6683e700c401587bc8387012c2af800d006231ba0a8c267015d046e06588c312d1020e02580310abe00ac33940318096156c006803119ba00c40068ce10062003460682510bf2020a05ac3e91fb1020e018800d01063032053c42b0059020e0418031001a30d2041c031001a33840538031001a020c66f8ca3011200c400686530235020e018804b0ab6003466e85fb0062012c2af800d0a9e020c3bb8b97016a01046518daf03860674117411b991e20646724083814e18d42fd8251010600c402585570ab6157c006854f19461b841f185e317c2037c0898929033a35740cc40a7801a012c018855719b5020e0068c530063020c0f980a70096155c2a68c4d18ae2ff40d3811b1ca638a45a680311895046e0eb876318b639dc5db408383e6029c02585570ab600ac2a680830fa230146138cb104a2046c65281d70ec605641408caf01e62f2c202863501be03446c6892919120784120813c8237012c0538083196230141288c2700561f440f9854d0ba62d5c1c78369080a046c0ce81b1171e0e4c5e580df0f1e0ed208dc0a7010632c46d78c04810707cc02585570056020c60884010f91020e04181f3034e012c2a6811b182e38a472984668237046c0f9804b0a9a10647298b49071e19c45d8880103ca0784601813d04e20b5a08dc11b009607cc041834b034e15340a884191ca634dc233cb6d193200c61c7803120a105460f981a70a9a2ec47298d371692300c1c98451027205445c04419880207ca08dc11b03e50d2e39c811b982a1004685408383e6069c0eb80830ec619f40f981a703ae020c39c84011829020e6858e77023500c60f981a7009615342bf855b091a09c412087cb0a5a005c29e8ff1069637b40198031010507ce025855b1826012c2ad8c5903e6029c025855b0a9a32b46828c3d16d209441c78369080a119c67585050ce22fb406f81130f060ed40ce84188a0b029c025855b195a15341c7836920a2145c682855719f215fc21e8393173a06947148651192a171c68344678096156c0eb87631a0620545f641f38096155c2ad8cf903e63412232c23909f1108606388b4871710842ab855b0a9a0db4762838b08c9029e05381d7009610842ab855b0a9a119c6a482b91f5e0a443588503113e0db2233c0a701121414025855708ce194c60d8d0103e62dc2282c0a703ae022402585570a9a0e3c1b484310a06119c3298c9d0e8e3402281c54f1a920ae431287df1195119e02585570dba3262228c04b0a9a0e3c1c983691f7e0d7e3338de2814f012c2ab802b014e30443e482510226067432988871a01029e1af8763014e012c2ad854d0e8e300c64c8c95192209442e98b51071e0e4c1b48b8d07d710146d543d79a0a194c684416f871605ba1c9c04b071e01cc333888286bf029c1af8393075f2fc43298bf486bf029c2a6804b0ab6155c140802b0a9e0d7c1d782f901e60f5c1f580d119310fae015804b0ab6155c1eb83eb0ca631821f5c3eb01a230821f5c0df07d6034464a43eb8c6a25c436c80d119390f5e68086530f9103ce7a580f30a3e0db21d7c0a70727012c2af8d49110e0ae4115821906420c8c180906a86bf012c2ab8d0b06be325c40c8cfa86bf194c6874267852e402a053c0a70a9e025c0fe81f103c2012c2af85e30dc215342ad8557050203c4133835f0ca634245fa8d011a1e311460d863501be0944494435f9882342c5f88e13080a10440ac8cee84cf221c15c824704ce09c474d80270de6391a053c04b0abe178c62e86530ca231840538c5e857f0c8c0be42819e9a3f4c1b4411b801a1fb467040b7827e220a025c02b0a0a00ac05b8c8b0502012c77b8c6c809700ac05b8c8b185e0a0408d845118a2003465e804b199215e42ae8392850300ac6288c09023611440068cbd009633240eb80b71916153c0f081e5193e0fac0cb819b1a9231b40df829d119218dc5c940b78af2012c0158281016e163466482bf199a00ac182c65119950afe2a68271027a078409d88e7057e046c2288625114e1a3c1af88f71f02005c030804e816f16342a680b703c204f4025802b06da33242a7854d0c6218f4344889e8503153420280b703c204f4138804b0056153c2c6836d113e18f466440b780563144015800d197a012c66481d70112327c05b8281053a0a9c667829107ad0a06015804b199202240c48c9e816f00ac665404b8b1a012c01580b70b82157433940b7875e02dc02585fb023611440158c6d191615640f68714816f046c228802b0501012e08d8451005602dc233804b18a2322c0f6830488cf046c228802b075e034464543af816e046c228802b0b1a0ebc140c40508220a021d7c54f0056046c228858d08ce0ebc628446783c207a404b8c9e875f046c7098450863f0bec835411b82360ebc23382bf063e00ac1eb87bc857f148c2a682be88cf0c7c0158c6c875f046c2bc804a8237046c0158c8a863f046c0158c8b023600ac006854f075e153402585790b1a119c0158753199609442e98b5d11c23ad408585610ca20c7c666866d04e203fc2c0813b1c8a056c0ce81a50de22e4c15485a8875f32f464f87ad1915046e2c8811b075e0fae0158747193d0ebe2c8811b028a0ebc0158c091dea0faa1d7c11b0e62164208dc5910af2140c015854d0b1a) (ReplayFast.packedGroup 6 0x195462f45c1849e170462d856b0c2517062a5824f1892170462585730c25170662b84e10b8119761e6836f0b09189633b835c8a97093c2b286128897152c62f424f8cba199c19c844b0cba199c127862509fb09c4015813d02763f6c24481fd0322091c27e86b50a6a1c7a127c24f0896199c312865d0672155c13886a589121a26354867d84e204ec0c0838a8ce7419437081ff09fe05bc34146678d46189632e844b0c4a184a2f5c5eb0d9e144c3904665849e112c25386128cbb14c412786130b3631242258c4d04e21972253c2f5094d19762fa8c588c8b11e474e44638b7618aa0aec1f702b90c46338831108c6392231ec5810cda0aa421d46318b5a18ae0158d7e8c4b00ac413434b82960d2c2e9460d881a19ea225c44b1895179638585b3025a04ac12c81e11a9a1f54318416586f20592225c6130bca3124298844b18b600ac6ad444b98ae00ac270844a8bef069473c45e58c26093c29885571aee356c2cd8c49189a316c3fa8c58807700ec0c9424f849e14c22f1c14306ea36c22efc37302c916860a285868aff079c20586a4849f31541278c510afe168462945c1903231322d0cc5713aa0f4c62c85ad106915fe2c6857e849f314462485a118a635cc3598a91152a317462c824f189a16a62dd88348b4335cc2bf4369834e39e20fdd051071e0da401581fa8b37156c6b7459583ce102c69386bd0c1916461e98e5e8b1b16b404b457f811e31622a7c02b1aed021604285ab1ea914766b381f9062d11de23b80ee894f09c42b9802b0922239c35b8fdb02fa0cac144829902be091a244c5730d1e1464292813c85ff15c41c782fe86d715c417fc36b0afe1224160415f8a32057a0ddc54507fd033606682b30375057e34782ff0d92057c47d441f83da0b4a1cdc39f073503961b780c8802f039400b406f80de107c67a840d19cd107e209841119a90e2628e871885c7145c016402f805e02e41db41998382066206dc2e301b50b661c482d9004910765a88b67028a2d3a198c5f7066216a2053c41d014d0cc62aa8f5285b3153c1a6425785b2095c19881de8107107c04143ad894e0eb226dc5fb07f607b426d44718a6614d4238458580560d3228fcbed0c6a2faa282c2d903b5140e2798b9d034a31d2279c1ab08622e22119c2331c09134e29f854508e2134a274c1a7030d134e1c4834e888b16e40128f1d0852053422280230a1e3c242a68e81010112966838d0d0c6a33fa249c567071a155c2cf439b873600b220dc02b069d0b9e0ec907105cd020618380811dae0c9476443e587ca106a15dc5af0042009415d817887df0fbc1cd8dfe891b0dbc0a7448b9fce13a478e44678382287a232c6331af503de07b865e88c7166c432445187b60cfa227c651196510c60d881a7171d10ae5b8865316d910663838cce8803098c3b943eb98261c9c66343e38ca22fc21e2c1490b0905562f28b7b0c562ee20a9c15302aa009a1e0c38d0ce10e662ba86e1163d0b7e03982de87270f9c2ef817906a2363c238438b869e23c41a643838566009a1c0c4cf094e00b21afc65517450ab63298ba083e307c41568026869719742c341bb855a06ec01343398056355a189c1e51c4a2e1201fc3cd022620ac045819d067a031436d8061007d0be609f81e10af90a460d28186820b1294082403380663ab2117c2e10bda41c20f9c3cd1f49070e2de844f083e027a0cbc4a1091505be192846482b30fb47ec413982b604e208dc037033a061a079c4131c3d02c61ec879a8147102c70f400780560fa469d888f01460f1447980071fe20e24214842509e600b2051c02b039e15441e08398813f00ac69d888f1e12026626784a7010710b4016404b809631cc2b2856918f631bc6338c1f0906098c6008e5d06b6027c5a7836f014638fc699404b8096020c63940978056154a041c567005631b40478c750b5e154a025c2f518e500c60b7802b06d20ce4056802d1b1e0f12015c02b0062012c2af8c1e805700c4015804b0abe3002015c0310096157c62481f30062012c2ab855f18e603cc5de802b0dc2319c0418b4f0292194c0fa812a8107070c025855b0abe153c1c98451045e015c7bd819700ee077a015c0310096157c0798bbd012e31c42ab81f30386020c2ad802b0a9a31a408d828118ee056404c8b4f071e0e4c1b483eb0fc9026602585570abe00c463980830c6a070c2a6857f03e6000405286530ca231ec0b7866d005a02c4269829104b2026416b8c67027a192c0f0838107060c4c30342d78292233a148c86f1c4e09c463341598096157c01881f30a9a0564201822f169e0294328809d013631ec23c8492845f070c025854d071e0da444e835e82b3012c2ab855f006231cc04181c303e603cc5de8c69023631dc31a854d0ab60a04015865118f605bc0ac8b4f07261f940ec81ab1211056600080a50162214208dc55f086a0e2c0ac40f38096157c018809703e6070c2a6804101be03cc08d8291045e31a2148c1c3012e012c2af803101be153402080f3023607cc041855b0a9e0a441c584310a050a4663e82f91182032c231422f8096157c018865118f605642c9829118ce0a7469f41598ca631f208dc04b0abe00c4638855718e6020c2ad854d050231dc31a84111b1a046c0f081e91a9231a204bc04b0aae157c0188c730386020c2a781d70ec6)) (q (ReplayFast.packedGroup 6 0x16e404f8c09001a050c043400d83c616e404f80830a6a2d74223842f0019078e2dc81e305c319ec20283c7079a3e0a0f1c5b9001a3f6421783cd0ef62db46928b48801b16e404181e3001a2d5c5b581e7005638946ed8b6e801b020c29e85b907463d0c006888307da376c09f8d331966341c3fa8d0c83c7309c5a5877b074610bc4418c3f027e233a041c5b901060f1c1e584c703c5020e216808303c60cba0dcc2e100ee06e42dc874117d630ec1aa840106c21b220dcc02b05c2011c09285b90572221c6a485d50372067428542e180ee011c170802b06c616e41b3831306622f5a1b3c02b0b7230bc198c1050a810c4e2dc84010626187c0f284051dee3c2466243138b72327c6558313196604141984363805616e43a68beb18760d54200854106c333ec2b58cfe866b1d345b3431397960d5465742e180ee0b842b1836285c30b842dc802b1bb60c4c5e58bef03a62fca189c355195e20c468642e18b720d9c2dc802b187e376c6218335176905c61978f4280730ae427386c90aca16e4039877b02e210b4441904b0746113401c428398621d245d9422f805615041c98282805b17ac0164047808e055615c84d1110d011e0238b8102aa011c5c785b9045e2e6c0a28ef5174108be2ab8ddb090a2e8c5cf81e71c4a2e0a023c155008e0b8411781a50b72121418987971a6e342a189c6dd18290b861708cab028a3014088825119610b862dc85571bb61cca11ec55b07250556023807702aa2e4c5c78b81047a2e6c27089d505c22e7a11ec5b9047a2e7c0f3812f00562e0c6ed8263174508f67ec83cd1a4a2e820c1cddb19650556023818302aa08be0d2879d1a6e304467d81cf85c234ba0c1c155034a34dc01585d5182a1e5c685417583c2016a0aacc0506521e446584047824a011c076c5b90d920ae44438d49039e412411786210d9d011e0aa804701da122c5e38b7b179a05146da83bf179d03b60aa807701da05d401581831ab6365c0a2823d174d060e0f28ef7030508f61aa8b8483070c4c5d441758e5203b65c7817502aa01dc22c818301da32ac65681451b6903b62728cab06de05140764183996e05146da83bf197105d60238c9e82ab011c2dc8175179605545eb8485168e183c5f74155808e05d45e58bd70e860f9c0aa85b9090a34dc5f7417582ea08f40f287290e122d0a0bac04700ee08f40f28e71100209640c1802b0baa05d41aa8b82847b011c03b85b90a5e16e464f848506c105d65ca81751755060e0d287831cd2060a023c5b9047a011c3a084b916ce011c09283ac808f08f427b8077047a011c2ee814309b611146cb8caa89b7136c65986c5195517765b3882116ad011e11e80770b7213dc023852f8aca20d227bcbcb0d7639e45a34047808e2d5c5b788311695011e0a1867b06ea011a11ec4f7047a01dc09286c9039e206461d856b17d633fc200c483080113de092823d075b1b242b181ce847b08f41d684f700ee122c222802b1876356c1aa8cfa89ef08f41d684db8916079477b8c3b1c4a33fa245cbeb0f3a2df21d6c23d00ee0eb422ccbcb195611160a280d10dc215ac2f243ad80ee32cc655814506e603b211ec077047a15941b1c5b9106908f61b180770b7208f435d8d3717de0d9e2b18834847b01dc1b185b9106a07944008d97027e0cec2b18367047a14e471283551a190d9e68185031ced0d8e5e580770b7220d403b856306c332bc1aa8c29066b104c3128d34866305142f2423d86860d041e6836f047a0062173cb5519421b645e340ad8b723c7426384291fce11140568366847b153411e85f309ee17ba04fc3e90a5e027a0e2c5b901d60fb47738e2d1dde0714363833085c30f347ec42838b720ae444382e70bba0b84806822b8d0e091a016c283065e0d34263839d0059073e15c88871a9208ac10c83210646073a0bac3e70e85041603d80998a9a385c1f483631e1101ee2a68e171a763c24035809880ef1b241d685670ada04942dc807b06c2136c03b8fe70de61b8203bc14500ee2e7c8338cae80ef04942dc86f30852122c78e84c7060e1164040802d00ee0e541b38105003605d419180f506691bce06886f28e372e048338c048de72f2c35d8d3689b7159c2b68b9b19f61b7465543618ada15c42dc82b9110e35242f5822b1fce08646fb8321039f3d84835407b8a9a159c379871b028a16e40e7856d0ae21cc47f383c706c201ec6578d9717dd01ee09286f30b723f9c10a8145039e136c03d817712f203445eb837f168d01ee2dc83c91fce1bcc0f58545007201ec068864d17961c9c69b819d1af51cc61f687311992023c681473187da0f343938f1d0e5e1cc469b81a7198e0af45b447319966309c4688b568e5f10a435f472781a22f2c3fa8bec8e37159c2b8871999fe1c563288cfc8de716e40e7872f10321bca383c08f18791bce662808f19f11b86657882117dd0eb636483ad172e1bcc2b2856319c6337c3708d490e7e30d2379ccdb10321e7465146e18dba328a2f5c2b9110e352411785ea8dbb069469b43ad8d9215342dc8ce10de6336c370832f0dba1c1c65e8e171a7601ac1d6470796c21e1466d46dd9e861b745f046e187da1b8466e46f399c215941c846e190321cc465146dd828a1d046cb8ca28db3050c77846c98b72025a35ec65119c11ac62e085308ccf093c2e08c610ae2) (q (ReplayFast.packedGroup 6 0x8bc360846d06262daa13cc40b03ce3b4469b82790c120f340ce84648307060c64f427981461fd42bf85651a0d060e6578279014616b40c142f780020bdc17a8ce1181a328c128849902221e0c5b0813f172e0e8444142f78056175419a81d305ee159c024808f1ca2304c68283eb079a0f541ee8b9c85ef00342e08ce1181a328c128877108da34943b482f6866b332465e8c9f00921fd4663432f97f60cbc01585d5184e310461f88cf1a6e1e5c7688143033a2e0c1e6843b16950cbe61a82f5065e30ba198c40b1da219741ac432f986a0124383431d8aca15fa0e9c00d065e00340e9802b19e21754068831c83a719ac015800d0baa074a197c02b0b76376c6a48cf10e7e30da18ecca519da1fd467541d3994a33b467881d3186d0c661ea8e508587163c161431382261f6c1a142f7972e0124281811285e3012466f42e7860a333213cccad195e0f4c76842778f622db2117cb9f1a161dc460a41ed8c86109a000c00d00021702068c5ad1bb5020e2d9870b0ece0562027c6bd19c50006000800d009e020c06841e383c633ea05dcc151ab63062041c6b30106292c5238beb176205147798ef71dea0444087827705de08745da824d1c6a34cc32b40838056103404180510176100430b81e103da20646578d5b196507b66a48caa812300ac04840d1800203440158be117d635b45f784e110322f2a0f1cd5b19fd03460068001009e00ac04180d1028a20646cb8ca31ada32ba068ccdb1ada33ea05dcc3b028a20646cb8c268107034420881ed1c2630ea027c04f17ca00ac05d80830b66356c61b840119ee3bdc3a081e503c502ee1aa80d11871013e015804f17be2f9c6b6814517d2233c40c8bc8809f00ac02780831ada334a041ccf51032020a027c0d119d1000600680010176013c01585d5176a2fbc0518bf30aca35dc2bf8bca8177013c5f240ad9ab633b2027c0bb081a014401585d5009e32bc61f8d4903c2185a027c355009e02b462140bb8056175461b835519d90006000800d045e0bdc5f082f517ad0006006822f05ee00ac2ea80bb00021b6417882f50ace01246bb8cd10e920b9a05dc02b0baa0bdc092831305ea159c0248d7704f2188c70980bb080a10443a4822316e50c4e01585d505e10bde17b8be1011e159c6b98bec85ef00ac2ea82f1011e159c0248c3d1aee340c0738cac85e3337c61a828383da1eea117c283045e2f5417a8bde845f0a0c17880010db200ac2ea822f05ea330a178c2830056175417882f516be30cc66b83a101be07b43ad8ef085e32d6c65d8c2d1986088c06f81ed0c750a0e669808f0ace35cc675422f98162d7c0a1822e84f30a0c611422f9dea33620f1cc25080232a205dcc230f763282028c1e500a2062405d83b8838b069c68141598e1616cc17b81418d9e13ac37d40ed88c20232056c1ed081a362c33c8d34810f156c1a44083994e208467a404f8aca104c0f68d3506ba1d4412c84790c66182c34a403987c62fca016c1250286107200cc5710b350036006803918910036027800d0b72049400c8c51005a3134041809f170d020e2dc81a50dba316c2428e2918ad00b605681c300590066006804f0b7203b46268141170e020c29e808718a605645a680191e861d7c62b41598b720b8200ccb87169a01cc1d1802b183a00646ed813f1a66317a043c1d7010e3c743978c5b18ae0b5c5a64141834a00ac69b8e2918b6175462b40ed801a16e46a48c1d0056078477b8c571bb618bc62f404f801a2edc076804f18a20efc3a48c58809f03b42dc814118a60794027874d18b6315c1508147900231620a0c1d718b600ac068852918ad03b66268819183a00ac62b85d50fe2112c62d405d80ba223a027ce670826069c0f38e6700a2365c0688d3503460bc40a090630632013a028c1e500a101ee2b8814c80ef15c42a04039807200342dc807718da03b403d86c881db003403b8c6d01da0d4c01c8125171200b4634802b18020e4c2818d37039e31da016c5b90d92101c117802b00d600b42bb407781da00342dc80770e9a31ca03bc00d01da16e403b40ed8072003463785b9029a15c404ccc7b0ca231e2043c567029900e60068bbd01da00e400685b9010e31b404c8834810f021c076800d18e60dcc0158c1f019231ec0a38d5b18ed021e04380ed801a2ef401c800d18de03b40038c6c81db075c63b81ed183e023c709840f18e9034e0478c6c80730034092803901a605645de80ed001a31a463981c509e6399a0e2c00d18da31d4272836f07ce16e46cb8359029210145a783c3098a131c1cd41b98b72011a0acc0d30072003463983730b721d3a0a3c355183d034e01c80878b72003403bc579008f012c41a4039824a03b401c800d0d660ec46398bbd171231bc63481d718ee07945578aab1802365c69a880504f2051c12c829d05460a7c1238e37183e09243cf8e13063a2ce420a84d5098100e609280ed001a2ef45c48c6f18d207942b38d73053631d2006c047037200342dc87410972071406980830a6a14f42dc803916ce0ae47a1844707761d8201cc0390d9235242b28b4b03c238945b7400d808e06e403b800d0b72021c04f8c9f198a051409581e7021e33240d38159198d021e00680830a6a14f42dc82e1010e0cd43a68f43088e0fb42178cf90fea33ea043cb5719561d7c7a1400d83c6) (ReplayFast.packedGroup 6 0xe7668686551a1d05762b4815c84e719545b841b984e61c6a069c5450d520e742cf40978bf6089c04b81b918ce0e8c069836c8373025c2fd82270aea153c2fd8227012e06e45de8c7d07ba31c42088e2318910f762fd8227012e099e2de862a83731eb435c85bb0d31034e2b3854e812f17ec1338227012e319c1b685671ae631d40dc80d2812f06e463685fb04ce025c113425f81a2397204bc575012e16b412f40d1814a11e4240847d1abe06cc202836f076a1b6c00883d107aa0f3c06841b98bf6089c13383dd05ea06e21eec5fb044e0f0e2538098843b15d41c684d91cde39ec2968517043a3b8215dc5b90c5505e62ba84a7073205e405d8e6f092639ec25188ea84cf31f46348c4904ce1374633426798d2089c63e8c490d16186463d425f811e31d2125c4291ea215d4423827101fe12443f081811a3d08ee2148023000e0b12113c04718dd07d600a8267004d070e2ba85a304763ad2011c02b004505e62ba867280470e3c27f8e810496008a010c2bb02f2097c01040238aa2008a068c2271b91012e25f87f8808f31dc068804b0056307c624804718e2102c70f8b3d077231ec6398fc31181011e01583b10b7a011c34c8fdb0785011e2de82b9001a011c63383731bd60f145de40d198ee31b40258c1f03861ac40fa80d118e22ef470981e11a9223043fc41f583861ac460f804b18e2102c1f08c6703ea31ec1dc88c10b760f720fac65503ea38921f0cc7103fe35244608d228387307c015804b0b7a31240e18bbd08260d5470f8c671fb631ea0e1c23d0762070c1e181ff0f990f760158fdb1bb606e663980b718cd034620584131775012e63b804b07ba00ac6368c1f037231ec1f08c7108163d1c59e8c7501a231ca0dcc483014612f40dc8c7087c300342dc8fdb18cd0f7663b8c690d3231f462484dd1c3a319c1e5c1e108a9012e63b833100950eee2058dca809731c41dd83cb0ae609c402585570a821a921e5c3bb18d2012c2ab83cb111e0dbc63d835b0906307a1e5c5570ad215046008c4918fa2e241538637096a377c0bc822c8097012c1dd41f383ce0a6a025c3cb07ba00ac0f98c81009615020f9c02b18ee31f46348c1f0b7215040828e1f080a1a841e38c75045a07ca1eec65507970f2c63d857304e200ac41a88e7027604f42a084890b5e07846428c8118d60a646418d8d02fa1014209829b17822e2c35f904c879731ec2b98271027a07846348e1d18910b361f38179059a132c2678350878b104c1ac43c398e20eee63383ad801a0e8e63e839b8ca631e21cbc40502eb01840ba439382920de41ac812b0c020f121c4c5bb0f590dee1778b9c860f0bbc609427988b609e2077c02b0d6d01e62af84ff0aa20e3c6eb80ef09de05a43da83ff1bf6108c03c830686db02dc0008c72806f01cc0e881b5087600dc1fb8da286d70aa416f401d88ea0e5c111801d0b2d0d9e063808a86c712fc153863686c30a9c70a41f783ee05bc2be401d82c619bc3e5801c86931efc1c4836c868f0f4c11b414d8b5e05321a0c57500e60cbc38142f9813619dc04e4055a0ce0be41b2401d80aa007219ac2a710090afe4728491057e3b72199c2671bc10cbe2028e2285d304844808122845316c40e082e9045217c411d8f4e864f399c7318d9686272f743298bda85d70bac13a431184e2147217bc5710811010e2b8804285df15d43ab42d980560daa116c17f0a0505be116816e806315c401842c5805617fa146c02b0bb507c60fe81f084cb00ac13242798aea0c420ccc5b10331097e2ba832684b700ac6a340d789da035a125c3e105b100060858000843b0e342ab84571d15068e25f8f6c83070a9c3ca41558c6a22d205dc4231cf902de00080b7001a31c205bc0011802000460f80b7017600ac000800d0d662ef45578aab0b820554636818318de35b41418c76816f02ec01580010d662abc5558c1f02aa31b40c18c6f011e31d42d683330aa60d0c1a0857107aa0dbc63d8b89016e34ca0c1c37b0f2612f44ea847f09061e947fb4155805600040aa8c6f05fe35b463d8c771c4a079c3404155805600041988c771ab631ec0c18d328177000460080bb00022d3a05dc0010176307c0a48001102631b205dc001183e052401580011a6636c40368c7b06de0dac637402d8bee2e6a000c27900021acc10e824b005a051471484e11de63bdc0888d330346067c12c825b04be07841248247056a13e403080bb1dea1e9c0aa874503c62814504877e83c702940054155944e28ac3bf40bb805602ea016c24b04f20874015815500022e6c0f1813f005a09fe39b80730cd20a341498323048e09fc2d341e3919e34cc0f1424b843a05543ce81a505de304210ec27902aa1acc189814510322b446028ad51c5204441628251049604ac7798d33043a0bda189ccab1822221c0ce82ee85ef097c3f142ef9b5e33f213cc155000209e461d8bfb028a04ac77982ef04b2043c10e811104a2092c126824903c220643598247184e29d453c82b50f3a38dc27c8b830f5201cc3628b4a84f3055461a8c3b005635b461f827909c2309a13cc0910e7908be3288b6c83a71e24342418381921ebc1a3415582aa0bdc0e9802b0baa060c01583311a1632bc60a865104a234342fc85651ade340a0c1c1d3001a170401585d505ee0004197818304f230546648d0b04a2))))) (q (q (q (ReplayFast.packedGroup 6 0x74022802b1082013a022c01d007a1b94113823d0b5a00ac420873d008a0b9c071848302f212f46088c5719fa1dc45cd40458056210437285ad008a0344071c74d19fd034624184bd02a101166048cc50d4e2d7201ec03d0083036400e403d844e00f46578ca3195a0104652840b06620d6464f8ed1067a34b2020cc27195a00ac00e85b90a823f6c2b488bf196632ac2418041193e10e44ea84e316ae0f340b88b8e808316e404f806b0862191c0aa403d807a337411381a7084e013a01ec227003a00f4358804501a2038c0208ceb1a06331c2ef8cf88083010409281a715ae1d5c2fc8187084e0614087855104920a7414f82a3043e09f412382591d3603ec36b8e370b9a1dbc25281ef0c02387a071cc37187a30ec0d78c2e81a315a43ab8ceb1a06331c2e180d116d22e740b1827e808b089c01e804501c603fc0d3842702fb34341988cf081d70f8460c40e3807a007407180eb19d6340c0518c3c81d7007439d8483034e17e41ad824906de06146c0841b0b0a078427781d31d7213e2071c66b07ba120c1ad836f01d616142a883cd01c603fe67583311a05038e0d385f9030e038c124829d0dae3a6c12340458ad203ac3ab80451a0d03ae06d875719d6028c68140db805630dc1dd8c3e807b00ac00e85b90a823f6c2b488bf01b600f467f874d199900f600e80eb0b72120c01e84df02f208b40ec80d702aa03fc45841798b721dec2028e1e82ab076406b898f1162055431a8c5b182a031c5cf41559822315c0638b9a807b00f45b48e6519f100f601e874d02a316645b340eb987a30ec1ee8c2f06e6114419f8b83079a05c206dc5b9013e01ac11681d90c8e035c06d8c1918be12942108ba281b716e404f864701b6120c4c788b101d603fe6098c59018e2e72075c6511a1618d467e40db97f6307461e8c3f18762e0c063815481af036c16a80d70da503962b98271027a04ec157815f053209aa022c2710ad200ac069867d0716011428c819681c7069c2e840d98ade096a068c757198e0f54768409d822606945cd85d3168500f65ae8e531989007600e82b1007a0e640bc809d199e023c684403d803a0ac435c848f007a014c04ec6b907fd014e0758ce4807b007415880970d7207fc2de88bb01fa22cc37c8f7b09f209141218053046a04dc01382970eca084c1fc8486806333b466483471a05007601880e504f2025c01e8c9f180a309c327866d01fe09c438f84911a3e0a64658831701b200745ab403d81ca09e404b817d0d62027401e8619019615d41a481a1097e01541af834102a219546868415183100f604e80e5006209e404b817d0d62083404780cb0aea2fec61b8c3d00aa12fc32a8b83188619b407f82710e3e359c2488d1f0d2a0a64251826b007a310429c847305b609444d7409d81ca00c413c809702fa1ac4106808f03ea306c6228d09013a2dc406c8d12813b07dc2ba80731fd21c0c0ad843306d60e540d983331e3100fe2ba8041014a034412f8e51013a096412e82610c960f441e7803f01c639141be824d033e1e1a106c0cb0aea333c6608c2f1812232415383f717260d040a8820d16ba07840528d67048a21d20bec03101ca09e42ba814d0852211c125889f0a36017c0f0820d011e05f4684420d999e387462840e581ca08347c682590476328c1388c27014232ca11dc0e508463e3412c856f041a00ac12282710aa616ac20440e58c92089c01880e50d6208ec672865508ae338a11dc3871a1e33b425f823b081d0e1e1c3857304e204f40f08e1d19e6333c20585c3167a2dc42cb8d00870f03ac0ee81a081d733cc2008c4481cb089c072802b01d615cc1388fdb027a39142d781e1034e05f670e8c5881d71a8c15385d9052219545d18d0701d60fb425a838681cb00ac6728ccf02fa16bc3a68d751a0100c60728031094e193a018c0e5006209e417a802b0d6e15d40fb86b10d06078404b8e1d183631145b88d011ca6052c1b28d09174a13340a74097812e31da072c44701ca08342b78f8d04b2091413880050c9e102624786b102fa0a9c20484e91a0e30f40508cdc8813032c6378c1f118631ec24189c882fb102463e40e5888e1ac40728cb5194632bc0ee8ca481cb089c22386b10056112c07283f7172e112466e814f07ea19540be8ce281cb00ac2ec844d01ca115e2b9845584e2175c09e40e581ca30fc6868483081e12341ad40e5854e115414881dd173233c4072814e88ab1954621444d8b7e3f6c32a8d068897339467983bb1a1d111e22386488893069c2138448888f111c11e8423044e102401586551bbe069c1168d0707d2223c0bec57302f9111e11e8423044e31640d384270d4510266728c451a12069c2138185021e078409f883908110aa625f823b846e0f341c341cb8ade001201ec2a9039600f2018c575017610a4423823b1ea200c42508eb2888b069c213442d834a031c1b2817500510e1e1538ddf070e03020bec8e704e2122409d82990b3a126c16f817c884f15cc2e34423841a15bc7c6842f0b6a017c7b58302883b2d8c0ee8b6a83eb32d402a8ba482b7056c0fa441596de029470e83b90c06220204dc0a50135103e1fb8b9e88133454050c4831c3e39cc05044019a1e028c68a43ff8ca6084a166c55b05990fde0d28dde87cf112467243e199fe1a9c5b743dd987a30ec6138e531695) (ReplayFast.packedGroup 6 0x242ad805d00b215cc138869d027a08f40f086b101b6185c29d81d319d9016600481cb00c600242ad805880c70efc004c0630ade00240b8806301b21b9a031c05d00c62f2c5f681a7084e01740318bef0012147c1bb835317e6027410d8be508162ed41a98483091e277204ecbcb17da069c5f7851f176e2ed45f98bcb06a6377c241848f17ea263c2dc802503b1018e02e813b00ba02740318146813b017404e80d102aa051a068c00900ba02741bb85b9004a03440ec814706a6123c06f8113049236040788909120a120c252405d80ba002408286e680bb0024082808901ca01740dc8bee80bb153c2a6805981b63a440c04055803a016402a80d900ba072c07f856f0c9205442158e5306f20d2c682415184e217d467c405d80b2072c00e805900aa036432786e91a0e34540d38ddf18bd015619c80d900aa1ac407780d906721d940be81a080b3007402c805d033e054432486cb03a6036a0efc573106905460a8855b108200e40a8855b10821ccc2c5855b10821cf40e9c5430d6105460a8819f97de0cc45f24151828e018c2b986b101d632bc65283c502a214241b785571b7105465ab8caf02ca32aa031c15100c633b4686840d1c3d018e2098e1f033d017602c801d00ba0ebc11e8062833f1ce468341799a0e19546844063803a016402e809d028e037c05d8b57195e104c1e28ebd00c60dbc3e8888f171d055605d8151995e03cc65940bb8a861fbc681405d847a16e426c805d17da2d1c05d8bca80bb16e426c815b00ba051e6138c3d0e7230fa02ec05d090634340aa8cb2813b316c62681e9028d01763a5835b16d60de467d4059803a01742d88179077e01645f28bef17e634a42418bb480b316c40bc83bf00b205e40cf86b080b31b9402c405d803a017404e8bef0372054407741b997ca102c2dd8179176a387c5f9409d813a06e40a8c57304e2054408241b98d6202740cfc765032305f40c0cced01e633c20bec40d0096387c68a409d8b7613640bc805980b230fc5a58c3b02ca30da02cc09d0906343467f805916dd017600e85bd01ca05e402e80ee82f34114082405d8b7a136402e87650dc60f84353827282e309c4295813d106a186c7c3413b8ae609c4473813d0276085c09f82fb0f9d058e2b7815d8b6a20d20adc5730d9105560f4841310020d6468b837916e905462ab80d30cfa122204ec74b1b160d6c04e8b64820b15cc19c854f09f903de5f08cdf00362052010c655199d007600e802117c1039611e80e4804300740108313003a008425380ef97e600f632a8bf480432f5c0108beb08c62f2c2ba859b17da03bc7298b46803b007401e80f7197a0f9c19c81cb1946111466e40ffa08a155c138856f027a186c3448d1e80ab08042db819b05660e9c286856f00aa0b340ef8f790d5e179c16340f7807a03dc31582711ace124430d861d1a3e060476240f7807a03dc00e841907fe32d42b787570396342207bc287007900fe13888e70556361c196831f042d00f601e803f043604142b4801d19ca334c00d865519c609c461a80f70a96032c46e8e30807f041401e80ff040e054466f803f1945054601587f0820b03fc01e801d020a339466f8ca3029707a470e8c52820b15cc27e40ff807a00741f3403d8aea00f408282710556359c248813f01fe04d60f887ce807b15d400e810504e2359c088803d1dba14ac1848316822309c42488d670c5615d40fe8191048e0a2418b87e105ed041600e86e681ff3b74196858920d503ee09f8778803b036400e40418ad2153a010c4a70439007600e8021197a15d46648c2f1982118c64f80e70cc9008601080fb19c201042cd8573072103ee6518cdf19a610442e087811869008601085750b36129c39e866501d703ac3ab8d0281d71ce40738cea804315d4253854f0e65007600e85690d91007600e8021057632f2010c59b004203ea00ec5b901d6007436480fb8ae6013a075c5611afe32f2072c5b90d920ae40828d49110e095c09a824681c715cc2b48d0d1ff633fa068c431045a32b205dce5317d502761bc8cf480eb2db41ba8cca80bb30545a48c1100b3104c75e40558b7a0092020ccdf007f1ce466e403d8aea0afc6b3402580563c241f4805d079100762ba802b0b7200941088425051a0e042a4401b8e4a2f82005c01d001616b4315801a8017007400d82790016025c315827101ca00462488247027e09ea005c00b003a006c2ba82f30712004401e8cad16262c3c6838ceb198e01541bd8c3d060e199c0fb803f16d201cc7f4815b0e06246c16f403d8016006c04782e68023006c13c80968017006c253801b003a0e24399801b04f200f42ba80ef008202ec03a8b6919f2341c0a58c3d1826029417c8011001603741b78061051a016203ac2ef0035011603a865880830f0c00d403d8aea02ec0ae838d1cde39ec24985571d0a0ef200dc01b03fe352400e401b808200f400e801b195e328c0158c270dca21046558cb30906011411e83311949011625e8c9e8037089c00e803d008a00ac420804f003a00ac42086e5003602746668d0d19e2177c67f409d8e761c5424184bd05cd006e00e802b108202740be873b090600ac1ad836f0b0a053c1c584ab003604fc08890670e3609445d0409d8056210437280db01d60324241836f029e02740dc825119fa39945b64045807a)) (q (ReplayFast.packedGroup 6 0x1342af86e70d96125408e842b064e372c1d78405023206740c281e100b6017c03080dd03c6049c04d411d8abe172c0b88a1f1f2a0734082811c82e3095412981050221058e0ad864882bf2e8462e83631a25056e0ad804d0abe0576373869d0d95056e11280550a62056c60d80b11a11056e15384bf06c218dc6094155943e08cc6ce415188e237ec1a841418aba05020a5c1c90c8100be1ec81ab005e38520a3c23105a1050601381a911a504ee12c80d0827315642ea41358b6a3b32089c1db1d5e047a022c1c7008a009a088c027038e234a082c56b04de1c5c7c3410199e2341c60c80b118bd03fe64f878b195903ee1a8834f073e0f9200ac16d0dee21247c480151c0e0a4c334403382da1bdc42483a10e863a8c01985c481a7034c66640f7827e049c70c811e81e7338c67f8c1900da310a00ac11f1f12381c00a40db82da036a077c551031a03ba078c64d1e9e14fc16e88b681df1bdc7c340eb96da310468888d119f903965f98d331769038e0e881b50b5618fc27a40e1994a233c6748ced018633c206fc7130175036e1a284ad01c103662dd82b70e1e02ea069cd5b199103462b58628818704b412c8d4d08f212f205dc1410da9020e38585b31d86020c09140a383ce1b0a04fc5b906ad027629984c70e1a3a62044c12d025609640f0830c80f316c46ed4071970e012c5be40639aae1b9a02eccfd0ca63402026c55f06e101061e68092807f1594069403d804601e2012c55102bd00862918310803b027c012400b98ce0026005800880230044637809703ae31c42b68c010012319c1cd8c7d0b66351c1b680b71cd615543ac8c6d1d5231d2008c0090746011c633836d0ac616cc41a4009802200245de8009012e002419c8c69003a00242c9827118de31f430a8c48803b002460f8009003a0ec42b9824f008e09c4038401d808e15cc0ae8c7080230264004c011176a00440108bf50caa2fcc2b9800917de0ce45e58455176d0026008801d17ca00845fa80090816388c5db4009802200845fa801d17ca00245f08575007a09c4315802b1ace2edc04788cd01962fb42d58b1f17de00fc76e8bcb0386162418482a71c4626244e5403d80222fcc01e8021802200842c98038804300440108be1003a2f940048bef0816028c5f9805d167a00fc5f540218022118c5e582ef0c622fb2008c021009a004400e8c37188a012c3584021809a0104008801d001230dc62185730b1a008202ec5730b510136008801d009a0174112806304e21ac4038c56f1c82185a031c04d0dcd017600e80090022013402e86b103220f2c30b405d99e633b420986b11c262cf41ac81e119d20dd4337841c809b03640208011003a002402e86b1081a037c30b83b9096e12ec2c88e5f009a0f541e7822102022cf41ae867b08f601c418d87350f461c8c3028b1680bb33c4676857308261ac440a854f1949010639d80110906362c00e8468804310347a38c3c8023007403180210022338c6698ce5186a010419c8ca30306314a020ccd319ca337c0d18c5280230084031801d001200440208c430c560ce42d580ba80830104138862b0672359c2d5808f03c21ac46848e1d195901060208d150112034465940418c5616ac0478cea8023008400e8011186e311461f81a3183900460108063003a0024020801104e2239c6b3849101f6085a008c0111966027435840418012007403180210022010413881111ace1244155813f026901066868d1503461ac2008cced0c56023c0088ceb0b623292010c063003a00846718cd3186a164c0208cdf0d62039c651402180c6017406c802080bb118c02e858d0175008600480630042007402e86b10b1a03aa010c463004216b436640bb984e0bbc61e406380c61ba204ec18301ce343a031c73b01b2007423480410e5a00ac35880f70aea35fc2d680ea8083118c358801b0f01007600e8163003a075c0208ce300b300ac0ea4041803a075c35e401d803a01045e5805917e615cc138802b176e04f42a0809c80b300741f1404184ce2f84020805901dd01064438bb10f862fc200ec063003a01040bf80bb0056310c7ed85af028d02ee61f841303d219d43a5404180c602ec00e80630012309c2de874d0dbe010461d40bb8056309c0728c4280c7002400e80db01c603c40798d0f18b6377c15380bb034a018c06140f38a8614c2078c5b901e2077c68640f18a86077c62f40e381b6038c2b9827100b232bc62684131c82384a071cd0d082632cc62f88bb0b7a384c17081e101c62dbc7bd813881b7120c0798c5b0ee60d6c12c837306ea2dac2cb8cfa803b002400e86e901b603c466f814b19c903c604780111a0616bc3154011900a0a740788271002103c668a833518bd036e02e802b01b6338c65180e58b7a3f6a06dc02b011e18ac46d85af1959018e4058b9e803b0074364805d8aea15cc67140218c56328a00ec6510d9215d46704009803a00240108bd71982018c02e83390b2630bc64f8ccf01a3060c3584063803a00245eb80211982332402e8573185e074c64f8c511eda153c463405d999a3304206805c8043002400e8bd70042056c1524021999a008403180d91991018e209805d9c3e30ba02cc5730b7a20d202ac2ad1749002600e805500ba00242ad80591796018c2b98271108204f45db809d8bae2fd2031c03900b3) (q (ReplayFast.packedGroup 6 0x2dac0f38b670c6a2db412982551b1a181c32884110dfa2dbc5a3857102060112034c03300e235b4124807f010a01a46758b9903e633b2042cc05196232b46558b8f189a32bc59c86350292196c2c14069806601c46b6807f015a021403483d501861fa467e40c387aa0af2056c03300e235b403f8255024a054404d8113064a02b437f80c3019b31640f98c5a818700bc0268d02815b00cc6b684d301ea02b462b8cf9005e2e6a056c149015a028c0d640ad8ae204b412c869302520b12042ccc7172633240f98c9e80ff2d5c5b48b4303e62daa038c253006601fc042807119de33a4669865102920382038c33b018603340568719200e01c47c140cd99ba30347548ce0818730146588ea9195902b60568cfd19f23aa460840ad82920b5c0618d03182a3aa46854085806603340428ca519d2052446780ac819b013c02bc0570e3102160198085193e33140a482d7025a04ec66440858066356c0428cab194605946574085810a013466f4085809a33ec60a806d187d01fe0198b5700b62d740268b6b1ab609da038c3d307d501a65ce8ba11d522e0202dcb6d16d22d8c7548b4880af1b14079404396ae01345b5403d99da305468582cf173d00ce02d8033038216c401e88b31ed203a42ae8253028e13d201ec05b006616c42ae81070086015c0348531044a00f429483d5082e01c45d2406980b600cc03480570296173a034c55d0b62070446a80e30dee048c12a84f5028203c415982050329015e02d80330aba16c40e082a50dce13c423390450d3a0fcc16e82288087016c0198199019a094c074403d844a173c69282371a2500ce015805b007a2354071804300661ab401382b31ec23eec07c86e68087016c01e80e301dd00ce019805b044a1b9c2988d57075e1b2c1418494806700cc19d83fd00b600f406580e311aa11cc35686f5004e035427d86e70d5a05cc159819b0aa2015c086804280af0acc0cd819304de063c2a8905b00ae197c0c8403d80b600f42de86e7037237740ea842b0d96105c1c9805c807b00f402d807f0066089421585cf075e183420b8315010a1b2c2618ba0807b00cc112842b00b61ab401e81e102e606b40b5805c807b016c21584950b9e00f4034825302d6048402e813f102501a62e786e70d5a0cec01382b304de416c0cd8193031e1b2c12485c31056105c04783ea807b06dc08f813f02ce204c02e4033834601a401e8033054902ce2a280b281f33da40cf86ad02e6091c08a9003096202ca019c05b11aa038c35680270566067c7dd8f6102e603e401981c30dcd00f603480e300b600f4077c1bf0f6a1ab408882b30cb2235c176830901de1b9a01ec069007a0a92021c58104de040c336804301660c2c0c5410384de3e1a02bc30b00be015c2298a7c807b00f4019810300b600f40a88125032d06ee1c788f31d020e2c27781ba832f23543738d5705fe0864292819705660c040e1c6910136091a081c05b02a2038c46a86e705fe065c3568027056609bc0cd82470aa2026c349403d81c6016c356817300b600f40a881030dcd06be5cc8331173d040e0cb8d570206017c18180f505fa100c0cd85510d29068e2af82a4833f1ab445980fd036e0e0a03fc02b0d5a06fc1ef8f931e06196411c80270566235c101861100fe14fc6d14103819e10da034c19f054a016c2af80690fe21b9a034c05b01f2157c09281031b3a0ba4191829905161b9c1238d570d223e140348d4e8207016c08181b701f21ab42de82530136009c2808f610d221b9a0cfc2a50346067c17a8416833f157c02d8125033e06bc1ef419f8346157c02d8125033e367450f82e90516105c0c781b9905a1b9a0c7c18f048d067e04d855f02a2068c092819f0372117c75783250e3e105c373882d0aa21b9c21585cf092a1a3c322868c8373157c0d181b90dce20b420b41b98856016c1298255036e009c0cf809b0346154402d855f0dce017420b86cb05b209bc34784d30dd61a4c18783af02520cda0d1c1a30372157c11286e70d9600fc2058b19071506e60d1869f00b5068e0cf81a2832f11740cb82c0835f09542af8f03037e3abc11c86588347089402e86cb02ca10aa0cfc55f00c6016e02d86488323090c120830c831b00ac1b8409b89520a5202dc05b031a1b9c01581d501350636373802b03aa1b2c26e85308303389468a409b86e2343a02dc05b0c9101d6039865880b7016c03a8225054a1b9c2b8862707ae157404d414b80ba052c215846d02920dfc0b8cdb11881056e5d1869d173d0216329808482970174803842a80eb016c0ad822500ea173a071c2531f2901d60c08ccb19c2344c0a580750dee06746ef8c5c80eb332c03a814b0ab2344c2ca8d0b01c63954682414b9a261654685814b19fa042c37381af0f8e34140b881b4829733f409281af02161f1c68280a9036a052c7574181854a11b40c0818d02da02a43298d2d1a1106363298ce50d822dc20c0c65319ca1e4c680415b844a016c0c0815b18350606368865302f905ae2ac825302d604820adcccf1a2602161678ba480b7192402d855f010a1b9c17f8416810b056c042805b0abe1b9c20b842b0ae2154c2df8327075e0bd4338843500ba1c0c1b781490f6d05f65d0836318b9058e60c869d1829049e621869d187d04765b7869d16d5026e1b8815c80b719240b182250b9e) (ReplayFast.packedGroup 6 0x5e00a855d01c600cc2d68017036a02a40e88255027e050403a82b50e26149c0444017802a00cc2ae85e90b5a035c0178325056a1c4c36a86cf0dde132429b85350a2a14441d28017041e01f200cc019002600540198025065232946578c9f16ae02ac02485c31945009601a8019002a15740618015006616b46ee8024806b004c00a80330072012401a8ca5193e2e3c5ab8ca307aa3e0a01fc0150aba0dc4664403d8b5a377201cc013008a00d60098019002a15741b8803c803300cc00c8139004b00540e880a9024a06d4757823904aa196200cc0330272004c00c8cc116c633bc6749009181d006600a855d0bd219fc009848705ce1bfc1ea8d25088233f2009c015047a004c00c87328027004c00c8040802700cc00a85ad0aba009400980d7005e0ad438986d50d9e363c26484710a220d442f685e1023e141c316402f8aba038c0a081a9055e095437882e4804b0054150855d0bd200640128cdb186a2d844688ce2804b005415080eb002a15742f482a10bf6194402b811c803300cc00a85ad0aba006434e8ddd005e00946528caf194632ac0b28b56804b00cc00a8025005f16b46ee855d01c60fbc01782550136090412181410e1e41543488d8f021100be50f80cd0351009600a855d0d3a00cc00c866b0b5a37740268127008633ec66f806d02c5005601980150b7200d415c86c9005e03f405d802500723dfc82f40398b7200bc36482b9007e02ec0128d691f760eac3824035806a1ccc0158039006a030a020c55f018500d601980150082013c0338035065216040f58cad193e1e2c5c740358082019c194804f002a00cc2dc8ddd013a00e46558cad193e32bc651837301fe107c1ac8b8f006a2f2a033c041180a0054019809d009e157c07d8461013e16e46ee8041007232ac6588cad189a32bc5c78635167209243308e33143d013e00a80330b7237740208045002a00cc2dc8ddd008200e42af80770159010600a80330b72377401c804f0082019c60a85b91812304c608808f03ce30346c6829b05a610145c0877b1761019e0198015007216e46ee804108e60634032c5b9024a33ec6858cc918b611b402d807b0a4e30fc05182150e3a2fba02dc79319bd010600a80330072027c058801500660274027855f01f6118404f85b9007201fc0268d031a16316c0d58b390cc201042e8404f8072013c00a80330b7237740328c1100b62d22032c02b002a00cc2dc8ddd06e2016667d8d0b199240245b5404f802a00cc01c809d002a157c0278327009a2fba027c55f0066027c03b85410b723774035804d010233ec66f8b6b080a3af2022c329015500e6015803900b21cca01cc05900ca00cc09c801503ae17ec0928039008a038c068825500e20442022c487009e09dc38c86c501a61e4c68840398066005402c8065024a00e40688249008a0fac37f8487024a06ac14d86131a5e0f341ed8fd91d0d00e600a8033027200e402cc0590029019600a80330abe075404f81390b720494032803901a20924761871101f61184022c613090e2ce437f40398e66075c37f804f0c26121c02283270356073c01c4065802a00cc04f824302a9011667c8d070d8a2da200ac033002a16ec01782b90176011401f80650e423f34289406580660054012854e807f00fc2a740458612352201fc5bb057200bc05d86211a9100be0de9068804b0ae42dd86ad110e352405d80d9095e08aa00ac0150e660054652802506520352012c033004a04e400a8caf194a156401f838b071a0eec65140158066009400a813901c2162a00ac0250ab200cc0928565005e0434424816d0dee038c0228015064a09bc38785050cbe1d5410a8190802b00bc01286f70ab2038c0e38559002901162ac8083056a019c0e381ed00c900f601e8cc8805f00cc01281390ab201a40b58033027215942ac8045010a00bc0708c151a06342c61f8ea919920bd401f838b0232337c1b781c706b609bc387888881c315641b8402f86e200ba022cb6b009a0112017cd03005e2e7a06fcd371a0503566568d2d193d02ae6558b57200e327a02dc2d7182900960158024808b016c5ae4025808a00943994045804a030c0198045004a049405580d181c6048c09080d11d9608cc1908275048d02ae0228125015503460e381cd00e30ad403840ab82460484174819d051602ac123402580660114066802501c6048c090813f022e091c12c812c819b0ad41378246804b00cc6ad812502460ba4090819d065609a414c8247053a00942a98571030e02b65ab8cab195e0e4c65140718b66037a022c04504a6095401980ad0222033439982530066011412a80ad0222033403880c2819b0ad4137870f1f0e154476140ad80e2011412a80d5015a30146528cad19562e3c6268caf07b2031c31a8ed1194606ec1bb83fd11c502b60388069015a02c66098c1503e62e02056c07f019a0dc40588d0280ff0dc45cf4071808a094c12a80330b6601c403f8111056a037a03fc7330dfe121c23581010ca234140588c5c80e3056411f80d0808b00cc0388d6d008a3294034c37119d90116034803300e235b4129825500fe02b46588cab195e0524375812d1796194412c80450fa632ca056c0331ada02b4061c3710b1502b60198d6d04a609542b88371064e2fbc022870f020502161b88c5a80ff00cc6b68b5716d2)))) (q (q (ReplayFast.packedGroup 6 0x6400280170002004c4338667011e00cc0168d0f1a1231140f38d37033a18f40c0402d80e612fc153803e802f004c015808f0cce008c32a82a909ba005c675402380022dc468481430bd2233c687400f800a005400c800703ae007c0d2800f029a023c06f401f80020152003c015003200040098007034a003c333829106320a9c679400f800215c42b68d370739001e00a801900021bfc5d28b990cd615c472883d3005600d40ad84dd170d001600a8019000e003c0028001003e333c66484dd18a1007e1c781fb029e15c400081790fea0e72007c001054a001424f801f001e011c3948bea803f000400980230cce007c0d2802b174a0bfc1af401f800200f2007c17f028a233c3704007802a006400280071992183c5ae4007802a00640008013001e007c00382f50086199a00fc039000217dc02a400f802a00640008013001e001c333803309c200b2007c145001e17dc2708b9e801f233c5b54005800a15b40eb80010026199c00781fb199e3304662832f0445003e00f88670ada05140fd8d9717ad0016000800f054a01042b68001000a0da41eb404185ea2d9a007c00f0ada00e4020882117ad0106002882106d22fb2007c00100820a941e08803001d01060008145054a003e338836f086a15b43818061001e0014395810e803f010400f8001008a0a9424f805c808f2e4c24f8b9a808b000441083ae8083007c01c81430bee365c5be4039800210aa00fc0010ce2007c1c782a4803f007c2b680390bee2e4c1e08b9a807317dc5c980051ca62e7200fc1d70002004c5a18b7107ee199a00cc013012e00540098011086a19c41d1809906da0b0c6b64015802a006400084168033004c6374015802a006401c801f0081010e67d84dd1a01007e009800d0dce007c01581d5075e14c424a83550d95007e009800d0dce00ac0ea86cb03ce34dc384812b033a007c2154041807200640158013001a1b9c02a853103aa069401ecd371bbe343a01cc013075a006200fc13f0049006600f80190002089200fc015003e0062012c883070a10ea00fc01f00021b9c015815d0bbe0c7402e401f8002173c00f85310ca60aa40be401f9a123aa468940198026011c1d180990cd600f200ac015003e006400980150022009401c823d0e92337201cc1e5002600440008039047a1d240c4804118c6346c2a18c4680830a9c62c403983ca004c00885b5005600741b281d50dfd00d65d7865317590096009801100020eba00cc0150032007e0098039002100660098015002200940098011003e2f940f283651732399c6cb81a7028a006200fc02b1d22004c0088001003e2fd41548bb6803f004c008800117ea2df41fb8bb6803333a467582a1029e33b41b783c4802b007c01c8015006a00646294035847a00040158013006a01040008d0f0fea3422020cddf09ba071201ac0b5050a10bc11688a1030a14540f0805e803308f462c81a7183a00ac00c8d3718be075462d4015802a00960008cd318a633941fb82a9172d005600980150d620094019c00119da13746794025800200ac01283bb005b0aa468740258056372c1dd8405182a10b45cf4015800200ac00a8c55186e33cc00c8ddf19e2069c34e8cea802b00ac00a80251b96101413f850715c90096000802b1b9610140168025174a10b460d40258ca60092016c013170e1e7401a40158002010400a82a1005a0aa45b883691a1100b60008013006608b473c4015800200b41548b71002a3402020c01317fa307401a806d169900b60008033002a00b201fc11b018a030201ec02b002602dc6ad85d518fd007e00982270056007c00985d506d900e600082a4806b152c62b403396862d8c5a48b7106c62d32017c0010dcd009660b815f19dd007e00983a28033098c74780a0802f33c434e8cec802b0de40a48ebd035a0e5c0074013802a05a400a80170b9200cc00a801f0aba038c009801906522e3c6268c05184e2ce41248123024206a409f80cd1051006600f8013003200fc0128849049206346858c1518b61e345cf40258066005c0098015003200fc23985ad031a342c60a8cfb187e3494032805b079a34347f3883117dd007e00f8013003200cc00a802506522d5c6028cb1200e1b0465580491945009600a8033031a2dac6858c150d820bc402c401f8032004c01f8c9e8033005c00a855d03aa00643998033002a15740ea85ad01ae00bc3898033002a16b406b802f056a1b5425a855d0c261bfc24380c7017e0374044813f01ee048409781e1032100660098017002a157409a8045024a00cc00a801308e6005c2ae813503ae0ea40ea848f0032157409a81d50b5a0c8c19282b50e261aac057817b0daa1b3c259811f098a17b405383c6803300542ae81d5024a0bac00f82530242091c09f8d97025603940f08018803f00542ae813503aa04940d482e9023e04fc7578d9702de039200cc285085e1a6a00bc033002a049400c8017003e009401c8732804b005400b867f0e65007e00b80130652327c1a18b8f07aa329200bc0150aba00640718033002e00f406d8024802f005400c80130066049400b801f006a00e62ae80e3036a09540a085ad0e1e00dc10a85270321007e01980150032007c0098035802e009600a855d0185007e2ae80e30b5a035c01782b504de1c3c36a86cf0dde132429a850f003d) (ReplayFast.packedGroup 6 0x20b42b888b9019616c464a808f19160bd427f8c93050205dc376895a802b00140078c91191e102c1988e1f06b20ed46458c9b006a006401c400f800e025c000800f044a0004004801b003e00546878b6b046e0f3460a81430056178c6d88e891991005600f8015000200240ee80170041007e00d8001181a337c46e8b611eda0ee40a181e317c210140ba812a8037002400a8001000600ac00d8ce5046e0f343a18cbd07a60f9c03c8cdc8037005400080090036007c0ee8021800600ac02980791a11007e00086ca80370024000801b1a1e08dc1e683d30e86332200dc0090002005e205802b1da2388c1dd83d3199d00560008225000200546728d0f1a02177c1988cce802b002400a80031c46101400b801b19b61d0477b8ef30aa2078412c803d00bd005e0048237079a000c0ee804b182a33ec5f7806d028a1d047148b6b0b6206746818031087636d40d740158002002402980151c46005c1318e251de6078403780a119b5005e67181dd1a19003e0038097001e00ba00ac0010341003e0038097001e000c0158571163e0004152808f07ad003e01585710006025c00082f509fe0b641b7800f1c523bdc77985a1033a078412c86970075003e608816116cd00260028c4b002631240008530800f000c015801700c5001600180090592148c3568027056609b40fe82cb048e04540c94003800600143ae80050042000c007813f1806001c00a800b1dea326200ac00f027e312c6018c21005600545a88043024606d40ce8b8d1a5e031c6d883cd008a0dbc230808711450056015869d192e003c6258c03184205b400a8b8d018e00fc1e6801f008e03b41a8401f879a322c1ea8c911fd616bc1e38571080a323c01a8358802b308462585c9006e32440738bc4800f001401080031896003c09f8c951e2a002c610802b000e06740d581231f2e2e34021825516a21964088816d00c201cc0828bc507f618e2003cc4b1806003c09f8f15001600ac6ef8c9d000e325c00a8c8f003e324c2b2816d193215045a886c119220cc4645401f8b4a3e947418547191500560478c8b05ea0b643318c92801f312c015800f002a323c41680231926007c17a8c95011e322a011c02b002a323c416800f0016312c00f8c95011e394c64582ff16a1007e2d685af193a324415382a900810056601800f0016312c610802b002a06740d281a7171a325434e8c970a862f1400c8c930d4e2d44012843b07ea322a00cc02b0d3a325c62585651ae6081c64e81dd19210056601800f001636bc64c400f98963084015811f02420674129804316a211bc030800f1bbe325c0038c9c801f300c73b8bc50eaa2e340638028800700840158009051e00b40018cff1886306400c8009027e055c5b78813199a36c41b7837908ee338a001c02100120a3c001800f006604fc00a836f005a007c0268259009206cc3288479182e310472e8b6c803f00ac004801f024600cc29181310a42091a00fc009051e000c0078033027e0054016802b048209540a9804d041604cc10485530092008c2a2801f0b721b9a026c009005a0a3c6b380498e3210fc1824033801200ac00cc11f024206741208e43026d0056019822e801f002401685230056006441985fd02ae3e3c23782410aa208d409b80270412003c0e880150dcd00ce3288171182d000e0198009005a0a3c01586e70ca2001c67e8d0b009233842ba80030e0204fc7418d048093194462080c900670024147852306de375c23b8ec11df619446708cfd06f22db2016c03304e200b2010c00519120084652802b1962192432885b91fb632ca010c005191200241478049193e32ac1948021092e328a024c005191200846518cb10ca20cc465986490b2632ba010ccb1000a3224004828f0042113a002c049000a004c6344049800a0004324403f807e324c6018d2f033a32646928c8b08be287c09f8249167211846eb836f0cb6161a01fcc211806031c01f8b5106ce01146978249033a01240058a1f114501261288c98807f300c024849f007d012660180490016323c69781b1034a3254644804d047a3244768869f192d0136601803f807e322a024c6f7033a34ba023c3cd157a2b041a688f306de323c1ad8359012a101422180bd017e135c1d9879919220a9c82f8c88808b029404640438492300c41580430abe228a021c249180620ac230808b06ce2e344518c030232376469d819d037e0f346488c89076e02e40c340418012002c1488b8c807f349464c40398072324201ec4030cbd00e61e98c94806b322c6478373192500ce291857304e223b4123802b07e2048a016c81f0ae61ad40fc813c80473f2c769852c803f15ec2ba8fdf087a14d41718fca8033055c0904007800e351a00bc0070a9d00560ab802b1f1e04841208243026e07e405d400f88de400c0598dee800f15bc0078013000d003e007856b013215ac017400f8ade001e64c856b0ade194464d4005803200140008015000e075c015802d0b5e06e2003c007001e00640028001002a004c0478667002e007c01980231042014424e804280472fbc26e8bf4803f023c01585e9075e33ac68481831879005e015802305521fac5f24007801e006400a800703ae007c0518364800f001c002400f802a003c00c80050002005c0eb8ac3005b023c6818c5909ba342200bc015001e)) (q (ReplayFast.packedGroup 3 0x1b9c001800f0b7a00243a08013001a00ac3f8805c8013001400780030b7a002400e8c8b180600540058c9911461daa004c00518060054005800f00122e3400b8c95047a322c3b88c98802f00145c680150016300c00481b11a5e000c00785bd000a00ac1e683db078e0f2464580cf0a220d341c08350802b000c00785bd0012001401581690f6a32545c6803f079a0f6c0498c8a801f00240028003001e004c0b48c91192a005c13280151719005e002800f0026001c64b800302d23254648800900562f1400b8b8d107e22e47b64017802600561ec803e801f001c002800f192e00543ae8005192e002c001802b0122) (q (ReplayFast.packedGroup 2 0x4461a882d0ae216f42d88c37019630f425f808f185e0bd417f8c3b050205dc0a2895a8023003c0058009000e30fc0068001188a3074001802b03ba30dc2de87f10e8230ea007c00b005e003600480051841002e00480051842004c60f40098006003c00480130016025c203801080170024009800f001a) (ReplayFast.packedGroup 0 0xe002c0068001021600240028003005630746228c3f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33955 : (runProg 6 (evenMask 217) (s33955,get4 s33955 0) p33955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h41 h50 h57 h73 h89 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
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
  have u121 := (R u57 Z2893 57)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s33955 := ⟨⟨⟨⟨⟨⟨Z141,Z4762,Z141,Z141⟩,⟨Z1187,Z5994,Z1187,Z1187⟩,⟨Z1975,(R (R (R Z7208 u41 41) u74 74) u105 105),Z1975,Z1975⟩,Z2797⟩,⟨⟨Z405,Z5050,Z405,Z405⟩,⟨(R u32 Z1426 32),(R Z6278 u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2208,Z7556,Z2208,Z2208⟩,Z3034⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5211,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),(R (R Z6602 u41 41) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R (R Z7822 u41 41) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3226⟩,⟨⟨Z1044,Z5373,Z1044,Z1044⟩,⟨Z1837,(R (R (R Z6910 u41 41) u74 74) u105 105),Z1837,Z1837⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z3616⟩⟩,⟨⟨⟨Z261,Z4816,Z261,Z261⟩,⟨(R u32 Z1209 32),Z6054,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2009,(R (R (R Z7325 u41 41) u75 75) u105 105),Z2009,Z2009⟩,Z2831⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5072,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1476,(R Z6342 u77 77),Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z7648,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3067⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5236,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),(R (R Z6646 u41 41) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2437 112),Z3262⟩,⟨⟨Z1099,Z5562,Z1099,Z1099⟩,⟨Z1860,(R (R (R Z7019 u41 41) u105 105) u122 122),Z1860,Z1860⟩,Z2676,Z3741⟩⟩,⟨⟨⟨Z300,Z4916,Z300,Z300⟩,⟨(R u89 (R u73 Z1283 73) 89),Z6122,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨Z2029,(R (R (R (R Z7380 u41 41) u75 75) u105 105) u122 122),Z2029,Z2029⟩,Z2870⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5116,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1522 32),(R (R Z6423 u41 41) u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2316 u41 41),(R (R Z7741 u41 41) u105 105),(R Z2316 u41 41),(R Z2316 u41 41)⟩,(R u57 Z3124 57)⟩,⟨⟨Z991,Z5262,Z991,Z991⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6706 u122 122),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2479 112),Z3397⟩,⟨⟨Z1128,Z5712,Z1128,Z1128⟩,⟨Z1911,Z7094,Z1911,Z1911⟩,Z2734,Z3835⟩⟩,⟨⟨⟨Z353,Z4973,Z353,Z353⟩,⟨Z1379,(R (R (R Z6205 u41 41) u74 74) u105 105),Z1379,Z1379⟩,⟨Z2136,(R (R (R Z7473 u41 41) u77 77) u105 105),Z2136,Z2136⟩,(R u57 Z2953 57)⟩,⟨⟨Z736,Z5160,Z736,Z736⟩,⟨(R u96 Z1560 96),(R Z6484 u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7779 u41 41) u105 105) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3167⟩,⟨⟨Z1024,Z5294,Z1024,Z1024⟩,⟨Z1797,(R (R Z6849 u41 41) u105 105),Z1797,Z1797⟩,(R Z2574 u122 122),Z3510⟩,⟨⟨Z1148,Z5847,Z1148,Z1148⟩,⟨Z1951,(R (R Z7138 u41 41) u105 105),Z1951,Z1951⟩,Z2774,Z3879⟩⟩⟩,⟨⟨⟨⟨Z161,Z4769,Z161,Z161⟩,⟨Z1191,(R (R Z6003 u41 41) u105 105),Z1191,Z1191⟩,⟨Z1988,(R (R (R Z7250 u41 41) u74 74) u105 105),Z1988,Z1988⟩,(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨⟨Z478,Z5060,Z478,Z478⟩,⟨(R u96 Z1440 96),(R Z6294 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R (R Z7571 u41 41) u105 105),Z2232,Z2232⟩,Z3044⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5218,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),Z6622,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R (R Z7826 u41 41) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3235⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5408,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1845,(R (R Z6952 u41 41) u105 105),Z1845,Z1845⟩,Z2660,Z3620⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4852,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1221 32),(R (R Z6074 u41 41) u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,(R Z7341 u75 75),Z2016,Z2016⟩,Z2835⟩,⟨⟨Z588,Z5086,Z588,Z588⟩,⟨(R Z1488 u25 25),Z6366,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2280 112),Z7665,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3086⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5243,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1647 96),Z6654,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2461 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1104,Z5567,Z1104,Z1104⟩,⟨Z1867,Z7025,Z1867,Z1867⟩,Z2680,Z3761⟩⟩,⟨⟨⟨Z320,Z4926,Z320,Z320⟩,⟨Z1307,(R (R Z6142 u41 41) u105 105),Z1307,Z1307⟩,⟨(R u48 Z2048 48),(R (R (R Z7404 u41 41) u77 77) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2888⟩,⟨⟨Z677,Z5138,Z677,Z677⟩,⟨(R u32 Z1532 32),Z6446,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z7750 u41 41) u105 105),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3146⟩,⟨⟨Z999,Z5266,Z999,Z999⟩,⟨(R Z1759 u97 97),(R (R (R Z6757 u41 41) u74 74) u105 105),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u112 Z2485 112),Z3434⟩,⟨⟨Z1134,Z5738,Z1134,Z1134⟩,⟨(R (R Z1922 u69 69) u97 97),Z7110,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2754,Z3859⟩⟩,⟨⟨⟨Z372,Z4986,Z372,Z372⟩,⟨(R u89 Z1390 89),(R Z6226 u74 74),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2153,(R (R Z7505 u41 41) u105 105),Z2153,Z2153⟩,Z2965⟩,⟨⟨Z740,Z5174,Z740,Z740⟩,⟨(R u32 Z1574 32),(R (R Z6541 u41 41) u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R (R Z7797 u41 41) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3181⟩,⟨⟨Z1029,Z5303,Z1029,Z1029⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6864 u41 41) u105 105),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u113 Z2605 113),Z3528⟩,⟨⟨Z1164,(R Z5891 u75 75),Z1164,Z1164⟩,⟨Z1957,Z7148,Z1957,Z1957⟩,Z2778,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4778,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1195,(R Z6018 u122 122),Z1195,Z1195⟩,⟨Z1993,(R (R (R Z7272 u41 41) u74 74) u105 105),Z1993,Z1993⟩,Z2820⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5064,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1450 96),(R (R (R Z6321 u41 41) u77 77) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u75 75),(R (R Z7605 u41 41) u105 105),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R Z3048 u121 121)⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5225,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1628 32),(R (R Z6634 u41 41) u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7830 u41 41) u105 105) u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3251⟩,⟨⟨Z1083,Z5516,Z1083,Z1083⟩,⟨Z1851,Z6992,Z1851,Z1851⟩,Z2668,Z3677⟩⟩,⟨⟨⟨Z288,Z4863,Z288,Z288⟩,⟨(R u96 Z1236 96),Z6086,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2020,(R Z7357 u75 75),Z2020,Z2020⟩,Z2839⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5096,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨Z1501,Z6378,Z1501,Z1501⟩,⟨(R u112 Z2287 112),(R (R (R Z7670 u41 41) u105 105) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3104 u122 122)⟩,⟨⟨Z967,Z5253,Z967,Z967⟩,⟨(R u96 Z1652 96),Z6670,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2471 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1114,Z5638,Z1114,Z1114⟩,⟨Z1871,(R (R (R Z7046 u41 41) u74 74) u105 105),Z1871,Z1871⟩,(R u113 Z2714 113),Z3826⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4933,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1327,Z6154,Z1327,Z1327⟩,⟨(R u112 Z2064 112),(R (R (R Z7446 u41 41) u77 77) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 (R u49 Z2895 49) 57)⟩,⟨⟨Z695,Z5142,Z695,Z695⟩,⟨(R u96 Z1546 96),(R (R Z6465 u41 41) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z7759,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,(R Z3154 u121 121)⟩,⟨⟨Z1015,Z5272,Z1015,Z1015⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6811 u41 41) u105 105),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u113 Z2511 113),Z3451⟩,⟨⟨Z1140,Z5746,Z1140,Z1140⟩,⟨Z1929,(R Z7115 u122 122),Z1929,Z1929⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z3863⟩⟩,⟨⟨⟨Z379,Z4999,Z379,Z379⟩,⟨(R u89 Z1401 89),(R Z6258 u75 75),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R Z7539 u41 41) u105 105),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3006⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5185,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u32 Z1578 32),Z6566,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R (R Z7801 u41 41) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3193⟩,⟨⟨Z1035,Z5308,Z1035,Z1035⟩,⟨Z1819,(R (R Z6868 u41 41) u105 105),Z1819,Z1819⟩,(R u113 Z2615 113),Z3542⟩,⟨⟨Z1175,Z5954,Z1175,Z1175⟩,⟨Z1966,(R (R (R Z7155 u41 41) u105 105) u122 122),Z1966,Z1966⟩,Z2782,Z4740⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4802,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1199,(R Z6038 u75 75),Z1199,Z1199⟩,⟨Z2002,(R (R (R Z7276 u41 41) u74 74) u105 105),Z2002,Z2002⟩,Z2827⟩,⟨⟨Z531,Z5068,Z531,Z531⟩,⟨(R u96 Z1457 96),(R Z6326 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z7615 u41 41) u105 105) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3054⟩,⟨⟨Z924,Z5230,Z924,Z924⟩,⟨(R u32 Z1633 32),(R (R Z6640 u41 41) u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2433 112),Z7839,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3258⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5537,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1856,(R (R Z7009 u41 41) u105 105),Z1856,Z1856⟩,Z2672,Z3716⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4887,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),(R Z6102 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,(R Z7371 u75 75),Z2025,Z2025⟩,Z2864⟩,⟨⟨Z628,Z5103,Z628,Z628⟩,⟨(R u89 Z1510 89),Z6414,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2305,Z7680,Z2305,Z2305⟩,Z3109⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5258,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1658 96),(R Z6692 u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2475 112),Z3339⟩,⟨⟨Z1124,Z5666,Z1124,Z1124⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7083,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2724 113),Z3830⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4946,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1360,(R (R Z6174 u74 74) u77 77),Z1360,Z1360⟩,⟨(R u112 Z2071 112),(R (R (R Z7469 u41 41) u77 77) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5146,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1556 96),Z6470,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R Z7773 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3163⟩,⟨⟨Z1019,Z5288,Z1019,Z1019⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6839,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2552 113),Z3456⟩,⟨⟨Z1144,Z5798,Z1144,Z1144⟩,⟨Z1934,Z7133,Z1934,Z1934⟩,Z2769,Z3875⟩⟩,⟨⟨⟨Z386,Z5030,Z386,Z386⟩,⟨(R u32 Z1418 32),(R (R (R Z6267 u41 41) u75 75) u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,(R (R (R Z7549 u41 41) u105 105) u122 122),Z2189,Z2189⟩,Z3018⟩,⟨⟨Z777,Z5198,Z777,Z777⟩,⟨(R u96 Z1599 96),Z6582,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),(R (R Z7818 u41 41) u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3208⟩,⟨⟨Z1039,Z5330,Z1039,Z1039⟩,⟨Z1828,Z6887,Z1828,Z1828⟩,Z2628,Z3595⟩,⟨⟨Z1181,(R Z5970 u77 77),Z1181,Z1181⟩,⟨Z1971,Z7169,Z1971,Z1971⟩,Z2786,Z4753⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4763,Z158,Z158⟩,⟨Z1188,Z5998,Z1188,Z1188⟩,⟨Z1976,(R (R (R Z7220 u41 41) u74 74) u105 105),Z1976,Z1976⟩,Z2807⟩,⟨⟨Z471,Z5057,Z471,Z471⟩,⟨(R u32 Z1430 32),(R (R Z6282 u75 75) u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2209,Z7560,Z2209,Z2209⟩,Z3035⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5213,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z6606,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R Z7823 u41 41) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3232⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5376,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1838,(R (R (R Z6925 u41 41) u75 75) u105 105),Z1838,Z1838⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z3617⟩⟩,⟨⟨⟨Z262,Z4817,Z262,Z262⟩,⟨(R u32 Z1215 32),Z6066,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,(R Z7333 u75 75),Z2010,Z2010⟩,Z2832⟩,⟨⟨Z565,Z5077,Z565,Z565⟩,⟨Z1480,(R Z6346 u77 77),Z1480,Z1480⟩,⟨(R u112 Z2274 112),(R (R Z7653 u41 41) u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3075⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5240,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),(R (R Z6648 u41 41) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2456 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1100,Z5563,Z1100,Z1100⟩,⟨Z1864,(R (R Z7020 u41 41) u105 105),Z1864,Z1864⟩,Z2677,Z3758⟩⟩,⟨⟨⟨Z308,Z4921,Z308,Z308⟩,⟨(R u89 (R u73 Z1286 73) 89),Z6134,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u48 Z2032 48),(R (R (R Z7381 u41 41) u75 75) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2873⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5122,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1523 32),(R (R Z6424 u41 41) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,Z7744,Z2319,Z2319⟩,Z3133⟩,⟨⟨Z992,Z5263,Z992,Z992⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6724 u41 41) u105 105),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2480 112),Z3399⟩,⟨⟨Z1129,Z5720,Z1129,Z1129⟩,⟨(R Z1918 u97 97),Z7097,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2748,Z3837⟩⟩,⟨⟨⟨Z354,Z4974,Z354,Z354⟩,⟨Z1380,(R (R (R Z6206 u41 41) u74 74) u105 105),Z1380,Z1380⟩,⟨Z2150,(R Z7482 u77 77),Z2150,Z2150⟩,(R u57 Z2956 57)⟩,⟨⟨Z737,Z5161,Z737,Z737⟩,⟨(R u96 Z1561 96),Z6486,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R (R Z7780 u41 41) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3175⟩,⟨⟨Z1025,Z5298,Z1025,Z1025⟩,⟨Z1808,(R (R Z6856 u41 41) u105 105),Z1808,Z1808⟩,(R u113 Z2602 113),Z3512⟩,⟨⟨Z1154,Z5875,Z1154,Z1154⟩,⟨Z1954,Z7139,Z1954,Z1954⟩,Z2775,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4773,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1192,Z6006,Z1192,Z1192⟩,⟨Z1989,(R Z7257 u74 74),Z1989,Z1989⟩,(R (R Z2812 u51 51) u183 183)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5061,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1444 96),(R Z6302 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z7590 u41 41) u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3045⟩,⟨⟨Z883,Z5220,Z883,Z883⟩,⟨(R u96 Z1608 96),Z6626,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7827 u41 41) u105 105) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3248⟩,⟨⟨Z1070,Z5436,Z1070,Z1070⟩,⟨Z1846,Z6958,Z1846,Z1846⟩,Z2661,Z3654⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4854,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1229 96),(R (R Z6075 u41 41) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2017,(R Z7353 u75 75),Z2017,Z2017⟩,Z2836⟩,⟨⟨Z590,Z5089,Z590,Z590⟩,⟨(R Z1489 u25 25),(R (R Z6373 u41 41) u105 105),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2281 112),(R (R Z7667 u41 41) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3100 u122 122)⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5247,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1648 96),Z6658,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2462 48),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1105,Z5592,Z1105,Z1105⟩,⟨Z1868,Z7027,Z1868,Z1868⟩,(R u113 Z2708 113),Z3762⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4927,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1321,(R (R Z6143 u41 41) u105 105),Z1321,Z1321⟩,⟨(R u48 Z2050 48),(R (R (R Z7416 u41 41) u77 77) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2890⟩,⟨⟨Z678,Z5139,Z678,Z678⟩,⟨(R u32 Z1533 32),Z6454,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R (R Z7751 u41 41) u105 105) u122 122),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3147⟩,⟨⟨Z1005,Z5267,Z1005,Z1005⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z6772 u41 41) u75 75) u105 105),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2487 112),Z3436⟩,⟨⟨Z1137,Z5743,Z1137,Z1137⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7111 u41 41) u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z3860⟩⟩,⟨⟨⟨Z374,Z4992,Z374,Z374⟩,⟨Z1395,(R Z6238 u75 75),Z1395,Z1395⟩,⟨Z2155,Z7511,Z2155,Z2155⟩,Z2999⟩,⟨⟨Z747,Z5178,Z747,Z747⟩,⟨(R u32 Z1575 32),(R (R Z6542 u41 41) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R (R Z7798 u41 41) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3182⟩,⟨⟨Z1030,Z5304,Z1030,Z1030⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6865 u41 41) u105 105),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u113 Z2612 113),Z3533⟩,⟨⟨Z1165,Z5907,Z1165,Z1165⟩,⟨Z1959,(R (R Z7152 u41 41) u105 105),Z1959,Z1959⟩,Z2779,Z3885⟩⟩⟩,⟨⟨⟨⟨Z186,Z4779,Z186,Z186⟩,⟨Z1196,Z6022,Z1196,Z1196⟩,⟨Z1996,(R (R (R Z7273 u41 41) u74 74) u105 105),Z1996,Z1996⟩,Z2821⟩,⟨⟨Z518,Z5065,Z518,Z518⟩,⟨(R u96 Z1451 96),(R (R (R Z6322 u41 41) u77 77) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R Z7612 u41 41) u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,(R Z3049 u121 121)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5227,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1629 32),(R (R Z6635 u41 41) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7831 u41 41) u105 105) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3252⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5524,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1852,(R (R Z6994 u41 41) u105 105),Z1852,Z1852⟩,Z2669,Z3679⟩⟩,⟨⟨⟨Z289,Z4868,Z289,Z289⟩,⟨(R u96 Z1238 96),(R Z6090 u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,(R Z7362 u75 75),Z2021,Z2021⟩,Z2840⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5097,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u89 Z1503 89),Z6386,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2292,(R (R Z7671 u41 41) u105 105),Z2292,Z2292⟩,Z3105⟩,⟨⟨Z969,Z5254,Z969,Z969⟩,⟨(R u96 Z1653 96),Z6674,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2472 112),Z3333⟩,⟨⟨Z1119,Z5644,Z1119,Z1119⟩,⟨Z1873,(R Z7058 u75 75),Z1873,Z1873⟩,(R u113 Z2718 113),Z3827⟩⟩,⟨⟨⟨Z335,Z4936,Z335,Z335⟩,⟨(R u89 Z1335 89),(R Z6158 u122 122),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2065 112),(R (R (R Z7454 u41 41) u77 77) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 (R u49 Z2898 49) 57)⟩,⟨⟨Z697,Z5143,Z697,Z697⟩,⟨(R u96 Z1547 96),(R (R Z6466 u41 41) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,(R (R Z7769 u41 41) u105 105),Z2348,Z2348⟩,(R Z3156 u121 121)⟩,⟨⟨Z1016,Z5277,Z1016,Z1016⟩,⟨Z1765,Z6814,Z1765,Z1765⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3452⟩,⟨⟨Z1141,Z5764,Z1141,Z1141⟩,⟨Z1930,Z7128,Z1930,Z1930⟩,Z2763,Z3864⟩⟩,⟨⟨⟨Z380,Z5001,Z380,Z380⟩,⟨Z1404,(R Z6262 u75 75),Z1404,Z1404⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R Z7546 u41 41) u105 105),(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,Z3009⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5186,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u32 Z1580 32),Z6570,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R (R Z7802 u41 41) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3194⟩,⟨⟨Z1036,Z5309,Z1036,Z1036⟩,⟨Z1821,Z6874,Z1821,Z1821⟩,(R u113 Z2616 113),Z3572⟩,⟨⟨Z1177,Z5958,Z1177,Z1177⟩,⟨Z1967,(R (R Z7156 u41 41) u105 105),Z1967,Z1967⟩,Z2783,Z4745⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4804,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1200,(R Z6042 u77 77),Z1200,Z1200⟩,⟨Z2004,(R (R (R Z7277 u41 41) u74 74) u105 105),Z2004,Z2004⟩,Z2828⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5069,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1458 96),(R Z6330 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R (R Z7616 u41 41) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3055⟩,⟨⟨Z927,Z5231,Z927,Z927⟩,⟨(R u32 Z1636 32),(R (R (R Z6642 u41 41) u105 105) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),Z7845,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3259⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5543,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1857,(R (R Z7016 u41 41) u105 105),Z1857,Z1857⟩,Z2673,Z3719⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4904,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1245 96),(R Z6110 u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2026,(R (R (R Z7377 u41 41) u75 75) u105 105),Z2026,Z2026⟩,Z2865⟩,⟨⟨Z634,Z5104,Z634,Z634⟩,⟨(R Z1516 u77 77),Z6418,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2310,Z7733,Z2310,Z2310⟩,Z3115⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5259,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1712,Z6694,Z1712,Z1712⟩,(R u112 Z2476 112),Z3392⟩,⟨⟨Z1125,Z5694,Z1125,Z1125⟩,⟨Z1899,Z7087,Z1899,Z1899⟩,(R u113 Z2725 113),Z3831⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4953,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1368,(R Z6178 u74 74),Z1368,Z1368⟩,⟨(R u112 Z2073 112),(R (R (R Z7470 u41 41) u77 77) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z723 u74 74),Z5147,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1557 96),Z6474,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R (R Z7776 u41 41) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3164⟩,⟨⟨Z1021,Z5289,Z1021,Z1021⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6840,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2554 113),Z3460⟩,⟨⟨Z1145,Z5800,Z1145,Z1145⟩,⟨Z1943,(R Z7134 u122 122),Z1943,Z1943⟩,Z2770,Z3876⟩⟩,⟨⟨⟨Z391,Z5042,Z391,Z391⟩,⟨(R u32 Z1419 32),(R Z6270 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2198,(R (R Z7550 u41 41) u105 105),Z2198,Z2198⟩,Z3030⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5201,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z6586,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2399,(R (R Z7819 u41 41) u105 105),Z2399,Z2399⟩,(R Z3210 u122 122)⟩,⟨⟨Z1040,Z5353,Z1040,Z1040⟩,⟨Z1832,Z6889,Z1832,Z1832⟩,Z2645,Z3596⟩,⟨⟨Z1184,Z5974,Z1184,Z1184⟩,⟨Z1972,(R (R (R (R Z7181 u41 41) u74 74) u75 75) u105 105),Z1972,Z1972⟩,Z2787,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4766,Z159,Z159⟩,⟨Z1189,(R (R Z6001 u41 41) u105 105),Z1189,Z1189⟩,⟨Z1977,(R (R (R Z7231 u41 41) u74 74) u105 105),Z1977,Z1977⟩,(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨⟨Z472,Z5058,Z472,Z472⟩,⟨(R u32 Z1431 32),(R Z6286 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2212 u41 41),Z7563,(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3042⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5216,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z6614,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7824 u41 41) u105 105) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3233⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5378,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1843,(R Z6926 u75 75),Z1843,Z1843⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z3618⟩⟩,⟨⟨⟨Z263,Z4818,Z263,Z263⟩,⟨(R u32 Z1216 32),Z6070,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,(R Z7335 u75 75),Z2014,Z2014⟩,Z2833⟩,⟨⟨Z567,Z5078,Z567,Z567⟩,⟨Z1482,Z6350,Z1482,Z1482⟩,⟨(R u112 Z2275 112),(R (R Z7660 u41 41) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3077⟩,⟨⟨Z936,Z5241,Z936,Z936⟩,⟨(R u96 Z1645 96),(R (R Z6650 u41 41) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2457 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1101,Z5564,Z1101,Z1101⟩,⟨Z1865,(R (R Z7021 u41 41) u105 105),Z1865,Z1865⟩,Z2678,Z3759⟩⟩,⟨⟨⟨Z309,Z4923,Z309,Z309⟩,⟨(R u89 (R u73 Z1292 73) 89),Z6138,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u48 Z2039 48),(R (R (R Z7382 u41 41) u75 75) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2876⟩,⟨⟨Z671,Z5127,Z671,Z671⟩,⟨(R u32 Z1530 32),Z6426,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,(R (R Z7748 u41 41) u105 105),Z2329,Z2329⟩,Z3135⟩,⟨⟨Z993,Z5264,Z993,Z993⟩,⟨Z1749,Z6738,Z1749,Z1749⟩,(R u112 Z2481 112),Z3432⟩,⟨⟨Z1131,Z5727,Z1131,Z1131⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7100 u41 41) u105 105),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2749,Z3841⟩⟩,⟨⟨⟨Z359,Z4979,Z359,Z359⟩,⟨(R Z1383 u25 25),(R (R (R Z6207 u41 41) u74 74) u105 105),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2151,(R Z7485 u77 77),Z2151,Z2151⟩,Z2958⟩,⟨⟨Z738,Z5167,Z738,Z738⟩,⟨Z1570,Z6488,Z1570,Z1570⟩,⟨(R u48 Z2364 48),(R (R Z7781 u41 41) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3176⟩,⟨⟨Z1027,Z5299,Z1027,Z1027⟩,⟨(R Z1812 u97 97),Z6859,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2603 113),Z3514⟩,⟨⟨Z1160,Z5879,Z1160,Z1160⟩,⟨Z1955,(R (R Z7145 u41 41) u105 105),Z1955,Z1955⟩,Z2776,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4774,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1193,Z6010,Z1193,Z1193⟩,⟨Z1990,(R (R (R Z7258 u41 41) u74 74) u105 105),Z1990,Z1990⟩,(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5062,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1445 96),(R Z6314 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2238 u75 75) u105 105),Z7593,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,(R Z3046 u121 121)⟩,⟨⟨Z894,Z5223,Z894,Z894⟩,⟨Z1624,(R (R Z6630 u41 41) u105 105),Z1624,Z1624⟩,⟨(R u48 Z2411 48),(R (R Z7828 u41 41) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3249⟩,⟨⟨Z1072,Z5459,Z1072,Z1072⟩,⟨Z1847,(R (R Z6964 u41 41) u105 105),Z1847,Z1847⟩,Z2664,Z3658⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4860,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1232 96),(R (R Z6076 u41 41) u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,(R Z7354 u75 75),Z2018,Z2018⟩,Z2837⟩,⟨⟨Z591,Z5091,Z591,Z591⟩,⟨(R u89 Z1497 89),(R (R Z6374 u41 41) u105 105),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2285 112),(R (R Z7668 u41 41) u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3101 u122 122)⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5248,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1649 96),(R Z6662 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2466 48),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1108,Z5603,Z1108,Z1108⟩,⟨Z1869,(R Z7028 u122 122),Z1869,Z1869⟩,(R u113 Z2712 113),Z3763⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4931,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1324,Z6146,Z1324,Z1324⟩,⟨(R u112 Z2058 112),(R (R (R Z7427 u41 41) u77 77) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2891⟩,⟨⟨Z679,Z5140,Z679,Z679⟩,⟨(R u32 Z1534 32),Z6458,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2345 u77 77),(R (R Z7752 u41 41) u105 105),(R Z2345 u77 77),(R Z2345 u77 77)⟩,(R Z3152 u121 121)⟩,⟨⟨Z1008,Z5269,Z1008,Z1008⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z6786 u41 41) u77 77) u105 105),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u113 Z2506 113),Z3437⟩,⟨⟨Z1138,Z5744,Z1138,Z1138⟩,⟨Z1924,Z7112,Z1924,Z1924⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z3861⟩⟩,⟨⟨⟨Z377,Z4996,Z377,Z377⟩,⟨(R u89 Z1397 89),(R Z6242 u75 75),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2156,(R (R Z7524 u41 41) u105 105),Z2156,Z2156⟩,(R u57 Z3000 57)⟩,⟨⟨Z748,Z5183,Z748,Z748⟩,⟨(R u32 Z1576 32),(R (R Z6543 u41 41) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R (R Z7799 u41 41) u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3184⟩,⟨⟨Z1031,Z5305,Z1031,Z1031⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R (R Z6866 u41 41) u105 105) u122 122),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u113 Z2613 113),Z3534⟩,⟨⟨Z1167,(R Z5943 u122 122),Z1167,Z1167⟩,⟨Z1960,(R (R Z7153 u41 41) u105 105),Z1960,Z1960⟩,Z2780,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4782,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1197,Z6026,Z1197,Z1197⟩,⟨Z1997,(R (R (R Z7274 u41 41) u74 74) u105 105),Z1997,Z1997⟩,Z2822⟩,⟨⟨Z519,Z5066,Z519,Z519⟩,⟨(R u96 Z1452 96),(R (R (R Z6323 u41 41) u77 77) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R (R Z7613 u41 41) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3051 u121 121)⟩,⟨⟨Z920,Z5228,Z920,Z920⟩,⟨(R u32 Z1631 32),(R (R Z6638 u41 41) u105 105),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2431 112),(R (R Z7832 u41 41) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3254⟩,⟨⟨(R Z1090 u81 81),Z5526,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1853,Z6997,Z1853,Z1853⟩,Z2670,Z3680⟩⟩,⟨⟨⟨Z293,Z4880,Z293,Z293⟩,⟨(R u96 Z1241 96),Z6094,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2022,(R (R (R Z7363 u41 41) u75 75) u105 105),Z2022,Z2022⟩,Z2841⟩,⟨⟨Z621,Z5098,Z621,Z621⟩,⟨(R u89 Z1505 89),Z6402,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2295,(R (R Z7672 u41 41) u105 105),Z2295,Z2295⟩,(R u57 Z3106 57)⟩,⟨⟨Z980,Z5255,Z980,Z980⟩,⟨(R u96 Z1655 96),(R Z6678 u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2473 112),Z3335⟩,⟨⟨Z1121,Z5645,Z1121,Z1121⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z7061 u41 41) u75 75) u105 105),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2719 113),Z3828⟩⟩,⟨⟨⟨Z336,Z4940,Z336,Z336⟩,⟨(R u89 Z1338 89),Z6162,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2067 112),(R (R (R Z7461 u41 41) u77 77) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 (R u49 Z2904 49) 57)⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5144,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1548 96),(R (R Z6467 u41 41) u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z7770,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3157 u121 121)⟩,⟨⟨Z1017,Z5280,Z1017,Z1017⟩,⟨Z1770,Z6819,Z1770,Z1770⟩,(R u113 Z2549 113),Z3454⟩,⟨⟨Z1142,Z5767,Z1142,Z1142⟩,⟨Z1931,Z7129,Z1931,Z1931⟩,Z2764,Z3873⟩⟩,⟨⟨⟨Z382,Z5007,Z382,Z382⟩,⟨(R Z1411 u75 75),(R (R (R Z6265 u41 41) u75 75) u105 105),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R Z7547 u41 41) u105 105),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5196,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u32 Z1581 32),(R (R Z6574 u41 41) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),Z7804,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R Z3206 u122 122)⟩,⟨⟨Z1037,Z5312,Z1037,Z1037⟩,⟨Z1822,Z6876,Z1822,Z1822⟩,(R u113 Z2617 113),Z3589⟩,⟨⟨Z1178,(R Z5962 u74 74),Z1178,Z1178⟩,⟨Z1969,(R (R Z7157 u41 41) u105 105),Z1969,Z1969⟩,Z2784,Z4749⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z4808,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1203 32),Z6046,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2006,(R (R (R (R Z7300 u41 41) u75 75) u77 77) u105 105),Z2006,Z2006⟩,Z2829⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5070,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1466,(R Z6334 u77 77),Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R (R Z7617 u41 41) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3056⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5233,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1640 32),(R (R (R Z6643 u41 41) u105 105) u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2435 112),Z3260⟩,⟨⟨Z1095,Z5547,Z1095,Z1095⟩,⟨Z1858,(R (R Z7017 u41 41) u105 105),Z1858,Z1858⟩,Z2674,Z3724⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4906,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1247 96),Z6114,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2027,(R (R (R Z7378 u41 41) u75 75) u105 105),Z2027,Z2027⟩,Z2866⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5107,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1520 32),(R (R Z6421 u41 41) u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2311,(R (R Z7734 u41 41) u105 105),Z2311,Z2311⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5260,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1723,Z6696,Z1723,Z1723⟩,(R u112 Z2477 112),Z3394⟩,⟨⟨Z1126,Z5695,Z1126,Z1126⟩,⟨Z1900,(R (R Z7088 u41 41) u105 105),Z1900,Z1900⟩,(R u113 Z2726 113),Z3832⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4959,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1370,(R Z6198 u74 74),Z1370,Z1370⟩,⟨(R u112 Z2074 112),(R (R (R (R Z7471 u41 41) u77 77) u105 105) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u57 Z2950 57)⟩,⟨⟨Z724,Z5152,Z724,Z724⟩,⟨(R u96 Z1558 96),Z6478,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R (R Z7777 u41 41) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3165⟩,⟨⟨Z1022,Z5290,Z1022,Z1022⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z6841 u41 41) u105 105),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2555 113),Z3462⟩,⟨⟨Z1146,Z5824,Z1146,Z1146⟩,⟨Z1948,Z7136,Z1948,Z1948⟩,Z2771,Z3877⟩⟩,⟨⟨⟨Z403,Z5043,Z403,Z403⟩,⟨(R u32 Z1424 32),(R Z6272 u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2199,(R (R Z7551 u41 41) u105 105),Z2199,Z2199⟩,Z3031⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5202,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z6594,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7820 u41 41) u105 105) u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3211⟩,⟨⟨Z1041,Z5357,Z1041,Z1041⟩,⟨Z1833,(R (R Z6894 u41 41) u105 105),Z1833,Z1833⟩,Z2646,Z3614⟩,⟨⟨Z1185,Z5978,Z1185,Z1185⟩,⟨Z1973,(R (R (R (R Z7195 u41 41) u74 74) u77 77) u105 105),Z1973,Z1973⟩,Z2795,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4768,Z160,Z160⟩,⟨Z1190,(R (R Z6002 u41 41) u105 105),Z1190,Z1190⟩,⟨Z1978,(R Z7248 u74 74),Z1978,Z1978⟩,(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨⟨Z475,Z5059,Z475,Z475⟩,⟨(R u32 Z1432 32),(R Z6290 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,Z7568,Z2223,Z2223⟩,Z3043⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5217,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),(R Z6618 u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R (R Z7825 u41 41) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3234⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5380,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1844,(R (R (R Z6939 u41 41) u77 77) u105 105),Z1844,Z1844⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z3619⟩⟩,⟨⟨⟨Z267,Z4822,Z267,Z267⟩,⟨(R u32 Z1218 32),(R (R Z6073 u41 41) u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,(R (R (R Z7336 u41 41) u75 75) u105 105),Z2015,Z2015⟩,Z2834⟩,⟨⟨Z586,Z5083,Z586,Z586⟩,⟨Z1486,Z6354,Z1486,Z1486⟩,⟨(R u112 Z2279 112),Z7663,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3078⟩,⟨⟨Z941,Z5242,Z941,Z941⟩,⟨(R u96 Z1646 96),(R (R Z6652 u41 41) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2458 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1102,Z5565,Z1102,Z1102⟩,⟨Z1866,Z7023,Z1866,Z1866⟩,Z2679,Z3760⟩⟩,⟨⟨⟨Z310,Z4924,Z310,Z310⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R Z6141 u41 41) u105 105),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),(R Z7391 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2887⟩,⟨⟨Z676,Z5133,Z676,Z676⟩,⟨(R u32 Z1531 32),Z6434,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,(R (R Z7749 u41 41) u105 105),Z2335,Z2335⟩,Z3141⟩,⟨⟨Z996,Z5265,Z996,Z996⟩,⟨Z1750,(R (R Z6741 u41 41) u105 105),Z1750,Z1750⟩,(R u112 Z2483 112),Z3433⟩,⟨⟨Z1133,Z5733,Z1133,Z1133⟩,⟨(R (R Z1920 u69 69) u97 97),Z7108,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2750,Z3858⟩⟩,⟨⟨⟨Z365,Z4985,Z365,Z365⟩,⟨(R u89 Z1388 89),(R Z6210 u74 74),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2152,(R (R Z7494 u41 41) u105 105),Z2152,Z2152⟩,Z2959⟩,⟨⟨Z739,Z5173,Z739,Z739⟩,⟨(R u32 Z1573 32),Z6538,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z7783,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3180⟩,⟨⟨Z1028,Z5302,Z1028,Z1028⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6863 u41 41) u105 105),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u113 Z2604 113),Z3515⟩,⟨⟨Z1161,Z5883,Z1161,Z1161⟩,⟨Z1956,Z7146,Z1956,Z1956⟩,Z2777,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4775,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1194,Z6014,Z1194,Z1194⟩,⟨Z1992,(R (R (R Z7265 u41 41) u74 74) u105 105),Z1992,Z1992⟩,Z2817⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5063,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1446 96),(R Z6318 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z7598 u41 41) u105 105),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,(R Z3047 u121 121)⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5224,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1627 32),(R (R Z6633 u41 41) u105 105),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),(R (R Z7829 u41 41) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3250⟩,⟨⟨Z1077,Z5495,Z1077,Z1077⟩,⟨Z1848,(R (R Z6975 u41 41) u105 105),Z1848,Z1848⟩,Z2666,Z3675⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4862,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1235 96),Z6078,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2019,(R (R (R Z7355 u41 41) u75 75) u105 105),Z2019,Z2019⟩,Z2838⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5095,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u89 Z1499 89),(R (R Z6375 u41 41) u105 105),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2286 112),(R (R Z7669 u41 41) u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3103⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5251,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1650 96),Z6666,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2468 48),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1113,Z5633,Z1113,Z1113⟩,⟨Z1870,Z7030,Z1870,Z1870⟩,(R u113 Z2713 113),Z3764⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4932,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1325,Z6150,Z1325,Z1325⟩,⟨(R u112 Z2061 112),(R Z7444 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2892⟩,⟨⟨Z680,Z5141,Z680,Z680⟩,⟨(R u32 Z1535 32),Z6462,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7753 u41 41) u105 105),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,(R Z3153 u121 121)⟩,⟨⟨Z1014,Z5271,Z1014,Z1014⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6799 u41 41) u105 105),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u113 Z2507 113),Z3439⟩,⟨⟨Z1139,Z5745,Z1139,Z1139⟩,⟨Z1925,Z7113,Z1925,Z1925⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z3862⟩⟩,⟨⟨⟨Z378,Z4998,Z378,Z378⟩,⟨(R u89 Z1399 89),(R Z6254 u75 75),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R Z7532 u41 41) u105 105),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3005⟩,⟨⟨Z749,Z5184,Z749,Z749⟩,⟨(R u32 Z1577 32),(R Z6558 u122 122),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z7800 u41 41) u105 105) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3192⟩,⟨⟨Z1034,Z5306,Z1034,Z1034⟩,⟨Z1818,(R (R Z6867 u41 41) u105 105),Z1818,Z1818⟩,(R u113 Z2614 113),Z3536⟩,⟨⟨Z1173,Z5951,Z1173,Z1173⟩,⟨Z1962,(R (R Z7154 u41 41) u105 105),Z1962,Z1962⟩,Z2781,Z4733⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4789,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1198,Z6030,Z1198,Z1198⟩,⟨Z1999,(R (R (R (R Z7275 u41 41) u74 74) u105 105) u122 122),Z1999,Z1999⟩,Z2823⟩,⟨⟨Z522,Z5067,Z522,Z522⟩,⟨(R u96 Z1456 96),(R (R (R Z6324 u41 41) u77 77) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R (R Z7614 u41 41) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3052⟩,⟨⟨Z922,Z5229,Z922,Z922⟩,⟨(R u32 Z1632 32),(R (R Z6639 u41 41) u105 105),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2432 112),Z7835,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3255⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5531,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1854,(R (R Z7002 u41 41) u105 105),Z1854,Z1854⟩,Z2671,Z3684⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4881,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z6098,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2024,(R (R (R Z7370 u41 41) u75 75) u105 105),Z2024,Z2024⟩,Z2852⟩,⟨⟨Z622,Z5100,Z622,Z622⟩,⟨Z1507,Z6404,Z1507,Z1507⟩,⟨Z2304,Z7676,Z2304,Z2304⟩,Z3108⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5257,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1656 96),Z6686,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2474 112),Z3337⟩,⟨⟨Z1122,Z5658,Z1122,Z1122⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R Z7075 u41 41) u77 77) u105 105),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2720 113),Z3829⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4942,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1359 u74 74) u122 122),Z6166,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u112 Z2070 112),(R (R (R Z7468 u41 41) u77 77) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 (R (R Z2916 u25 25) u41 41) 57)⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5145,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1549 96),(R (R Z6468 u41 41) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z7772,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3158⟩,⟨⟨Z1018,Z5287,Z1018,Z1018⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6822 u41 41) u105 105),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R u113 Z2551 113),Z3455⟩,⟨⟨Z1143,Z5785,Z1143,Z1143⟩,⟨Z1932,(R (R Z7130 u41 41) u105 105),Z1932,Z1932⟩,Z2768,Z3874⟩⟩,⟨⟨⟨Z385,Z5015,Z385,Z385⟩,⟨(R u32 Z1414 32),(R (R (R Z6266 u41 41) u75 75) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R Z7548 u41 41) u105 105),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z774 u77 77),Z5197,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1582 32),Z6578,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),Z7806,(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R Z3207 u122 122)⟩,⟨⟨Z1038,Z5317,Z1038,Z1038⟩,⟨Z1824,Z6880,Z1824,Z1824⟩,Z2626,Z3591⟩,⟨⟨Z1180,(R Z5966 u75 75),Z1180,Z1180⟩,⟨Z1970,Z7159,Z1970,Z1970⟩,Z2785,Z4751⟩⟩⟩,⟨⟨⟨⟨Z247,Z4811,Z247,Z247⟩,⟨(R u32 Z1206 32),Z6048,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,(R (R (R Z7313 u41 41) u75 75) u105 105),Z2007,Z2007⟩,Z2830⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5071,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1474,(R (R Z6338 u77 77) u122 122),Z1474,Z1474⟩,⟨(R u112 Z2269 112),(R (R Z7645 u41 41) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3061⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5235,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1642 32),(R (R (R Z6644 u41 41) u105 105) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2436 112),Z3261⟩,⟨⟨Z1096,Z5551,Z1096,Z1096⟩,⟨Z1859,(R (R Z7018 u41 41) u105 105),Z1859,Z1859⟩,Z2675,Z3733⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4910,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1281 89),Z6118,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2028,(R (R (R Z7379 u41 41) u75 75) u105 105),Z2028,Z2028⟩,Z2867⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5110,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1521 32),(R (R Z6422 u41 41) u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,(R Z7738 u122 122),Z2315,Z2315⟩,Z3121⟩,⟨⟨Z989,Z5261,Z989,Z989⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6698,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2478 112),Z3395⟩,⟨⟨Z1127,Z5697,Z1127,Z1127⟩,⟨Z1905,Z7090,Z1905,Z1905⟩,Z2731,Z3833⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4971,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1377,(R Z6202 u74 74),Z1377,Z1377⟩,⟨(R u112 Z2076 112),(R (R (R Z7472 u41 41) u77 77) u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z2952 57)⟩,⟨⟨Z735,Z5158,Z735,Z735⟩,⟨(R u96 Z1559 96),(R Z6482 u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R Z7778 u41 41) u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3166⟩,⟨⟨Z1023,Z5293,Z1023,Z1023⟩,⟨Z1796,Z6848,Z1796,Z1796⟩,(R u113 Z2558 113),Z3465⟩,⟨⟨Z1147,Z5838,Z1147,Z1147⟩,⟨Z1950,Z7137,Z1950,Z1950⟩,Z2773,Z3878⟩⟩,⟨⟨⟨Z404,Z5046,Z404,Z404⟩,⟨(R u32 Z1425 32),(R Z6274 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2207,Z7555,Z2207,Z2207⟩,Z3032⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5203,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z6598,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R (R Z7821 u41 41) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3222⟩,⟨⟨Z1042,Z5368,Z1042,Z1042⟩,⟨Z1834,Z6896,Z1834,Z1834⟩,Z2647,Z3615⟩,⟨⟨Z1186,Z5982,Z1186,Z1186⟩,⟨Z1974,(R (R Z7196 u74 74) u77 77),Z1974,Z1974⟩,Z2796,Z4761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33955 ok33955)
