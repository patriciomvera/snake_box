import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s36615 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3375377) (lf 909809593604456470) (lf 1106053)) (node (lf 1302559) (lf 7379454319987958022172) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 9298122896727891165262) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 675614716399370248) (lf 6376087631) (lf 6376087631))) (node (node (lf 614427) (lf 3211591) (lf 8781532974780047196196) (lf 614427)) (node (lf 57727112241189) (lf 8043600158137004769310) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 725160913262510092) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 8559964867118130970636) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 3187075) (lf 9224434997425697816650) (lf 79724190736521)) (node (lf 131404458745999) (lf 8855392010868080934952) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556239) (lf 1157516373765963798) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452495) (lf 8559964868217642598414) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6715326495144419672198) (lf 7896107262643771342864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 8855392018564662329398) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 909834887673495620) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 8707556838504631844884) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 8707601877799440515098) (lf 13221798021)) (node (lf 7010483411371519295630) (lf 9371765730346996776988) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105533) (lf 9371927891819419615318) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 8560027915313891016712) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552868493) (lf 3277139) (lf 9224434976534976888868) (lf 112711552868493)) (node (lf 128104447385737) (lf 8043735266125826129950) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 1157552656979132428) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 738667310205927436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46731190542357) (lf 878304192522305566) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879653521) (lf 8855355984270085161004) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 738678859909857306) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 7453223274187839537166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6789122479188201341064) (lf 8043483061248158040088) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16845873339) (lf 9371864826031473524794) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 1157554859894734918) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663316666) (lf 9224254823753788719124) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 40134926016521) (lf 3260711) (lf 8781532969282489057306) (lf 40134926016521)) (node (lf 1315079681447624741) (lf 9371864809538799108124) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521434181) (lf 88520082333708) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105565) (lf 1044909887320637448) (lf 2105565) (lf 2105565))) (node (node (lf 43433863553039) (lf 3490145) (lf 9224434977634488516646) (lf 43433863553039)) (node (lf 59926403915789) (lf 8855220874082240544808) (lf 59926403915789) (lf 59926403915789)) (node (lf 981897982156300482) (lf 1157533965415399438) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1639378441600868396) (lf 7453376395475658784780) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 117110136316053) (lf 9371630615761105649680) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622741) (lf 9371864819434403758126) (lf 12416622741) (lf 12416622741)) (node (lf 16174948559) (lf 1157555956453589018) (lf 16174948559) (lf 16174948559)) (node (lf 15369674933) (lf 9224254820455253835790) (lf 15369674933) (lf 15369674933))) (node (node (lf 87421711769747) (lf 7822203197156533583896) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107765) (lf 9372062984415078187066) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 127554154201170) (lf 138003676356811) (lf 138003676356811)) (node (lf 14093889002893577404478) (lf 6125012669280108625942) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 110512261111941) (lf 3506491) (lf 8707908122574102265882) (lf 110512261111941)) (node (lf 1324087980348211239) (lf 6715371534432717832222) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 882794046778015752) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1941733) (lf 5534689831825006821388) (lf 1941733) (lf 1941733))) (node (node (lf 927837190414786694) (lf 3309935) (lf 909835981883523142) (lf 927837190414786694)) (node (lf 130303739076749) (lf 9297996775047603634216) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1157515274120101908) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399170220) (lf 9224443970540092112908) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1252047977422454807) (lf 6862945479326081286160) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639127) (lf 8043618184630142189620) (lf 12416639127) (lf 12416639127)) (node (lf 14564368581) (lf 1157562554194542628) (lf 14564368581) (lf 14564368581)) (node (lf 139654621610198) (lf 9224443971639603740686) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 33537051025421) (lf 6198817663272125448220) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 9298276015816687157320) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 630578720125583368) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 9224110709665224228886) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 1044917583902031894) (lf 1597575)) (node (lf 34636696870927) (lf 8043555121041219354652) (lf 34636696870927) (lf 34636696870927)) (node (lf 499769) (lf 9371927887421373104206) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 7231817306008113594376) (lf 8523604055) (lf 8523604055))) (node (node (lf 3020038157) (lf 3342663) (lf 8707755005684329529380) (lf 3020038157)) (node (lf 57728185999397) (lf 7896044219945569435678) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 725164211797442572) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 6125012663782550487052) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316510998665) (lf 3416479) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288702993) (lf 8855419032465845207080) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465358) (lf 909815645481811990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788341966) (lf 6051225688587089690638) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7896026205551489900678) (lf 9298077826646756917264) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622761) (lf 8855419040162426601526) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 1157552660737228868) (lf 5973401625) (lf 5973401625)) (node (lf 8389615707) (lf 7305649324896429572116) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 7305658335394219212826) (lf 11208302727)) (node (lf 8191210140627843072142) (lf 7896044218846057807900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1450145) (lf 9150666044325327929434) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 9224119709167897591816) (lf 778329) (lf 778329))) (node (node (lf 774704907479523460) (lf 3490133) (lf 9224254833649393369126) (lf 774704907479523460)) (node (lf 8560118009301034123428) (lf 8855419026968287068190) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 1157562552583929868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 7231871351402665394188) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1243039680132481045) (lf 1144026468625399884) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12282405011) (lf 9371900847131911159852) (lf 12282405011) (lf 12282405011)) (node (lf 1712209) (lf 882794047985975322) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 9224110705267177717774) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7969822190145161560200) (lf 7895918115857467949080) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325083) (lf 8855392020763685584954) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978075) (lf 1126008767151816774) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732019261) (lf 9224263830953043476500) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1188989886728896521) (lf 3391789) (lf 8560181047596826542106) (lf 1188989886728896521)) (node (lf 99517413531813) (lf 8855392004271011168284) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 141303082745889) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777825) (lf 9224443968341068857352) (lf 1777825) (lf 1777825))) (node (node (lf 43433863667727) (lf 3211625) (lf 9224263857341322543172) (lf 43433863667727)) (node (lf 90673421238059478307602444) (lf 7379508369780556333096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 78073983287310) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 8781541968785162420236) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283269) (lf 7379400270195359711248) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548469) (lf 9298086850338686091310) (lf 1548469) (lf 1548469)) (node (lf 14027432081) (lf 882795697723179044) (lf 14027432081) (lf 14027432081)) (node (lf 136354744402100) (lf 9224263827654508593166) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 120409073885339) (lf 8043618169236979400728) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 8855365006862502707272) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051466) (lf 141304022384722) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 17114816703) (lf 693636811490279446) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 110512261243017) (lf 3440961) (lf 9224443978236673507354) (lf 110512261243017)) (node (lf 100617059377319) (lf 7895963155152276619294) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 909815644542287880) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876133) (lf 7453151215494289850380) (lf 1876133) (lf 1876133))) (node (node (lf 9346855575561) (lf 3441009) (lf 1062958370959016006) (lf 9346855575561)) (node (lf 61027123585063) (lf 7822320299542938452008) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306960629963) (lf 909815645347594260) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826572574767) (lf 6124985643284297842702) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615582834835) (lf 8043537100045640073232) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564855) (lf 8855392017465150701620) (lf 1564855) (lf 1564855)) (node (lf 1761367) (lf 1157533967026012198) (lf 1761367) (lf 1761367)) (node (lf 139653413519542) (lf 7305586274501646270484) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 85837127537679366701088780) (lf 6715326497336932417564) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8523341879) (lf 9371873843126332932172) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 5682236760618164142088) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 747680007018823702) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 10000343173) (lf 3277079) (lf 9224434968838395494422) (lf 10000343173)) (node (lf 52228882882575) (lf 8043564128240474112028) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 9298276019115222040654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 8559982879317617229832) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957921293) (lf 3195211) (lf 8560199067492894195748) (lf 24740957921293)) (node (lf 101716168335525) (lf 9297996769550045495326) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 747686058225090572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361843598065704) (lf 693631313932140556) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 7583703057) (lf 9150666016837537234984) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 1044923634303172630) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144045712428351662) (lf 7453178238191565750286) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 31337759301641) (lf 9298275985030361579536) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622825) (lf 9372026953419035902006) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 1126007669787672644) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 8781388850795878055956) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 8707610884998695272474) (lf 13355835527)) (node (lf 270361) (lf 9297996768450533867548) (lf 270361) (lf 270361)) (node (lf 1614019) (lf 9372063002007264231514) (lf 1614019) (lf 1614019)) (node (lf 106390194915959185433296928) (lf 8781532959386884407304) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828892453707908) (lf 3490135) (lf 909818389697478694) (lf 918828892453707908)) (node (lf 8560118009301034107016) (lf 9372026940224896368670) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 1157507577135939598) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 8707610877302113878028) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117108257235091) (lf 1144052856904466556) (lf 117108257235091) (lf 117108257235091)) (node (lf 12483739828) (lf 9371765740242601426990) (lf 12483739828) (lf 12483739828)) (node (lf 5436448841) (lf 1157536165243994138) (lf 5436448841) (lf 5436448841)) (node (lf 9445818463007429755056) (lf 747675608972312590) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50029859676187) (lf 7379454317788934766616) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845856923) (lf 8855419042361449857082) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 1044946175029739594) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672121417788) (lf 9224281845351552991252) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110510650499207) (lf 3391797) (lf 909811792627712026) (lf 110510650499207)) (node (lf 99517413499013) (lf 8855419025868775440412) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 1157503178686709768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 6124958620587021942796) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 3195245) (lf 9224281871739832057924) (lf 96217938927759)) (node (lf 12684992677) (lf 8043600163634562908200) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162629) (lf 1157554856136638478) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 8707773006888699510796) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822230218758660702340) (lf 6198817656675055681552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622757) (lf 9371909855430677545006) (lf 12416622757) (lf 12416622757)) (node (lf 5839167571) (lf 1157536165915082788) (lf 5839167571) (lf 5839167571)) (node (lf 17114800343) (lf 9224281842053018107918) (lf 17114800343) (lf 17114800343))) (node (node (lf 981871590655615122) (lf 9298059816646293913624) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058221) (lf 8855392028460266979400) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820175514) (lf 1126027460996972648) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056893) (lf 9224065673668950442006) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7379454317793297612932) (lf 3547567) (lf 747687703600218148) (lf 7379454317793297612932)) (node (lf 127005875364007) (lf 7379481342685233922078) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393151111) (lf 1044923633363648520) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 8781316788803793485836) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898505) (lf 3252619) (lf 9224434995226674561094) (lf 44531361898505)) (node (lf 16040468655) (lf 9371846801737359360040) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132676) (lf 1157554856539291668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648386740367253550) (lf 8559955861018387841038) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 118208171548823) (lf 7822203192758487072784) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282290327) (lf 9372026952319524274228) (lf 12282290327) (lf 12282290327)) (node (lf 52232641470487) (lf 1044926383820439590) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693423836756377656) (lf 9224047658170929299476) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 86322065875085) (lf 7600770212876601507868) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 9298140910026889052236) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 6051198663690790535176) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7453367393773962166294) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 11074117765) (lf 3424537) (lf 7305649328194964455450) (lf 11074117765)) (node (lf 86441664369572614550798350) (lf 8043591149838238384156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 9298239993616737894484) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 7231862342004387381256) (lf 14967070879) (lf 14967070879))) (node (node (lf 86321394720901) (lf 3490125) (lf 1062939679261343780) (lf 86321394720901)) (node (lf 97318121808009) (lf 8043699237328807100446) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 909815644810723340) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 6125057699778824273932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1237139) (lf 3539327) (lf 1237139) (lf 1237139)) (node (lf 16174686383) (lf 9372062974519473537064) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 1071945232067444758) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991999184944) (lf 9224065669270903930894) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 84122774184073) (lf 6198808653873847435288) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624193450011) (lf 8855337977568157040698) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384921) (lf 108862456348742) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 747678907507195924) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 7453367395972985421850) (lf 7305658333200028598407)) (node (lf 1319065) (lf 7896107269240841109532) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 9372081028500401651824) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 9224263824355973709832) (lf 2105567) (lf 2105567))) (node (node (lf 3154255887) (lf 3375457) (lf 1071947978161930278) (lf 3154255887)) (node (lf 1523884) (lf 7600842277067709333544) (lf 1523884) (lf 1523884)) (node (lf 6107537483) (lf 747686058359308302) (lf 6107537483) (lf 6107537483)) (node (lf 68727060930605) (lf 882782498282045452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339658901) (lf 7379382255796850196496) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 9150485876150976970798) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 1157552657918656538) (lf 5436416017) (lf 5436416017)) (node (lf 16711983285) (lf 882783597793673230) (lf 16711983285) (lf 16711983285))) (node (node (lf 3959676955) (lf 7895963151853741735960) (lf 3959676955) (lf 3959676955)) (node (lf 4094124061) (lf 9150666026733141884986) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 1126010965704917025) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980598973) (lf 9224416953340374351892) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 92918464454789) (lf 3473719) (lf 9224281848650087874586) (lf 92918464454789)) (node (lf 1026919682631049348) (lf 9372026939125384740892) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172895966150788) (lf 1157507576733286408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 639588118403596300) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198697607) (lf 3162479) (lf 8707908145663846449220) (lf 113811198697607)) (node (lf 15906349229) (lf 7379535391378320605224) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947084) (lf 1157562552718147598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 1071933684510769164) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650343447) (lf 7895918111459421437968) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 9298276001523035996206) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369477) (lf 1157552658589745188) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114652887) (lf 1125977980356149262) (lf 17114652887) (lf 17114652887))) (node (node (lf 1286173) (lf 8043744270026546003992) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 9371909869724328706120) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 1157562559026380908) (lf 6241869901) (lf 6241869901)) (node (lf 2105597) (lf 738672807764066326) (lf 2105597) (lf 2105597)))) (node (node (node (lf 221197) (lf 3260741) (lf 7453367401470543560740) (lf 221197)) (node (lf 1035927981128999046) (lf 7379508364282998194206) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486430125394151096454) (lf 1157555955245629448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 6124994649384040972300) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 1071967769371230282) (lf 82209907356971112272592904)) (node (lf 12819226767) (lf 8043708250025619996712) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 1157509776696098838) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 6051207674188580175886) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 100615985488019) (lf 7379535378184181071888) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639541) (lf 9150485880549023481910) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 1125991177113255974) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040025) (lf 7305604288900155785236) (lf 2040025) (lf 2040025))) (node (node (lf 8117288054694580748428) (lf 8855148809891132719132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819292335) (lf 9298276018015710412876) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 5682272789415183171592) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 891795195094941718) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 1204357) (lf 3408145) (lf 8560199059796312801302) (lf 1204357)) (node (lf 17044242358287) (lf 7822176177757792567324) (lf 17044242358287) (lf 17044242358287)) (node (lf 516157) (lf 9371909873022863589454) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 8559964864919107715080) (lf 8523604059) (lf 8523604059))) (node (node (lf 1197998184555724812) (lf 3227975) (lf 9224254832549881741348) (lf 1197998184555724812)) (node (lf 57727649128487) (lf 9371765731446508404766) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259987013) (lf 1157506477490077708) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 8707538819708075819020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 97316511015053) (lf 3219847) (lf 9224444004624952574026) (lf 97316511015053)) (node (lf 8781505959783715618958) (lf 8043744278822639026216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61029271330887) (lf 882794047717539862) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773452463) (lf 8707538820807587446798) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7895918115861830975622) (lf 8043681215233716191248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639145) (lf 9371900852629469298742) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962077846) (lf 1157536168062566468) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8523849851) (lf 8781343814799604269076) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 8781388854094412939290) (lf 7231862348606289805445)) (node (lf 8191075032088930599054) (lf 7379535384781250838556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515697) (lf 9150666042126304673878) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 8707601867903835865096) (lf 14966972575) (lf 14966972575))) (node (node (lf 112710479093893) (lf 3293523) (lf 9224443983734231646244) (lf 112710479093893)) (node (lf 128104984289417) (lf 8855392005370522796062) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 1157554856002420748) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 8560027917512914272268) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46732801155093) (lf 981891931754414110) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686377) (lf 9150503889449974857772) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 1157515274522755098) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074417) (lf 738668409717555214) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969714099905612644488) (lf 6198817661073102192664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16845873339) (lf 8043708259921224646714) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 1157555959406379078) (lf 14564270233) (lf 14564270233)) (node (lf 138555311210682) (lf 7453376399873705295892) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 9224254827052323602458) (lf 40134926082057)) (node (lf 160531650773029) (lf 8043708243428550230044) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 88520619204628) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810593) (lf 1062924286098554888) (lf 1810593) (lf 1810593))) (node (node (lf 3154370575) (lf 3514795) (lf 7453376426261984362564) (lf 3154370575)) (node (lf 11068316686594672459788) (lf 9150368779262130241576) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 113263389532354) (lf 909815644944941070) (lf 113263389532354) (lf 113263389532354)) (node (lf 1639371844329504812) (lf 891789697536802828) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 99516339626117) (lf 5829873768000938803216) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515701) (lf 8043708253324154880046) (lf 1515701) (lf 1515701)) (node (lf 14027448465) (lf 1125988427864424474) (lf 14027448465) (lf 14027448465)) (node (lf 138555109966036) (lf 7453376396575170412558) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 102815008792731) (lf 7379508360984463310872) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 9372080998813587701818) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 141302814277714) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093889002893577273406) (lf 7231817313704694988822) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 92919001391241) (lf 3350935) (lf 8781695098869074690074) (lf 92919001391241)) (node (lf 161631296618535) (lf 6862945487022662680606) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 1157532865501102088) (lf 179225630408775) (lf 179225630408775)) (node (lf 15906676933) (lf 5682263784414951669772) (lf 15906676933) (lf 15906676933))) (node (node (lf 927837191354318991) (lf 3342703) (lf 8560199086184591867974) (lf 927837191354318991)) (node (lf 8707709976289488437388) (lf 9371783751342576058408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 1157516373631746068) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135037413527748780) (lf 5534689832924518449166) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1252047979033067543) (lf 7379454313390888255504) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1515703) (lf 7822320306140008218676) (lf 1515703) (lf 1515703)) (node (lf 14832804037) (lf 882796797234806822) (lf 14832804037) (lf 14832804037)) (node (lf 139654621610166) (lf 5682272796012252938260) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 51129237069837) (lf 6346391615862070296604) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 9372062992111659581512) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 8559919828922833928200) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 7231871356900223533078) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597587) (lf 3522833) (lf 1062931982679949334) (lf 1597587)) (node (lf 52228882915343) (lf 9371720694350722990108) (lf 52228882915343) (lf 52228882915343)) (node (lf 499761) (lf 9150666037728258162766) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 7305604282303086018568) (lf 6376054815) (lf 6376054815))) (node (node (lf 5167521805) (lf 3457353) (lf 8781541981979301953572) (lf 5167521805)) (node (lf 57727112224777) (lf 8043618172535514284062) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 1157509776025010188) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361844068098120) (lf 7231817308207136849932) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7583703085) (lf 9150566937645734903848) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 1157536164975558678) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788341934) (lf 6125012664882062114830) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7896026205551422750854) (lf 9371864802941729341456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 9150566945342316298294) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 1062957275004371012) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 7453223277486374420500) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 7453232287984164061210) (lf 13355786375)) (node (lf 1318945) (lf 8043618171436002656284) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 9298239996915272777818) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 7453367386077380771848) (lf 778321) (lf 778321))) (node (node (lf 918820095555379332) (lf 3539285) (lf 891803991187963942) (lf 918820095555379332)) (node (lf 8560081976655523119240) (lf 9150566932148176764958) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 725160913396727822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063144) (lf 7305658327697637818380) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1243039680132513813) (lf 981897981551394894) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12550840467) (lf 9372026947921477763116) (lf 12550840467) (lf 12550840467)) (node (lf 5436465229) (lf 1157532866709061658) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107210014896) (lf 7231871352502177021966) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 8043492068447412797464) (lf 1269787) (lf 1269787)) (node (lf 16845889723) (lf 8043744288718243676218) (lf 16845889723) (lf 16845889723)) (node (lf 52232909905995) (lf 1157562556476244038) (lf 52232909905995) (lf 52232909905995)) (node (lf 14020102025499227553884) (lf 909808494092828692) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1188989886728962057) (lf 3457325) (lf 8707755000186771390490) (lf 1188989886728962057)) (node (lf 95119098552453) (lf 9371900838335818137628) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 725156514947497992) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105553) (lf 5460875833932270125068) (lf 2105553) (lf 2105553))) (node (node (lf 87420906365063) (lf 3309929) (lf 909834882371895364) (lf 87420906365063)) (node (lf 11879686309) (lf 8043591156435308150824) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710789) (lf 1044923633766301710) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 9224263826554996965388) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6641530511650192507012) (lf 7526974222785304559632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148056213) (lf 9371873826633658515502) (lf 12148056213) (lf 12148056213)) (node (lf 16174948553) (lf 891802896977936420) (lf 16174948553) (lf 16174948553)) (node (lf 138553767657652) (lf 909805195557945358) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 102815008776339) (lf 7527172385566955733016) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 9150512912042392404040) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 1062977066213671016) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 9445881521099197104318) (lf 8559982887014198624278) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 6198790635083801870468) (lf 3473729) (lf 7231871364596804927524) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 8043537107742221467678) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486189767) (lf 1157536164036034568) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369543845) (lf 666609716167868428) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3457393) (lf 1071965570347974726) (lf 26939175854093)) (node (lf 61026049777679) (lf 7896107275837910876200) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849485) (lf 88520618819604) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856700463) (lf 7305577264003856629774) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118207768879251) (lf 7379472327789397770256) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282290327) (lf 8855401024664405458996) (lf 12282290327) (lf 12282290327)) (node (lf 48934106587207) (lf 909818394999078950) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 7453160227091591118868) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 6862900449926877265948) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 8855392030659290234956) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 639585919380340744) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 8707610882799672016918) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 11074084997) (lf 3293463) (lf 9224443976037650251798) (lf 11074084997)) (node (lf 52231030431767) (lf 9371729701549977747484) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564861) (lf 9372081009808703979598) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 8707556831907562078216) (lf 14967070935) (lf 14967070935))) (node (node (lf 42333143965709) (lf 3244363) (lf 8781559996377811468324) (lf 42333143965709)) (node (lf 92919941079177) (lf 9371783745845017919518) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 882794047046451212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 8559982881516640485388) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 9298239969427482083368) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717255) (lf 1157552657650221078) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 693632413443768334) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210772) (lf 9372062961325334003728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 9372062982216054931510) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 1157562556342026308) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 9224110708565712601108) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 8781397861293667696666) (lf 11208417415)) (node (lf 270353) (lf 9371783744745506291740) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 9372081016405773746266) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 9224254817156718952456) (lf 1827037) (lf 1827037))) (node (node (lf 7527046286980976582788) (lf 3539287) (lf 8560199068592405823526) (lf 7527046286980976582788)) (node (lf 12550791341) (lf 9372080983420424912926) (lf 12550791341) (lf 12550791341)) (node (lf 1663051) (lf 725164211931660302) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 9224119711366920847372) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99516339626131) (lf 5756068777307456864272) (lf 99516339626131) (lf 99516339626131)) (node (lf 12215287954) (lf 8043618181331607306286) (lf 12215287954) (lf 12215287954)) (node (lf 7583965261) (lf 88521021472794) (lf 7583965261) (lf 7583965261)) (node (lf 1007699) (lf 9224119712466432475150) (lf 1007699) (lf 1007699))) (node (node (lf 3959660571) (lf 7527028270378879615000) (lf 3959660571) (lf 3959660571)) (node (lf 16845856923) (lf 9150566947541339553850) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694859) (lf 1157552661139882058) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025498287898684) (lf 1044916484390404116) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 92919001325703) (lf 3424565) (lf 8560199061995336056858) (lf 92919001325703)) (node (lf 1026919682631073957) (lf 9150566931048665137180) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7822338331541218279556) (lf 725160912994074632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 7231763265011608305676) (lf 1876163) (lf 1876163))) (node (node (lf 113811198713999) (lf 3244397) (lf 1044942872669470788) (lf 113811198713999)) (node (lf 11611185293) (lf 8855256902879259574312) (lf 11611185293) (lf 11611185293)) (node (lf 59929625468997) (lf 1071945231530573838) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590605) (lf 9224281840953506480140) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230220957683957892) (lf 6862900443329807499280) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058213) (lf 9150666020136072118318) (lf 12685058213) (lf 12685058213)) (node (lf 6107603027) (lf 90170758676516) (lf 6107603027) (lf 6107603027)) (node (lf 17114800311) (lf 1044913185855520782) (lf 17114800311) (lf 17114800311))) (node (node (lf 981886983952629915) (lf 9371864807339775852568) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 8043744296414825070664) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967331803290) (lf 1157562558757945448) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056889) (lf 7231862349700968775702) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7379454317793767399558) (lf 3178821) (lf 8781397866791225835556) (lf 7379454317793767399558)) (node (lf 819750800968704134) (lf 7822203200455068467230) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127007486173319) (lf 1157552656710696968) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 9224038646573628030988) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 3375481) (lf 9224444002425929318470) (lf 44531361882121)) (node (lf 12819226791) (lf 8855355982071061905448) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 1071945231933227028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648379043718479918) (lf 8707529813608332689422) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 100615582834823) (lf 7379508356586416799760) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655833) (lf 9372080995515052818484) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 1157552658723962918) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070709319761976) (lf 6051225691885624573972) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 121506572230797) (lf 7822131141761518780444) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 9150666036628746534988) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 7453151213295266594824) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 882787995840184342) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13221601413) (lf 3490073) (lf 7453223280784909303834) (lf 13221601413)) (node (lf 86441664369572614550765582) (lf 6863008536317934354460) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 9372026969911710318676) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 7305649318299359805448) (lf 14967038159) (lf 14967038159))) (node (node (lf 95117487743109) (lf 3359055) (lf 1071946878650302500) (lf 95117487743109)) (node (lf 128104984289445) (lf 9371864810638310735902) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 88520081948684) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 7231862344203410636812) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269907) (lf 878288799225069596) (lf 1269907) (lf 1269907)) (node (lf 11879686313) (lf 9372080988917983051816) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 1157555956185153558) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 6125057700878335901710) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 101715094462601) (lf 6862891440528599253016) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414164371881811994) (lf 9150485882748046737466) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564368585) (lf 141300532396102) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 9224119715764967358484) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1122313) (lf 3162407) (lf 882790194863439898) (lf 1122313)) (node (lf 1319057) (lf 8043681221830785957916) (lf 1319057) (lf 1319057)) (node (lf 1459212463857270853) (lf 9372081032898448162936) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 909801897023062024) (lf 1826977) (lf 1826977))) (node (node (lf 5301739535) (lf 3408225) (lf 1125991174495682598) (lf 5301739535)) (node (lf 1523886) (lf 7822203205952626606120) (lf 1523886) (lf 1523886)) (node (lf 6107553867) (lf 882794047180668942) (lf 6107553867) (lf 6107553867)) (node (lf 62129722466349) (lf 8560172032700990390284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525703317) (lf 7822104113566684741648) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387141674337476628) (lf 9371846805035894243374) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 7583965201) (lf 1062938033081122842) (lf 7583965201) (lf 7583965201)) (node (lf 16711852213) (lf 8560172033800502018062) (lf 16711852213) (lf 16711852213))) (node (node (lf 6107160603) (lf 8043537104443686584344) (lf 6107160603) (lf 6107160603)) (node (lf 8389107771) (lf 9298239979323086733370) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 1126010968322555978) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980484317) (lf 9224434967738883866644) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 110510650499205) (lf 3522871) (lf 1044919782925287450) (lf 110510650499205)) (node (lf 1368103) (lf 9372062967922403770396) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 725164211529007112) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 8559928838321111941132) (lf 1908965) (lf 1908965))) (node (node (lf 113811198828687) (lf 3211631) (lf 9224416979728653418564) (lf 113811198828687)) (node (lf 15906218125) (lf 8043618178033072422952) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114897932) (lf 725162013311025172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399366860) (lf 8707908114877520871436) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 47830836387863) (lf 8043492064049366286352) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 9372062977818008420398) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 1157554857613033508) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114652855) (lf 8707908115977032499214) (lf 17114652855) (lf 17114652855))) (node (node (lf 15944730714125) (lf 9372026936926361485336) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 8855419050058031251528) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 1157562559160598638) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 8560027923010472411158) (lf 2105593) (lf 2105593)))) (node (node (node (lf 614413) (lf 3293509) (lf 882795692421578788) (lf 614413)) (node (lf 1035927981531652230) (lf 8043591150937750011934) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 1125988426656464904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892551) (lf 7305586270103599759372) (lf 1892551) (lf 1892551))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 1126010965704982602) (lf 82209907429036952849072140)) (node (lf 16040583343) (lf 8855364989270316662824) (lf 16040583343) (lf 16040583343)) (node (lf 61028197556295) (lf 738678859641421846) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735759) (lf 6124994650483552600078) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118208171532435) (lf 8043618164838932889616) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825541145) (lf 9371846809433940754486) (lf 3825541145) (lf 3825541145)) (node (lf 14564384919) (lf 1157562554328760358) (lf 14564384919) (lf 14564384919)) (node (lf 2039993) (lf 7453178241490100633620) (lf 2039993) (lf 2039993))) (node (node (lf 8117414157133615939732) (lf 9150296715071022415900) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292319) (lf 9372062994310682837068) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 7231799291609604079624) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 8560181045397803286550) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 1597573) (lf 3440913) (lf 8707773012386257649686) (lf 1597573)) (node (lf 34636696870935) (lf 8043537106642709839900) (lf 34636696870935) (lf 34636696870935)) (node (lf 516153) (lf 8855419053356566134862) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 9224047651573859532808) (lf 6376087583) (lf 6376087583))) (node (node (lf 1155085) (lf 3260743) (lf 7453376408669798318116) (lf 1155085)) (node (lf 57727112241161) (lf 7600896314765679738910) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 725162012774154252) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 9224047653772882788364) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114908697059469) (lf 3375485) (lf 1062977062656868434) (lf 114908697059469)) (node (lf 3288719377) (lf 8855401018067335692328) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 891801246972297238) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407143362735) (lf 8781325797102559870990) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7896026205551489900690) (lf 9298059812248247402512) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 8043744286519220420662) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 107762944720964) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 9224065672569438814228) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 9597689991) (lf 3473693) (lf 9224110711864247484442) (lf 9597689991)) (node (lf 8191210140627843104918) (lf 7600896313666168111132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515681) (lf 9372026971011221946454) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 9224110701968642834440) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835717) (lf 3391829) (lf 7453367402570055188518) (lf 112711552835717)) (node (lf 128105521160329) (lf 8043744273325080887326) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 1157555955514064908) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 8707601870102859120652) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 1144021519950659638) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686353) (lf 9298077842039919706156) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 747686059164614682) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 8560027918612425900046) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822190145161576596) (lf 6862900447727854010392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564859) (lf 7896161328929044070458) (lf 1564859) (lf 1564859)) (node (lf 16711884953) (lf 1126008766681628705) (lf 16711884953) (lf 16711884953)) (node (lf 139654822838458) (lf 891794095583313940) (lf 139654822838458) (lf 139654822838458)))) (node (node (node (lf 1188972293469110281) (lf 3326247) (lf 7453376403172240179226) (lf 1188972293469110281)) (node (lf 160532187643941) (lf 7896161312436369653788) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 141300800765985) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 8707908112678497615880) (lf 1777873) (lf 1777873))) (node (node (lf 5301854223) (lf 3539297) (lf 891820483862380612) (lf 5301854223)) (node (lf 11068532865974057410572) (lf 9297942731852075089960) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119860459299010) (lf 1157536164438687758) (lf 119860459299010) (lf 119860459299010)) (node (lf 1639378441399271468) (lf 8560181039900245147660) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 117108525670533) (lf 6198808649475800924176) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058213) (lf 8855364992568851546158) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 1157562553523453978) (lf 14027432137) (lf 14027432137)) (node (lf 138555109966004) (lf 891790797048430606) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 102814874558611) (lf 7379517368183718068248) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107757) (lf 9298077857433082495048) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 141303082745938) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186097745982) (lf 7305604289999667413014) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110511187435657) (lf 3375425) (lf 9224416956638909235226) (lf 110511187435657)) (node (lf 161631833489447) (lf 7379454321087469649950) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 891801246032773128) (lf 179226167279687) (lf 179226167279687)) (node (lf 15906676901) (lf 6051198665889813790732) (lf 15906676901) (lf 15906676901))) (node (node (lf 927837191354310790) (lf 3375473) (lf 9224281872839343685702) (lf 927837191354310790)) (node (lf 1433647) (lf 7527172394363048755240) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 882794047583322132) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 5682263785514463297550) (lf 1957999) (lf 1957999))) (node (node (lf 1252047979033116695) (lf 7527028265980833103888) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639143) (lf 8855355988668131672116) (lf 12416639143) (lf 12416639143)) (node (lf 14295802005) (lf 1157532867514368038) (lf 14295802005) (lf 14295802005)) (node (lf 139654621479094) (lf 6051207677487115059220) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 51129237020685) (lf 6420178592157042720796) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309039) (lf 9372081006510169096264) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 8707493781512778776584) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 7305658333195195957270) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 106662426886276) (lf 3293461) (lf 8707908120375079010326) (lf 106662426886276)) (node (lf 52231030431771) (lf 6715398554930970476572) (lf 52231030431771) (lf 52231030431771)) (node (lf 466993) (lf 9298239990318203011150) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 7453178234893030866952) (lf 8523604047) (lf 8523604047))) (node (node (lf 5167620109) (lf 3490121) (lf 9224263839749136498724) (lf 5167620109)) (node (lf 89464347826477860678565896) (lf 8855274911780210950174) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259970569) (lf 738678858970333196) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098088) (lf 7305604284502109274124) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7674638256168252850312) (lf 3473789) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3288670225) (lf 9298140890235679752232) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967755) (lf 88520753037334) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080995317645164718) (lf 7231817309306648477710) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1253401) (lf 8043744265628499492880) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 9371927874227233570870) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 1157554859760517188) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 8560027921910960783380) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 747682206042079258) (lf 10134610055)) (node (lf 270367) (lf 8855274910680699322396) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 9372026973210245202010) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 882780299258789896) (lf 761945) (lf 761945))) (node (node (lf 918828891648401540) (lf 3359063) (lf 8781541983078813581350) (lf 918828891648401540)) (node (lf 8560118005452542083208) (lf 9298140884738121613342) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 1157506477624295438) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 7453232280287582666764) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 86321931657363) (lf 981902379597906006) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550856851) (lf 9372080991117006307372) (lf 12550856851) (lf 12550856851)) (node (lf 7583965263) (lf 891801247240732698) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107209818288) (lf 7305658328797149446158) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2080612379) (lf 6715371531134182948888) (lf 2080612379) (lf 2080612379)) (node (lf 1532059) (lf 9298122885732774887482) (lf 1532059) (lf 1532059)) (node (lf 52232909905947) (lf 111061479604298) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020102025499227553852) (lf 8560199058696801173524) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 84122371432583) (lf 3506477) (lf 8781541976481743814682) (lf 84122371432583)) (node (lf 125905692598437) (lf 8043744272225569259548) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 1157502079175065608) (lf 117111747289221) (lf 117111747289221)) (node (lf 1712289) (lf 5534662810227242549260) (lf 1712289) (lf 1712289))) (node (node (lf 96216999387271) (lf 3342697) (lf 8560199085085080240196) (lf 96216999387271)) (node (lf 11879686285) (lf 7379517376979811090472) (lf 11879686285) (lf 11879686285)) (node (lf 42336231399437) (lf 1157552657113350158) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 909804096046317580) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7822122132367603810436) (lf 8043483056850111528976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482917) (lf 8855401021365870575662) (lf 1482917) (lf 1482917)) (node (lf 14027399313) (lf 1157533966891794468) (lf 14027399313) (lf 14027399313)) (node (lf 1135043460841767092) (lf 8560199055398266290190) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 120409073901723) (lf 7822320290746845429784) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 9298086864632337252424) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051418) (lf 1157554862176436328) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2105473) (lf 8707556839604143472662) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7379382255801213173892) (lf 3506497) (lf 7305658340891777351716) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 6862963501421172195358) (lf 127005338443943) (lf 127005338443943)) (node (lf 113812943986823) (lf 88519813513224) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040927463) (lf 8559955859918876213260) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 3482023) (lf 8707908146763358076998) (lf 44531361898509)) (node (lf 11879702695) (lf 8043681228427855724584) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 1044923634168954900) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438094895) (lf 7453151216593801478158) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 87421443301511) (lf 9371720687753653223440) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499303) (lf 8855419039062914973748) (lf 1499303) (lf 1499303)) (node (lf 48934106587159) (lf 91270270304294) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693423836756508760) (lf 8559964871516177481748) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 85837127663781805736280076) (lf 7379409283991684235292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 9371909871923351961676) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 9224011622776840503304) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 8781397859094644441110) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 13221568645) (lf 3326231) (lf 6125057707475405668378) (lf 13221568645)) (node (lf 86440483642843358226989070) (lf 6862999529118679597084) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564857) (lf 8855401042256591503444) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 8781343808202534502408) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217707533) (lf 3391821) (lf 9224281854147646013476) (lf 42334217707533)) (node (lf 128104984289447) (lf 7600959365160463040542) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 1157532865769537548) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915945) (lf 8781343810401557757964) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220755) (lf 3383707) (lf 1220755) (lf 1220755)) (node (lf 11879702697) (lf 9372026945722454507560) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 1062938032812687382) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 8559982882616152113166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252200188107210760) (lf 9372080975723843518480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 9372080996614564446262) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 909835987185123398) (lf 14564384981) (lf 14564384981)) (node (lf 8255135803) (lf 7305658332095684329492) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 9224119719063502241818) (lf 13355901063)) (node (lf 1319071) (lf 7527172387765978988572) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 9298276037806919712880) (lf 1663171) (lf 1663171)) (node (lf 1827033) (lf 7453376393276635529224) (lf 1827033) (lf 1827033))) (node (node (lf 1171471) (lf 3359067) (lf 9224281855247157641254) (lf 1171471)) (node (lf 12483674284) (lf 7527046293573482151976) (lf 12483674284) (lf 12483674284)) (node (lf 50033081294923) (lf 1157509776159227918) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 7305793435686459179020) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 5829855753602429288464) (lf 117108525670547) (lf 117108525670547)) (node (lf 12483723410) (lf 7600959373956556062766) (lf 12483723410) (lf 12483723410)) (node (lf 5436448785) (lf 141297579606042) (lf 5436448785) (lf 5436448785)) (node (lf 16980582613) (lf 7305793436785970806798) (lf 16980582613) (lf 16980582613))) (node (node (lf 6107144219) (lf 7600815246673852039192) (lf 6107144219) (lf 6107144219)) (node (lf 4094124085) (lf 9298140900131284402234) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 1062960573539254346) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599021) (lf 1062930883168321556) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 110511187370119) (lf 3506485) (lf 8707773014585280905242) (lf 110511187370119)) (node (lf 1026915284316102788) (lf 9298140883638609985564) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412634141899923931268) (lf 1157506477221642248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 7305550241306580729868) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911367) (lf 3309933) (lf 1062957271447388228) (lf 96217938911367)) (node (lf 15906218149) (lf 9150404808059149271080) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 1157555955648282638) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1044912086343893004) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309060) (lf 7379409277394614468624) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148056213) (lf 9298239972726016966702) (lf 12148056213) (lf 12148056213)) (node (lf 1522266157846528083) (lf 141298250694692) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16711999671) (lf 1062927584633438222) (lf 16711999671) (lf 16711999671))) (node (node (lf 981886983818403986) (lf 8043735262827291246616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091061) (lf 8855401035659521736776) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 1157555961956515948) (lf 1810525) (lf 1810525)) (node (lf 1056881) (lf 7305649325995941199894) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7379454317793767399556) (lf 3195205) (lf 9224119724561060380708) (lf 7379454317793767399556)) (node (lf 1035927981531660455) (lf 8043564129339985739806) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489772093634) (lf 1157554855733985288) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1958119) (lf 5682272791614206427148) (lf 1958119) (lf 1958119))) (node (node (lf 44533509398537) (lf 3408249) (lf 1044946171204354122) (lf 44533509398537)) (node (lf 11745419407) (lf 9298077839840896450600) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132620) (lf 1125988427461771284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648386740299874350) (lf 9224038647673139658766) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 118207768879239) (lf 7379517363785671557136) (lf 118207768879239) (lf 118207768879239)) (node (lf 8120639543) (lf 8043618185729653817398) (lf 8120639543) (lf 8120639543)) (node (lf 12617996333166656897046) (lf 1157554857747251238) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 13872528070709319761976) (lf 6125012668180596998164) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 103914386137229) (lf 7895918118056491204636) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 9298239989218691383372) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 666607517144612872) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 9224254824853300346902) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 11074183301) (lf 3522841) (lf 738675006787321882) (lf 11074183301)) (node (lf 87421577519247) (lf 7379517370382741323804) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 9372081013107238862932) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 7453223270889304653832) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293082253) (lf 3162451) (lf 8707908128071660404772) (lf 95118293082253)) (node (lf 101716168319113) (lf 8043708244528061857822) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906183) (lf 141296640081932) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899561) (lf 7305649320498383061004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 878304192388087836) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 1125988427595989014) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991730552880) (lf 7231862345302922264590) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 101715094446217) (lf 7379400274593406222360) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414197357364863002) (lf 8043699252721969889338) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 16711885013) (lf 1044943976006484038) (lf 16711885013) (lf 16711885013)) (node (lf 139654890217690) (lf 7453367392674450538516) (lf 139654890217690) (lf 139654890217690)))) (node (node (node (lf 22541666230281) (lf 3211559) (lf 8560172040397571784730) (lf 22541666230281)) (node (lf 1351717) (lf 9371846795140289593372) (lf 1351717) (lf 1351717)) (node (lf 1459212463857270853) (lf 141296371245064) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 8560199052099731406856) (lf 1810649) (lf 1810649))) (node (node (lf 25840603766799) (lf 3440993) (lf 8707908129171172032550) (lf 25840603766799)) (node (lf 1417261) (lf 7895990182247599030312) (lf 1417261) (lf 1417261)) (node (lf 1486237360290627659) (lf 1157532865903755278) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68726792233005) (lf 8707745985290935238668) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190661) (lf 7895891089861657165840) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363464596172608667668) (lf 8855355985369596788782) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448525) (lf 1157554856941944858) (lf 14027448525) (lf 14027448525)) (node (lf 16980418773) (lf 8707745986390446866446) (lf 16980418773) (lf 16980418773))) (node (node (lf 50031738740763) (lf 8855193843688383250456) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 9372026955618059157562) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 1126010966175072330) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 9224443974938138624020) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 92919001325701) (lf 3359035) (lf 1062934181703204890) (lf 92919001325701)) (node (lf 30239724216359) (lf 9372080982320913285148) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 738678858701897736) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 8781289767206029213708) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206245908614) (lf 3244399) (lf 9224434994127162933316) (lf 783713206245908614)) (node (lf 97318390243469) (lf 8855274917277769089064) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 725164212334313492) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135039063399366828) (lf 9224416948942327840780) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 47832447000599) (lf 8855148803294062952464) (lf 47832447000599) (lf 47832447000599)) (node (lf 1396149973103861782) (lf 9372080992216517935150) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 12544200349672429731860) (lf 1071946882073083940) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114521783) (lf 9224416950041839468558) (lf 17114521783) (lf 17114521783))) (node (node (lf 33537051025429) (lf 9372062965723380514840) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 9298239987019668127816) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 5534653800828964536328) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 8707601875600417259542) (lf 2105585) (lf 2105585)))) (node (node (node (lf 221199) (lf 3342661) (lf 8560172045895129923620) (lf 221199)) (node (lf 1384489) (lf 6863008537417445982238) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1157562552315494408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892519) (lf 7453160222693544607756) (lf 1892519) (lf 1892519))) (node (node (lf 82209907429036952849072136) (lf 3506553) (lf 8707908148962381332554) (lf 82209907429036952849072136)) (node (lf 16040452239) (lf 9150512894450206359592) (lf 16040452239) (lf 16040452239)) (node (lf 43435743043599) (lf 1157515274254319638) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735727) (lf 7453160223793056235534) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488007) (lf 7527172381168909221904) (lf 100615985488007) (lf 100615985488007)) (node (lf 8120639529) (lf 9371864823832450269238) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 891820489163980868) (lf 14967038151) (lf 14967038151)) (node (lf 16712016057) (lf 693635711978651668) (lf 16712016057) (lf 16712016057))) (node (node (lf 8117414157133615939724) (lf 9297870667660967264284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819226783) (lf 9372081008709192351820) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 7305586267904576503816) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 8781541974282720559126) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 1204359) (lf 3457297) (lf 9224281846451064619030) (lf 1204359)) (node (lf 52228882915351) (lf 9371702679952213475356) (lf 52228882915351) (lf 52228882915351)) (node (lf 516145) (lf 9298140911126400680014) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 6051225685288554807304) (lf 6376054863) (lf 6376054863))) (node (node (lf 1946296333) (lf 3293511) (lf 891802891676336164) (lf 1946296333)) (node (lf 26940786647049) (lf 7822257243650597011486) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874311) (lf 1157507577001721868) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 6051225687487578062860) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316511015049) (lf 3391869) (lf 9224435013918372233320) (lf 97316511015049)) (node (lf 7583703087) (lf 9298122875837170237480) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330831) (lf 1157533965952270358) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203773255855) (lf 9224047654872394416142) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7896026202252887867526) (lf 9371846788543219826704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 9371909859828724056118) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 1044942876494856260) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 7231862348601457147924) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 7231871359099246788634) (lf 10134560903)) (node (lf 8191210140627843104910) (lf 7822257242551085383708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 9372081014206750490710) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 747672310437429256) (lf 778333) (lf 778333))) (node (node (lf 112711552966797) (lf 3424597) (lf 882796791933206566) (lf 112711552966797)) (node (lf 6789194545579406164104) (lf 8855401012569777553438) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 1125988426924900364) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 9224110704167666089996) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1243039678521868309) (lf 981891933633462330) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12550856885) (lf 9371864818334892130348) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092566125265038) (lf 1157516374034399258) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856689) (lf 8781388847497343172622) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161576584) (lf 7379409281792660979736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845889723) (lf 8043735281518988918842) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 1126008769299300422) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 8560181044298291658772) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1188989885655154697) (lf 3457321) (lf 891797394118197274) (lf 1188989885655154697)) (node (lf 160532187676709) (lf 8043735265026314502172) (lf 160532187676709) (lf 160532187676709)) (node (lf 125907840344261) (lf 141302814277665) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105561) (lf 9224416946743304585224) (lf 2105561) (lf 2105561))) (node (node (lf 5301985295) (lf 3178857) (lf 8560181070686570725444) (lf 5301985295)) (node (lf 11068532865973856010252) (lf 9371729708147047514152) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119860593516738) (lf 88520216166414) (lf 119860593516738) (lf 119860593516738)) (node (lf 139104396091621) (lf 8707754992490189996044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136348821) (lf 6862891436130552741904) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058197) (lf 9150512897748741242926) (lf 12685058197) (lf 12685058197)) (node (lf 16174948557) (lf 747687708901818404) (lf 16174948557) (lf 16174948557)) (node (lf 138555109834932) (lf 8560181040999756775438) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 120407060603027) (lf 9371765728147973521432) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107741) (lf 9371864833728054919240) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 141303216980050) (lf 138003407790235) (lf 138003407790235)) (node (lf 17114816751) (lf 7453178242589612261398) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 110512261177481) (lf 3408193) (lf 9224434971037418749978) (lf 110512261177481)) (node (lf 161631833538599) (lf 7822176178857304195102) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 1157533965012746248) (lf 179226167328839) (lf 179226167328839)) (node (lf 1876165) (lf 6124985642184786214924) (lf 1876165) (lf 1876165))) (node (node (lf 1187857) (lf 3408241) (lf 1044943972181098566) (lf 1187857)) (node (lf 61026184060967) (lf 7600959370658021179432) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 891801246838079508) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 6051198666989325418510) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87421443301523) (lf 7822176171160722800656) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292327) (lf 9371864822732938641460) (lf 12819292327) (lf 12819292327)) (node (lf 990910679573102740) (lf 891803996489564198) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136354878636214) (lf 6124994653782087483412) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 85835946946058649289785356) (lf 6641539521041959993372) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 9298086866831360507980) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 9224002615577585745928) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 7453232285785140805654) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9463472261) (lf 3326229) (lf 9224416954439885979670) (lf 9463472261)) (node (lf 34636696838159) (lf 7379481341585722294300) (lf 34636696838159) (lf 34636696838159)) (node (lf 1056825) (lf 9372026966613175435342) (lf 1056825) (lf 1056825)) (node (lf 6375989279) (lf 693629114908885000) (lf 6375989279) (lf 6375989279))) (node (node (lf 5167751181) (lf 3162443) (lf 909817290185850916) (lf 5167751181)) (node (lf 97318121824421) (lf 9150422816960100646942) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 1157515273583230988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621357445551554600) (lf 7453178237092054122508) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7583703081) (lf 9371927866530652176424) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 82472029798422) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788145326) (lf 7305604285601620901902) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 13745439023113) (lf 9372026932528314974224) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 9150666024534118629430) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 1071964474259128388) (lf 8120901705) (lf 8120901705)) (node (lf 8523833435) (lf 8707601874500905631764) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 8560036932408750424090) (lf 11208351879)) (node (lf 270365) (lf 9150422815860589019164) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 9298276025712291807322) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 8560172030501967134728) (lf 761937) (lf 761937))) (node (node (lf 918828892453732493) (lf 3424599) (lf 9224263840848648126502) (lf 918828892453732493)) (node (lf 8560118009301034123400) (lf 9371927861033094037534) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 725162012908371982) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 747674509460684812) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516071190675) (lf 1144046259834699888) (lf 99516071190675) (lf 99516071190675)) (node (lf 102266796671122) (lf 7379508373079091216430) (lf 102266796671122) (lf 102266796671122)) (node (lf 5436465169) (lf 909815645750247450) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464106941382832) (lf 7453232281387094294542) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 32437673631771) (lf 6862945483724127797272) (lf 32437673631771) (lf 32437673631771)) (node (lf 2056379) (lf 9371909862027747311674) (lf 2056379) (lf 2056379)) (node (lf 52232909840411) (lf 141300800831562) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020102025499227422780) (lf 8707773011286746021908) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 92918464454791) (lf 3522861) (lf 9224263834251578359834) (lf 92918464454791)) (node (lf 99517145063557) (lf 8855401011470265925660) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311429) (lf 725157614459142152) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445732885817342951584) (lf 5682236762817187397644) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113809185431687) (lf 3178861) (lf 8707773037675025088580) (lf 113809185431687)) (node (lf 15906250925) (lf 7896026211044618059816) (lf 15906250925) (lf 15906250925)) (node (lf 59928551710733) (lf 1062938032275816462) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 8560199054298754662412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957885309074) (lf 9371648630159615164432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482901) (lf 9150548926545760272430) (lf 1482901) (lf 1482901)) (node (lf 16174948497) (lf 909817295487451172) (lf 16174948497) (lf 16174948497)) (node (lf 17114800359) (lf 8707773007988211138574) (lf 17114800359) (lf 17114800359))) (node (node (lf 837756402579759250) (lf 7896107267041817853976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16980091067) (lf 9371873840927309676616) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 1157555961688080488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056895) (lf 8781343815899115896854) (lf 1056895) (lf 1056895)))) (node (node (node (lf 7379454313395251101828) (lf 3522881) (lf 7453232293481722200100) (lf 7379454313395251101828)) (node (lf 127004935774343) (lf 8043555122140730982430) (lf 127004935774343) (lf 127004935774343)) (node (lf 118210990497927) (lf 141296371646472) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908967) (lf 8707529812508821061644) (lf 1908967) (lf 1908967))) (node (node (lf 26939175854089) (lf 3506545) (lf 9224416980828165046342) (lf 26939175854089)) (node (lf 11879702671) (lf 8855337967672552390696) (lf 11879702671) (lf 11879702671)) (node (lf 130305886822541) (lf 1157552657516003348) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648386740367253582) (lf 666610815679496206) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 100615985504407) (lf 7379481334988652527632) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499287) (lf 9298239976024551850036) (lf 1499287) (lf 1499287)) (node (lf 52232641470535) (lf 141298384912422) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693423836756508728) (lf 8707538824106122330132) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 85837127663781805736230924) (lf 7526983236581629083676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 8855419052257054507084) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 5682263782215928414216) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 9224119716864478986262) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 10000375941) (lf 3408153) (lf 7231862351899992031258) (lf 10000375941)) (node (lf 86441664369572614550798358) (lf 7379508363183486566428) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 8855419056655101018196) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 9224065665972369047560) (lf 17114587355) (lf 17114587355))) (node (node (lf 42334217805837) (lf 3457357) (lf 1044925280483426340) (lf 42334217805837)) (node (lf 101716168335497) (lf 8043681222930297585694) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502125765) (lf 891801246301208588) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608430249) (lf 9224065668171392303116) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 11879702673) (lf 9298275998224501112872) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491851) (lf 1157554856673509398) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946257) (lf 8781343811501069385742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84628054252200188107194376) (lf 5829873772398985314328) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624059232283) (lf 8043681238323460374586) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 1157536168196784198) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 7453232284685629177876) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 7305793443383040573466) (lf 13356032135)) (node (lf 1319069) (lf 7822320292945868685340) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 9372063014101892137072) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 891787498513547272) (lf 1827025) (lf 1827025))) (node (node (lf 2080514063) (lf 3318163) (lf 1044926379995054118) (lf 2080514063)) (node (lf 1425580) (lf 7379481348182792060968) (lf 1425580) (lf 1425580)) (node (lf 5302231115) (lf 738678859104550926) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 7453367388276404027404) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283283) (lf 6862873421732043227152) (lf 117110136283283) (lf 117110136283283)) (node (lf 12483739794) (lf 8855337970971087274030) (lf 12483739794) (lf 12483739794)) (node (lf 7583965257) (lf 1044923634571608090) (lf 7583965257) (lf 7583965257)) (node (lf 16980582581) (lf 7453367389375915655182) (lf 16980582581) (lf 16980582581))) (node (node (lf 50031738724379) (lf 7822176175558769311768) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 9371927876426256826426) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 1157555959674814538) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599005) (lf 1071938082557280276) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 110512261111943) (lf 3359031) (lf 8781559990880253329434) (lf 110512261111943)) (node (lf 1026919682362613892) (lf 9371927859933582409756) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670170696942895236) (lf 725162012505718792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15436906690) (lf 7453124193896525578252) (lf 15436906690) (lf 15436906690))) (node (node (lf 113810124955783) (lf 3342701) (lf 1071964470836346948) (lf 113810124955783)) (node (lf 12684992653) (lf 9371765736944066543656) (lf 12684992653) (lf 12684992653)) (node (lf 100344237589254090412032012) (lf 1125988427059118094) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 1062926485121810444) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 7600770206279531741200) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 9372026949020989390894) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1044925284308811812) (lf 1744981) (lf 1744981)) (node (lf 16711868599) (lf 1071934784022396942) (lf 16711868599) (lf 16711868599))) (node (node (lf 981886983952621714) (lf 8855392002071987912728) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12684992669) (lf 9298122893429356281928) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 1126029660020228204) (lf 6241869909) (lf 6241869909)) (node (lf 2105599) (lf 7453223278585886048278) (lf 2105599) (lf 2105599)))) (node (node (node (lf 122893) (lf 3227973) (lf 7305793448880598712356) (lf 122893)) (node (lf 1035923583082487942) (lf 6862999530218191224862) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 1071945231127920648) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 6051207673089068548108) (lf 16040911047) (lf 16040911047))) (node (node (lf 82208726765350394861289480) (lf 3424633) (lf 1062960569982271562) (lf 82208726765350394861289480)) (node (lf 16040452263) (lf 9371864816135868874792) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898083468) (lf 725164212468531222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735783) (lf 5682272792713718054926) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782161559) (lf 9371765723749927010320) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 8855337975369133785142) (lf 3825639449) (lf 3825639449)) (node (lf 14564384967) (lf 1157555957258895398) (lf 14564384967) (lf 14564384967)) (node (lf 2040041) (lf 7231817312605183361044) (lf 2040041) (lf 2040041))) (node (node (lf 6936696433977169445004) (lf 8043492070646436053020) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325179) (lf 9372026965513663807564) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 9224038644374604775432) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 7453376400973216923670) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 13221666949) (lf 3375389) (lf 8560027925209495666714) (lf 13221666949)) (node (lf 122606218043535) (lf 8043600157037493141532) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548449) (lf 9298140915524447191126) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 738665111182671880) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479126669) (lf 3195219) (lf 9224416962136467374116) (lf 112710479126669)) (node (lf 128105521160357) (lf 7896161313535881281566) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125705) (lf 1044923633632083980) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108474212521) (lf 7453223273088327909388) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004497941) (lf 981891931620196380) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 8043618180232095678508) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 1157562553255018518) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279994892218925104) (lf 7305649321597894688782) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 119309428007049) (lf 7895909108658213191704) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548475) (lf 9298077849736501100602) (lf 1548475) (lf 1548475)) (node (lf 14564368537) (lf 1157552660871446598) (lf 14564368537) (lf 14564368537)) (node (lf 139654890217658) (lf 882786896328556564) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 40133852274697) (lf 3227943) (lf 8707745992987516633114) (lf 40133852274697)) (node (lf 29140078370853) (lf 8043699236229295472668) (lf 29140078370853) (lf 29140078370853)) (node (lf 178125984563269) (lf 88519813898248) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810641) (lf 9224281838754483224584) (lf 1810641) (lf 1810641))) (node (node (lf 43432789811215) (lf 3473761) (lf 9224416963235979001894) (lf 43432789811215)) (node (lf 33538124849165) (lf 8043564134837543878696) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410416455883) (lf 891801246435426318) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868428) (lf 9224254819355742208012) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 117108257235077) (lf 8043465042451602014224) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622757) (lf 9298077843139431333934) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 1071945232335880218) (lf 14027448521) (lf 14027448521)) (node (lf 16980418741) (lf 8781532962685419290638) (lf 16980418741) (lf 16980418741))) (node (node (lf 6107389979) (lf 7379472332187444281368) (lf 6107389979) (lf 6107389979)) (node (lf 4094074909) (lf 9298276008120105762874) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 1157562556744679498) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 6051225692985136201750) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110511187370117) (lf 3391803) (lf 1071941381092163610) (lf 110511187370117)) (node (lf 1324087980348211239) (lf 6420223629252828135454) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 747686057956655112) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 9224011624975863758860) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394321764486) (lf 3285391) (lf 9224444001326417690692) (lf 927828394321764486)) (node (lf 103915460010125) (lf 9150422822457658785832) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 738678859507204116) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994217999302828) (lf 9224434963340837355532) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 47832447049751) (lf 6420223621556246741008) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639143) (lf 9371765743541136310324) (lf 12416639143) (lf 12416639143)) (node (lf 12544200349672429617172) (lf 1125990077601628196) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 15503909047) (lf 9224434964440348983310) (lf 15503909047) (lf 15503909047))) (node (node (lf 51129237069845) (lf 9372080980121890029592) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 9372026963314640552008) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 7305541231908302716936) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 8781388851895389683734) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614415) (lf 3162439) (lf 8707745998485074772004) (lf 614415)) (node (lf 22542605918217) (lf 7379517371482252951582) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 725157614727577612) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 675616915422625804) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 9224416983027188301898) (lf 82209907429036952849055752)) (node (lf 131403384938639) (lf 9298086847040151207976) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330891) (lf 747686058896179222) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507191861423) (lf 675618014934253582) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118209782145159) (lf 7822320286348798918672) (lf 118209782145159) (lf 118209782145159)) (node (lf 8120639513) (lf 9371873831031705026614) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 1157533969039278148) (lf 122609976533143) (lf 122609976533143)) (node (lf 16711884985) (lf 8559982885914686996500) (lf 16711884985) (lf 16711884985))) (node (node (lf 8117414157133615890572) (lf 9371657643955939688476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325167) (lf 8043744299713359953998) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 7453160220494521352200) (lf 6376087639) (lf 6376087639)) (node (lf 3358987) (lf 9224263832052555104278) (lf 3358987) (lf 3358987)))))))
set_option maxRecDepth 524288 in
private def p36615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36346d0847f0aae48d42c3923d88ca48ee2209239a24e21fa91bc37d06fe2b5c03489c6a46b103463a8dcd0942128c3eb87dd172248cc38c88e90fd623dc3ed8b930f9a1dd238cc40d0fae1f745c887cd0c96190431c871f0e3214cc296853b0dca2df45bf897709ee04042935233861e0c4456b806712ed48be01a800ca45b10343eb87dd17221f645ca844516fa1adc63a84a31b9948a629d80fe881b19843eb87db17261f743ec86470c821b6c206858b0b1e164c5c18b7b138e11142b381410e89485e2dc8dae881b48a408e92170d6a1f5c3ed8b930fba2e443ec8b950f9a192c216842b245a288411785e9078e489c3d9840d06fa0dfc483890f15ae271c3f487ef11ce209c38f81ef0a6e14ec0428b7b12ee01a4087522da45204743ee87d90db61b7490b86b50fae1f6c5c98b910f9a48b43ba88f511ee23f43f487eb0fde241c474881b245e271c1188197007648844bb9231862214ec38f522f8fb21f5c5ca87cd027604e45c18b5f0bc20f043d9522d86fe0de44e3813916bd48a63ee87d90db61b743eb8641085a1084914922b9442029c0ff5229a42e1ad43eb87db17261f745c887d9172a1f34323842d084e17a41e387b3244e241c206837d06fe1fa456b89c711ce06a438f80690a6e2dea913c3c70bd21dd43d9922591ea488e4848906a443192c216842b0142043a90ed21d0885487e19c8744887710ec90ec87d2296091a90dd15904c91f9e6ac8d890fce090243dc837107322dc43d47e790721f9c22152198d2e195a90bc7d70fb62e4c3ee8b91124a1f6432586470d021a143418ad716f6198436e86db0e86485c22284a6903b1fc440e52178fb61f6421584270cae1d1433f8249055148561aa8744a42715943a1521196fe183c541520f888a1d0a906c647085a109c0d280270351482e320842d084207fc08981fca3db0ec48f6520985022c52895c6692255481e33a8708a40b0ec40e752038cee11f255ac6851569480632586470036003c25851ff809247f641d87f592021fd28a9c84522a611928fdc7331b8d47e633091f78fba1f6436d51d1863609248e851f58636092415351f38fa6161c2ff863088fb10cc23e51e58a8a4792647cc8f055d471e31c87d7238d47c620d8639044d47be0e2800c8da71b4c32b51ed82360cda8f5c6310f86244c45c51e987a608dc09981c703f5476611b85f123b1323e18d8c8f0559479e11b83cd07e210ba8f2c4450951476630a864ea39710c429f861523b2472c32784bf0b361162398c7dd0a961cc28f1c26b054d47866498c95085d477e31c863b085d477634b869f0cad476e3ee8730a3b317ac2f6845899c3338466f842ea3af044c0a551d590ce10428e9c7150de5472e29f91cb0c9d474615382b10ce609ea8e7c43108ad46d63e191b50821473612482b0a397125c29151c9886611b400651c78e16149a8e2c7f11189470e3b991c18fd623da8cdd19b03cd46fe20882c310ce46f64848848a377196c22c51b9846e17ec05381fca36f242445248c18fde230431848998bca1af416484db109a230c44c51b590ca244e48a8912a36712fc2e551b1855e00dc25751af8fd223d43b851ad8cfe195a8d5c565029946a633e865686cf0e9c1b38336991f19a412c4c8d991e32342174d5f9abe358421751a78472463c323842ea34b23e442951a38ce6195a8d0c6590cad467e1e8831b085d4676332866b09e1068611c81a0a337209c20887ef10d946661a68330a32f0d2c0a551958cce195a8c9c34d0665464611c85a3034d463e11c81a6a31b08d41fa8220a31719dc32b517d878e45f28c4c6750cad461e21a84c6a30b15c42b68630a3071f1c33a8768a303245442e517f875e0aea25ac4b509ad11d62198474a2fb1f442f4841103de219c8bdc909104145e620888eb11da21aa8bbc7d10faa1b028bac431093211d28b9c2d3015145c63348656a2df045400648ad922a22b2467c901119d45b61aa825891bf19ec3b348419082204646f8810a2d7190431c811b0b9945a63258641004e003400a9167801e13da8b2c42b0842008456fc01b05c52b763ee87db15be2b643418adca2c71f643eb9161875e1e7a8a6d14d08c5457e45b8886a2bb009406f515b848a4566898883a913f1f743ed889e8fcf1f9c43e51578fce21128aac84508ce454e3f38888a2a31f743ed86a90d5611fc13e914f88c6098c8a6c887116e210a611c01500192e3e3ee87db0d0e1a245c7489f8d0e1a2461148819102240c44f489391e2224a8a5c7e71071452621a8656a28f10d400d84e708b12276893889ca2831f743ec9140a28b09f412a5143804e0032451c8b71145228646f88a0a2830b5436e513f8222003289ec7150502120c577513b85d6099a89cc48308c544de00d800ca26b076c09551338ca21f743ed864b0c8e19c425486b2a2632404418512f82020094070512d907a098a895c7db0fb20d343a2512980620032588c7dd0fb61f5c58c8b110dd22b0a893c90110e544961ab8266a2470464016800ca2430094006511f8996110a88ec7db0fb21d1288dc903110144666a08db70b6a371a604cc090dd2301288bc76106de160a41ec9031079445627d8466a2271f743eb82f70e1544463ed87d90fae1d943b083270ca21d12887c36d0cfa1d8a886c42b084e09a4154510b8c96191c884c469094d) (ReplayFast.packedGroup 6 0x9243f68ad7108e0c3c021828c84271f5c3ee8b910fb62e4c0688b7b0d0610343ec8b95124a084c21c9165163a13fc35c8dcc8873199c22b42138fae2e0c27f86410c9610343eb87d9172a1f745c880d116f6084c5be84f7010a1f6c5c98683124a191c216842b084e373435c8b1d014202940538977144248ac1be837f06f22b5c4e38b5f04920ac4029800d025e04640d242138d6e10e46c640d18fb61f643258647042600ec068843d247e12c221ec7db0fb2199c3a140d18fae1f745c8843d16fa14cc3ec8b950d6e1794109803b0f9a192c3238641085a1084541843701a212bc340874d166225dc188871f11ce1fa444a84db010a024c510856503fd2cc63eb87dd17221f645ca843d16fa1adc109803b081a192c216842b021a03340678b3116fe1c3c3758dd48e9b192c109803b0c8e034425786811506112c21b87d70fba2e4421e8b7d0a661f645ca86b70bca1f345c3808509b6225444b87e90fda239c486871f08161eca068ca83089610dc20687d70fba2e443ec8b95087a2df435b8c490a661794109803b0fb62e4c3e6842b084e12643a68dcd0d0a2b5c15882af0cfe09ec5c3808509b648b444a87e9117618c406882d3015903463eb864b085a10ac08680d301a248425c3c7d7087a2df4109803b0c9610b4215810f245225da541c7d70fba2e443ec8b95087a2df435b8213007610343258647085a10ac254874d170e2a0c0878ca312ee024c914814514412a0e5418b878c8e19042b34a83842600ec323864b09521d3425886810fae1f745c887d9172a10f45be86b724651d363eb87dd17221f645ca843d16fa1adc109803b081a18e4216842b084e108420d8031006a11bc11491a71a2e2e1c541815b138d10f6109803b0fba1f6c3258647087a1d3422284b1245f44cc3f0c65b0d551d363eb87dd17221f6c5c9843d15ae1a141be8213007610343ec8b95124a1f3432586470c8210b42138b830b1617843ba88f50fd222943a686b9163a48844bb803d138e06a48c7811d0222157c21b84f709520294917474d8fae1f6c5c987dd172210f456b8685081a373427fc65b0fc110f6109803b081a1f5c49287db0fb2192c3238641085a10ac213842109fe10f434084b1095e0ac41578445088e112401b8b830e9a0d5467881a9138e04840c78a211a2e07ec89fc117001910f627f840d0c9619046e6869f0fc2111421e84f68fc31f6c3ec8742887b103427f827d0992084c01d847f0c8e19042ab844523ca363421e887310ea1f7c3f0883b0fee44fc2b392338fae1f6c5c987d9172a24943e68017245a003409b813516be28841bc9226a27f084c23f840d0fae00c401b846d009233446ba8b7f0182097a27fc213007610343eb87dd17221f645ca864b0c8e190435c913f163a48844bb84ff09ee12c42548085014a029c3408a2124562e0c38c922d842600ec3eb87db17262494323842d084e161c2c98b87138e11bc0d4813100191c663ec87d7172a0f1c2f487dd172214ec18882330fb62e4c3e6842d0e3148ae3ec87d7172a0f1c2f487dd172214ec18882330fb62e4c3e6842d0b161c663ba88f511ee1fa43f58821100a22f40f680fb0c6206ac10580b523e22a0a27fc7d70fba2e443ec8b950d722c7489f821300761f6c5c987cd0c8e19042168427084210dc2228b830b16178427f86810eea23d43f488a50abe04740d489c7024248aa27fc7d90fae2e5422287db088e1f745c8821300761ae458e842b084e48b41584213881a1f5c3ed8b930fba2e443ec8b950c96191c21584270e321a043428ad7042631d425882b10d721adc3358b1d16fa0924222874c84271f5c3ee8b910fb62e4c38c868515ae1a043ec8b950f9a48cc034805700ce01844e389770462164c29d821316fa179435b9229010a03fc401880710121fa43f687ef112a22fc47784db09b218c438d843709fe2dfc8858764a4531f5c3ee8b910fb22e5435b840d124a328c049924484271f5c3ee8b910fb62e4c38c868515ae019c4bb8069138e018402b923724661034492864b0c82084c27b8445088e48a491a8b1d012249165109243a416003291ac7d70fba2e443ed8b930d0a2b5c20687d908561084171922d84921d32914c7d90fae2e543ed840d0fba2e44215842119461ae43a68b1d04920b8a109c7d70fba2e4429d87db1726164c11887d9172a021407f8803100a201c3f487eb0fda2084424881910d622fc0ca82131442029c58e86b9078a0b12109c1570fb21f5c5ca87cd0c7210b420d85e9078e18c40f68411042606ac1128a828e3310343eb87dd17221f645ca864b0c8e190438c86b90d6e2c745be913f246a48b427b80850142029c4bb8a2104660c442f483c72452200c3f4882103de04742b35241a2d2069289fc7d70fba2e443ec8b950d722c743ed8b93124a191c216842706fa0dfc1bc923715ae271c5af91f50352463c09e8033227d48d63ed87d9246a31cc91fc65b0e8548d63eb87db17262e0c2c587d9172a1f343ba88fb0fda211c47b87eb100a1f745c887190d6e2df435c8b1d081a192c320842b084248cc91484f705c6111c11e828d0e9a092456b5229810a02844bb823324511c6620687d70fb62e4c3ee8b910f9a31d46e684a1094648cc38c88e90fd623dc91b92351706162c3ba52358fae1f6c5c9840d18ea48dc6e684a10946)) (q (ReplayFast.packedGroup 6 0x1d141a787e713a6056c2c18bec81672e0c1878681225647e43eb89290fb22ff43ee8bf70f9a190431c842d0856108420d82e3164e0c2c35c83c518922e1c4c580b30a76290438f81fd2416239447781ab001a1fcc3f7885d10122f1c01d8027004a03f468b8229075a2a6c5d0820f07352f1e5c1912b23f21f743eb8bf70fb22ff4210842b05c62c9c35c8b87131602cc5208929241600346518d5b084e31d40748cd1005e2e561538d7504fe2bda5c3c7d708562e0c494864b085a043c0858025001a04545c34b9185ea09da5c3c7d7241629048fc87dd17ee1f645fe8421085644ac1718b270d72328c67881db023634f25c1c30f225647e43eb87d917fa1f745fb87db0c8210b4215842117062e1c1718b270d72328c63a801103fe2904048898b00b2016c3584b8797060c3c34091f90fb61f5c5fd87d917fa1f745fb87cd0c8e10b42138085001e005c63a8c3d03521ae44e98b270b260dfc04d8775131623fc188853b01fe202e3f8880a97070c3c34087db0fae2fec3ec8bfd0fba2fdc3e68647085a109c01d8b87002e06a44e9859306fe2e0c4c5809b01322c9c52086b9244d2e0e3eb842d084e00ec3238b87002e06a44e9830f085644ac5c18af7054e19cc01f8bc70d3e1f5c4948656970f00ec213842b22561f5c5c18af7054e00048fc87d917fa1f745fb864b0c8210b421082e3021e2c9c4c586b9194602440748a4119a207f417a82b5038603725c1c03b225647e43eb87d917fa1f745fb864b0c8e10b4215842708422e0c171810f164e262c35c803d1ab6328c4e9823f012206a45b3814314812e0e3ed827d00760c3c3ee801b245d0c3e89591f90fb61f5c5fd87dd17ee10ac2108b8305c62e1c57b8685061e4804007809b178e31cc020898a861f0c3c3ed87d717f61f745fb8b8715ee1a146778b9122563564494800d0fce274c5f48d13172a063c0128c7297d3009c0198c7304fe35ca5cac7d70fb22ff418787db17f61f745fb8b8715ee1a145c88929001a2e5469c83ad17420eec3f389d30b260df43e68639085a106c1148a9b07c21dd41cd918111e52e5689587db0fae2fec3ee8bf7170e2bdc3428d590c7210b420d8b94861f2e4489587db0fae2fec3ee8bf7170e2bdc3428d5923f22e0c210842b05c624a431c842d0836005c006830f172b06ac5f48d7304fe31cc013802517290c3e5c8912b23f22e0c3eb8929084210ac1718017001a04743ed8bfb0fba2fdc5c38af70d0a311c187837d010a1f645fe87cd0c7210b420d8d3903e20eb452080ab1742073c1e3919b07ba032c068817d04512fa63ed87d717f61f745fb8b8715ee1a1469c8639085a106c019802f172b344c1128ccd04062a6a5c9c03d18e52e4600187db0fae2fec3ee8bf7170e2bdc342912b23f22e0c210842b05c624a43208639085a106c08a811b02321f9c67781fb1a72344c11289d30156063c54d8b9318e52e1e89591f91706108421582e30fae24a43ed8bfb0fba2fdc31c842d084e106c15882a90052003c0068b87178e1a0c5c88d39022a04643f38d13044a01b454d8b938202080c6664b91a2561f5c5c1842b084e0ac4154802923f21084171800f12522e3608d800c970f47e4210842b22560b8c3eb808500761f6c5fd87dd17ee1f3403380691316274c11983110a7603fc2c9837f16832d044024b83a25647e43eb89290fb62fec3ec8bfd0fba2fdc2158427164e1ae46e686830d0a2f1c57b8b310562019c030898b01662904056924296ff19bc3554b7d8cd2095a5bdc02d02192d7e208886916831fac47b87709663192c323842b084e015c8d84b1d806e0aba56bc64b085a10ac033810e950710fc510c87b0485271e3ed87d90cc21d124bbc8211212205a492cb4101822fa2475c7ed11d5222e017810c908f10ac210800d04a21ace00782e28167076415e86b9012202cc65146b18d661944358471998ce318c2418c72881b1dd424988fb051b23b444542138856109c15482af00264482068c2130fae1f745c887db172603445bd86830b1e14dc20687d9172a24943e686470c8210b4213828d0cb61d1438c8b1d06161ae41e2871f11ce23a43f487eb120e23dc3d987750bd2176c2f2837f14422e345be89c7028e47a492081a88e330a3432d87db0fb21f7406886a90e8a19cc3598213081a1f5c492842b084e10848fa824900760b8c0078719138e05043f34719810a1f5c3ee8b910fb62e4c0688b7b0d06163c29b87cd06fe1dd447b87eb0e3208c44028a21013a25dc18880fe8e3302143eb87dd17221f6c5c980d116f61a0c2c787d9172a1f3491387190d6e25dc0508b7c8fcf191c2168427034a48343a6c11900190a3610985570fae1f745c887db172603445bd86830b1e10343ec8b950c9619046e686b90d6e2c745be828d09ee021405080a712ee288438c837d06f22b5c5af82490fcd0a363eb87dd17221f645ca840d0fb62e4c0688b7b0d06373435b8b7d0d722c74109858f124a191c21684270aca0a3404280a1014e25dc510871906fe271c0d481a5087304648b4428d8fae1f745c887db172603445bd868319de1f645ca840d1b9a1adc5be86b9163a24943238641085a10ac213842105c632840ff8a2103b634e414689c70352069408b9168851b08f43eb87dd17221f6c5c980d116f61a0c2c787cd06fe047c3ba8b5f11f6) (q (ReplayFast.packedGroup 6 0x1b72631c7ed100d05b63238639085a109c20d816d231e00941144c499056086261ec91510552c9e32386390222160a418c01f23751af635e865317411f7e3ef88310485271e3ed87d7138d2bc608a836d06651af649286bd002212048b749c78b021d824c9c42b084202ac171488b833204440c346bd826a1f743ec86bd17da271c4ee888b0cc21b6a445c6470c9612a45938bed0fb61f6421584271326222a4eec719091a27724e3c6bd17da191c32584a9026a1f743ed87d70856109c6318d7f1b1212245ef8be3164e1a146c68af1187a271a5f6c6470c9612a43ee87db0fb2196c358921513152c9e3ee87d90fae2f9435b8bde8d7b1af42198bec861f1f743ec87d7061e2c9c61c4bed8cb612043ed87d912531d143a1814912512e863ed87d9069e1d125b3c10f131d1af62198481026a10ac2138421083647e435e91a702222d9c09e800c96cf1f6c3ec8747027e0032445c64b0c8e12c43ee87db0fae222c6e68c3717be29063448b148d7b1f6c3ec842b084e1af44c9cb6705611af6325864709621f6c3ec87d711ca222c35b8c3b17ca277c58d86830d7924a609b800c9117192c32384b10fb61f5c6e68d8d18ea12345fd8be2890304d43eb864b0c8e10ac21389250902264c5d08bed096204ec4458929006e0abc47286b71b9a363463a8d75050a123457849298902222c09d8bed124a264c5d081350856109c5208929187b0d54158488b8cc2222a520c009124a264c5f6848102762e8409a842b084e271c49482b1055e09bc8b849298c96191c25887d711ca24a435b8a411b9a2fee3428af082771f6c3ec813b02721d1a5fbc04118e52fb64e9848097431f643eb864b0c8e10b42158427174200c401a810d231e26544ef89d317d31f643eb87db18761f7461c864b0c8e12c45f28683007e31ca5d0c7d90fae1f6c61d87dd1872192c32384a913a629045f249938056009c4c98b7f8ca21f6c3eb86470c722a6e2c1876093271204445c7db0fb21d140a387428903249409a87dd0fb61f643eb8993187230ec52e8533045e179c54d802b004e00944458b1b06fa1a145bf87d90fae18e420d842d04522acc3ed8c3b0f9a192c32384a7199a36246cf8d1317ca08442408b958c621dd48e088bc96ff222c54d87dd000e00043ed86b100aa0d3c0a54b278d762cb2445ca9b16fe009401580290fb21f5c4c98a5d0fba30e400081350fb6192c31c842b084e106c154888b00ae196c3548b27132a19b404983030a4e32945c1cb5d0dd6304a5bfc00700020d54334814b00a6095a54dc993124a1f6c3ec8a9b16cf0d5457bc6690e892a6e000813515ee02ac8fc8a9a95ef1f643eb87db18761f7461c864b0c8e10b4215888b021a2c6c01880cd019e1a142548b5d0e1e304c35886eb1b9d2a6e3ec87d70fba30e4325842d0856108408782e3132a2cb404a86bb1945264e4928007000204d43ed87d70c8e18e41a7814b132600ac0138583223a19443b0430f8fba1f5c1874993953600043ed87d90c9610b421584270842106c8d38035005a05d40b9810d01a223bc323864b09521f6c3eb8427191e2bdc5f18b191326010438c4af78c8e192c25487dd0fae0dd457b871914822c54020898e95ef1f743eb87cd17be2bc451e8bd90d6e1a142c39226953710ac2138421083600a401991a694831a0c38c8d8913bb12146cf49298fba1f6c323864b09521ac43eb8be313ba2c64021871891cb1f743ed86b10fae30dc4ed8b1517be1a2435ec04318e50c3e35b86bd165504d63ee87db0fb21f5c494912b061e2e0c059865b11ca249409a800d164e1ac435591330e8a1d0c0288147015504d6472811d15ee02cc042830f0d021f6c3eb8bfb0fb22ff43e68639085a106c0898111044a2a6c1168133148217a41e381ef10421fa447a876e82671f6c3ec813502661d1a593c88b0156274e32d87db0fb213fc0a3874493171f743ed864b0c8e10ac21382a7095219cc35449258aca10f2472caf701660214187868122561f6c3eb8bfb0fba2fdc3e6864b0c7210ac21388e5241a274c11885930eea23dc3f5880511d22e54445898b062214ec07f80fb0e3a00ec05a86e5054e00dc135852712492396187865b0fba1f6c5bf8b8322561f5c3ee8bf70fb22ff447286b9164e24a4006830f0cb6108421580b30fb6192c3238641085a109c08d87450e8607ec194856701561154251810d054e0bd48e84af78fae2e0c49487db17f60df41bc837515ee2d9c0688ba106520032445c64b085a10ac213804f11160a9a5e3c77510a3214448488f497431f6c3eb8bfb0c8e109c1bf837513a603440298173231d2e5618787dd0fb6196c5bf48ef8cb61d12472d1f92256356c5c1830f0fae24a43ed87d911ca196c3a287430672155c477827d170e36342518454970f110c43dc87b048923be18788e50cb61f6c3ec8745069e1d0c3ee86470c821ac4251856691cb23945c187d712521d348fc8c7511ca2e0c3eb89290856109c210841b1a2e469c4e9818f001a045467848e591ca2e1c019802f11dd2e1e8fc8c752256356c3eb842b084e2e52477c30f0d021f743eb8bf70c9610ac216810d13160c443e6853b0e3e23a43f588f70fb62fec21384210836469c4e9859306fe1dd2472cb83061e47e43eb89290fb61f643238639085a106c0158027004a345c1148a9b0cb6) (ReplayFast.packedGroup 6 0x101c1848b2b23ea2dc408f877514b223cc0fd87f303563122623c7d70fba01344ed8231010a311a8e1c7d70fba01344ed8231010a0c14623cc4701f546e63f680b503862cc434087d70fba01344ed898f02fe1f6c61b837f0b2608c404287cd01ae03645588b5707d60c1462380fb01ee18ac0c7821b10561fcc4798774988f1f5c3ed87dd186e0dfc2c987cd10b7470c40247ed8fae1f7402689db131e070c5a086470c9612a45988697000218e4215842710b6140c29191c709ce09ac05682d3054d140e0e187d70fba263c3ed8c37009a276c2c98231010a1f6461c87cd181e2f1c5ab870f01820c1466a8cc101f6140c27d8807198a1fb427388bf026a17943184bc78fba1f5c215841b04d61c241814b41800e00043ee87d70fb618e4216842b084e106c01a8031006e08a415782a7156219c432f8c470d5230948e4815b181e02fc65841c38fae1f744c78007000201344ed8231010a2c5401e830d038623945a087eb100a03fc07b852f016a303c8e4885a968300f43eb87db0fba30dc1bf859304621f343258647103223dc0ca815713161204257498b800e00043ee87d70c7210b420d91c90062303c6288229017e2ac20e1c7d70fba263c58a830d009a276c01e80010fb630dc1bf8593046202143e68025005601d40e18831968203fa0e1c7d70fba1f6c32586470c7214d42978135181e148c29384e7094e19b43f0417f8fae1f744c7809d000e00043ed8c37009a276c1bf859304621f3432586470c7205fc0e185350a5e14e409a8c0f17be47244188b15007a065c62a881b004a1fbc29188fd09ce120425348318002001c8e487d90fb6191c02b8b3123ca1a7c3a1417f813a1f5c3ed87dd186e01344ed837f0b2608c43e6842b084e0c14186830916ae2c54595826b02fe065c40d87ef11fa0b4c15484818d021dca0e1c7d70fba263c04e87db186e01344ed837f0b2602142158427237600ec01f803d17be2c54598868103860a9c0bf8b2b0fb21f5c3ee8c39078a08f43ed8c37009a276c1bf8593010a1f343ba88f50fd22124161417f8076109c21587d70fba00f458a81c3054e08f401f8bdf16621a043ed8c3706fe164c3e6817f23ea2dc45e3833c83871f743eb8639085a106c017803304d632b41148b57017a2ac20bfc7d90fae1f7461c8641085a109c21083c707820eec52c8b71177a07ec8fa81c3005e09ac5588cad017a2d5a04ec7d70fb61f7461b804d13b60dfc2c980850fb230e44978427084204740bf840b078e0f041e28a5916e22cac0f881472372027409a898f0a6a46ec01d803f007a2f7c58a8b3123ea0924418869f006e262a0bfc11d0fae1f6c3ee8c37009a276c1bf8593010a1f6461c87cd085a05fc31785e90bca296409a81f1014e027c595898f061212048f88ab113a61dd434091bb007e00f45ef8b31162946ee118819701fe46c640c88f91009274e11888f711fa1fac3f7880510d2206c07d8411041e064a240c031004a00bc4e98cf882ff1f5c3ed87dd186e01344ed837f0b261f340bf8481006200940178cf90d021dd408e87d70fb61f7461b804d13b60dfc2c98231010a1f6461c86470c7210b420d88f511fa1fa43f78821103627740c98a5903e20894558815b0b06309267cc64b0c8e10ac21382af095e2392240c17f0fae1f7402689db0c8e18e4216841b04522ac42408cf902b646c461251658cce13c267cc11d0fae1f6c3ee8c37009a276c1bf8593046202143ec8c390f9a190431c8d0b0326205c3f48821120e27743d78a590f0207c42e78cf90b7230b2240c7d70fba18e40bf841b085a08a4558811d0fb630dc02689db06fe164c11887d918721f3424084e7237630940ad8cb10326205c40c87e90fd645944348a5903e2029c04f8cf91656263c1048309082146ee3eb87dd0c72106c2168229156201344ed86472363311c2c148a98fde22a2623c7dd0fae192c216842b08e200ac2378c0f021a2f7c4c7803f017e31420bfc11d0fae1f6c3ee8c37009a276c1bf8593046202143ec8c390f9a192c3238639085a10ac21381570066009c01680350326043440b8819131e1fa43f58821112a21a445e89dd14b207c48f88ab110b618c4302860f0c1630b46078c250a46149c25f817f096604d406884d707ce10dc20884a9060a2f7c4728b570e320a9c382865f0d51216e3eb87dd0c9610ac216810d131e191c31c852f0a7214d46078bdf026a148c27384a8809b1f5c3ed804d10b605cc0ba876490b7013462387d70fb605ac0b487648fe31fc442d4c47988e1f743eb892f0019215e48a8856988f191c2168427002e003c0d4404d8856109c210841b234e003c04287dd0fae1f6461c892f0fb630dc323842d084e069408e91b1001a014c02a816d009a009458a86b114822ac44c7837d188e344c666830d041e080c8be8d3903e229628d8c42d084e191c0d287d90fb604c40978746a33717343c087aea3031ad43d951718562200c01d80fea2cb1f3432586411042241c4ee87b3010a1ad427b51338ae630926eac37f0ee2065c6bfc8fd17ef230c40d4b518d0e2fda5a5cd9f1b6613ec6e74b3b96762d2c22e8b509aeb00bc00649dd878e07ba38cc9dd0e3235fc2448d8897f719845d04a418fba1f5c5fd868314812fee3ee87d717f62f7a668c42b084e47325c9c6851725323e3ee87d90cc2)))) (q (q (ReplayFast.packedGroup 6 0x161c45d882d0fb230e42f4822f009a1f340b3840506fa0dd458a80d1027e05bc0cc8ab10c1618c410d80f101da31320b3c7d70fba03bc61288f50fae1f6c3ee8c370b0e0ba209fc42d084e191c0d4920d0fae1f6c3ee8c370b0e22ec3ec8c390bd208bc49787cd00d201745ef85390c62182c5588167001903be3eb87dd01d62dc447a88670fb230e41e3822f009a1f6c61b87cd0c9610b4215817102d605dc0ba8ab101a20dd41f3841101de06640a0810f1836263c2c5830d06121dd458a8b2b0d023342077c7d70fba20b4117804d0fb630dc3258647085a10ac21381a901de04fc4c7806302160b9c35880b519de32840ed8214827f1f743eb892f061a2c5402e800c81df1f743eb806500d2263c1868b1481d7219c41688170fb21f5c3ee8c39078e08bc02687db186e1f34325842d08560de416389db073618a42c3858b0b1e309460d8bdf090e04fc0b88177156203441f38411043602d4085898f01d603ba09fc7dd0fae24bc323842d0856109c210841b034a469c09f80550019121e323842d084e05ac09881a481d71f743eb8647084e101c18680eb162a086c0348ab102e2463a077c7d70fba1f6c61b839b0b1e2f7c2c38c250c52205c16389db06f2219c41687d918720f1c117804d0f9a321c0b88177156203441f3841104360c340778b1500d231321cdc7d70fba1f6c61b837911ea0ba63e6877085cf018c0328a40858f0de41178593023e064a026c04d05871f6c3eb910e85071f643eb87dd187217a42f08a59028e306a137c8f91031070e325842d0856034c086417f8ace1d0a0bcc5670e8d03e600b81130019032e4348410813b19042168421038207ea026c09d0fba1f5c49787db01f2032c006804d156205e40bd8764809b1f5c3ee804d13b61f6c61b837f0b261f348d787d90fae1f7461c8421019603e404e892f001a045c320842d022207ec52c83c70bd201344ed8231010a1f3431c8821120e07b43d781b10f02173461640cb809a032c3eb87dd13b6027449780f9001a04540bf87db0fb2191c32087470e8a199c2b3417f8fba1f5c31c842d08360ca408d80d1044a056455840f98fba01343ed864b0c8e10ac2138019001e006c15388e5240212a433887e08197070c215841b01960c0c07c87dd0fae19dc38485131a1601fc65840cb813a03e43eb87db0fba30dc02689db06fe164c11880850856109c05a80cb0076003c0808195131e01ac036881909421fac154880505a603dc1848b2a819703e43ee87d7125e032c0bf826b8ce209aa0bfcc591a021f743eb842b084e344c157817e84d7197c32b41c381f234043eb87db0fba30dc02689db06fe08c404287d918721f345ab826b1a360bac17482e71962070c065823d05a62cac1e291be84d71f743eb86770e1505fe1428b1481f31f5c3ed87dd186e01344ed837f0b2608c43e6817f0076065440d87ef11fa12043eb87db0fba30dc02689db06fe164c118817f0076065440c87eb117a205c3f48849104218e420d842d01f208a45588cb11a0e340421584271a2609ac154920919f909ae3eb87db0fba30dc02689db0b2608c404287d918721f3411e82d316560f1416182c706120a0c187898f162a04d4033809f17be296424385e903da082c318417f8fae1f7431c841b085a03e41148ab11962341c680804d0c9610ac0868cf9019605fc4c7865f05ca0c0c05f866d22a103e66808d07009a09ac17280f919f2032c00c865f05a60bf412a8d1b04fa098c41f87e311ba1bc207cc0b5013a1f5c3ed87dd186e01344ed837f0b2608c4042803b001e04040ca898f00d601b440c827d08fe1fac1318805108603e43f2852f110e118a135c7d70fba2d5c0bf81c3816a1f5c3ed87dd186e01344ed837f0b2608c4042803b020206544c78819060a1fac40280f682ff032c16982b68197316468087dd0fae10ac21382a719fa09fc58a409d8fae1f7402689db125e05fc0e18031005a03340678c0f0e1e02746838d1b09f6342c15b80a1098502763eb87dd02fe01344ed81c301962ac40678c0f0c1e03345ab83eb006200940178cf90d0202d404e87db186e0dfc2c98231010a1f6461c87cd0c8210b4210815901a21dcc47988f50fe61fa44158821043206ac0fd8a590bd206bc4ee8bbd023e0c9c5b841c38fae1f6c3ee8c3706fe164c3e6864b0c7210b4215841b021a009c028804f045229043588ab11a26333410782031a721dcc47987f310ba1f643eb87dd18720eb45de83bb073505fe3eb87dd0fb610ac20d898f038605fc01d80250052015c5ef853904d61a041378b57060619b432d86a884df1f5c3ee87db186e01344ed837f0b2608c404287cd060a216c07f426b8fae1f744c781c302fe015c5ef8539005200ec2158427055208f43eb87dd009a276c11880850fb230e41698b2b078a0c2416180ff10922424401417f83861f5c3ee898f009a276c325842b084e2d040bf8bdf007e14e46238c4918f20abc38c826b04de471c2814c798fba1f6c3eb842b084e19b4354865f23c61c2a624cc5118ce1f743eb864b0c72149c63c8505181d311e00387dd0fae24bc3ed842b084e00bc10982a70cbe1fb633786a882ff070c0bf87d70fba263c04e87db186e01344ed837f0b2608c43e68641085a109c2108b310d021fb405a802f2372303c29791c316ae0354558860f188e) (ReplayFast.packedGroup 6 0x109c210841b00c6055c075810f234e263c4ed8053026a024c626818f0d7a320a077c6e1061e328a076c42b08423344124869f23ee0b8a029c64b009a014c32084f50d6a1f5c3ed87dd186e10ac20d8421084e018c0ab80eb234e276c1bf85930fb230e41e385e90f9a04fa075c0530fb21f5c3ee8c39078e17a402687db186e1f343258641007603ac60d80ef13b6164c1bf80ed0166050427a40ed845e1f643eb87dd187217a41e380ed01e207b4026842b0842025c595814922560b8a0a4c7d70fba1f6461c85e9078e00ec0758c1b01de276c3ed8c370b260dfc3e681418d6a04fe10a87b281e320843f488f50fae1f7401d80eb183603bc4ed87db186e164c1bf82e881df03b4029806302ae1f643eb87dd18720f1c2f4822f009a1f6c61b87cd0c96191c320842d0856109c21081a5028204745b881eb1046209c3f587ef10a6243c07787b3047a1ad4171813e81db014c03181570fba1f5c3208639085a106c07640eb80a6018c0ab87d70fba190431c842d083603ac076c1ab044a2ac40d885cb185903ae3eb87db0fba30dc2c587d91872014c0318157078e17a4117804d0c96191c320842d084e03c44ed81a5023a07ac41187eb114e157c21b84f30d79014e03181570fb21f5c3ee8c39078e17a43ed8c370c8e10b421380ed035603ac01d8149183603c44ed81a50226014a078c58b045e0dfc090819712ee07aa029c7d70fb61f7461b81491836162c3ec8c3901d603b40d583c70bd208bc0ec892f0f9a047400881eb001a0534410805300aa1fa458a8a4111ea03c20a4c0eb01da1f743eb8167185a06ac03187d918720f1c2f4822f009a1f3432586470c8205241738567023a1af40f584f7104e1ad43f7890f0f650b9e0ab87dd0fae24bc3238639085a109c20d8015001a009401582290b062ac4612815b13b615940d241498b8e45aa075c0ed0fba1f5c0b38c2d0b8e45ac3ee87d701da06ac0758149183503ae3eb87db0fba30dc215841b0842109c0318157234e276c1bf85930c9610b4026810f131e1f6461c83c70bd208bc3e68647024203ac0f587e91046205c47a87eb032e1dd4453803f0d02157c5ef8437096105263eb87dd0856106c210842700c6055c8d389db0c9610b4026810f131e24bc3238639029200341cd8439007a2c545988b410d2e160c1738c2502b62ac221cc7d70fba192c215842d009a043c4c7806302ae191c626898b01264794059439b8fae1f74215841b0842109c0ab91a713b6192c216804d021e263c323863917be239401f8b4118de160c8998c6682931f5c3ee842b08361084213806302ae469c4ed864b085a0134087898f01da059c61685c702922f7c01f8c7d0e6631ba0a4c7db0fb2192c3238641089612c42b3814911dd059e03181570fae1f743238639085a106c0b386010c0a17fc6078ab1184a08a428a858282cf1f643eb87dd18720e6c5de878d02cd0e6e1d680ec85cf18e40ab841b085a08a43ed87d70c8e00c454d421b86ea0f94208416781da06ac25987d90fae1f7461c83c70bd21f342dd88b50fe624143d740ed80c6055c02687dd0fb21f5c31c842d0836089455880ed185a06c43028c8b02ce276c0ac80d10436047c5b882e70f3a3512173c7d90fae1f7461c878d064e2ef210dc7d70fb61f7461b837f0b261f6461c83c70bd208bc02687cd0c9610b421581eb10421fa440b88bb032e18c401d80f316cd059e3eb87dd083618e40318157085a089455881b10fb230e41e385e9045e01343e6864b0c8e190421381a5023a07ac41386bd0fde243c3d986b5124a13da076c06302ae1f643eb87dd18720f1c2f4822f0c8e10b421381670436276c0d2811d03d6209c3f7890f01d9086e3eb87dd0c721f6461c87db186e1f34320859306fe17343c083c70bd21ebc10ad1af120d05de337865682cf1f5c3ee841b0c72018c0ab842d044a06b455840ed878e17a43e686410c72466a031c7d90fae1f7461c83c70bd21f3403187e9120e46040b380630fd2208402687dd0fae24bc325864109ee05dc643821522d203ac0768c1b088a2f7a10ac04d0232321a0bbc1770fae1f740268421085644ac1718b2b0c96059c497842d01220b044c78cfd0872043a0bbc7d70fba018c3f489070fb230e41e385e90f9a1eca0b3d12b009a1f743eb842b084204d48fc82e316560c3c04b8ca2827f13d4187813481df0de419e40eb8fae1f74325842b085a0134087898f120e229441087d918720f1c2f4822f0fb630dc3e686410b161ecc35a80eb13ba157c049843709ee02ca075c7dd0fae191c2168427023a048407540ed8fae1f74325842b085a0134087898f0fb230e41e385e9045e191c21381ef189a047401f80eb8352276a031c7d90fae1f7461c83c7045e01343ed8c370f9a192c323842d0856205c47a80eb16e2018c4ed859306fe06540c9803b0242043c60d898f007a00fc58a8bdf01da08f41248b2b012203bc24084b081df0c2421b8445026a14d444c40ed8f9a10ac21384810561018e3eb87dd01d62dc447a892f0fb630dc323842d0856109c210841b00c606948d3812f0022050460d858b01da0df458a8053001903b63eb87db0fba0ba461b406391ea01343eb87db0fba30dc3e6864b085a10ac0778c250b0e03b44c7810f05ce018c58a80f186fa1dca076c7d70fb61f7461b80ef184a)) (q (ReplayFast.packedGroup 6 0x1f5c3ed8c3b1262013432586470d7a04bc09b80f102621944333865b0736129c00b8be5001a1a0c0888b270297367c6e18d130ae6309a098c7d90fae24c40988137825e1f643eb842d0c9610ac2138001027e04dc01b803100560a9c08689950436196c0b34137826e2dfc5d04137825e1f643eb8001027e1f6c216864b085600b40138035021a2654173865b24262fb2097c12f05062e82098c7db125104be35e811d0fb21f5c3ed8c3b1262013421686390836021400b80a1014e265452e83110a76069c27382e1029600340888225156605b40988c1d0e8e162c09789df06fe2fa401d91ba8263013429d8311023a1f643eb87db18761f3409b813116e6277c1bc83bf0b26274c3b8416d8cb605da0a5c6bd034e139c02687d70fb202844ca853b0622029c52e8017010a04743ed8c3b1262001c0b689df029a08840a5416d8966013429d82330fb21f5c3ed8c3b0c8e18e40b68ab3061e304c25f8c330bba06c40f4882910e223148f98c2708e205d42c1430f809a14ec18882330fb21f5c1aa80bf0c1e06bc07d8bc31002245444d85090dd60acc5ae42e1834e01343eb87d90d7a02844ca853b0622029c52e8085023a24c40d580f902260b840b68ab303a20d5425f8c1285c3044c35e81a709ce01343eb87d90142265429d8311014e005c042811d0fb630ec49889df23ae0534110c37f0b261d048dd803b007a00fc5f48b1b24322f920d3c04d0fae1f6435e80a1132a14ec18880a714ba005c042811d0fb630ec49887cd085a18e420d82e1044206ac07c8113061e1a0432d81a70872304c1aa8ab302da08a44ef8157057d10e63ee87db0c9618e429285230cda11b435441a7885a191c2138025006200b40d391ab17d90d5611980bf0c1e03ec4008807122a23b441588250432100c0f3430f8fb21f5c3ed8c3b009a10b432586390856109c20d821b05ce00a401380250552148c1148b1b18262acc34280bf19990886187822085c31f6c3ec864b0c820b841aa84f10aca1d1a187c65b17410886026853b062208cc08e87d90fae1f6c61d8931085a190431c842b084e106c110800d0222172c1128c33156617740d881e91a722084342890922e22c6a110c7d90fae1f6c61d804d085a192c31c842b084e106c10d82e70052009c01282a90a462c6c6098685199a088405f8ab285cf01343ec87d70c96191c2158427056212bc58d8b5117c9086e3ec87d70fb630ec026842d0c8e10ac2138037006a00ac15481a716362e4c4ef413f8cd245b2078c433012e03ae00b916e816717a44ee821b0f65025e3ed87d9027e025c35e82e70cce484a04bc13f016610cc3ee87d90fae192c320842d085610840ff80eb022e0c3c09a86e101de03c4087800d002a025a077c7dd0fb203bc09a40eb827e03ac21980b3061f0b9c174c6670fb61f6408d8743089a0032075c42d084e191c0d284210c8207fc3ee87d90fae192c21581350dc20c3c6788d17194603ac04b866705d2043c63a818f12810ba621980150936115204bc30f1b8a33c43eb86470c82159c6c6855b1496025c59442e78c96190464784f6857f08c41bf8593032635fc3ba421b921e07ae461882683b319c425841678fba1f6c33886aa828f10cc8d6413f850603462198062816710cc3ed87d90fae1904216842b084e10840fe82e7087644ac15f86510cfe19c43a2874317420aa419c83270656155c068800d01660af409f82b305c6132422686b502ce051c6b981d904ba284a0b3c04d0fb61f643eb87cd1632281c58d8ac7045e17a41e3830704361ecc9118866828f01343ed87d70d0a1a1c52d8b5b03d6076c12e8ce28167192c3208c8f028e0c3c059844d09ed051e3208421085a07f402687db0fae059c0a38dcc857f1904210842d03fa01343ee87db0fb21f5c3e682e908721b8409a86bd0a660c3c0b38ca31ab6296c52e8a0b01d60afc2f2830b129e115c3d9439b8c9619041cd4457920e1fa4473871f0d0a1a0c5038ad7147910ee895843b026a04fc8fc830f1a7910ee173912b1a4610cc3ed87d9099210e4328867f0ce21d143a18d271a720ce41958557050200342268b871a5510e6325864105d20e6e647919509ed0ba614186568283050452b8a33037a27fa0a0c141152606c45db42e788660ae4031828388561084334866105c508563ec87d70f3d07ae21584270842106c64a843b191907666508d3903b633ba0b3cd3d1946076c6784149a2f21c7a0a3ca5b0d0a281a0a2c04d0fb61f5c5e0868515c505060db81af155d04fe215842123f20b8a09dc6770e1103c6075894f012e25b2075c093012a282a031c67b0cad014e24d806c809b1f5c3ed87dd186e10840268641085a014c52c81ff023a04ec4ed823100c600ec3e685931ba9018e031804d0fae1f740298a590842190421681ff0fb21f6c32580eb0e8e15945fd84f681d71f5c3ee805314b210840268641085a07fc075813b241624bc078800d0fae1f744ed864b085610b4026810f131e2d0401a8b1511ca00f44c540f18fba1f5c210804d0c8210b40298a5903fe051c60d828301d61f6c61b813b13b60dfc2c98063023a24bc3e6864b0c8e2fec27b84370cce157c22b88a5095e1fa434088f50ee903ae3ed87d9028605143a340638fae1f74216804d0c8210840298a590d7a07fa029c04d0fae1f74325842d0856) (q (ReplayFast.packedGroup 6 0x1f6c61d920d13be0dfc02b86810f9a164c3ba88fd1186206c47b88f9117a08c431c841b18a2313462a819503ca055c318822904222aca032c04d06221f343ec87d70fb630ec078805d241a277c1bf80570d02164c3ba88f711f223a429d871d0dca2014118842d0c9618e4215841b007600ac0148027004a03f4114852706062acc60980c916b9017e216864b0856043c012810a80bb015c032805d094604c407887d90fb6191c320817e80bb03c43ec805d0fae24c402f87e713bd017e078805700ca1f6c3ec84ff0fae2f9401d8c3b009a1f34323864106fe059c21b856680bb019401d80570d0204c407887d90fae1f6c61d8931009a1f743e6842d0c821084001800f223a07fc52e822f00be2f9435885370b1e017402c89df132a0dfc188877511ee23e440288e901fe48c404886b5108e2cb202fc7d90fae10840788641085a003c0ff8a5d045e004c01d80570d021f6c61d804d0f9a10ac02f805b13be26541bf8593062214ec3ba88f711f2201447480ff2462024435a82e31659019609880f10fb21f6c323864102fe1f643eb87db187610b421380f10c8e06a44ef859306fe015c34087cd0eea23f4461881b046201a40ab819500ca23dc47c88bd11ea242444a864b0c8210ac2108437013204dc2228bfd029607fc0878a5d132a0b1c01e809316e62c6c07680ee8297013429987d90fae24c43e6842d0c8218e42108085227e07ec52e85e70c62135c25985cb186616ac2d78d34826f1f643eb893100ca02643e680570d0210b421380f10c8e06a44ef87db187601a40ab82bf026219042108c1d08b2048452e82e903f50266225843c80d301943ec87db01e2191c02b81310c8201a424c817e80d3191c02b86390b061f6c3eb866f0ec101963ed805702621f743f6405781e21f643eb87db187624c4026842d0c8e1904213842100ca07ec0ff805700d206a44ef813717ca1a0c6778c73007e063c4ca8d13013244fa09bc7d90fae1f6c61d842d084e03c432380690352277c2c9837f00ae1084320806503fe02140fd8131126201343e6864b096212bc9008437001a071c619867b0ee21d0c3b088f5088a11a44848bfd18262254299812f8bb212d2034c057084203c4320842d00ca07fc0fd81ab02621f643eb87db187624c402687cd0c8e18e4213803b001e00348f7809d038e045c5e18ab3186606941f0822d0c0a277c1bf85930ee21d0c4798567122a10dc4158167042e2f940ad849b02e9015e07887d90fae1f6c61d804d0f9a48344ef837f00d200ec0978069004e00ac3ec87d70fb630ec02686470c72015c58d85830d0a052a04bcd130ae6370a034c7d70fb203c490689df0fb630ec026842d0c96191c215813717ca2cc42578b1b00622e4c086899480cb03c43ec87d70fb630ec026842d0c9610ac034920d13be019409b809717ca043c598899517262c6a032c7d90fae1f6c61d80f100d248344ef837f14ba01343e6803b00560194097cbe50d06059c21b812e80cb192c3238065094d025e3eb87d901e201a490689df000210b432586470856025c09b8be5095e069c018810d015504de3eb87d901e248344ef8097086e1f6c61d837f009a1f34216864b08561a0c0b38cef007e063c4ca8b7b1a25025e3ec87d7085a192c323842b09622fa45f289950e3200c408640698fae1f6407887db187601343258647026e01a4258821a80d304dc3eb87d914ba08bc3ed8c3b009a1f343258647007601a41bf859305061a0c3428be51636129c0338097132a0214188853b10610a0e09b80f1025d0886007800c80d304dc3ec87d701e21f6c61d804d13be08840348b1b0d0a04ba110c0f10fae1f6409b87db1876013410dcbe50d0604be3ec87d70c8e19042b3812f183904de3eb87d9026e2dcc07887db187601343e6843704362f9429b86830b1e088401d8493111a230c47e876c844301343ec87d70fb630ec3418dc319de24c4216864b0c8e190431c842b084e06a463989df008600fc0c78b1b132a344c1588cd1021e093c058913709ce045c6d985cb1a7216d4619421b886e1f5c3ec813716e6297411780f10fb630ec498804d0f9a10b432586470c8218e42138065035212bc4ef809706fe164c042801b034e2ff405885330bce334458d868519de31cc6e18775031e23d447b8d13121223e40068895117a045c26b86311a7212cc2d685cb1865069e09887db0fb2483a032c7d90fae1f6c61d806506fa0dfc58d806913bd019601d87d90fae1f6c61d804d0f9a01944ef8593034e1a1458d8067132a1dc4026853b06221f643eb87db1876164c11788f711fa23e44618805103603fc0cb809302422ff42228c1c834f1f643eb87db187601944ef8593093600ec11780f1009a1f34323863919de370c3ba812111ee23f460e88f91186111445e881b17fa065429985e702ae46140bac583184d019601d822f02621f643eb87db187601343e6806500d2265458d83110a761a143b788f70e8623e4222880517fa024c07f41678a6e1a0c2c7840c826f04c43ed87d9243d04c632d866701e21f643eb87db1876013432586470c82159c60e812f0d061a145f28b1b094e12c403480670076277c4ca805700c20c44026853b0fb21f5c3ed8c3b06fe162c0788931085a19042108097010a46ec0908a5d171a07ea097ccef1b12156c6e140f18fb2) (ReplayFast.packedGroup 6 0x17633e805c88db026c171405d8cf60172206c251242e34d2128c5b70b6634c2109c7dd0fb62e2c5c4868515a104f63ed87d7009a30c43428b0e812f1f743ec804d18561e1c5d8405d8fb21f5c8b086550fb2192c31c84c70cea19bc04b83ad02360aec109840d027a368c6d58d9f090214dc29687870dce11b429080db00ba075a09ec4c7012e0eb4256875f06de19bc08d840d0caa084c33a813d1af6374c6ed8d1f04a215cc6e4413d898e025c337813d0e66370a255cdcd0996362209ec3ad095a1d7c08d813c88db2bfc3438bcc812f025c263405d881a19541098d9f090235a432887dd0fb214dc29687870dce1c546d086db00ba12fc6a6828115fd10ee23386f3061f16ec4414283a2220aea09ec66f22220c3a04bc097096a36aa04bc6390c82173433786550fb61f5c2998213012e35ec6e48d45027a15a42b9876506de347a09ec6751bb619bc6e9840d0caa191c31c82510ebe160c199802d001a02046df84c500f232a427680a5027a0ada128c4810fb61f5c3b2850306ae1ba4373843c812f19bc2068655042619d432887dd0fb2191c31c80970ebe160c2568333005a003412882b30dba04f41418b4b090247ec27d86e71b5e34c42db8586827b1954016800d085a191c2139187098a036c8b48181027a06a2141c64b0c7214842d587d909021e3c3c18c0684a3195415b82510506131405287db087612ac23684d709fe062a255cd3900f23282236c48109561ba429185871ade16dc693443b9a8201e465242838ca21f743ec842d0c96190431c842b08421484070809b021e0b8c00a84f30db5025e337840d0caa084c33a87db0fae1d941ab836f0506461c27c9111057610ec1728509012e1a5c29b852d06aa1a0c2da445d8e663712141c41b0c7210b4112864b0a4211b428485e505060b943148267108a218c47187db0d2e16ac37986830d0e2bf2141c64b0c721484375828316960b1c22e42838fba1f5c141446d8c9618e429086bd0dda2d2c2368481113e1e1458146ed8fb21f5c6008c030f0a2ffa375c6550ca20adc07280e30002009491084550e311af63ec87d717b22f4c3c28bd68a6718e432887db0fb21f5c32381190b0614cc3b24697a29a099a21dc7d90fae10ec1aa8baf0f0a2eb2314c4fb1b5e15cc68545e59b8e15cc68d45bb91e223722dac687161516be41e88748b5b1adc09a45ab9a7202046d944c78c96190431c842b0836336466086750606335429382bb075a32d42e686550fba1f5c2638cc509f616e46048b4288771f643eb843b1755161e3ee87db17b630a43448b0883171f743ed818a861f0c3c29b455f8502090a29bc6550fb6084c2068add0a5a1a1c3428b9a822f00b408b45038fba140a299c3290e8914b624087dd0fb610e43c38add17721a245cc44398fba1f6c3ec84388a471f743ec825d0dd22c4c3c28b088a072c1444f8bd489031f6c3eb804d148212043438be2896b1ccc6cd445d896a1f743eb85090a0613e422e8b3b0dce2cda284cd010ae635ba281c2671086211445b8863110e238c23186f30d061a1c58844b58fba1f6c25a44ff8d0a1a1c59c44d78fb21f5c5638ac50f0a2afa0c5cb5315821a2459b4117822e08740c544b5969e2af43428b4c895b19ec3ed87d70c8e18e43b283370232160a255c7dd0fb612ac5c78b770d0a2de2255c7dd0fb62b4c56a86831599124e00980cc890f2bec57e868315cd12063ed87d714822c62236c7d9160e227c5eb4457805a0874072444d9206236a21ed15504cd10ee60f8787184110e661a8b130d122f72206c6550c96191c25384af0737009461143558f261e34027430f8f221e2c02743078caa194400d845485d31e0c5da42e78fb204d45cf878517390b86241843e858f1bb4375804c857f02fc0608a7485072cd45e786e9179101d633d852680e701d40008072843708bc090837b032d07fe39e865683cb0c7408541a789561914256417f87b61ef20bac5450bda193a0b3c7d50e39055611b81fe829f062c0c28027071606a20a5c3c70f6104de0aa8003029d04c6331845481e3198c22c40ef805a0372076c22f078602440f740cd804e1d32064d15304c9026617a82ba80d32884220405f802e003202ec6652281015e27380aa80a3230c404404f8fb21f5c3ed8c3b009a1f3407880570d02017490689df04620dfc2c9877511ee23e440288e900be0214034804f132a0c4429d871d01fe1b9401f803d17ca2c6c34b805118262f1c06440518c9618e42368526809f1f743ed842d0c9610ac0868051009e1ac2034c05f010a1f643eb87db187603c402e920d13be0dfc02b86810f9a164c3ba88f711f223a44028231009a02d40328995019a033c5ae8c13060e14b4375871c80cb0c4429d80fa80bf1f643eb87db187603c402e920d13be0dfc02b86810f9a164c3ba88f711f22014118804d085a191c3208427084207fc52e805f132a0c4429d806500d202d4018802f01f603f40488093007e00f45968bfd17ca2c6c8fa91e50e8d01a602687d70fb2017402f899506221f343ed8c3b01e248344ef837f00ae1a042c9877511ee23e4474853b0e3a1b9432586390856106c0348099006a00cc2938303170503263758b5c813302640748cad031e32c204ccc83031e321a034c7d70fb2017402f899500ca013429d842101e2190421681ff14ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2afe169801904a905ae0b581a490d321a43c84abd8c9618e436e82f50a490fb63b883ed11e62ae648987c294b3004c52c4ab380ba10ac2138ab2956f36fc2658d92956711e40158b1c95631e0c0264a9b80ba0a0c52ec4330cad117622e8a33850610cc5194a5b8502098a52cc29304a9295e16d84f2842b190431c85c9042a172a525c2690ec5290627c843c86ab455c466414586ae0ce4199413d8f3e1e741d885ca812f025c0a28355027928f60038003050610cc320842123de04540fd40978fba1f6c3ec809706aa1e145dd8bbf0d0a2b8204bc7d9012e28f43428b0d0f0e2b6a51ec7db0fb230bc3c38bb29467198402e86569443351403e8cd8942701743ee87d70a261c22505c42b083600c401b8302940f0b0c6b749df850209924eec2eb04c5276e01589d38022003202cc2bb00ba00dc13b88f90866195c325863913a61494196805893a710cc02e847900c20cb400649c785b60ada4cac6610cad263e2348760931700ac006496da4461e42249c4931b7d253e3738b5492830ecc15d4931806e0a9a497c83d117924a623189258ffa222248ac37104f5094614982509213120c541490789da130a128c02904ed062e0c582c704a1240e241812d887e48e4231409d8856109c15882a90052003c080806d0156003406e812d013907060e082249203243c3d9434b86960cd247cc03704f523de1fe822691eb32ec65e864e8d5b11fc35648f181ca037c477c317021d23b6310852091cb344c688842e91c719b432b48dd857a451246dc22501c9234e1e88313085d232633b8478918f327464d842e918b34d4699842e9187151c8ed48bf863e1caa45ec35704c922ee2428e109173150423c48b7891a14b245ac03700623cc2458c7a70f7e1e72457c01b08a9229e3338454914b44c4445489f8a821caa44dd15f08c9226638a868e83e7074411b81f30c9d225e00a849b239d225624a8478911b19c424c8478911709fc12148878862197432b487389121192438c48d1c1521be3d386c490db0e8419a435186a20a445be48278cd6209a435c549021921a691187ae90cf0fec1144865890a1192431c4cb0ab6110a42fc28b048521762b484f908f9216e23f843e8f6f1edc3d1485385ca213e389870c909721dc3f386c490930b9413b484788624652422c7a70e261afa418c66b00421162415c3b11053046c19a482780420962411c47f09921152410c11303e2075240cc4331031206e08c8336903300d489f48178e3608be47587ca816708bc05948158fa2489a409c22f22f9086e2c6821a82971f440a5480f8712467a3b9c7d30ee507b611781ec83cf08bc0f341e9845e07a20f7c22f03dd1f0e3e787c28f8b1f3c3e247c18f9e1f0207bc23301ed1dc63e987708f5b1f443d640ff846603fa07dc23301f51c7e3ea871e832f08c40cb41938462064a0cac23103291ebe3e887ae8f671f443d947ab8fa21eaa3d8c7d10f611c6e3ea871a901b21c44274809918622c2403c8c31119201643188149007218c40747fd90c61ff23ffc8b710251fee45b880c8fef22dc3fd47f391da225a3f7c8ed10951fb647c88ae8fd7242444a47e99212217a041c91501051f9e47888d28fcb240c46447e392061fda3f0c901118d18c646286308f9722fc31847bd917a18c23c8c8bb0c611e3e45c8630882321b4208477590d61042041c7ff01051dbe2189136842f08b410b4219845a086207ec23301f905fe3ec817e83cb08ec0f240578036015a098c431026103c621880f0827f007409f4065846601923b6c7d524611d7e02e89c68e9b166c8f2473d871247d2397c01922e5043e11d810e821b08ec08641fb846e07ea22ac43108a9042e11d810a83f308dc0fc41f7846e07da0fec23703f9130e21a84c2845308d41144225846a0892396c7dd0e5d1cae3ee872c8e531f74395471d8fba1ca2229c43108a51166218845888a310c4228447b886611ea23bc43308ed11e62198478835308e40d441a38472068a0d2c2390349130621a84c0898b10d42624223846a088a113c235044d1c663eb87ca8ddb1f643de46eb8be247a236ec67922251af6013888a8c53104431891c510dd179643284108b6b1044438886e8b5719dc28f803108f914de08080ac8a67040406f452d899610fa291d11b1065142621a816c8a0701fc66c44ff85ea00bc07244fd875a0aea216c2db0571016602e842d0c7210ac213841b05ea00bc26b82b7001a0dac12682250562016406e44d785ea00bc13d44c790fe24044398442896b120c256d23b08c508561d9821489271ccc6d7428380ba1f6c3eb86470c720a0a243c4350903196c32b4283a22e1d8a128c7dd04a20a0c344868517910a0e3ee87db18161a1c5e5425d850a099202ec67b0cfa01720c5c7db031509463ee87db090d084e3998dda80bb017405a841b085619d418186390c96149c33786470c82458c15d83ad0b9a461c12e82830ebe160c249821304a10a0e02e8675016a106c21583030505097625684811b45094631c86410b9a1f743ed8b45168e2d0c55c840d0d0a374a109c6390c82173432580b50a4e1f743eb82131ad235dc6b78d7b0a0a094460442138c72192c05a852705d6368c6e791191b6e084c27e825d15f1062e0c584ff15861a0c55b44938caa10ac21382a909260aba256c5010a0a365a240c4fd1b6d) (ReplayFast.packedGroup 6 0x2a6a02ec839088101665da81af14a9013624987dd0fae0174026870b05fa01640e0850280b30164109864b0c8201848ce801905a6027415c40618fba1f5c02e804d05061c243ed806108e21d82030c2830ebe10ac02686dd084e016407c800f054e005c33380670fba1f5c02e870b05fa0a0c384821314661f6c3ec86470c8218e420d8229026611a43588763042a159c56e8747081a0c9c04b80608267016407c828300ba2b1c23d4097812e12aa07cc653001a1f5c02e86670fb61f6432386410ec60ca408a8178813b016414187dd0fae0174026870b0e12194c15980ad0162070c51e898a80cf084c519864b0c824592030c7d9026a2fc43c382e680b30704030866700b101861098a330c96190427a8135084210ac33482e30fb2018456a865b1b9a356465082c10f062c92030ca33084210ac33482e30426192c32084f5009a1f743ed842708361a0403380611bb2357c65482c10dba2c8459182a91569019e340842b084e24c436e82a880c3084c519864b0c8213d43c1813480b310ac21384210836016426791e109960162026c669009901665198d8d099a328a027c36b030101360278427009a10ac34f8059055201743ed87d714960ada02cc04d009e1a7c519842708560ac4033806116620a343298641084200344c98133023607ea027c04d042628cc325864100b2093402784f10cb60272027c04d00b20934210842b14660a0c16182e30ca6109c32e82b101f2013a02cc2830426013402e866902d60b0c02c847882d710ac213865b055104f60078536813b0134109864b0c720274141852515650276519842108560b8c21382a90ca60bd404e40f981f20054026821300ba192c3238639084e2acc23d852502021dbc0b5806c80b32af415b404f809a10ac21382a90562084c1418ab3157a0162026ca13027a013422e87150926132c32d86671b110136026818b050601743ed87d90fae013c146898f17cd0a361098a330c96190422384f0809f0134027845d027a1ba40c58283042628cc3ee87db0fb2192c32086390d620a346088bf9162e2d645f0852509e2113c50580d300de2d444c8428d809a084c51987d90c961904146916517890a3622e8a13027a1c54026804f0dd21c5c0c5828308b6084c2c7828d100e23f4333821314661f64325864109e22bd41be8772851b28cc3ec864b0c8218e42478491086e13c45f38b3f15ea14940698041131104f6026818b0506116c5098213146601743ee87db0fb21f5c3258641186a3034589837d0ec211a43588bdd0872163c6d9877311f60a3409e916517e904f629884cb091d013622e8a13009a1c5432d86b70c96084c3208a330cce13c43e68134809b084c3ec87d7027a124c333818b0506284c334804d0cb6192c1098641146613c43ee86390b920b1c6c48dd309961e145f742c78c82084c31c85c900ba1f5c3ed8761009a192c51984f10fba0b1c3c28d93156e35845f98af3159a1a2421f42c78fba0b1c60244938426070424942c788d2161a0e0c2131581062e333845d042628cc3ee87d90c961904278818b026a0b1c3738bf48317196c32582130c8228cc278845d0c1a140427c8283142619a4329805d0c8e18e421584270842106c26584cf11ea36248f080310316480423e84b1001a040405680df132605ec0e042c788ba284c32582130c8228cc27885ad009a19a432d860d0a020b1c27c828300ba1f743ec87d715e62cf4505847908fe253c5738783027a3582573c64b0426190451984f10fba1f6c5f9804d0c8e18e41408acd087e23d417a8d64959b0df443b87e70d861e0c1e2823f16ca1d045f585e10b161ebc9128770929f084c02687cd8fb21f5c3c1813d1ba5183622e82c709f20a0c5098669042601743ee87d9188a3544566804f129e1b9c3068a0b162611e423f8ae71b061f743ec864b0426190451984f117ea134426987db186a0df43e685570e8211045b78877047e1f9c36047cd8fb21f6c3ee8c350f9a30642c58af9918223f43b84ae78426197424d8db3051631aa566c6671599062e02e84791416062a566ca1308ba084c519864b0c8213c456685ad8dce16b2566c04d04261f643eb8783027a36fa558c03704f1284e51982131b8a1ccc5608dd892631f743ed87d917ea2bd43428bf88f3b07c4058445d8426371c3998ac11bb50b0e2158427005624c2109c45d0f3a0b0c8b18212940f044402f479d8586371c22eca1305050b0e22e82c3159a1e7435c8ab08f3b1f6c02e87d70f3a1d8c3b08a07159a0af422e86670cb619a457387150d7e132415b84c3221a442c21c494f809e1f743ec894f16912b36161845d159a013438a873315cf196c6e14acd88ba0b0c3ce8a0715992b8e00b81f10226054a566c7830d82196c5664a078fb601743eb876306ae234441e8a070cb619a46e189df1aa92b8617280e4959b1c546e14a218fce1b0a3cec73305871f5c3ec8acd0f3a461c14182c30a2a2882566c6410c72458c2e682c38dca10ac20d811b05860a0c566830309f92b363298a3300ba192c320851500622b342614add82360eb40eb445d946611748b18dd8898f131c2334ad784fe032256ac65b1ba52b4e014800c95a32a2453e815d13492a4e3c28a92959b003423c844f09ee2b1e32d9200958b139c2614ac38ad21192560c7d90fae04f632086390279)) (q (ReplayFast.packedGroup 6 0xd5c0c08c850fb6001401d816d05612d6e000887a8fb708d411c8a6502b226c2125c8dd1926000c0008425047608d420f8429083208e4648824b00e6312c3ed8c81003a323413f896314ca26c45ac8b5b04be0d5c0ac818119092d6e11b8239108620ec41c9131088209142ab8339026d2d66000823b046a2d623edc23b0472092c0398c4b1922237408e80230fb626c41428c9f0cbe19bc5aac7770d5d2d3e32486430acd1f6e125823b047201cc62588dd023a192432181210fb600f45a747db8c9208ec321856712fd092e6488005000610942148b551902092c1ab8333049e05b4154424b84fa000411d82350472092c49c89a70fb62d6617280bd01ba31fa3edc8dd1926109420f842908321f6c6258013191a0984421883b107244c4220812504891f6e02591fd04bd092e13e88dd19261924212841f0c8610a420c8121023e0704646824b049e1f6c5b14b55884a10a400e8011054d017601d88dd1926109411d8237085208e44a4899d007a28045aa82e516ae0d5c13482a719220074127825f1902285c421812300b92d5e11c8237133a08d44f680030002060450e815919092d5611b823513da08ec4a4800101ba2d6450748dd802a006c62584190852109420f8021191a2d5413e827f11ba32425aac0150036312c00f8c8116aa063c5ab4b59817a31fa5abc0010006006c6428015086e013c5a94b55802a006c0108001084a08ec11a8429047224e44d889a7054e02dc3ee8c7e91bb006c20c8429084a107c0108c8d003e096c001800111ba0a2c64f867306da09e246ecc81047226c40c788dc96a7000c0008425046a08dc20f8429083208e45a980210036007c64682a71902312c648827f140229944d881ad031e047c6448c851592073c193818096a719242128237083e190c2148419047247846b18c610032005c6a482a719ca09fc50089b116a304845a7c56715d12d3611d8237011602344a44b4b891a120c6324b4989da1b843cc84c487430e843cf4b218a862c825a3ce2d1c82120c71b4b4587120e0413c4a9b8ca20a7416182d115360ae20aac1cf0be205524acc4a1005611e249ec95902b224f2471c65911c52d0e2829138889f0024190831501c10c6618a8319089d2d06188853b02cd2cfe1bf8593032a46c407e4b3d87060c5413482ae96770dfc3b846258c4a08a2183c4e7060d0b7e2cd859508f50b7616e82df058522e628a84c28e631cc445c91da9673146c2614b378c2a149a59ac5fd03f52cc62a0871c965b19ac12b4b2b8bde1bb2581c2d316052ca61c382c2964f197c0bb4b25889a2342581c2b7057210bc5814b238cea19bc14644ab8bf212aa590c31701a6042a58ec2d305aa13da58dc63309ed2c661ff83f70575253e1fc894e895712ac37683cf05712c5e3848b158e222c4e18c91da9623130c8c3847908fa05d63098174961f1c543614b0d8c3e23da581c01905a62afc5738b0304b12c2e17282b6960b0ae415b825504b22bec1e48b0496070f245814b0785720adc582c3f316070c541614aff8bf6055257ec87508812bee12c838904a92bd6009829d04ad2bce246843e95cf0b4c00c8abf0712096256ac61f044d1ba601b86e8959b03a40244ac78a961cb255bc01305262ada17fc02f0cf20bfc13d4ac18ffa012255ec5f3058d2ade12a83d104ad2ad62c08186956700dc23e4a9b87920962537c6210e3129b61e680a89497012c21f87fd8ffa21f251fc485087d23e633f88f8947b063c0254a338d4e0ac24c8c2f5005e19e44c8809894630aec1e582b694270bb418f82b682eb165c0ba43a387460ae20e4c2db085a02bc05683cd0392005c0fd4a0b89c6125c16349938cfe00dc15d899184ee263e15b83f113170e0c4bb498985760adc4bbc31b07960b0a139c273129f0fc415d4931805e1f72452c23b047200a445248dd9922013c64248a580262292027c2350472013a469c235046e22be1d681ce914b0a4c035487b847608d43ee480f803a08dc11c8115232d20161d785cc8fbb0bd406e47db827e159a3ecc4c908851f5e13f8263114a20ea3e6c87f224e10fa3afc2350472446c41e846704ca05740af89a28e2f08dc11c811502991bfe2a086ff06321cb2385c4830d1e118c8af88ca8dd319fc23c46e78a961c7236ec16508ce2014444469f8c360b1a344c6750f8e1d82327c0030002446c3f1883d08ca012c1328569031a0d5c0c3464b87ea18640e6822488db0c7423646478202003c09e80ab0c830f5c0fd4639821e183618b82b68b5b19b4240458fa37a0b122c3c3790ee114de15d82b707960c74171450389ca130a255c3d90db21bb2249c5a5072606a2247c2850d220d54132447186920cc222ec5a5034906264bb8192830b06140038188889f195432986aa887313bc457442f856e0fcc15c442b8cda1c843864427816202ac18e810c88431c8436f404d809a234a0f9c04d03e505d60268174883701348e5440d809a47621bec04d101d0b9e02691e6858f013432742c3809a10ba146c72d0e3a0c64141c2cf056d09362d384f9230d085626484f90985084e02c8aac838706c451841c190f611020c5c68f11ba1b0a0bcc515230d05ae4fa8159133d04d651f8a99035e2e72099c32d0ec503e64f18a6f036e29b204ec10100d9025e1d982b880cf318c412406182ce23ac47d404d809a) (q (ReplayFast.packedGroup 6 0x252449c80bd02422d3c4bf40bd847608d40338955047224e411b894900ba005c46e8003000202f40f38b4f032225fc66d85e30b1a06040c481e903da085c308875d130d07b611d823512aa08dc0d6894883d709bc06541e9905a20bc8bd826f03de10240c94189880610140c481ee83cf08ec11a8955046e25240e88983036233720c8c2370476019c4a488dd00ba005c0008003017a2d3c4bf85e3046a255411c893902b225d40d681e9103e30f40c8875d130e18441f782188323000c11b823500ba005c11d806712aa25240d68cdd039e003c629841f084a0064214841919c200040f38287047224e40c8864300fe083c6748813076608fc376898483cf08ec11a8955047224e40ac8975084a10a44b182a704d203744b780c3195502f611d823512aa08e449c81831302056c66d406780ba003c00b801911ba000c0008425083e10a420c81ed18a6339467081eb007a02f412f862f0bba178c0e08069077e0c243ed80b7035a03ec03381e68fb7314c01e8425085208d453287db152d097e000800300ba006400b800f03da07ac05e8235046e1f7412f81d1152e06d466e47dd8002000c02e8019002e003c0f681eb017a08d411b825f03a206b466e40bd98a600f42128235046e10a411c89ed14020a9c05e8269030228740ac8cda817b08dc11a89ed0476037405e8a0e84bf017400b800f03da314c0f5803d084a006421488dd0006000411a825f14ca1f6e153823b046a20943ed87dd19551f6e11d8235046e01f403f80bb19ba33a454a87db039d209611d823501ba29c405c8caa84bf339420f842508521064670823b046a08dc3268643016e06b46558cdd03d2037c06e81cf104a1fbc12f8a83057a0f0c18480af097e13c435a82c484bf08ec11b84c9056602ba0f5c235046e08e44ce89a7035a07aa05ec0bd195508fe11d864309da07220f5c003046e08d402e801703da33740e781d10472267446e86490c76190c2b389cd0bc607a40f5890f04be08fc2e447db856612fc057425f8f021e644e8824b878e1eba11fc1ed046e017400b8ceb000608d466e81d10b8e1ccc67a41ed80ba003c46e80010c9218ec11d82350c9a190c11c824b134e02dc0f68b530fba23d20f6c239046a092c4d38237133a01740d68019000607b44578d2083db08e411a824b134e08dc4ce805d035a003c00181ed11a6316a0f6c239046a092c4d38237133a01740d680b70006097c0e7823f0bc604944e18327138a0f9c3ed83c3061207b440f8825187a318c10c862b01f51f6e11c824b13860c9c000824710661f8c025827d051609fc3ed89731ae108fe220887510fa1f8c401804b02520c341df823f137e02944e585e70a6a07b403380fa84bf08e411a824b134e08dc4ce81ad016e000411d8cb304be110443a87e3009609fc3ee8d2484bf08d411c824b134e08dc4ce81ad0ab634ca127c6490c7608ec11a864d0c860b9405e824e849701740078017003223740018001049631840c7803d1a06013c3248425046e190c21482a716a22802127c0dd11e9092e000800300ba006400782350472093c01e825f0242110443a883d0496315c0c0835712f225ac1338c5e8497017400080030032003c127803d0496317c4b5c23b046a25ac11a82371445092e12f80010006017400c800f0496047c090844110fa452c12383c310ea20f4127830d007a0dec11a823712f2285c511c07d115e316a50bcc3f045603dc028841106b6099a4bcc23b046a0b9405c80dd189d25ce3378b5484bf0004001805d0032005c007824f007a237412f8649046e190c4b98327142e048c2b38a3692e708d411b89ed039e288c0dc8c5a92d71f746274395857a091a12fc237046a27b411c8181143a056462b424f8496109411a8237085208e45b189ed14020a9c1588673049e09a40c08a1d02b202dc26b8cae849f08dc11a89ed0476037450780bd189e063c0278cae8497109411d8235046e10a411c8c5d031e00f467d8181049627b450082a704d203741278a0e849708e411a8c5d031e33ec0c0803d084a08ec214811f04962b2453c82a704d20374597824f817a32da125c239046a060421282370852013c19382a7039e2b6453281af1a41017611d823500ba255411b89ed0496093c53f8b5d16ca29941348a710002037405c8c7e80bb000c11a823700ba0e540e781b9191101764b58b5d047608dc02e894912f2093c08f897312e901764b58b5d11ba324c212841f085210645ac8b6516b632441258b5700ba0d5c625825f002620ec5b38c8c92d732040088c4b00ba092c57e8b5b19020044625805d049e08ec4ba897912d625ce193897292d70044625805d04962374649801d000208dc11c8339026e155c4b58ac1088125ae20c8429084a107c646823b04fa0a2c64f867304ee08fc159896a96ab196c5aa4b67a24e44c4220812304892d9611d823904fa00f40398c4a96bb08ec11a8237047224e44ce89a716b6092a57ec003046a08dc1ca81af039e3222127c24b00020d5c127827d0fb719f413c424f8002000c11c823506ae060464287db049623746498b5d052600741278c4b1902063c02589c30fc6049457e4b5d847208d412588dd1926109411d841f085210646468b5d189600446408b631272269c5adc0b716b631fa5b1c121023e07025aec429084a00040018239046a) (ReplayFast.packedGroup 6 0x144c02980b7017b1f740c840b7885210641818649084a08ec11b864300ae02bc05582bd0002006400b800f054e159c31780b71956337c629827f111645644ee40b7847608e405b8cb71a923174175855b1576270401e8970816f08ec05b80bd12ce25c413f82eb189d02f611d80bd0ab60bac630827f12bd02de11a824f017a156c17580b718c209fc52f424f846a08dc11c893d04fe280c4db8a67157620945b1824e927b08d46278979016e29ca412c239136e2aec01f89788c5f19243218567047608e46c78d5d19e631dc13f855b12ce26dc01f8068843302e425f80530432359c3248425047608dc3268643085208e40428057015635f400c8017001e0a9c6a58ce70ace3194254827f0ab6017411fc967007e26da10cc053192e01e469685c7042f1ccc6d34191832201dc03e8c88832331fc03c8cb2817302e411d823501be00b401780e305ca064440f84c30992014c11b862f12c6209402b872f04320af43eb8b4b087e21d488d84650ae633fc11f8216904b258c317864900a602e440f863b047608d406f802d0b0610a40c88509084a00bc157864d095e20943ee8c5b19ee12242b9893c92c718bc05c823b046a037c0178191103e130c26485091ace258c41287dd1a59258e40f8c65047608dc02b872f043235f46a582bd16960a1a4aac7c7240d24f611d8237047226044e78a3915d6021c5b249398cc2462246ec34d16f918be05c823b046a037c284802f1ae20644638881f1b3a130c26482370fba34dc41280570e5e08646c38d57057a18ba05cc50900a602e4665807d1a6e171c3998dd08173014c11d82370172015c46e88af98fe01e445748dd817208ec11b805712d6014a05cc4c309921424324863b047608dc326864304722554334866109ee02e447a895d196e258c05482bd150609f4140828b1972313c014806a8173014c03e80b9029b34a42e387331b2102e603e84c30c86193427b84c90a12014c11b8239017210fc221847f091a155c2ad88dd18b6314c0898017029902e605c807d0a12193421491db10ea20f422687dd1a4234ec52d893d1a4a24e469f496b80ee01f464485c712cb1ccc65349638c86193431d864911ea11fc24688dd189d2576321864d0c76192447a8085001e12c46278957891a01724aac4350852106432b867d0cea0c0c4a4c7dd111d24f611d82350e2a474c06280bb12b924e633c82f70e19237611d8239001e019c03648d38e66335a457ccb30e66171c66b489191220172447c63b0c8645fc2e6482f8ad2060a10bcd03150633ea0b5c23b046a08dc11c816a817308ec11a80c3018e02e44ab416b82d6021c49e4191847608d48ae40538322014c21a86490c76109411d82350c9a10a411c816d042e01dc663881f126220bc15784af1b32223c44884bf01be00b46b68c6d1b82160c686828515d626c40ad8a64912308ec11b8b4d12fa021c51a488f98da12246e0482f847608d4029843502da064410b8077198e24c440f8425085208e4012882d01ba037c13e82a905ca13e4009806d08fe36648a78d6c905b192411d864d047201ac0398015094d209603c8c91192e327c3248425046a08dc326842918960abc2578285091228040d68a64903f08ec11a88138062145406f40678056192411d864d0472129c033807283230644663807d1a661f7608d88d28323064402947d798c235243eb8d628fb745641214191847608dc02b80850c9219346c28191015622e400784a91b3207b46364191847608dc02b8d850e5e354c0c482f51ada064410c82bd086a08d426484bf014a037c890803118da1d7e6cc862f890a0a1e13f8a82832308ec11a82370006001c0c880aa84bf34b42428c5a843308ec11a8237015202bc0008191897e037a029c0531b5a01fc6634053847608d411b805304320bf406e8001000e02ac12f823b046a03740188025005e001c00082bb01de234c0c8421980a618ec11d8235046e193410c852101be000400380ab1b5a097e03d808111a6322210cc053084a08ec11a841f0852106401880dd10f636b403d8081118e109411d8235046e190c21482390e5e02bc05581c9057a0acc001800f0036073c62d82a71a5234946908d3b04fe132c4b289b3007e2a0a0f6c48500b9014e11d823503da037c27c80dd0c76193443d82fd0a4236b40408219047608dc39784c90c76193432182390b4e34cc2e48d6d1aa60ecc04b842d057a029425e84f1111e014c898888b18d908fe62b827f19f5086603d8217884a107c2148419118d07be212823b085208e4007806b00da477415441ed899208ec11b85a7000200bc0128031005a07b40f782b905760af417282fd042e34bc6b58c6900f2326439787d71a9d085e212823b046e10a403d808119ee32246928c5b1a5a34fc39784fb054e348425e827f0ebe22420f7c425047608d411b8429032201ec0408cf71912349462d8d2d01521cbc15982a71a42038c13f84f90ebe224425e4191847608d411b8d2f00f23264054872f057a0acc07184f9032107a63bb87448323109421482a71ad631a46ca8d091a9e07a40c841ed800e234a0f4c27f0ebe20ca0f3c34d0e9506466b58c691116353a0c4c23b046a08dc06e80e3000212fc05540bd8c9218ec326864311ea156c6634067884a10a415880290551017611d82370472237402e801700ce)))) (q (q (ReplayFast.packedGroup 6 0x20742f2878f01ea06524e7c235046e27421cbc2e90c86107c3c086ed046a08dc1cb89cf13a306f40db878d13f9273e3c0863b08321c6411d82371342273c4cd81b1128e14ec2978a2d0df628924e7c60f0b260dfc321841f0f021bb40e187d10b6216a41158af8939708ec11a895306222a324d0c235046e2a3c0d88a2e838708d411b81c2933708ec11a89530a7614bc54686fb1509183e11a82370472266c0d889a4872f1e04321841f0dda08ec11a822b0c9a10a411c860f23b626841cb8a8b12f62ed44e48bb317621f444d4c3c706fe164c18889a9101620742da8209040a271603281db03250e5e11d823504560e5c1cc89b7035e2aac556895b138a2aa24d0c23b045608dc11c8a2b14aa294c4a689a114a20e5c1cc89c58fa20dfc2c989c386222d7a4d4c8ff0ee1183e3c0863b08320ba438c8643083e1bb411a82370d0226a41cb83991386183c3aeca53035e2aaa307c9b7047608ac11b87d306fe164c3b988f311f623fc42b88eb0b6a27144d989cb035e183c3058207129a290c526835d060a1c1c3ae8a0c93971b9411d823512b62d041828aa90dfa29d24e2c6e5047608d44e281af12b62d042978aa90df62a724e2c6e5047608dc4a68b410a5e294437d8a429387190c20f87810dda08d411b89bf1383247c0b649bf835e17a455649b7846a08dc11c89ab035e26824d9c7d306fe164c5ca49a98dca08ec11a822b046e08e4545897b176a28ac4e48bb30fa217a41bf85930ee623ec47e88eb16822ec437d8ba30c1e14bc46049a78c9a10a435191da85d308d411b82e90281267e631877485d3190c20f87810dda26744c582e8933b08d411b87930f0e084a4c5c235046e1e140e1c1c31521261e11d8237083e10a4171801b015526166978c89099e34ea4c1c7390cad2606444846292fb0b7c1634125824a110a4bcc31305c525d62f8864092e30e7c15c496f85560ac41c184d692d7162c3b849678c3e08924b1c31d021d257e2b08563058d252627284c4927b0bf415d48f5a40605d446448e5a4761182457c4c50a7a461a448c7b50f45223e246828b10be1a3c37cc7e51065150637c85410e590d2e1d6834a9103156c2564831875a0ae2412c2f905de0b0a407c743071a1d2a2fcc11b066a0e0419b41c58006071405841d98c6a18dc23e81d908ed114e1f8825913162df2008c0112285112e007912084330f642fa85f90f7611644188ade833b140c30a84c4830719bc443416b85f20404161819d00d505368bf83af05720c4c05c82c3017b0d8c1a1833081730eac58c87a480a7190c11b82350c76014c05bc5cb0b92046c902405380a6192411d82370c86169c05c84bf016e02f410c818300ee22bc0a685a700a602e425f80b7017a190c11b823b0c9208640b58182829b169c02980b9097e02dc05e855709f210d4212841f0852106400080030d2e0534225801511221c5c2b98c5702da1224472414d8172169c02980b70c8608dc11d8649097e02f410c818300f2116c3268567029a0044254893d1121086602b80ab002e159a0c1c55709f2060c64285730e2d060e27c8717046a08e42b4836f030902f605c84bf043202f43338458817b086411d823700ae02f4001800108a608ec11b821900ae02dc05c84f9046a08e406e82e5101e060c0c0856906ae0dc421e8c90901f114c11d82370432015c00a8c4b003e320405b845b00a6192431d82350472160c6428573031e26a44cf8733035a329c2e38c8888a702e425f8219106208ec11b8057016e014c03c84530002000c00f8015017a1a5c324845b0c76160c212823b046a10a411c8931054e1f746908d2519ba316c67b827f0ae6063c4dc4697846a08e41b7818088a702e425f8219106208ec11b8057016e116c324864d08a6116432e84af017a116c212823b046a10a4012882d12620aa210cc0b7017212fc02985a70d2e18bc0b586970b4e014c05c84bf016e08643178079047608d4000800301ba0b9431d823b046a190c49887dd0b9a348469283af05720cd419b82bd06720d5c123915904cd053603c814c8d2f02dc22d80b9097e192431d823b046e193432180bd0156003c25488910d2e23d403e89488d2f116c2428c4f00fa2092317c4f9086a08ec11a8237047218bc2b485730d2e02ac642802d0232060a34bc45b0c9208d432682390002000c0c18c851a06003c2548c57090a2242317c45b0c92109420f864d08521064317869723c2003c2548c61112212240b68d868d2f116c324864d0d2e005c00784a911221214629855b0e2f119c44085548d2f116c324864d02da129c64f8483112118be11d82370156324c233888511421c5c4474219816e02e425f84f9086a014c2d38219017a18bc0b58c930d2e119c44288a1101e223e2aa855b19011a5e11d8235047215a42b98c8501de0614172835706e2324459386970906327a0b5c435224602dc05c807908b613e402986490c7608ec11a85830fba33dc498857302d6349421e82e5111d05360a680528c5f086422d86490c9a004c25488910c5e01e449e89498fba34a249ec45b104b1f7412f462f992612146254219847608dc00c80aa816f02dc10c80bd047608d4498424f86da23e210cc0b7129202e425f8237047602ac00180af05660db419b40b7817212fc10c88b9016e32e403e87dd1a4902de05c84bf1172) (ReplayFast.packedGroup 6 0x2dd453e81b1143516c6253806c8b5301644488235046e074c1f5c4191a86109420f842903dd0c3628d918684170c4438d4209862214ec40b412589da131206ccd290c92193412f805d8952017202cc059057a0ae202cc235046e074c02c80d91a5e08ec0928d210e5e01ec6444125846a08dc0e9805901b2082409287a31a86082c186878b0f122e721f3c65b0eee1aa21f0c65b0eee1aaa186c1250f46016411a823703a6350c10580d904122e7c3ca8bf0824b08f41058235046e074c02c8d3b01b234bc104823b04721e9c36288d511ae20e48a5830d1a52447c21f8243048e155c23f827d067201cc09b8c5b19ba0104092894a861b261c15c420b846a08dc0e980591a760364104823b0c9a190c27a84f10862006c05482bd0cce082c6a187a50cae1e8c15d87bf0e061e9c0b682e51a7e1b1469b88d10e2a1134378420b80b208d411b81d3084a107c214841903df1ccc46240d9846a08dc0e98059230e13141058d3b1a7e132415c82bd05760b9427c84350c76193406c8d2505ea149c33f86570cb634dc38a91d3164a1b0a06ccd3f0c9a10a439584c905760b9427c82b9086a34ec11d8643083208e412d8303103e0364696830d0cae07bc58e802107ce11fc0368c5b09120f821f3c463110616ec8e983e18cde34da0f7c25b057a10d411d8237083e10a469082e300ae07bc6948c5b04be0a1a186cd2d04b61924212864d085219a4333865b1a420aa469484a7227a34da106c71515dd082e26284c905720af415d9187086a08d411b81d300b21c1428982f71a5a349432b86690cce196c6908d291a6e0a0448442099a5e34ec11d82370992261426580af0e5e261c6944207840e1e343c38aae840f2a4c54541bf830a27d44f4815d1a32345438a8d10819708dc11a8239132e16242c989f50ea227ea02cc0cb037e0162102d1db0d021dca07ac64d08521bec39540cb80b208d411b80cb036a27aa065c1bb00b3032c493864d085201645d8872b0b5a476a02cc2390196272407a8bb30b260dfc1f08927046e28ac11d897b046a2a2c212822b08520c4429d89a900b208140c983bf078607740f08b61163e46ec39f803b007a2b6c124873d23460ac2102c9270472272411d897b046a2a2c104820507d60f9c59f8b3316ea05b401d803d167a2b6a0c9c2070a760c44314841103be078c0288bf700ca080c0c94207862208341058207082201445fb89c481eb0f840658239139208dc11d897b046a2a2c07a85b1061a0dec1b9837715b62dd45b089a70ea62ec40a0853b0c2208e44e48237145608d4545822b0e761cdc5d380590bc6163443443e18196249c11a82370c9a10a43ea87cf1762050439591db0dee1202186c0cb0bc216c41868239139208dc515823b12f608d454580f5045610448ea8bf7244616a456d803d04360f845d345a9819617842d8830d047625ec07a89a70b5214ec5d845e1846a2a2c11b83ef07ce05043a98b748b6308dc0658a2b046a2a2c1df83c716c21cdc02c45a98472272411b8a2b046a2a2c115841123aa2fdc91183e1174e178c2c681210c52081c0c9426d97ee01442c8826c87c31cd402c85e90f5d0c3611d897b061a0c4456d89a717610e5e11a83770e7629ea19ec23512221cd419e41eb846a08dc1ee83e315021d4c0a041b386f60c3401e841103d601440d9433d8f5e2ab2136c03f0a72065c0d9c1db01fd032e0d989b7084a08ec11a822b046e10a411c89f7129a0f841cb8a5504da1cdc39a8a19026e291c1da83770246163462181eb140a269c5288311019609bc8d28197067a00ec01f823d146628ea0f5c03d061a07ac0cb426d883e08dc1cb8a55046a27dc1f0823b129a247c4db864d0852294c1bf85930b52476c52883110a7616c41db83b51412286439f865704da281401e86850ee623ec1a68c6305c6021407f426d884a10a412482a904da0aea2d8c23704762534188859306fe1f4c11585b511fe2cea2d4c23713810e5e11a823713ee0f844db83bb072e294c1bf85930fa208dc11d894d01ea08d4115864d0b521a043b988f311fe244c2da8309060a0c445048a1114a222fc37e86e50f8205022d4c7d1046e08ec4a6822b0c9a10a48ed89c314a10e5e1dd87d10f4e08d411b89f707c208ec4a689b701ea08ac3268429072e1e840a08dd70b52476c6e88a510e2a0c443e089171232488c2da87af06ee178450c873b148d16a607a8dd7046e08ec4a6823513ee16a452886b70d7204d450485b118f600fc01e8a3b0d4e28122d8c23b0c9a190c11c85b10c161a9c251916700d5182e11d841f085208e4039806d05421aca2d8c025004e335c1018d1c8b5308dc11d894d0472269c3508a0500e600f463d43978f4e08d411b89f7136e03d411c87530ea2287c0c281590f463472174c85706b903d631d823708321e0417487190cea0e5c3a9875101ea16a430581af123e16c2305c235124616c64c183308b5308d411c8643083e1e04376823b045608dc3268429151625ec5da8a2b13922eac5ba87d10bd20f1c2c4860b06e60f9c3bb91db17620c4429d862881eb1e0431d84190e32190c20f86ed046a08ac11c85a90b6e16c44e7860f03861f4407a81b113362b4454485890bcb1ef43f6857481eb1f4411a8239030a08ec115823713d6251c50d8a2902b20dcc1f385890aea345445988ad0f52)) (q (ReplayFast.packedGroup 6 0x3dc2ec89ef0d9a1b644fc80f906220edc8da40f780b216a404880ed036e06f407983e30c061e4c0498235047208dc4cb85930fa608ac8f540f3846e08ec11a89430a6a14ec4f786cd13f103b604885a9036a16a40488235046e06ec4f540bf8d0a1db2059c64d08521bec3964093816602442d48093036208d40db8a8f1242177402c86b5046e193421486611122183c07981410386180c4c583c70f66241448980bf080e272c3e286a30dca1cb205fc0930b5202440db81b1046a2a3c07981c3078e177402c86b50f66241448982370cc22244490860f0282262c30180bf080a1f0a05fc0930b5202440db81b1046a2a3c07981c3078e177402c86b50f66244411b86611122248430781410f9e08ac2da80bf07d2182a05fc23512421d544ca40b3812216a404981b1046a06dc5478239134a08ec4a985dd00b21ad4531837b007a03cc0e183c70f66242c13791a504362a1c39d8a77023e0cea049c0910b5216e40494051846e08ec11a89430a7208e44cb85910c761934028880701fa124405a845b0a0a149c4f84093846a08dc4d081bd13f5024611b8091145616a411a81b913ed02462d480590d6a08ec11a80b3136e06bc4ad80ed012602fc202839903d61a842c98091042626fc0a5890b121a09bc63181b3032e076c03e80f6836716a405981af046a08ec4ad89b701da024c05f840500b21ad41cc8091137e084c0a5890f04da2a5c48688eb07be29d41ee8a81007600f45358b3d0d021a943b68704812316a405989b7035e03b404980bf046a08dc1f1814107be29d41ee8a810476256c1dc80590d6a06cc382809101f21b5411a892301ff1d6c32b40918a760244162884d237a014447380ff0e3e00ec01e8681167a29aa0d9c2351246193421486c70dfa05dc3964093847608d42d480b3035e256c02c82370faa1f443828aad0d9a1b3c54c80af01263102076c23b046a16a405981af12b6016431d823708320c24182831101f229d438286cf01da064e37e81358f461c62076c23b046a16a405981af12b60c443828059046e0c2407c86d11532024c36782130f42081c2168ca6817f08d42d480b3035e0ee44db822b046e02fc31685890b1a164c5528aa10d421d441cb81410b6a0cf439a899c817f08d42d480b3035e26dc02c86b5046e02fc1b9837f06ee2a043508a7b0ea6050439b8213137e26740a5890512261f0c3048757154902fe11d82350b5202cc0d7895b077226dc02c86b50c9208ac11b864d0eea16d48ea84110fde1fcc475891122f62fdc1368a97017e06cc0c980ed0c5226fc2f381df0bc604d40cb8aa10d9a00ec222870509621a040a440ed8b5202cc0d7823514d62a5c11d895b0772016435a864d0852189c0ee871b0e0a1a9439680ed04261ec410386fb0dfa0afc54e40ed847608d42d480b3035e256c1dc89b700b21ad411b86cf0d9a03e454c8091059203b45b184da83bb189c05a82350b5202cc0d789230476256c02c86b50c7608dc32684190dca141c54e85250a4e12cc234846b154a18240a087190f461b4c54c809309b1064e11580b30772475405f85b512221dd44758c63047608d42d481af12b6016435a863b046e10640f180fb0c4e024404980f9026a1b6436882130e0a1ec41058781040e1b9438c40bf847608d42d480b3035e256c1dc80590d6a08dc29a853b026a1c1436880f90122163a059c5a900b208ec11a822b046e10a411c8927151627244bd81dd0166078435087d30b261984448860f02820fbc0c98bb1077e1a0405f8ba30a82195a05fc22b0b5208d4545823b12f608e44e481e10d421f4c2c980b303ba08dc02c8661124e2244307814107de064c5d886110d6a14bc05f81e306122c7c36782130bd2230448041e38eea18a463181e301f50efe3e986b5102a1dcc5da88ff0d9e16d41848b1e83c316a42f080b303ba08ec4bd8239139208d4545892700b21ad411582370cc2224430781410f9e07845d88311032616d4316858d12222e9c3d987351769078602c8661124e1c0a059c1dd047625ec11c89c9046a2a2c2d480590d6a08ac11b840f06e60dfc1bb860b0d422d843a981410c221cdc39d8213174e17a42c681210f6602cc48780910126230458f81350a761b445d841dd8b520164204840b078607841df81dd078e2c7c5b08bb50d9e2ec4359823b12f614ec11c89c9237616342c98ba70e761a82359cb1f16c208ec4bd82391392249c2128429007600f401f8adb172e09248ee82b082930c4429d81488c1f18ec20c91890e3118162ed87aa845f14ec117876c81e708d411b85a900b2224439e85b90362248435981410c061f3c11d89530bba183c11582390e6a1cdc09b8a8714ee1634090837701e516e62d4873d0c1e016444886b5047608d41158237047224744a389eb0d6618140a087cf0eba1cd439b8137144e28542eb858d06ee048c079ccf50b7216dc674855d024a22ac8db8c81103a1e4407981968ebb08d411b89eb07de18140e1898b0bb61d743d5473d80b222442d486b5046a08dc0db81bd12361acc0a087930c060f8c39e89fd07761eb43aecab912091cf611a8239046e265c39a8737026e27cc4f3812319e91c1611a823714a206bc55447038c9a10a43bb91890e591ace3a789948d4316a43508bb2842716a411a823704251a8611a82370eb9182e2d48235046e) (q (ReplayFast.packedGroup 6 0x174205fc5bb107d02ce33e8914812b0dbc19940938ca2137422a853f098502463cd86170e31014602c8235046e27dc0288235047208dc4cb80cb012202cc4fe87d10bb608ec4a189f10a5e08ac3008631103a024c4fd837f118223f43268429012a02fc10289f8817f08d411b80cb016627f43e8823b128627c4297822b0c62202c460890f062203f406089e50566278c1e286b90f65025611a8239046e265c1bf8091016627f43e885db019608ec4a1852f045618043c887eb118223f432484250c9a10a401d803d007e27844f689b312d6161c34089f313ce0ac42588445049210dc4f789e3012a04ba049c0cb046a08e411b89970476250c32484250c9a10a43a9875113d227d41b9815d032a00ec01e803f13c227b435384af055e018633d8ab280a308d411b89f700b2024405989fd0bb6032c11c89970476250c48d822b01ea27e43ea83110a760144383870113ca195c03089fb0ea61d444f489f506e60f942ff862907821ce44f34061846a08dc4fb8059012202cc4fe80510e02246c32b86e5046e08ec11a894301ea27e429d8311019608e44cb809300c102ce20f86430f2e1bb2030c0610165024e11b823b046a250c07a89f90a761f54065864904561934340868313da03b447d88fd11d6230407f85ff0d6e27d407b89ee80a308dc11d8235128601644fb809101ea27e429d8239132e246c31d822b08321c643cb89fd0bb6014432b874f0eb21d6c4fd89f513d206142ff815d1a3226cc38a8d1480a308d411b89f700b218ec20c87190f2e27f42ed823b1286024407a89f90a76032c11c89970c9208ac3268093017e27ec0798dcb136602cc35b85ff00a227bc4fa89ed01ef111c88440f3846a08dc02c89f7012203d44fc863b08321c643cb89fd0bb6024c05f89fb0476250c29d87d501961924115864d0d0627b407688fd118217fc4fa8469094e23b422384c481db08d411c82371676265a05fc235047208dc4cb87530ea206fa049c237047608d44a1853b0622032c11c89970d02024c4f6803f00a202cc4fd87530ea21a744f4818513ea01cc0ae8c5681670dfc3b94051846e08ec11a89430472265c01f853b062223ec47e88eb00a2059a049c681046a08e411b89970476250c48d863b045619348ee869b13c227ec1bd803d13661dcc2ff88fb13ea318c23480fd016a149a048c235046e08ec4a1891b012214d429d852f0a7227bc4fc89f113da1b2405986930cad024611a8237123602fc4fe85db0fa21ad4065823b128608ac04986e501da1bec07f89f911d208248e085ff13ea08d411c8237132e246c3a889fb06fe1bec4fc80cb0c92193433a88e30cae1dcc3418663012103b604986e5046a08dc48d80bf13fa176c3e886b5019608ec4a1822b13e21804076820913f102fe3cb80be81db08dc11a89f10476250c48d86fd0dee279407180c10cae08dc11d823512861b2c36489e3015e27bc04a8c7e81271ad40658235046e18ec11584190e321e043cb89fd0fa2176c04989f10c0203b2049c235046e18ec20c87190f2e27f43c086b50126239c9118604812708d411b863b08321c643cb89fd0bb61f443c086b5019608ac04989f50bfe03b6460890f0c09024e35a8235046e08ec4a1891b0c9219343a8875913f6195c8d08663016627e43b68683012344244f640598c7608d411b841900b21ad42d4809101da06dc0de80f7028203cc04986270c5618044f880f913fa0eec3d8890d11d604d407fc237047608d44a186e50df6082c4fc40f9846a08dc2d480f70282024407681bd036e016407980930bfe27d43ac891b0cae1b5415c40f3846a08dc0db81bd12361e0405fc6610c1d024e11a82370b5203dc0a08093012203b40db8239037a265c2c9823b12861f4c02c86b50c7608ac20c80bf08060f741ef89e913ca047c07989fd0f62243c460853b032627e2079c05901261f4c2d4809101da06dc0de8235047208dc4cb8593017e100c07b814107ba27a408f80f3101a101c11d894312361ad40a489ef029603e436a80fe8297025416241498db20ae208fc235046e246c2ed85d913fa27bc3ad86d2817f08d411b85a90126024407681b7047206f44cb837f0b2608ec4a1891b0fa6016435a86490456193405f811f01f20edc07985db0bb2175c4fe89ef13e61b344fc81490d021a0c4f684450da619ec25340f392221ad411a822b046e18c43d880f313f9047e11b823b046a250c115811f0c6214d429d89ef0da227e208fc235046e047a05fc0930b52024407681b7046a08e411b81bd132e0dfc11d89430fa60164115814b01f202fc08fc5db0bb227f436c89ee817f16a411b8235012203b40de822b01261f4c0db823b128608e44cb837f029603e42c9891b00b21ad42128429023e27f407987cb11d61b3c36a89f9062208bc05f86290d0227841da89e70492195c33e82a882970edc18485b4823f024c2d4809101da06dc11a8239046e06f44cb837f0b2608ec4a187d300b21ad411583bb0f6216d44878311061223044fc80f90a6a1b444f740f7812616a404880ed036e08d411c8237037a265c1bf85930476250c3e980590d6a08ac3c9860307c603dc4fe85db07761ec44878911118216d429a853b061227bc4fc86d101f103de07683e30122180c3c980930b5206dc11a8239046e06f44cb837f0476250c3e980590456) (ReplayFast.packedGroup 6 0x119c164c71710fe169c89382c88267046c00386510bce354c843865b0cce198484b907b2132120c099918709861324275843f10ea446c41e84650ad217fc2e686190c2e13fc072876920e20b9489241338ca213e428d8463213621fc44187150fc216ec34591d30dde1dac17287bf02660aea300c3af22fe0be415c82250142037a2f3c5e71a961ccc2ff908c8bf71314264844310ea21dc22687e70bf5179e33387330bce352484185ff855a0ebc8bf80bd104917ee37788b10d7d179e330865b0236046408a80070ca2179c7ed8cfb1eca3f747f084830ab6110443a8879089a22842fd91870986169c2e082ab0aaa1de42b487670ec21a241b487bf1fbe089438a8ae10de117ee24184f90959179e08d8119022a001c2b985fb10fe220c2f391270b76156c7c68f8f1f2617fc8c384c30b82132451f8df10bd304042f4912e8bff045427c851b1f22474c172917e8bf715cc00385d708ce121424184f91c42427c8c3912f020217042f4c39501bd179e43f8885224e22842aa85a705910e561fe822484970e54125811b0cce3cdc2e9c0811e190e56125811b072a3c4c0408f4a872b092c08d8119022a196c330839487d30fa48bf4395872a3c3c0408f42872b0e5477b80811df90e561ca84830bae21fc893844105c2156c77984cb1dd90e567a680811e29092e08c8115000e194432d8667072a174c1258cbb1e721ccc2f38f408497198432d824b1e8a3d547a98cc7000e19442018f570b5209f413b8279040a0bb41af858f058516a638a848311321c2c46584f9107216a4261424b8cc2196c00386510e66092c65f8f490bcf0db413d83e986da0ebc1798331057202f4026424b8496120c08d81150006179c43a82e1088213242ad84c5098632ac77a86150b7a100c1f485268bcf0464003865122361f942eb8f03195e100c1b68f0504f209f444c424b8232045400386511de23c047ae855b0ae60db41258279106e09f412283390bc70ebc19845e18882177691c85d6872b199c32d8119022a174c1ca8cbb1e721ccc7a082498ca209241d7917f06861ce419482b90ec62c6402643958cc2196c32883951e62331c7a28f551ea60a0424185db10fe20ec232846304ca15a427c83570ed21d9c8c384c30c2e1de415545db890644c489387e104860b842ecc6bb0d1d10f6241840985020d2c1bf8068872b04543998395197e3d1c7968eeb1e92156c124917f08120b9441d8a5a872b046408a8733072a176c2ad85511dd232ac77a85d90879176e241844110ea446c2eb8efb195e3c1c18885d9867209222ebc57308c90e566658ef11e023d742ad857304920ebc1258339057220dc1ca45d39e463c7c7738ef91e4a3c742e8c55b0b7315cc2dac4832479100e003865105ee100c1af827a8b531324170459385ee09ea2c8c1fb014e164204fc1fb013e16462f884c4834306840d285a300dd163e16b897084930ebc8bf8331049214ec1fc83028b0f18cc31e85828a8302a405685fb03f514ee16682b88a730aac163850b0985149629e84f08a470e9419b83f9057514368c384c30c26141e2f685cc89b7144415544d9815221ac05844af891a0a2c0e04491846e08ec054440587a60f44202841d07a60f4408680a888d7130c30a85cc84eb0db413a445d8c7e149a229c3d107920ae21dfc3a5077d10f61408483048a148c2324439848e1b14208c7e71069103e291846288170fe4026440980060ce48989127048e110c15e84c9098a1bac05841f5802e07d416b80a8880f0ae420383e309e202c2203c2b907c6101605885490151100e003865107820bdc115827b05760fbe1f882c28557138415543e989c2130c2a180ab0c8202b21f3c3f107e623e21f1c3cd03f50f8637080b1079e2cd21efd187115e1a7a1eec3f304f50f1e30c822284530ff411443c5862e04321e1c3ff0e310f0617b8a30877f0e7c1dd82ed05850eee1cf82b7059a0b0a1dbc6510ece1d8c2ca83b6877319443b387630b320ede30e8582876b144c8c388f5098503b61b580ec867b20f419e43a38bd617cc2624399890611921cbc01702a10e3e28684e109850dfe15e8b0a8497457c41c824a86f7460c1568b290d110dde1d688288697120c52d85af088108be8bf83af05f608bc198433d85ca296a188c2810906070217fc3570ecd0b263ec84c4857f121413f81c0855b0b5c1d142ab89d60b1a139c2b905ae0b0c8ef86430b9a0162137c175230d09b631a85cc8497119c10a8442849308ac15d82b906620bec16b822f86c60b0a115c2cd05e20ada10dc013153505263328148823f17cc08f421980362572109c66908a5082e24a8a0a81f319b407c40f78a7a03da0cec4e50339082608d834a840f199c10c401182220042102c2f304e507ae4b1863883cf264c47c409d801e02720f1c66f07cd078633783e083bb17a412541db805e2e420e1c66903cd06fe333801f0aca473a0dbc2ad08460aaa0d9c0170f39065e4c882fe809f046402740b3806602ca04ac119012902461fb8090832b19c44ac4193880218920bfc6630871059e1c9845c829717f40bf414985aa094c12c800300260adc59e8332828312342204135871e0692097c4cb1205047e2b3864509ed03fe1ec80fd8bea1bb207cc7210d5503de29f88a681eb1414175843c81e70e7c41240ed82320cca065c5d30c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232c42f85d9087d041608a81190236092c02383e1088e196c33386610a4a1a1c08286290602065c230430181023f0a0cbc11b023204542ad856d09f6020467b8fcb1f9e10f40cb8fc0820b045408c811b0cb6199c3308687020a0c042ee80811eed177624280811efe17747c043018cce196c08d863901021a0c81e41058cce196c3088105010237ba082c4fb0ae6198433380070ca21a4c71887331c661f1c30787110c6e041418046938ab6020470984cb09760eea343c6871bfe3dac8018ff1051612242ad8069057a1ccc31790068d0f1a1c3498fad1f3a3ebc14584890bb621fc2eb46938c721a0c86646879be638f42e88e2a8a4b1a1c292868b81023efa292c5251be23e347c38f8f091217762ee88b68a4b1a2c31c85248d17020470346879f163f5c70e863920f11a0e244845f124a175a31cc4850bd3156c2f045998b32068a223c5e90c6618dc31a8647076e111c253865909e10ede080800700060eda1f0c0470236046408a84f907c2196c3338661026618b434386830d121224231887f025e449c7cf88b71f6904be31c8ff3025e402a344c08120b51a0e7d5868320011a1e71d8e411c5a04bc7214685890a118a341d0f50c731224494845e8c5f0ebc15c462d8236423c301c08120390f8633083e109f2011c08d8119022a196c33381330c5a180c2b68fc301023fc2301c6030c5e02047bf8f77025e3e02317cfaf1f5a3e74145860b0bb621fa301c5730c0618bc8668631810240f2317c4850ab62392316c6111bfe18a60408df88c2318446f780811be518462b9861101023824708855b09062392308ce3d1c56120c440460388be2494305456d890a22047b5846181023d8a1f0c4f9008e046c08c81150cb6199c330813307c211847e98f650ab6040a230c57308c241e4292c081202d118608184850ab611847c78f8b10fe132c8938a3e87c338647108e1d025e388a099c1330c4608941fa80db05750ede04e8135826a01ba0eec11b022a000c16d842d138e0e7c06985408267001c08080dd05fa04cc2928646826718cc31f8520808f046c08c8115026607740238fa51ff20edc56291870986431427f84c91c6e063c32d90e7091a0a2c52541a1834201aa1dbc04703ba146c87585190a1e04cc08d800307c243a432d86670ada439c8628715076e13142e6862d0be204040588e37057a223a1dbc51b0a1e0f842b685191b320eda27fc0070c510ee6510887682071214256404783ba04cc08d8119022a001c0238103158a461c26186031f3e3fcc27585cd0c3213fc07280df214e0b9407381011c5a09fc0c7826323fa0112081c04703ba04cc328850f0a32146c1f0865b0cce15b414690d31b0a435486b8715020613141dbc4ab05561de41db82bb057202f416b8824876f0464195832d076e1d1a05fc6f3017e296a081c1191fe604547cf90d30a32046c2e6862d0c7a04040818e2d034625bc145818f1379011e08d80070ca2011c8c384c30c0613ac28685cd0c32185c06f80a105720cb43b4404783ba15b402384830a36146427c811b02321944231887f224e0b8426484c50b9a18b42c380d305760cb40488768808f143c28d83e10cb6046480481151f6637042b68519000e184443f87f5224e011c31684c5099212ac1558443147e10fc3bc85571c8211fc3a3809d06520ee2316c11b000612fc2e6862b8be202aa023c0e702023904242818f008d184627c84370ca2119c231856908fe12145a3809d02ce18441dc43e182360454001865909da0b6c216828d07c118463b0828986d229ba0eec28903ba1842314c1010bd2186406f46118cce18a430186108c53199c2b686118e6643220eec2890266077426184eb230e046c08c8115000e184430185cd0c32037c08087331ffe3ea42ea8e388c07130c30191868c23196c399861083bb1ccc0ee462786da135a0eec28903b917ee38a85fa8bab156c2b8c28b031e12340a087fd0095077628d85190a1e1984333865b0236046408a856d03ba43ba2b6c11b022a000c15683af22fe0ae40698591015612fc0a6c0590299077638e84f921e236946d48fff1f5243cc2ad871503ba1314264844310ea21dc22687e723a614c61bf86c283bb12fc2e685d50c7a0e8c2c385f10bde129c5f58c15149230645e885310ae215b44b681dc8c2336742ff90ee851304cc14486108bd3001c2f446258d861a1c12146118986461c30184c309d6461c08d80070ca214342e686190c2e03943b0876905f20bbc3bd832d04e5183e330865b0c0b19443e38b1512a90eee221889d0aa90a2639984f90a360a241dd445f89120fb61458a3c87771984333865b02320fb422f8605077623848af860b1a0617fc7fa460b8ae6119a302cd8b0bfe43721ddc6670ca21c548e986ef05ca1efc8bf82bb1b220cb41d283bb0ef61d8a22fcd8f0bfe437a1f6cd870bfe436a144c2890aa2156c2a9855709f21ccc08a846710fe449c33086670cb6021432883ed05c21324317845f0bb617fc7dd445f84fa0a040ed85ff1f350fb667685ff1f710a2628d84f90e66198432d81190c120a2425a900c8513196c08c86050c16120c38a844110ea446c3f2844d08be226434591d30dde15ac2b7828907d9182e68885ff201d181668c86048c1315cc2f3430181be0c0411246058bfe404a301c5c10236046400386008bcf) (ReplayFast.packedGroup 6 0x1a8a3eacf970d4e3bb21e3c0812075064e1e3918d03261e923e9ca130e51100e20182768fa3196c33390cc8f1319843c447cf8cd2196c80f47958cd21e523e2c6610f891f3653685408f97120c2eb47898cd21e223e2c65b21791f0633090f68f7b02047c047b38cc240123d8c66120a91e7643a911b0bae20e4023879d0d3e3f5a3d7c6611f5d1eb632d866121f91eae03c8ecc8f5301f479047a180fa3d2a3cec04710ea446c03e85d71dfa1a9c7f34797a2be175a381c8390e051e5632d90908f27196c7bf47918cb643d23c7cf110d4e40aa3c6c65b20a51e2e3348667202d1e2632d909c8f0f04547cf4775823240223b9c1191fb108ce08d905c810701f474840478466020c023877300f2046c3ba477b8cd2199c83d47758cd240723b9c6691d411db63338e8a8ebb199c3308ebc8eb3196c7e547538232046c7e4456b823239fa1f0c3e10d3d08ce119856b0cce020c08d8079207515ae1198083008e15aa3a8c62304491cee32d903c8ad7199c75c42338ad6020c1f0823300f201dc08d87028467020c02382330e6d15ae04180470e76046c2b5474f8cb61984830473d8cb6416a39dc65b1da91cde08d8e908e073c4c34f86a7205915be77286a71ee915ae041865b049b01e482d423380fa1a7c72c86a71d5d020e32d86670cd2020c08d82330e6609342b58079202d15ae041811b00f214a63308667207e34a482182c122fe0fa417281f9204d0936333811b00f240f2119c6670cd2020c0238e9b1d76324c3998ebf22fe18bc1f482e5057a3aa40fcc2810fb6296a041c1150105077e74985d11cc5020e32d8082838f046408d8ef70d4e3f02041c08303be08cc2ad8047049a120c21b84ad09f2461c26185ed038e198408f84f70a8a152451b808712fd071e0e381f8849b046408d80791f9508ce08c811b00f23d8a0efc1df0ab617a424180790cc2046c83084d50499077e0ef84830bae21fc89382e100f2135408d86611f01077e08d80791efd020e02387030e5a1cd424186610ab6110443a911b086e011c25984ad08ca13e42b5856f230e130c08f85ed09ee14a42a285490a8e25fc5e8823301761f54032880118c6020c3e581ab03be07e451b473582323a02396c1191cc11c0e33487030e3f156c304c609042a0932381c0471cda399408d8e6307c201f434f870287af04647b641f783ee0f341eb82b884ef194400382768e3719a43308ea48e2f19847e6470589aa0b82381ce4b0d4e399a380c0791cd90f0677a86a71f3509de17b83c1056e09dc18d82e2808f199c02346fd8b36167c04e46c989fe461a1f0c48322be20e41f046c78aae040a0e2c65909da241c09282db085a271c0e286150dfe1aac5a485cc8bb304647f945a98d561732023c66908b6041408d80470d9e19a422d81050236011c2ee866908b6041408d86610cb6011c32880070d8e1b1403e905f20ba14145a185a9110609f414085d88d8f19a422d81050236011c1c785b10d92120c35c807d22ae1b1c81646c982361b2237dc5c7230d14c64198835107a1f9c2988a5a8bb340b42dd85d88def0b948e946eb8ca21de43b046d584fe1b4e90d824488731e9c21c46cf80fa40ea366c07d2079177603e901c8b6308ac32d86690ca2001c001840305ee08e411d86490b621772364c65b0d891b1e34f8a5b22be031c23146c580fa416a35cc483111221f41f0c463042a0b82023c6670e660f8422d86690236041402386b700fa046c69486b28d6f01f482146b387d209220a6c3af02991aae00184eb098a17c405846a7800e135a352c51b127a0bf48c3879b0e211a8e32d866121b11a8608d8fc28d3f0a0441b88430d3b090c1bf8a5a8d2704547b246298c52461a1f0c66907c11a1e08080a88bcf446c30543e18bce130c27c845b025e196c1f086871102120c08c811b0d251a1e1f0845b025e045408c811b00fa3d8a1f0c5e7098a130c30a84f908b604bc05a8115049608ec2a1852707c2046c08a80b500fa1ccc7c28403049109362b9824c8bcf132422d812f0cb6045408c811b0bce1a1c03e8fbe8d0f132432d81150232116c097811b0bce1a1c241869b8f9a175a2f3c5e7087e21d403e911b107a175c2318fcb19ee14140638a5b1f9e100c7e045e78906179c349c07d1f95179e2418573049a156c03e8f7e849b179c12683ba8d130ce4122468780fa407a316c281113118ae14088bc89af21ec0edc65105ea135c0ed898f013104b6242812c8c5324f417e86118c9603922eec27704f60e0c15845d99092474a2b6c31b056d1496036842780d611fc13e8a8288231044361409f80061314261824b0a860434213841d038e027a230c65b1ea5111e2de82c68497000c12580ad01560f5c2c843e18ab61822125c003098a071c05541978202000c262862b0c8d04be08d824b008e0414097865b0cce065c87083018102411a0cbc11b023204540cb830107c2111c0408f78888f046c08c8081206e3f142ea904887c3020470543019f4638d47fb90c30baa438a0cbd0850267020480c412f808e046c08c8115088e199c3308132820b092c023811b023204541f08447020a196c33386610c5a065c1808689025e02047be412f825e11843f1845f01023f22230c875010212dc51f903a8603020470741979f5638ec80090f5219643dc145848908be1f8c3fb883310ea)) (q (ReplayFast.packedGroup 6 0x43fc2ff8ece873b406c82c878d055b18bc3ac917e84ef088c6b5878f216a17fc03c8eac84e73c847978f510cb608be317917f0eb23d32111c6a719860fa47a842118cd2046c0239045025e01e4760420f841e1ccc33483c100fe156c03b80b503261ad43288007023601f482c878d1a5e406c74782110c5e0ebc8bf83e90d02415c16680bd060640ac38a873105520da41408b010e820cc2108d0591a5e3a3c31783af22fe0ab411580bd05f60134117420f8326011c08d807f00fa41120dec11b2099064e33483c10ab6083c03e8157023a06ac13b856f086e0b7c35a8651000e196c3078733037a08441398715044618bc1d7917f03260c4c398830317522a8c20981af073a25e2111c1ab0ade055c32880071e52335c7998b1109f2142c28880bf0e3a088c172807915460adc5188e5f035a0e762c88a4884e7196c6658f5d049218bc8bf8979045b0c4c20983028423334c7b0824900f239720dec73302ae06ac307865b078204742b7843705be156c35a87d3042208b438a82730c5e0ebc0c98ba9154606f40d78c17149216f432042738e66055c08e856f086e0b7c2ad8651000e3ca466b85d51622079c1b68ded0a2223dc13c8b81093e0a5c5518159034a275a116c65b19960fa47ae421199a60fa47b0420f823609dc2b783c10ab61944003865b0c1e083c7848f1519663c5c2ea8b111bd213e428585110e663c6424f84470bf5083e13b860f0ade19440038077041e1ccc108822d0e2a09cc31783af22fe0c4c181894f16320cc439f879e84e740946a1876d206908b669f8e95049241a2108c65b1a6e3a4c1249064841f0f042ad807702ae09dc307865b023a15bc21b82df0d6a1f4c399877f0f3a1c54139862f075e45fc0c982bd17520b94551822d0422083c1ce88610fd2245c3e186f111c2236441c88cf088611048bb84d309a2122c46042738ca2001c8128d431d2e17540f3836d1c2e0bcc1768279052e0efc139479d9a7e0fa4834477f8cb634dc1f4906484ef19a413b83c10236156c02387330f2a01f409780470cb61e743d787cf0efe1f6603c8e9c8eff011c34f8839088601e42648ec91d96130c38a917f09f21dfa3e7d0ad20da3aac38a84d505821f061dc84428f5f01e4762479d808e1a9c65f83e91e911e566969019209e196c317917f07d2412415e82e503f240a213bc6690d6a10dc13b8733008e055c2d8879500fa04bc03c8e548f2b046c0238d2d209e18bc1d7917f04921f1c4bc83d90f3d15be32880070dd10f0633483c10ade045408d80811ee51bae08a8f888c4b449c21f88cf226218922b7c3c101020f04265807f09661bac35a843702ae045408d856f1dca1a7c41c807b116e10fc7318def08fe077e0ef83b68f27046c08a8f78878304541e0476d96220bac27c80be8c0b040405543c18c0a1db439983c104b601e403e879319d23bb47d885ff1cd11e4e32880070dd2392c65582491de90f063b686050e660f046748f9707d23ec21e0c7330ca2001c374807d1dd20f0465583e88c0b046c3b686b50dd61a0432880070faa3dcc66e860516223e0c27c87150e663e141f4917f1eea1dfe17280be8edb011c7c486eb19ce1ccc7d483e90c5e45fc7ca8759857a0b940fc46eb822a1bac08d80810f251cee08d8f728dd71bac32d81150ca2001c6768fad02362c4428a8f7f00fa3bc2381c62f075e1c0a375c047022a1baa381c7a3057a21ba0e5c007127a0bf428f81cb01c91bae32d8fa689b7461c26d84c4893f15dc24f847a8dd3145440f8b108c8f461c32384c28c1f19440038513076a11f4326860f0a1918a6003851f127a16ac17e80e507ea259a2d8c0070a3618a213bc40304ee19342d845e78ca2001c2f346058ca2001c28983b508fa1934302850c8d430a243b3468b8efe1d1a323c4bf0dd205d4030449d893a15dc23d45e7874625f216fc651000e0e8c16f85668a5315dc37543bb8912063c142804a83bf18f432284f10c8d04161428262808f19a4330810503be046c08c8047200a02047e641df83be0eec3308105010208ca0efc3bb020a077c08d80810cce1f620efc5290d020eec22d848300fe020434d84cd022a046c09781de8a530eec082808102361d3a1ddc105008e1f040828047022a0eec3d785d10cce198486743bb808e1eb4082c047020a046408d83bb0d163f5a1ddc3bb0102046c08a8105203a3dcc3e785d10f150eee08280470776423c08a8f8b0ba2199c83c43bb820a011c3ca41058cce04120e3c101000e44bc06e82bb0c460fd41124105808e04140e383bb0102046435043bb82323fc20e3c3bb01020eec08d811909961d64170807f10721a7c0e343bb808e045408c811b20023dac7e3855b0cb6400c241879d0881041608283bb02360f1c1dd81050bce020408d845b00fe1ccc09785290ed9179e08d80810e7512ee38a80be87770414265811502360eec040873d05c201fc38143bb899615cc040869b09061e4c2ad8863077621d425d85e68fab045408d8f7a820b011c0828d810fa2432c39990d122fe18bc1f482e5057a07e485241058fd6011c22d87d500f23b3403e81048fab1fac02381150fda120c2eb85e922be01f434f87d48fdb1fac023845b00f201f4097865b1d9d1fae02387eb0fb6045408d8f7b0ba21e323f5c11b20711f6e08d90508fb3198481f46a38cce) (q (ReplayFast.packedGroup 6 0x1cde08c8fe68e63046408a8f6684ef046413b4717822a046c7ba44c18c7e18dc2a285cd09811c0e39990b48de31ccc7d84251914a09420c5c71503151bbe08d902a8d871ccc81245fb8e6617ea360c7330d4f046435346bf8e66046408a8f708d67045408d8f828d571ddc3a4426f903e145413788b88d4f046c7e842118232084234ec081023204547b54693822a046c7c2468b801605b2323c11b20a51906246828502821ff451e462985a60962312c80910a9183e08a873a8bf704547c945e3822a3e2a2d9c733214516ae39990948b5301f466345918eee096407fc74901fe1d121d4c3a9056914e6040908e8a6301f47914251956e09441498a5904f2095c18983f9168a0b0a144c7670ec20a2423e412796060b4c24840bf824e02fa1a2c00305a62b9c12c832b068a209415a4461817a101e8cc83690585100e005865687d3027c1dfc00b00c50b7e28d82fd0a6e03820bdc1151ed1027e0bd809f008e0b7c19ec11902363f1216fc047023205ec04f866900fa04bc03c8e7a83cf01f47a2419381023fda0bdc09f02f6064c0e2c119022a046c7b14193822a05ec04f811901023dac2b7807d1dc505ee04f817b0232046c38b817b013e046c08c8cf70ea6064c108856f1dee1ccc7e880770d6639d20c9c11b0232027c0bd87530ab61944265886310ee21e444987e71142064c2d385b30e063f420bdc11902f6027c040807900fa079c2b78f03038a3932124c36d0bc5079e04f87b282f7027c040817b00fa09242b781e68493196c78041e78cb6400a0bdc33d035604740bd809f086e0efc2b782df0c1e01e403e8e4d195e3c140f3873304923c1a1e0c39f08e1079e38a8651000e2c440f384f905ca474c46c9131119e14e21dfc33d0102027c684807900fa39f477e87330bfe401a19ec33d013e15bc03e8efe867b027c040900086030464349429782363f320d0c119034105ee08c809f02f619a40d0427782363f3a108c11b1f8d068608d8fbe82f7020404f817b0cd215bc04f807d1df105ee3348fd6824f001c28f82fd0b5605ec072409f8cd20684023809f024e421a0d0c09f024e19a408d901d010201f40d041db822a3e920e5c07d1e350686847856f1e4502fe0e58628813f02fc040812702361cf413b8661017e132c3408127013e046c7898d33034212cc21b815703b618a4816905f05021c54298807b04861cdc15e83e88343046c0238300817f0efc093809f02ae0f0410886b502360a5c08a823d086e02fc7a587910cb6100c140871500f23b341f482bd111e090c71d8833067a06821f4c11b022a1944003800305720adc203839f0c7a18fc2a0810101a612c423c40bf8422046c32880070ade331c23083e916220a0438a84f9017e0b948bf82b71eb20af41218833106a11343f386ef0f061b021e0c127077e027c0ab82110d6a046c11e83c10b223d2c6d681db2161164608a84370ade0b7c7988cc708c2079c323871505ca13e437988d92262233c29c8e5909aa0b0431245398c8e14440f382ed05e614e426484c50b220af416b82b3048e0b0c19c835f0661164608d862f0b510efe093811b013e0a5c11e8047025e01e47614297808e411c2c88f128467198476b409f80fa17ec093807f0fb6046c6998651000e2c441da84f920be027c81682eb00ee1cdc0e2823309761cf204fc437022a0b7c08d8d3303ce0bb417982e5000e0ed482f8651162213e405a81150e7a09dc38a86f311b244c446780770e6e14e4264809f0c8209e413e8297048a0efc19c83308c83046c1af858f118914e632880071622144436186bf057a1e9c15c86ab06560efc34585388bf7046c093804700fa411a2c8c56f0fb5157e2468a3c8aab198432d8f5a87db12341f644d382021502268c3b50a2612f602991868343001c00182b71462071c171842306360c740d0444780f23aaa111c6610445100e1f4856f0c5243e21f4cf4b0c1e3d5a1e0c3c10d4e18a485c43c19e62331c2018f5684ef198482e42118cc243dc2b78f54824f198433482110102049c08d811504ee1ccc0ab80470ca2001c001904b20423e0469d90670e9e175432d862f075e45fc1f48e13057a0c4c05e9031093e0aa40d2828100e211fc0344277824e08442ad811b022a1ef2108c669042109ce2e384c4842308441398277024e1ccc33083c102361ec48808db50bfe01e476843c18cc23d3a1cec2810d3909de09387330cc215bc0038ccf1ebe0ed4317917f07d20c4c1248303082625e2139c273024e046c03e87b084e709cc3308127023601f481042738422198403e81270ca2001c08a811b1a763e04588850b0a2209cc2ea8e130e66419c24f83af058e16f43db4273824e1d3a108c211024e1984097811b008e412c03c8ec68447196c87642118236049c023807d0cc2412a107c0791cad049e334820f024e132c1e0886310ee224c0408879114221f48a587e710721ccc2ad80470ca2046c3ca81930b4e08443538703206a196c812869f20c908467848cb31e32196c31783e91e2a0af42af8f0a8327001c25e885d0aa9049e334819304221ccc08d822304e609dc1ce81930cb601e422381271a9e42542ff8e9e824f01e40c983c10ab61944003869f0baa1fec3ff88391146110423f847b0ad215540da81bb0256049c0b28339031a0d5c19883af1da6027471f44479b62) (ReplayFast.packedGroup 6 0x4640c983a70ab605dc8d480811fae101e39b843d20050e9e0de869c832704640de83e903250d2e1a687b0840b027c0cb81bd0696046431782d500f208121a5c3a7013e002c8d48197037a17ec2ad809f001604648bf82e502ee178c04f87af069601e473b434b823a10dc30484830696110473c887d0f62200c203460980f23a022fdc09f0f661ebc03c84fe8bc73fac7ee834b201913fe08a872c874f027c00591a907d206f40cb809f001605dc08c8fe51faa0ab47fd417b823205ea149d11b107a118c3568262840b3a0c68a8b0283872adc452829314b20b2c10241bd838606f42f1809f074e17443e584ff0faa21fc307912705c2132c3de43a78006001c1f481c3013e065c2f183a70bd2046c3ed81bd001605dc323807b00fe3a4c2ff8f14874f002c0bb86be83870fa42f187930ab606f43498197013e002c0018177235218242fd8641023634b470581c320320e9c03d8e8c83870fa42f1800b013e065c8d485fb02ee0ab430441bd8bc6065c04f800b000606f434d84830ba21f2c2dc887f0aae462489387e10d660b84264827309fe183c08a81c311ba1ed413e88991f0113fe2f185d10016027c8d484ff0e2d1a6e0de85e3013e002c0bb871f0d7d16761d287b6837b027c00581970bc60fa43c9855b02ee46a42fd86090c82046c70581bd055a40620dec11b1a5a002c04f81770c1246240de8793023a000c21b834d074e09642ce8e8d057a1ed434d84d50d4d1afe08a873e8d37046c825469382364112304c11b209117ee08d90288bc718242fd855b0496065c04f800b02ee46a404086930e8201e427f85e3022a18bc1698e688c1317ec2ad824b032e027c005918902ee1a6c08a86bf0bae01f403c860910fe220c89385bb05c2132426284c300a613e431783af22fe02f43758f9105a639c2375c2e50dea474c3df879f0f721ed44128ef28d7f027c24186088d37002c04f8197235205dc2fd855b0496045435f869b00fa01e426484c500a61bac27f8e670bfe3ba2375cef10bfe39b235fc1970bf6156c12584830016027c0bb811500fa3bc467685ff0e01182603c81150c11118616582d108c11a4e08a8fac8bf7002c04f819702ee092c2dc85fb00f218bc1d7917f0d260b441698c9f00fa02f44128e5a8d27355c75185ff00fa3c92304cced1f1a2c0c73645fb813e002c8d4824b0c12020404f800b02ee17ec3a085d1216517ee005809f032e05dc1258609010213fc6d8807900fa3b3c2ff8f4c888f457c34f424b813e002c8d4824b032e0fa4223807d1e59111e6b385ff088d101e19c91348497065c1f4824b0ab6002c04f81770bf6045431783af22fe339c15e80bd05ca0c4c0fc86eb05a2101a2fdc1151f4d092e0cb83e9010201f403c824b1b2a3d0c2ff8ec08497027c03e80790bf6002c32b809f0c5e45fc15e82e5062607e412587cf10ea1afc896424b822a027c001844302821324262824b00a63a746ef8e550d260be410d46bf8c5e0af408a809f000609f414286930f5e092c16990890992422c353c7150f81092e26280531606092c78f81011c351a4e46e8e9c8bf7002c0bb8d9d1e8e17fc76244b589060a04064440984ae096414882dc840b081416142c986461caa136c7770e85077668287c31fa9065e399811b07d2002c0cb904f0d4e1a4c2e881b982da41920cbc733022a027c0058003081207740cb81b923123ef40408fb122921f4c33e8fb91f36120c2eb887f0fc22264316827d11ba17ea0dcc409032e15cc0ee86b50e66046c08a8119086e156c31c85e9010201e423f807d04da06e427c82c90c1509b671f8ed303be3d420cbc4090e66046c08a83e9013e3ea46d3855b010243943e9914921de19f4857864100f238e47658b03211a1a7c41c844300fa13240cb8f4883bb1ccc08a809f0d7e07742fd8cf504d9077620484b50e66027c2e881dd0f2d1afe20484b50e66045404f86bf1f7617443cbc081220e1f4c88046bf88121ccc08a809f0016195c0ee816d0cfa3ee47cd84ff89061e5c34f41dd813e002c32b84090ae61ccc2ad85d1010219bc08d8115086e43fc03e8f5d00f206e40ee8edc896b1024399811507d2027c0058fa91b4e43c42ad878f02da265484690ef0cfa15c48578e390d3e20e403c84431d9601f426482db027a3d22204c733023604641f4809f00161afc7ff855b2312404c20490110102401c3e99149201e19f42418fef096a110427c850510ea01e48c38f070fca3a1427f8899050a3812204cd1d013e002c3c7816d132a3f84807867d090610247f747db88fe08e411d806d04bd09b63c78fba8373461c261850d04da17b42e68619153e06e40d68ba507c629123e9c66f22911f3e005918884db17ac136439da2ae0e7225ac4b5201d09b613685668f872c0c73d47bd823604547c08cdd0f1d0e9e1a688dd04b20a7416e83a70f6f0da48cc47b3823204547b747b18f6a1672356c27d0d591ebe16d842d024a13b43cc86e28b3b1d2c3a283a30b391e8616d84ed0dbd1e7638986f28f2b1ed43a54163831e058a3c8c0810f410a2633d82888f1f000c16a8b048b3b16742b34783a436090a208c41104851dfe08c8fe88edb046c7e047618c3a1c623acc7770d561d142fa85668e8304547cb43d7822a0f5a39fc11b1efd1a86350876088730ce421c473b8eee078c3578323113d)))) (q (q (ReplayFast.packedGroup 6 0x17210bc11906de0cdc6cc83af042d16a608c80350d2d0296016882f023208d411c802d014a0d5c0c04185823208d411c836f0e160cdc1d7818518da11ce3998c7a830b046434b802d0fba109420f8429083206142d488c4830b0dbc08c8337075e06143d9887f22621a5c0168001012a0ce43ee847303221f7411d82370e5e124469082bd0dad1ece0278d6d0e6635e20c2c23506de08e456181848f6300048e74797847608dc00780aa8ebf0bf429046d784fe0902052c02d047608d407780a501bd07b6324864d08b612a40f6413189ca04c2339c673110d149613f826289e3046c0e841cf98d2063c67440a585ca290203ac11b039d019e264864d0c8610dc58e84f100ce0af421a80750a4a02940388c6d00e235b41f4875e8a4b01c40038003047608d44988b8d198e01f469940a580e2354a03ac071000e000c2928d5280cf019c27884350f2e195a033c4370c9a190c58e807509e210d420f84290dae0b8c052800d0cb6019a3cbc79700ea10dc3268643163a1094214866f0cf6019c154882c8f2f10dc3268643163a107c214807509e210d4569800f05c61b5c21a91a880eb13c4029807489e310dc143c64d0c86295c2784075886e19343218b1d057a01d416d84c9046a08dc0e8828700b20ebc3cb83ea8f5f34343998d1c8f2f16a4239c07d11a50a1e8c384f9086a08ec11a881f1262146c239816d050d11ce32684290e5610dc32484a903c61eba03ad18709f208d411b805903a20acc21b864d0c862c7415e84c9084a08ec20f842905c61b5c3688075103e24c4153847303c21eba239c429084a0a9c0f0828788521094153864d086e19242548235046e1db41438473150629945008aed03623482143cd57050e35c2239c28b050a351a03ac075230e13e4264914908e61e5c3ce80771996240c65f47af98e2240c632479d993e240c64b4075a30e10d411a863b0476193406e9149231201d23cbc63b0c9a19c433685268f27010c49d478f886a44823b6cb4b18e212146ce476981ba038c01885208a4b08ec11c85248ea300d455a474186360aba39fc291067e17f62fe82570ca209e400383328e77197435745f78aca199c3a443e38bee0f8a39ac34d0cd21d22398c0210d5a25dc12c42758cfa09d2396c67d06da1ca613c831504f51c7e2cb91088e2f00b40c3470b804e0602380c66504a91aee18a806a8b17194436d429985960a6412a4213869a084a185c49b037d05ce0b9800c858b0a0424189030e161aec23184ad10fe222489887e122ae09143488265077a0dd42c5808f058a23ec3b842c586161fbc16246bb92061aec38543ef87020fba205c3810c5e102c8bf45cb8f6a22443cf86170bd6172a37ac36306820cca375c7f71072012c220818d0dd3155c0a8437186e200cc13c46bf84ba0a148fe855e817f02fc00642fb8ce2195a178c2fb05e11ace1d282f305751ab60108b2c84a70d3412946a986de1da2353c6750e191a4e34980ca84a719a4129469d86c20e2c0c0469b8236046411246938b9a17b4261467985a20ae2323c0dd0ea203822fec003066507f62fe81fc8c830eb415a462785960bb415b4609800e00041a683330427084c19a45fb8fea09fc5b3804a824f196409345958bd6165430982c6870f0e041c387448bc7473c22a8595157916be273845486ff19c4240414384fe222c1bf826281af035c0eb40a38146050c57f4593890a2b5a27fc66f0e75086e14c821a832b196c0ca41c38052070a204c0190811130629f84c084a300a412842198d0208620f4c65b03d109b632d826c89af19943c7449f8cf6127a24ec6790b251186338849c81f3196407c409d804a0272027c033009d05ae007816a887b10d4894440787fa0c0a1ebc1f1039d0e9e21a800c869710cc89442f185e20b0a0a3c661028d0cf62d78140861f12341458acc860319f4313429785021e0a149c65105fa146c15b870d09860c7c46142118a26480a0e2c02f09ad06f621989da832b19bc0ca84a10e75062e2b482fe82f700c4374407180e206f40e2855b07d20cf40c58211013e002c149817b0906110443a911b052e462413b429789f6118a149c09f001605da125c79d0525065e3da86e2831706f4038824b03420fa419e81c50ab6065c04f800b000610dc8c4817704ee05ec24184ad088213e443a887709861f943f384c9031604640e2811d06960a5a125c3e9037a01c419e81c50ab6027c00591a902ee05ec21e819382321db20bdc11902363f2a093c7210d5101c603881bd024e156c34e4127849601c40de8197013e002c0018081235205dc03c8119080e049c7eb4071832e06f404f800300e201e408c8127824e0ebc3178c8508c101c604f800b23520fa40cb81bd032605ec2ad80710c5e0af408c809f001646240bb8301090612b427c84c309921f0438a8fdf087a3fb2180c1191a2201e439a85ff00fa3c020eec3890e9101c604f81dd0016027c0bb91892352047435a8007000610dc08c83af22fe18bc7f28fd51ffa3fec05e82bd06260a0438a82a900d2223c3948b0108fe37f41d185670b3e01c20bdc1bd00f205ec27f4205a3a60c3c231417b87d206f40bd800b013e05dc1eb848323521cc40018127060210f434f85511135077611e8079023207720c9c193040a06f40cb81190c5e0b540409004832708140de809f0016) (ReplayFast.packedGroup 6 0x102e13d8729168a0cdc204c3c907e6021a1eec3dd03110fbe16084cf07d71c5420843e7800e0004122844106721ba2098c5030cc62524078813087bf171c1d987a2876b03c4262437d9bea1ccc6fb437b89de11621a2c5bd098907760ee82a8865b18540ec431f808e195a0b2c26710820592178c3ad066d0b7624285e0858f455413142c3800a195a109c33706660f9c1e48086807f00fc10942b3807e1822155c03f05e10a9e01f85e2850f00fc1ef423b807e102a11cc03f07dd08de01f8730846b00fc204421b807e135a10cc03f1605082e01f8344840700fc2f341f3807e136a0f7c03f055507b601f837a83cb00fc2ff41d1807e257a079c03f01e5073e01f82dc837700fc10d41b5807e20920b5c03f02d505d601f8174835f00fc4c44191807e2c1a0c4c03f12ed053e01f820a824300fc588404d807e0132085c03f029d03c601f841a81b300fc1be40b7807e0b1a043c03f0585013e01f80a5010e013a052c4dd0985028601f803108ee021e2ca9186810b00fc272866301e211440008499092e12540ce83b512920b1c2f786db0dc601d618f8ac680cf0dbc19b40598142258a02bc10b03ca1832029c4310cce46a2027c67122e900fe3ee803e808700543c7403f809e00fc21880530cae00fc218805300ea462433d83eb010201e4033805700b2010c0528c9905661d7a02bc03f047608dc02b896480cf00fc212823b046e107c21484191b5a015c463405d89ca1b6a02cc7bd035e34ba029c667007d010e31d823b046a19343b4403f80ba014c0218059007e06242648235046e07448c3807100ce13e46cc89031b81019e1f4803e80bb14240214059808600fc0c484c90c9a190c029805900ba13dc0c8881f230e34b427c890300a234da02ec05900a6010c0c4803f00ce192432680850e02124462d80d9230e0adc2d4867f090e12c44ab8d3680b3010c21a8189007e019c03c807d00b21c04248805d189e08640f68ccb06fe32fa02ec03f00860164380818900ce124436b84ed0c92109411d82350c9a10a440f87b30952017428d876d0e5624c415387770d61016603c80530086064440f918709f2190c326818909ee010c01f84c90f3a014632c87d28087010c02980588087013c31d86430b9e010c028803f0f5e192411c8567010e36ec6748d2f1b5a073c2db855b13a9021e212841f0852106404081ef1a8501460c4803f0c86193427980170e15010e321864d031213cc380803f807e169c11a82370086021c01f85a7031208d411b841f0c8601e40dd81b5192601444ff84ed009e1bb46c8878513f9021e01f85a71b021e5c02cc1890c9218ec11d8235046e193432184f3050e07cc00180a8808713c4694403f9b0a190c3268189007e021427980430c9218ec02c881f1afa160c25e87af0ae608ec11b84bf149a021c4c64059807e01dc65d403f8312192431d82350c9a324c01f8059050e124400180b703e634a205bc03f0e5d0166321803f0c7608d411b80b6807f324c11a823700a600fc02c81d108e50166649805300b2045411b823513ee08e44d586490c8633942b381211541016601f8cbb0f5e080c08d8d28807f014c02c84350f5e010c324863b047608d43268239103e35f42c18573131a27645528159170a0cb42258c61095200fc5e94797810234a2397c0811b0106be03f8cb2832f19840cb4189809e18ec11d8235046e190c0c481af0f2e06ac39785cf00b21edc057870b0566000406e87bd80fa020466147b7810232623cbc72f035e062411a823700a613c40298059047608d411b8c891a5e02bc385807f0566000406e8cb2835f1cbc3ee807b035d1cbe02984c483131f740c48c9300f234a20c4c7dd0c7608ec11a82370c8602bc05580010312173c02c8473056603720c4c23b046e1e5c05782bd0e5e08d426284731262062417287d68b5310a420c881f0b5101d602c863b046a08dc32180750b991ebe021804f0f5d1c2e11d82370e151c0600787010f2d1ece11d823501be1d7e00084908e1702ac380c06709211b5e11d82370e5d16a6289830288e734a403e8cba84d719ec423425f85aa1c0210bc43306fd06c633d8994835f01e46974185875e0cda052c63b047608d432680df0ebe0372027c053075e0162021c043023208d411c836f0e160cdc63683af08e5010e02787dd014a349402181850852013c212803b042e0a9c3ee80a51a4a06bc01f86d6835f06143de804f0fba349431d82350c8608e44d181b1035e26ec40289ae842f013c3ee80a51a4a08ec11b872f00f23242052c217007606143ee85a91a5a097c24480a51a5234dc659865d0fa601fc69742178076061411a8239042e010c13587bd0f6e00fc3d947bd847608dc11c8945007e2662135c433009e1094214826a8f6f085c0218235086600ec0278425047610a40d6895104d70a9c13582ae808706143ee863b047608d411b86430472010a10bc1850fba18ec11d8235046e190c11c8217008701040218933126a06c40d7893f100a24da10bc217084a00ec02784290f6e0a9c11d82370e5e1f7405281908f6f1f7431d823b046a08dc32187b7128a25440d781b112c220144b447b7830a08d411b8239007e26643d9c1ad13451b5e029823b046e25140da8968814b046411a823901491a5e8ff8264830b06142d4821680bb0214324864d0036)) (q (ReplayFast.packedGroup 6 0x30e8ab80c304cd0fd6298901c842719441b680370e52011c1098b4506650d96436836506650c8619083f50cde41f21fac0470006024c1fa85af09ce2b142b783b487eb0fd433780791d4515be02391470b5e2b14285c3a30b3611e628c80b687eb046c337901e864319bc0389096849f1ccc84f40478cce011a124c3210c8d05d63738b3108f104be3998ff4813f01fc8654047825e05d404f804702361b3a023c3f50a16011c04f811b0e66093c17682f320861be4124450b825e01f40ba43f5825e05d404f811b07ea01f481343f5825e05d403e811b013e1e2c32d850b0c61011e0978175013e011c08d820380fa40da097c203025e027c08d81c50102409a101c12f0406027c08d83c6840704bc040820307ea046c285c09f0e660ab482142038406027c08d878a84070204097c0b5013e04bc2b781c5214a027c86587330fa2434433482ad0d9904be04f80470eb2027c023812f023640da097c23d013e011c05a812f00f23ad20bac09f008e3cd43348f1d02ea3cdc08d85d282eb027c2b78f39013e15bc3a8817506721ccc1248f4082eb1d441fa8681013e15bc00384d11e7e05d428585110406093c14686b305da198479e87150df22da439985510aa63d045b58b6d0aee16f23a8c00709a2027c2b7817509f2198479e809f07ea3cfc79584bb05ca45fc3a846cd813e1b323acc66920ed0e768a5839c8e9b000c3e646cd9e3a15bc83c43f58cb618c20fac3f501b905ae0b5810103e918c6318809f1e76046c3664631813e011c863856f219a046c318471980fa3cea23ecb190e3105d6328800708f21944003847d230e05d426147018996447c21f855708fe1c0239dc6770e3f10cc4ca46f58aee11d2222c67b006e2bc41b6840a862f0c4c18b854083b3056c222874d00620762279c4f30669159e37a856708f11bd607b88948d570a2c12241d98c6e07622e5c5cb07551a7632d875882d70bbc0b544a98cea12a2249c1190925028628a80a0817f00c405f41ed845607b20a9c56502a5199608c869c846f19ac11b43d187120f421e2c6530789147632d851c89e300d4278425f8cca097a197c119065d0bc608d82f0863f002c18f405d8cc6017233cc4352311192608a86f48a7f14fc38f41278cda049a2fbc34f0bed16be00d85ae8533004c14c461d873e19e2128c01304a1165632d86aa8a8f147c32443d3879e0f4a0adc59b02b5019e08c8066893f00ac24f416b804a05aa24bc7670c3a1d8a1ffc489050a125c43942c988aa19bc2a381e30eee18dc164873a81bf001c00180e501be16541ff88ee8ec30be415d475f8e663e822cac0070b2a23c23a8c7331e811d263998ef48e7f1ccc83a47318e663ee2384c2c11115186e18b842f060517ce30d861d0e11148630d80b70aee14821ffc54908a9089e1ff83f30f3d073630c83f5039a089a1e8c31b23990eae2f9862f0cc21ed43a1838d07a20b3c04383ab0f3e0aec1ff804c8e5f17b430980b68e4b1684253470b8bda18548d945bd8c2a16f428580b68e0309b442281e286cb0d9404346f986860d2404346f3801e0d2a374c03109a11b6e3998fee8daf0d0c1b1c36306651ac604981d108b11a8608d867f875a133a326c2fd056e016407046498062232228bc6370a2d190e01281010c8d18ee43e914b10ea20f41f3c265028b0514122435b890622621acc50513ba0bac41f85bb0de5065e3fa9131224e012c0c683e680cb0a1424485730bae032443f835b06b21fd489887e10092217c122868f061201941de899e80eb1ed43338455032e01d436d439581be0e54070460d8e66420a304c4310866122424690768a2f145c58b454f9c5e01c4720404187f6021a01ec03d0f2625fa01ec041007a27321e9c7991655028e1e980a2864b153c19291db0cda1caa2ffc6370c8a160a2fac4dd016d136e56285af228e14fc26d45f38cc21e522f3c67b02f5178e14086d2814b142c05245cf833a074428785028b6f1d9c3b183f70ec116a6394827b168a1022279c4f3066502ae05589750159169e1b691ec8b4b19443a445958a7e153406f4547a39e078c2a381d08aff19443b38739066515ee28784c2878b011c006435f805a1dba0fdc543078906a61a78332821b043431f81fa822f045c0c0857b03510d061af873e865f0d841a0832e892719ec2c0836f0ece124c3a84239879208e22b6c3150ad9159e30d82a689ff1ddc32d866f0d4211a427f451d8eee1aac2fa874485f710cc17d44f387e2096412b8383031113c62bf851108ed136e0e884450b82131226bc3af099f0cd426783368727271c3d086ff120d054e33387490e9610c400f81bf022a054419a833302a60e4c1e781fd23de057c02a43c581a60f12267c38105760ae44a7804c8183030413144bf8cfe2ac225ec6530979097e16a825f097b0ae415b825915f60c5420444a98f8e255458b87251185103e244840f10bd125e492804a892b125424188ba892b21c482444918df21a42239c281048911468af883908c6085421f442985c210fc2468e36818303040244425a3da08ec1bb441f8646106e1c18086807f00fc8c9441992f225020ecc4a90a3a07620b9c02d140d05a61c985a5231d015602a919082bf05a40b9415b8be6151405b40598a9201620acc41902b226e40af89ac82b305640ad8ace883329a44d1815d14c1) (q (ReplayFast.packedGroup 6 0x4092062c681007640743999025018a0db40b083d1875e18bc1e8833082c30db433e827504f2001c36b836704460cda062d01d0e66409401d8681202a06dc2bb80c50c623efa062c2850af203143078f73069e06a41ab875704ba17dc42190170fee20e421f86eb0092022c00b8e86818b055c2b48285007604740c78a3d0b320ffc3fc87f713624064408884308d211bc0b08105136a080406282e501ca3c222bbc5770af31824244848d20321e2c03145778aee3efc142901d0e6640942bc8a3d0c1e3dcc1d7864a8af315dc7df8285203a1fdc3fa8843119621fc12e86910bae0d5c3b588df203115de80e87330c6240922a2c0470cad145e1d680668a2740c421290c0826b04d4036450f8b3e166c03641cd857207348c344f19ec21ccc7ab44e98912453408240ed9e2601e472c403386da19f401980ed0b52206a271c36d035113763998e3289b7199c2b0914689a31b8c26886e089ab006c05540fd879e03f2268c6590dfd02c600d80b088f3143c23c443d8ade1dba12fc02104bd0d562d283550e850f560188476821f1c5408740df82f2186406f843c86ab0f5437642a78a8a129a137c001054d081e10386ec821f041405bc35509310286052803102f214540bd88b904de028430985c7158a194405b8897021d11d60018047239d0f6e4bc82ba872b199c00d84da821f0e5408788ef082e236a148c4e30be90a1e27484df0e5e0a1a147c8b90bda05e205bc0350a2a13c426e84770af202da09dc4d5087d013e14782910a2619dc8c386930a1a18dc30b8475009e1c4409d890716261a6417d428f8a2619dc8c385c30b7e10d41ed865684231ccc821404f8a2619dc108804f0a06130c17f84e3051d130603b8e8a851f144c33b86a284230a442898677042211d401584c1230e130c2f685cd09ee0a3c07440618a2601848c344a9866e0f2419943b9877210fa030c50900c2144c26185ed052219dc17f86a10b990bfe30b851680c319dc28984c300c210dc268802b051e137c07486a70aee11d423f89070d6a1ba417f84a91bd601dc6f044a980c2144c26184c909a219dc5798875107a1f942548077116a04144298498895304dc33c42ff9daa01dc7a940e98c6a184c258847480c3144c33b86e90cfe241c14784a909ca137c79c8eb921a615f4030821108ea429c015847f1c5a12c407482850b420bfc34b457d8cfe12a42bb857d0d4f13a426f80b68cff144c33f91868d4702940a786f5016d19fe254867f0b8617b421a83db231119fe25485ed052219dc37485cd0c2e145c027903b0b5b01f479c44a98a26130a148c51305211266142868e86a709fc1224291886a130c2d6873b09510a3e32c84352315013e28984990cba013c3d8888c809f144c0274235851e0a44334823506a6021a22cc4e50b9e116221cc43102a615942fb8115069e112c0b4839684db165421c826c8c970d3c19a45bd8f721d120ddc383167a0c541fc81bb0551115e1d28086843f2ce4186851b0bda115c2de821f0b9918c608c84d68c3f3ae4222c7331d7d0f6e023861f09ae1732026c2ef05f2013420482b88733016c0f5436b80fa3942176c08100fe393a083c087036a041a0b7c16f01b9041e01281070c8d08ce3998ecc84470bb41cf8086828b21d443e883d2296011c140814513bd08561cf8283010d07f628d8222826f04dc3ae414b808e194c0098ad2826f0e64318866104663ac42228339042a123438d828b06d60974247884310761dac3fb88390bf6012c0a08e6f031a155c09b874707b6052c41581fc86d70ce40238357066508ce330823306d63a0a119c215073218c433082330aae050443a911b1dae1f2c1098ec684670e64318844506720854246871b051619841098ec7046621fc3fa91310fc2157c025885f0d2239bc0c682bd0ed604dc3a383db0296025c0fe4233842a1f2c11943998cc2192c76383991d6200a41b685d2873308cc10a871b0502120c02383e70c76222422085510731192e33080470c960ce476b87331dbe0ebc19a464b8c9608ca1b2c6f906c9192e38d82150cc2011c3998edf04263ac414086d306ae0612222c71b042a198401d828b0d561234257864b1066155c737911b0fca3b5c33f88731d8e154c222467f8cc2085438d84af0aa23b5a222c6690cc21a0402387330d223b7c3b58445069e06dc19a87470f322b2a325c215095e156c11946318cc237922aad11f0996212a0a9c34f02a5028e00183b1105609cc2e380a303a912763998edc85ef0db417b91890012127217bc2f7008e0db413a8333066e0e241d281ae8447194417e82b70d961c3210ac2150f5a02043254143906e210c0a142158cfe21f444486a3008e194c328861f0e9e01f403c85550c6205ec22582230d4e121421f82150d091b3600783a68cff1e248a591570d9a1f1433f81430d4d19fe33f8555008e194c225863100f2192a366c67f038a15521f3d1572296011c1f346a78cb61984722467f80fa192e30f874e8c63198432d8eda86d700cc1b585d28c3f011c33f45d3808e1944205c40b066505c630f8171044916f601680e48b2f0f6436c897881231a9c0484583958a143c2b744218b2e160a124c4170491059632c842081c70c3459c851b127a0bf43258059856e016407140c7874a192404340c38186059406386dc8187030c44480c508cd) (ReplayFast.packedGroup 6 0x3c32066c01d019a092c80e905b20ba132c1408267208e0784170905f10fa08dc1f387ce846f0a0411b424b803a0584066901d042e411c82e865b04be09b415e82c11d220c2c125905e8617196c3bb822b057210bc37c839f0e8a1474376424b89f62c2c125427b8456163c29180868477112c74b4165890a17ea066c01d02ca407482d81b1208e19842418281063e18ec170839d099213344668e910d1e0b6c06641e1850208ea0d8c4330361059613d901d208e0c2c0b28721063e078c0f0847f04fa18ec21f4165899213340b282db1d210c2e13d904720be13ec18584ad00f6155c748807f0b2a271c789834300990c2e3bb831f0cb211fc24281e30d5e383c389827d054a0d64789808f05720cd419b894f01b10b16033836f0b6d09ee32c82fa8477120c27d8463058a1f7c43f41c185021a420b0c1c102c20c2c11d833d206e0c7c13d903c867b10cc157c657008e135a11dc23b206e0c7c157423b88660bec0b4804704750c4603d8e8a8617070416ec07109ad0b1e2c0836f0afe034215fc01706950abe32d823882c3405c03881610471070600e81c12076407482d82af208e120c1ce888910fa118c25b82e084f709ec0c242afa0b6007438f905d04cf132c133905f00fe0e74789887d10b6151a133c3e909960a0438a83ef00fe10447488f13057a1bcc15b8e0f05ca0a4a0e0c01d0eee196c81d901d055e411c0e0905d0cae097c15e82b705ca0c64136883d04c6099c13e835703c21abc3b1854b0f8e1caa136c87511a21c0212fc4cb04da155c2aa921d0f4e0ce40f4423984be06120e0c77707561ed411c855703d211fc19c84ad038213ec13e80f920bd0abe32d8a5c8497113412542a1932a419a14ec01f002210e213dc357075e0cd4137c3390bc5097e201823b875e08ec19a42378c760b820b4c5450309051e19c86d4806706045868186803b00741b6801d028e00cc33e802106a20d34159919904f60fcc11b4147a07241440388033003a0db48c940338066014c00e40b38cfa1d8c3b38497078602cc13d85ff084209ba019d01b2072051c82a801d20a2097c14e904502d2414c2ed887f0f9600ca0b4c01d20a201c40b48295003a4144399905906ce0d9214ec01d042710cc10991a884bf007433e905100e209f41b88fc704be41140b490530ba2138c7bd4169803a19f41b88fc720a21ddc32d816884bf007413e836d097d08561b6840a828f051c822801d042a414c12f803380663f1a10ac661042a4144038801d0eee0a5439990590f6a0d9c37c8744842b007433e83711f8e051c822825f042a414a12fd0510b72155c39983ab20b1085600e867d06e23f1c82886610eee05a6357847f095e17820a3c1470039033638986de811b1be419a401da0a20afc00e8431011a19ac8c480cd20aa415c0b4902b042a0b74822825f05420a74829871506b23c441a6882722fe0b440da4169803a023413e8168842b414415f801d011a085412f834d104e0c6c157838307a1097e00e808d02d30d3435640cd803a097c046401188620042046c01d0cce40ac80d821520a605a482880cd1f8e0b74822808d08fe175c444915714b61ccc172917f20b102360668fc720a200740b48667058e0b7482285732056406c10a90530502005421891cf08aa158c2b0873320b2462482b808d1e22009409a8549020215f427a42dd802a19ec24d802b05b90b1e0668fc72056406c10a9053050205a400e9051022a06fc18581a908fe41141ab82c6819b00740b48015086203320b4c1691f8e08548298e0d003a40ac828801f1ef60c4482283238ae60ffa188c26b00390b762b3847a858f15cc0644215830600720b4d01b1c1a40ac13f801d0862025419c8169092641140c190530d561224419911b0fc620f4327912308c603047884169803e00720afc565069e0542095c04d0575023e07983a50429023628282eb058d007e08a801f086217dc0d4834f0aca05440af8168803b40ac00e9039011a004c8288071007d023681c901b011a41148288071011e3dec095836906de3f1c2e885e920a61e3423f866f0eee078c3578323083e1be443682bf8e664162095d051011e3dec2ad807106660cdc19c831120a61e3433787770ece1d8c2b483f70df20a8c357847f2479023e8288071069e19240d4864b012a0d5c1b48fc70ae612d4829878d0cde1ddc25781e90bc20f3c23f808705461aba046c02b086640e48288071011a0d5c1b481bd1ef6156c095905313be0a5c42188390886023c15f412b893e19ec3bb865b09421a7435782a30df10236015843320a201c419981a906723dec2ad821720a60a042398b87106e1fec095808d057f00340078e8e803b3834828903900e240ac15f834d007e0acc8c98095003a0d5c7e38f7b0ab61afc16e9053208a118434e42bf9c1a40ac828901b057e0d5c1b78fc70b32414c246833d052e17542f1848f0ab20ef41bc877110a20cea2ccc2bf06de3f1c7069051095e0b7410b9044895f41442ab855b0b2a0d3c7bd42bfa056383480d905100e20ccc0d483391ef6156c15f84af208a085c829457d875e172a2bcc48508810ffe0c783fe867b0cf412e45778cd20862149c48d021d08e6337865922921ed43bb81e30b9607a4357872704720f241c487630f92021a0fec1fd052511be03d8e8682c3011c80e873309ae))))) (q (q (q (ReplayFast.packedGroup 6 0x47b41d8886703ad05f61858272801b171c21a80a323da0ec4006817d03ad0c2e4a080970b2e0f7a183c7150583122424c42798a36193459c405d89ca25242818b390af613e414684e900ba0b943cc82ba828b0c2c0378307028a41ec13c826384c603220a2c30b028a0c1c13c81ab00de03dc32284d7022a0464160856f1f0e3f4c14a917f0b6215cc83f82e521020ffc38a8e1905c210ea13cc30b060e01bc26b827900f23a6a183c145061601bc16e83070632425c24180f70c6a135c14a917f000e024484c82e505f2426c08782050d36387c27c8532863301bc0a286810582135a183c2dd00de0c1a189c48508a10516185831300de06ac18c80f70c6a0c8401888b90a2a0512190c0f709b641da18cc5e700de1f62189c06f05ba179c843430b80de053c03e8f2305ba3c74125c24b108d0c1e03c8ea085830c8418f420d88b6435486990d7034e122410642a98202143a037c2a903ca01ba07bc0f70986461c2e081ee81ef146423c81ef068901be26b800301ee0aa403782c1060e0ab486981e101910c1e1f0807d1ea50bee8af814285c313e416240f78552079415482c705ba14241568718819f006c2738ac501ee131421e80cf09a90b1e00d81e1108d0b1621a86c9089509e6023827922910aa6154807905820ab476a42c189ae011c3e942b1822a135a154c14f00f20aa4155c0c909ae194413cc00308b209e2154c4350192135c156865100e205dc75d414f84b6053a137c35704dd09c621a865d02ed089e2428451028507e643292390af1030613f8685090a03020a7c0c90cea089a037c2710bce01ba0a2c6310c0101be0a2814f00de0324317917f04960af417281f90e31067e30d82b680df09c42f3825b04e2013c113406d80da01bc0cf856d05510a8614081a0829f121c33d8270814305e42e0828f0a2a22e401880a1029e11da138c27101910a5609284ed120e10b44e382db0f32134213ac017074d09c6138827504f30ebc31783db08a60f641d0875b066109d60a2827504e201e475a85cf0755051616e814484eb09c413a4227875e18bc8bf83130606104c11387b507b509d603c807d1ca909c60a284d7000601c40f082ad0cde431a0f0c1e10495098e00d81e084971944183801b09ce0ed456241e18ca20c1c8a38ac50126142a048c38f0456146c186893d05fa476c048870e828b032433d814483430b041f54147804a274a0a2c0c90cde0ab487340f980561b32064c435055d015617e82b6803f01d401b801f00aa1ccc33e903480ab015400f801d00ea092c01b86550166051439984fb01921b04223860a819313ec03d807f01f20e742448980816701d40644055803e01d401b867b028d007e00e824b006e407414a82ab09f6416c32a865103c240ec008807f00f60e747898e911112006c231912308fe12248e78e0f00aa02ca008c011003d01d6125803700ea068413c8675055a418a0d0c675204501d63c0824b006e007413a84fb054201d413184d7075e18bc8bf85cb05ca0c4c0d081930a2615cc38a843a834309c417986f9066101d600e824b00ea01fc03d82ad1d26079478a4075803a00dc1258275054213ec80f84d700e2068480b860b00ea220c8bf90210b761bda150d01d05420aae33e902c85430ab482d4275849600dc15082ab055a09d2155c67b20910a8633d9018852b00dc33d9046850740dc33b904080eb1b94001807509de11ba13cc67d0cea40ca059ce0f01663c4a13ac67d0cf640a2131c67d205d092e33780368473121434285fb10fd02ce2258e90805310c41b680b30052174c8d440b386da088c00380470e5a09e405983910561088e1b68333066e03341c683a5042b088c0d78274819303248124037908e00da064c733203900de01b80c9003a0c0412540378472032401b845b0506098c038836d042a0bdc1998337095200a40668339074a1dac1c68223010e09d413e8295048a12542488144850708e413186c284cf085400491a8806f032411c8263028e01c401b821484c708e40388185019108ee2ad81408473032400e807f06023c4a0c2c36d030905d618f82388193032411d90350e6605d212fc319050508ee423817501920b748134175819240b20afc4310cce4622064c8470191054e0e8874280bf11d402ac561076d004600a84310c9204540df815302be004402a805e82c31ccc83441478e66413a0a2c73320c9049e1ab814681f33c6411d8e16819b16dc19b40c982c2033406482108197046416340c981f203340b080cb003a1b0c399807120ca0a04093904f090618ec220855b1f0a06a41ab836f019215cc7e84127a0ca0a040388433024e154c15084cb223e2e1c43a8339107a18ac199412780e241941408433132a0a8426581272312051457988631c2e06f47c24127a0ca41a438a807f07de3c6474b80310de605d40db8b0881f30584066821102c20334361801d01f21ccc32d877720ce09b412f911b107a0af41608e9706160b147e8812704fa09fc3578e1708fe12842eb904e824f098c13282e506ae16dc15a40f98cb20bec32b877701f21ccc00e904f1fa215cc13385730aa6178423f812720d213ec25c84c684cf413c065892d0bfe161c1338721024e17cc2104267803a41a429084fb125503e63bb809500ce0b141a48343074a03e415581ae819b033481d424b80fe) (ReplayFast.packedGroup 6 0x135c2d94061817e033c08d9017010241e4030830101e9033e08d80cf003e088c04087a88447046c067801f08b60c040408183020900be09884b30232011c22d8583005e1f4c08240cf808e002c22d84b323521f4c06740bf817e41ec26b860c81eb12cc21a845b02da033a05fc4d7017e03d40e3d08f0d42088a0b1c07b211d03d605f845b0966087413881c6817f08bc1278573043a058c2d58733010241d4794801f017e03d20b1c22f049e15cc07b82ff09f61ccc88a8e25110a2044040801f075a0bc41ab829d02c61b741768f9285ff08bc2d5424f849e08bc1b782f105f3007c17ac0810b550a7617c9094845f10c422d84b300a602660b68104805f026417a802f075a08ba13dc4fd12f220c212ec413083a0c0c51842578c2a11742e641538cce1de40a9424f8e663f82111c081003d087633e82228263000c13d8130841f241c4e384ed05b61342082c105210a41b402e81cba11a1ccc8434105820a072c848908f02be41e433a8733212a1f1c10782b11f15083e2e8855b1fae083c2da41cb843a072c127807102be41aa127c21d0642072a10ec1cb00ba1ccc33a8679063e08740fe8f28843b1ccc02e86d70cf209a403b8ea6839741c402e86a1086a24e433a85dd1e460c3459c82ff0a0d04160e581c7019e1ccc0e99094819f071c0e5805d049e072c02e81c70b66072c02e81c7040a072c35081c7019e0414399805d086a420c812807104ae112c1a2410580ba1ccc84190251c4a120c142807908a23a9c42188cb020a0d6c17289c72141033e02e80cf043a010c2c1873306a908be15d8537074a191a10ec05d0e66095a067c21d00ba1ccc812829d00f2033c753421d80ba1ccc19e4117823602541b7802d043a19941a78116840b1ccc84641e18e663ca20e3c6a1038d02de05b825c838f423c84381cb213640740f0907b0a62425c241901d038e387c14280791d42114442188cb020a0d6c11741c7a12e120c80e843500f23a84225804702320e4c162909909f2081417281c683c3407421b80791d421dec0f0914886ab0d14812433d9e520cf4712434580f23a9a12bc2571e510cf628282eb09d10cb616682b6839741bc0e5800d20ea1ccc83841cb8396001c19090708397072c80a9071065a01e474c85830edd0cb683580710643135c39f41cb8396405218cd099138e3a820cac4330362196c8c48194862f007c82f4311836a0aea141c037003e0a0a185c5ed0be2181217dc08106210be603d8ea6851700643144197851612340cb425780fa4092104c2570e820962093c377024e0bc20aac3ad04122b7430e815485db080415442e3803200fa074c61501d1029e08980a685bf19441aa40c7873e031a124c31504910b7620e831684f7198c22c4269808e09ea133c67d04cd06ee13481ba859315341cc41d98b360762156c0470afd070e309832c8297052c0e1420b808e082a0f0c01b03c10aae03d82ec8553044c1eb40a3800a12f2006c0a3001906a608a81a8852b0454325406f847a01ba13cc65f0b2109ce32d82c884c7194435840bf86ae0bc204dc07b1d41016e33b8433017e147c2a382fd00621c3407082b70a96016c04d896283a7074c26b424b80fa01d2117c2e5138e42620e9c1d300ba01bc08d807500fa3c8403c81e51d3d0776003800303b9063e03f8f22808b063c022406f89ae011c005806f00ba046c32b917f05de0be431783af03ca172c37c83db06621d542de420f8ad21aa20eec2a9076d074e02e81d283af04647fc41d3823605120d0c72305c505f604090ca82ef009408084270139053e37c8087070e0cca0a2c08100e903de218839a818b01e475b40c385f62192053c3b3014e250205cc15503ad029e41083d70b8a08a2048c573018501be02e806f084a01d2037c06f00ba020404840a1808e0efa048c07d045d01be34584d680db020403e820e80c301f478e405d80ba031412d8061052a426403780f70c8a02848438509212e024484d828d0e2a01b470f81b709120a1457784db034d01b684380f70c8a0094080800f078a10f4036850f0e4a168c035856d03b902862f3806f818a017412d806101720fd2030c05d018a3a840be80792039017602e80a700c1017603780c5028a40ec030826300de0314030814520763a44138905b05020e74466805d004a010c00a804708b2417416f905f1132208c0d0405da0b602848238e0f01c6122402e905f0c5a41720a2c06100de03140bb85e7208d029e2e382730df6029c0be4061828a01bc062825b00c202e47894061818a01bc0a2825b01720184125903a80c30a5482e843500c2036e0a7904680c310d403083e901f2417c70782eb0526036a0a2c17d028905de21a814f87c2416c39e8176828b01bc0628e9100ee3c4a06dc37f20b503160a780c504e61bec2e38145014f0ecc4a0809701b6029c0e9414584b602e62e386fb0766250405c853b0f4a1c1c18140c5829e0514155827901ee031426d9016818b0514155814f086a09e4038844b1c0e03140b6901e84f3053c125814504f20aae0a78395055903c600d80f10b5d053e0a782ab028a0c2c0a780a304f30b7480b40e381c600b413c430b829e0aac0be82ac81af15cc36e40a38236171c37d843501460ec406b8b8c855b051428482dd055a40f2006c5c70df6046c006811b07620c2c31087a48617)) (q (ReplayFast.packedGroup 6 0x1a840d0806f0e66076476541a1818a19d433c8047099e0e7c0d084350d4201bc399816d056206fc15582b380f209e2158c06f20860aac83240c983fa01bc15882b30191062e3bb818a856719d418f822b0d42031401b806f0e661b5c03e82b31ea10ac60fe80c50cea1a8401b806f01ff1ccc07f41fd856219e402381fd04d31b5c13441fd8cf2011c267839f0d4219d406280830343015417e851b034207f2158d0e1018a19d418f86d70d4200dc158822b0f220ace02a893d05ae115a158c0c50cea1a843d5803685570a041f386b8834310ac0d0870c853f007c74a41e1818a420c00881e082d305a46f5429b8e66392214cc38b0d390a5677087331db109e624e8ed484e33ef43998fb684ab3d543998f5e84a73b5c3998ede84973eec3998fb4845f1d24777421180de0842111c675006d08363998eca84131ccc80841ff80f2411a0f4c07920b9076603c904e839f01dc78a414980f639aa088c07f1e8903fe03c8ed2818b03141d7861d0cd20d3419a919922fe000c1fc81cf0836237207ec019022100161a6865f03d2165433781ff000a002c27940c584b619a41a680c52292187400982d50292094c14f819080270d343348013041a000c46e82590d2a03fa009c34d002607640019193066a1d5439a80fd15ed07661a6866911ba082412c40c5869a03140ec822305aa086c1298971066a0a7c22b4223869a0314106800304f108360ec834d0cd2464c19a83a5073e021c1c3877d01fa1cd2062c34d06ee19a414582b3002603141068071066a0e941cf80950dae021c1658253049201b2106c34d0cd20a2c1bb820d0f560072106c669069a0a2c1bb807b0445004e1a6866900260a64106825905a2167404340c5869a052412d822f06ee19a414582fb018a0072117c6690042209c356820984120e4407f41d183a20072072c40101ca03742a188ec845b055430e8041875a0bc42fc804083ab0eb408d81d48447020474842218e66434210ec11b0441083619f8af483b30b2c14d825283a301ec74a41cf8596095418a82b480db01b4155801c839701ec86541c3a196013c86b41bf867a09c47294111839e0952019c111033200cc15b40ed89f2213a041c08301d9063e00f8e1481d318dc074407580ea07420a9c63502a5055608d815481e3160c078406b804a01aa0bbc00f061505d601286fc820b41c4014c3010051037e01d820c80bf06fc02f40a7801e05da04bc0971e46025c0e5802903a63c6a04bc097014e099c0829087009e08ba053c097052a0eb41fa4097820a00a404b80a720da04cc839804f0385029e15880290e7e025e082809701be081204bc175031e025c02e81330445025e0c7805d02ea092c05381b1012d063e0ba818f052a0eb403e86c282eb074c03f804f0b55029e00b8819014d025e0148097128208b420c4105805205d422d81050d42180a063c0c7052904168478509020905d603f802903b200bc22d81050cb619b40ba41d9805e116c01481050cb619e42d541c380fe41ba0c2c63709ed00a60e1802900a60db43c882f11e2500a60c2802900a601c41b6833701020eb40ec41858386014c10a802900e2061210ac7331ea1070e029821481931ccc872405385ee032421a81c3043900a601482ff1e72014c04f42ff80a600a417f8f370e6602047a085a71e190bfe029821586da0bc417f405385ee014c064836d0cfa1acc18f80cd06660cdc1c6821484271ccc71f402980a6116c0c1802882d31ccc6f6402986da19f421882f702d200a2101c75f1f3d014e02982131e6a3d1410187331e91080e1b6867d086205a2029c2f700a5051604090e480a7014c10986a10ce6080a029c21300a619f401490c90e664312029c0c900a6084c861842502890d160408f50867b01f4260428d85b60a3436f432d9eba1ccc7a9432182da3d7217fc07d03b10be600d866306f503c60238ac509ce03c426242ed9e8a01c479a429d82663e42041c077010509c603c8f0c84cf04cc84d424f826642020f0c1332145076633e803683a3007c834419d805e421a0c7c1330b6501ae080800f00d504ce0ce81d1211e180c0ce81d1211e063c3728133033a046c0e8908f086600c40ec8221013507660ce86e50266074484781d9006210cc5c680a500450766018811b0ede026a0e8c19d0dca04cc350901d0bce14c20cec6e5033a04cc05084d6833b1b940ce81cb839601f40f041cb8d421b0a0e3c67b0cce45220cec6a10266179c00f80810bce16aa052c3ad02360cd417885f906d2072a042c0a5010a06740e84133805e071c09981d320d904ce01781d9210a071c2d3813283b3071c017805d20da032633e80c883970d2437c81b5059a19020e3c02f0395070e02391a881bf017403f9084817f00c428a817b02f222e428686510d260f540ec81c3228e112406f40b7818e03cc19640998e2a02da017c099005e426c03880be813300bc04c80710236407429c80470016116c25987d32352041204cc24f0132071a127c4d701321a8417c409989ae133c259843508b60264133836d0cfa0ccc39c85b6845f01fc84740f5824a0b6c27689c70c360722067c4c5230e22bc58d852680c31a4c8c3402f80c2033c08d9023005e03d2111c07f212503d603e8f26805f033c030811b204600bc0409092805f033c030802f2101033e030909b017f) (q (ReplayFast.packedGroup 6 0x99c050805f02a201f47a5816f1c7619bc0a984a509461ddc34e834306920ca408381b501ca1d8a0a9c013022a024c08c811b001619bc0a991a103be1eaa0b7c01302a2438402f827f02de11fc2428153219505be3378013022a3eac8708a3d0fee1fd4421887f04ca062c2324153801619bc8d0800304e5017e0098093022a046c0a890e11f5643e487a807d1e9601e4766869f073a1fdc46683bb1c76040402f90f7085a0b6c3a6405f85020464316835b08fe017c86541518102024a071c0130f22024e009815b023640b4062809301b7088c18b40938026046c0ad902d018a407400580932076028406d40938236004c098905d02b640b4062901d01e23a44023800304d2452482f817f09921f4c150905a8027056c08d807104d2024c00980e30f020544813810900e905460718013012601c40ad815302a204261d7917f0c5e002c157800302620e540bf83db0b2e042423841538126056c05440e38e66038a095c74b101e0496195812a81c7024c0ad8071023642a481a80e3024a0132071c09302b6046c06940138e66011c0ad821b000a004c8a48093023602b60549034800b000c46e800b055e45fc1d79199000a06ea049c26900e20314399809303a60782049c16f00f205bc0408047001602b403780930e6605bc0718269022a04647d891031da6018c0a990e505020e7438a807d064623343478f511c7e11fc02f40ad81261ccc0b780e3031201bc134800302a61a040409101015a3b4a0a9c00b02da020487f40938e6605bc07180c502620174078809300f23b7a049c11502de1ccc0718131018a01740788269038e011c8a4800302fe06142b984ab023607dc0498189052a060c591815300fa3b741488e5f0e2a14648c3850d0c32293c0d68aa6831301e40b7418580f23b2a058c2f909de10b416d83e3016105be0628269023605bc399807482df046c08a8269018a05bc0718047000604c402e80f1229205fc264873320d2419c74b8183054241920b7c133204502fe05f85150589038e03880c5022a002c0239189049e01bc08c811b02da018c108873301c6436c7d085730646020434f807d1c6643448af80791e82119c170861e824b03c4092415b80520d340d0415182a201e4754415180fa003439981e5215104f685d855b215104e627b81fa819f033c12b811389861a4c2f6818482131d6c3cf40d3810240d2033c4c3057613140d580670226135c03e8003001a034c08441138356019c26184c50576116c0fd863f03fa034c2678003021302ac06e40f38fa642da06ec0791d5d019e03380c78d4240b2033c649018e01f403c800d00ce3aba06cd1890a4d03560f88113075a075406c82a90c3220c415d8275059a0b5c06a822907fa0cbc04340d983e210941d681d5055218642e485eb0bda2b8c0d98347059a0102054c081009901ae0438067859a0a62007c00f10620adc15c842f05ba0e7c2698302809b1a848588703003a42c40268ead03ca0272026c04d00f21bba026c73309ae42d2019c0770019009e22580098ca6086400486a100d6009c01980670152040412c8647001601340798334815310d40cd8655006e01f404082150f21019e01986a100160cdc25483330012003c1d2808702120b342a080a9056e04e435d40338686002c1b140278d42002c019802706c20ad4199403380ce1a84004800f06de02541d28453010e04241668541056e06d4019406b886a19543508037047e01ac04ec07d001901ae12886a103ea105c20e842301b20c9c04e806b036a05ba04ec423082e0404004800b001e072412483150312113c0cc80dd027a188c04e815b02a1036612881f5083a105c08086a10012002c218800f06660b2406c81c90492113c15182c30d7a14fc04e42c9883a01ac16682c38202003c34381390a8105be080800902de190a0fac00b03ea0ccc1618385070601aa161c3f1001e0b9c04383cb0d0d07d6080800907920ad420481f5010d0ad61c5838900d50966004825884a310d432a86a1006e002c19a833700ce08fc1c0800900fa0034080825104b30fe41fd80dc84a30134321423f8ca61954128802883430d0433e836d066617f41988003000e011c1ee8258801b3cc43998f3303423cbc006823f1e5506867988733056900361ca800d03410ad67998081084a3c2a11fcf3100e21ccc26b8f32846b12142448f3a833703140378096830f0fcc18a8302807b00f411f8ae8830301e403e8e5e81fb00643348351046a03f2013c415004e04641b0819b030e2b540c042b180fa413a155c6a1017d0a3e147851502f21a8428685cd07aa18641648812854b0a6404782d906210a6615b80f305710a3604782bb009a0cd2134c0470f9d098e062805c8117022c07d425f81963c1a10fc37704de0bc2107ce33002237da071c0c520ee01bc864402585fa24f410780e30a360c3410f80250c21083e0718b390a360c3417e80550d4a00943cd870f01c21b4419241fd898a2cdc26141fb88d613120e4c41d063615020b5c16d0eee097c330866f058610b416d89c7085e0c0c34383cd010e0a944b9806b02d6129414c417f8986131430a8262815b198c16d84ef02fe0a342a680ac824b01e475940f5938e083c2768125120e17bc0e480f5020207ea0d0c1a11e1601dc74441a180f20daa064c1fd019219e4023826902be) (ReplayFast.packedGroup 6 0x31414e806f1f663e9433781b10eee06540c18fb51bea3e7c055826d04fe24ba014c73300430024062829d00de3ef4259808100fe01ec00f8ef5014a39ca00cc39f0119005600480c5053a0a0403780150da60a5c19c82bd06ee00647c2807d017e0a6477a40198e663df405f807d053208ba00ac009018a0a7403782710012031414e806f050200641228357007e0e941e082f1006620cc3f2801507ca0bac1a1822f011e092c38a862d0d1a1dac0108203016e0df416080290e6616dc33d8fa880533e9433d85b680430dd4246848b06fa1dc408388f302ae0ba200cc357067200ca00ac28122b6296a005c081003e0742004c0090052002400a800b003207142bb806c8033002c0048627009a052c02982d300322afc14580a3018e1364202813f0041014e004800b002a0c04036404d86820022010c10d0a81002e004800b004203f417983a880430024313822c80170024169862705a2002a004c009002a013435080812059005600a805300423abc009839f074a027416680d5817e021a04ec01500a61a8481680bf05320272001c003029d02e600180b881a7000c38b40cd800609d2046c0030119031e0018d74817f000c36b40b7800603da059c003057d02b600182368157000c06640a98006051a053c00301f10286001835e8127000c26b40438006010a045c0030dd5021600181bc80eb000c1d3405d80060e5a013c003004d011e001810a807f000c19b403380060cca010c01500a601e4063401580a6002600180088027000c267400d80061a8426b808509ca25240fd863f0bd61eec0fe880f0519002626b8733002600240108eb2801342ec02e801521520024857800d007e3fba006c00300ea00548548009215e38a4023800d090a10d40b98f9b027a110443e914b0dae025419c8247057a0a6200ac015006501d62bb9074807f000c023800d00ea42a401f8649016e133a03ac015217500fe0018f9b008e0034013803f1c51017600180270065008603c80208013002410b90be8013000c0048e2900ba10cc0658fef00ea03ac1718f9b0ae241d2004c0030056002202ec0032176156c7cd82bf001a035402e4009801203e40564075806200ca02cc059098501c629a808a8013002410e4067844601d2031c0c50165017603e9034808f02d4019403f8c7242ea019c09d00431a8481a40158006006c1a5835f215e3fbc00180151d66006c01f907500223e6c0c190bf0042013403f800d004e1a0c7144021802a0b1c7594015800600847148015086244840194021804241d40088f9b03061a0c85f4021804200fe001803e8083000c1a54013809a1a84069400b80820552003c0070339001628a811302f1000e08c8003000a004c037800b00e204bc0028013001601bc0018119008e03c402e873300f23a1202fc06f0411011e023800b000a004c037800302321ccc040900680bb002c002801300de000c360404784d2001411e80030236007c13b400b8006011c005805d00c6075a02ec0050232000c0098753008e020480087d30eea0f8403c85d901e215aa009c00302b6064c00980810e6d004e08c800302b61dfc0388fe3000a08f439981091fdd001602e80c50006056c08c8013000a1b6a02ec003022a046409982691fbd004e001815b02323fa4062877280070454009805f00ce03140018267000f009404b40038142019c062805f00ba024c009815b022a046408d8047014e000c869878705020e7434f807d00f223343fb8f390c3e09a405f80f52292435c86290d507761c5444c8e2d0d1a11fc003876b03ba13ac16f4003808e002c02f86572312019c06280a7026203c402e8093000602a4140839d00f2233446b8253052a1c540bf868d099212ac3b58b0f0e8a0af419582b88153017c0788067018a01741598092814f011c3e9805e8143011c0058063014210dc033805f0026011c05387d3015238dc1f0854e8153011c02f801300ce1f4c13f81430fee0c4c0ed855f21cd029e2648437000d028605080a700ce017c0098047015238dc1f087d31c8102a6009805f00ce02840538047028620e418984290fa6439a053c0470016018c02f811b00ce031402e80a703f60e8c26285ef0c7e130c30a804700161d2c407812501b1001e02f84c50236019c062805d03f617bc31f863d0986185408a8119008e002c00380030fa6195c59180d9094e162c0bb8135164214da053c05f014e13b405080670026011c0548ec307c21f4c76a40a980f2024a053c43700be024c0ad81150232046c02380a904d2452405080ab014e01f417640ab84d2019c062805f00ba12ac08a811b008e047c09580ce8153017c03383e10126004c0ad81150232046c023800b23121f4c32b807d1ea6029c03c8ed480cf017c049801302b6045408c811b008e002c7cc80a9020a037407890a701c60fa48558067099209a48a480ab1c4e029c04e40ab947e21d43f1845f01e5029e27584c9001e0b1415e82d70e1611e4053814d02ea059c16f406780be130c06e81150006046c26280ab0a86185427c815b002603c4853800b01c60fa48558093008e09a406c806702020cac1e98e270d8e1d2a071c93901e903760ad801301ba024a054c0930026056c023821901b9017e049801302b6017c06280e30416037202fc09302b602a40498013022a046408d800704d2)))) (q (q (ReplayFast.packedGroup 6 0x202c05d8070809b12140048043008e012421f85df0a5609fc88d87e3107a1194060804b04ca15a42c28607031a08c40ae83570bca33240698d0e809309fc242887510fa446c3f1883d22961194025826506a6090c2c28607024605741b983bd0aea189419d404780861214004804703f209fc2bc84ad10ea181c3f1883d00961494132858902ba0dcc1f2857506ba1fc445940478086121422d8009018a001c04b802f211e0bf433a8055057a011c75089c72132132c1dc80ed0259011e00480c50086116c0038162808700240628043008e00bc33a809705fa24f401284850e6648f425684fd0ad213e40318711010201e41fb909503da3a7a023c4850bc209fc2bc84ad00d221d488d87e3107a030402580490a4a09941b983050a5e02241f2835d01f6318c42c40438012010c2a880c280870024062802f012e0bf4012873309fa018c0408093212900ce1ab8032807f00440af8000807b00fc02190e1007a1a848238013008e0004324802103cd011e009839f074a00f411580d4808712cc01f8009018a020406d803f007a0294088403f807a0024399803f04c61a8400980bf209e008403e8f48807f1ccc01e8009018a010c0268047014a00fa026c009018a024c84640478e6601bc0a240438e6600240cd8f4900fe439201fc223003e413201ec03d007e024c106403f8d42002401f804300de1ccc03d90e4808700240628093040900fe00482630e66076201ecec30d4207fa01cc07901b500d6054802d804a0002015c33b0aba22a442a4029801212cc0628081043e036a011c07d068900360b68e4680030004006800f817e0a92006c00904b6097400080f504c6003c014866100260e94006802b03fa015c0268635050e00d415b802d030e014405f82a7004602541b7804680470024062825b034a01cc01140358cc20b3c36c8002805b188c0e6402b8c7e137c0fd4023804600e403a402983620002007c00904b6097400080f510620eb427e82cf080e02e2000c009018a003c0028001012d001635080048003003c3508001000b010c0024001800200243508263005201f4278402982c2417a000c00f0012098c062825b0052071c00080a7005601d4147825d04f600fc31e863f00ae00b4009821701a2032c05f83a5034a021c01e8073006a0bac78c87331e2500f618d8190806b11fc2348289055a1dac1ab803510761f840e081cf04f100d689d826105023c52016c00904c6044c8c34001802a003c004802904c6096c155825d006a002412d825d001e098c00986a1074a00b4068867b017e021c16682b7033e0b7400081210a2229bc29481f303de103405740358012098c15581c7018a096c011827b00ea00fc01a863d0c7e0e8c10b81a3096207ac0db81bf00a600f42ad808280a7385c3998e0e808700241318043055500a600781c7005200540d5800f000a014c053807d00121ccc79c8deb02861fdc10b80cb1ea60fb477f4053801e00a40d5800503561ccc04140298356002400a800f04c6071c0028029014e0602014c00904c6071c10b807d1e823d646f68f5d0baa097a002c00904c60aac0138004801f003c014805300be01e4009873300b23b0a02fc00904c6004c03c8ecb00b302fc010405380a6003c3508733208d014e004800f04c61a8482740298012003c13180291e921a8415840298e66003c7a2807d0d42411c007c6a1001d00861cf83a500d5003e009839f074a00a4004843504b605b405f8087059a0adc14c800f05ca116c0048263005200b40fe84c900420314017805300b202b41138e1080b30024108903a80a70024062802f04c6014c1f0807d02d2095479f8235021d014e03e832c809b0024131852700c100b631f84e103f500a6004826300421a8401f863308fa18fc31e845b0052004c1cf83a5002a0314017843502da02fc2538087036a0a640d7831d057a0134891802d012a0dbc077802301c20ce403984f9048e06340b88833106e452c3b2911b0fca1fec3b5846700a6016435c90d721aa1c54140868c80b3093413c40538aa204a2026c1b5035e008401f863f0e3a0024062863d0c6600bc22d8263002a08940838587034a016427c804d04fe08e420780df0e66436a026c009009a1e0c1218357106e056441c8e011c06017c6ee87051bf501361408de300f2384201fc00904c607ec09c853d022622ba014c00904c6031412d825d04f6033a010c02100521a840f480290d420024062802f009a00fc38480791066417c3f28183060e416a026c2c70d42010c041403f80f2383a014c2c70d420024062802f1db23b5c0c18ed5073a1c5446680830582010c6f040218cce1a84163914900421ccc00480c5005e098c7708edf1d2e19bc76e839d0e2a23340c082c10086379a010c66722921a84399807900120314017826320ce41a43379065073a1c54466807705823c640218e16802b00a40108009018a0a7403786f10052005400480c5053a01bc28487308053008400a8fb30a123eaa010c009018a0a74037827100421ccc01484fb00120054062829d1f6600fc7cf804d1bea014c23f897303c609f438983591dde009c0a440538012031414e802909f600547d9803f1f3e01346fa806f04b6118c03d911b1cd609b40b5824a809b09fc342810310fe155c89886890b2900fe00a81831f6500a601480150012) (q (ReplayFast.packedGroup 5 0x1c01680170043084c71d4017805a002406280a50102005a009c4dd1c59001e32480210025001608e8011041e1ccc7164001800e00140008043004e00e43508009018a011c399808100cd011e04980ff003900e600280010086009c00480c5008e3b343508038808f000400480c501021a8406d40438056002406280378d421e4406d402b80120314399802b0d42019a01ac0930a2e401a015c7330126008a000c009018a00140198097001a00f41f080010e661a84019843502da1b147a94001801203140198097001a00f41f0843501261a8400081b8801b02140154001801203140198097086a024c03e8321001a0f840008085007900ce21a8034801b12cc004804f019100160498033012600dc39980051c7e01ec6f38081014a014a002c009012600dc05f82a5018a1ccc7128435000a00341f0803c806f00240628e1f017e00dc1528043086a00140b6803d07c23902021c093006e38ec01d808100a500ee052807b1bc100de049803382d21a8403e80528057013c00040178446063a003c02b0012001c01e80c50cf61a8401b801700fa00ca00bc02b000e00f433d8009018a00dc00480c50056024c17a8016806700240a180090056001c01e867b018a1a8401b883900f202040158093002e001c01e87331ea23b4c10b805b016643fc11d8014805700240498017000e00f4219803b018a013c00082ab012e050c39986a10cf603440158f61132a06a4190825506ae123404c402b8fee01f483485090086419200bc007007a00ec004802b00de00cc027800102860aac350804f086619ec068848104fe005c023807d20bd005e7898f5300f212341a78e59002e022a023c7f70d8a010e13f89dd10760bac1878293032e033409b4033801200ac0a18007007a19ec2198995019600cc004802b04fe20e4021802b0012011c45b8081024e416a023c0292209010e41c87f721ee43d4800848d0abe050409d804b1f56155c766818d069e0172019c007042e00f2015c007007a0024062809700b6099c0598ea102c6001c01e8009018a179c04b40078012031422d8485008600ac0038097005e423c17e867500aa00cc27c870d008e13342658318808f1c4c15e803b086e031412d83b9213210ac3689097034e06dc1428ae480670024062802b012e00bc02a804308b6001c84784850d0a21fc893852d21320b6c04d402b808e010c242800904fe00cc11c8685025a21fc44485df0fea44c48ab804b06a6090c132858d06e60ef401540338012011c021804d10660d4c19c80490066164a024c485009210fc2ef883306a60ce413f82430b0a00cc132869710760c240b2855d1156) (ReplayFast.packedGroup 4 0x1603f8f38800700140038009002200b421880b5007a024c0628667231200bc005800f000643ec6de8ed31b720284803806502da43fa007c015002600f400480c5005e09fc007802d01aa0bbc15b82cd01020a7a009c41d0031000e00a8009018a10c43339189005e09fc0078011005a002c0098017011a0e7c0014017859a08ca001c009018a10c43339189005e0044016800b04fe003c009801501261ccc0018ecd0162081a00ac3a50ec1004e0048011005a09fc21886672312005415c82b7073e0b9429288430fee1ccc76680a1003640042a080e70089003e00483ad06ee0bc405e833906920d5c0da82650c8220ec15e91310481002e00480c50d4201e4033873301b5001e0038013000a001c004803d000203140168025005e09fc00786a103520d5c132883b00f244c4384903e800f0004005802d002e001c75c40178126000422280070059002e000800b1d72432c05283c68017024c000873321a23afc0528081001500160498001000a02dc01380330c3e004e049800100261ccc03d90d0802700040e5400b800200240628223003e4102002c0930002001400b80930002004c016803d012610c433391890042002c1d6811706ee0bc401d834906ae0a6c39980b909f6381410080d68017002406286670862462400540178126))) (q (ReplayFast.packedGroup 3 0x19c432d9149013d003600380010016004c86a800921ae0bac04980c520f6000c86984bb09f2140433d90cb001a1a848c380e90d25004e0d880028017001c00180930002004c00682ab0015004e003809300020884001802b000e116c004809300020314399908301020a0c00882f106ee09bc86d4011886619c44ca80310082002404980c5075a0ddc05e8349036a190423684ff01c1003e3998022800f09ac001c009018a000c003803f006e024c0078215001e020439980930d423c62007c07f001200f403e801d05e20d5c04887330069001e00180930002001c005c7331e821a8435b400780021a8481d80030b59) (q (ReplayFast.packedGroup 2 0x13c04986a1001e088a000c0030016016c3728007000200140e1400b800e000400480c5001641ec006801121a600540198012802b001c000800b0022434c001800d0012031483d80930556004e01490ca8023000c006800700160004338801102f605f481d400d800e002c0008f39000e00040058003001a) (ReplayFast.packedGroup 0 0x100120314001800b00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36615 : (runProg 6 (evenMask 217) (s36615,get4 s36615 0) p36615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h85 h89 h105 h117 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s36615 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R Z7370 u105 105),(R u65 Z19 65)⟩,⟨Z724,Z5078,Z724,Z724⟩,⟨(R u96 Z1608 96),Z5826,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R Z6772 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u5 (R u1 Z212 1) 5),Z3644,Z7527,(R u5 (R u1 Z212 1) 5)⟩,⟨Z993,Z5253,Z993,Z993⟩,⟨Z1820,Z6034,Z1820,Z1820⟩,⟨Z2628,Z6926,Z2628,Z2628⟩⟩,⟨⟨Z380,Z3866,Z7811,Z380⟩,⟨Z1194,Z5399,Z1194,Z1194⟩,⟨Z1993,Z6244,Z1993,Z1993⟩,⟨Z2830,Z7062,Z2830,Z2830⟩⟩,⟨⟨Z559,Z4862,Z559,Z559⟩,⟨(R u96 Z1440 96),Z5689,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2235 123),Z6538,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3105,Z7197,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z7406,(R u65 Z71 65)⟩,⟨Z771,Z5137,Z771,Z771⟩,⟨(R u96 Z1651 96),Z5856,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z6800,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z289,Z3703,Z7560,Z289⟩,⟨Z1031,Z5293,Z1031,Z1031⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨Z2671,(R Z6952 u105 105),Z2671,Z2671⟩⟩,⟨⟨Z472,Z4212,Z472,Z472⟩,⟨(R u96 Z1244 96),Z5477,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2024,Z6294,Z2024,Z2024⟩,⟨Z2867,Z7087,Z2867,Z2867⟩⟩,⟨⟨Z612,Z4916,Z612,Z612⟩,⟨(R u89 Z1499 89),Z5724,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2285 112),Z6584,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3154 u121 121),Z7256,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z160,Z3503,Z7449,Z160⟩,⟨(R (R Z904 u2 2) u17 17),Z5164,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5879,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6863 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z310,Z3762,Z7626,Z310⟩,⟨Z1114,Z5336,Z1114,Z1114⟩,⟨(R Z1919 u69 69),Z6136,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7001,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z501,Z4750,Z501,Z501⟩,⟨(R u89 Z1336 89),Z5558,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2064 112),Z6336,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z2992 122),Z7136,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z645,Z4972,Z645,Z645⟩,⟨(R u32 Z1532 32),Z5751,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R Z6630 u105 105),Z2335,Z2335⟩,⟨(R Z3233 u59 59),Z7294,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z183,Z3595,Z7474,Z183⟩,⟨(R (R Z958 u17 17) u51 51),Z5196,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5990,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6901,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨(R Z349 u69 69),Z3824,(R Z7769 u105 105),(R Z349 u69 69)⟩,⟨Z1140,Z5371,Z1140,Z1140⟩,⟨Z1954,Z6180,Z1954,Z1954⟩,⟨(R Z2784 u117 117),Z7033,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4788,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1389 89),Z5603,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u122 Z2176 122),Z6400,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7169,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z679,Z5057,Z679,Z679⟩,⟨(R u32 Z1575 32),Z5786,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R Z6724 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,Z7319,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,(R Z7377 u105 105),(R u65 Z27 65)⟩,⟨Z738,Z5097,Z738,Z738⟩,⟨(R u32 Z1632 32),Z5831,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),Z6783,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u5 Z250 5),Z3651,Z7534,(R u5 Z250 5)⟩,⟨Z1004,Z5262,Z1004,Z1004⟩,⟨Z1828,Z6042,Z1828,Z1828⟩,⟨Z2648,Z6933,Z2648,Z2648⟩⟩,⟨⟨Z391,Z3875,Z391,Z391⟩,⟨(R u32 Z1215 32),Z5408,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2001,Z6262,Z2001,Z2001⟩,⟨(R Z2834 u117 117),Z7068,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z563,Z4874,Z563,Z563⟩,⟨(R u96 Z1450 96),Z5698,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6548,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3111 57),Z7206,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,Z7414,(R u65 Z117 65)⟩,⟨Z775,Z5142,Z775,Z775⟩,⟨(R u96 Z1655 96),Z5863,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z6817,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3713,Z7596,(R Z294 u69 69)⟩,⟨Z1037,Z5303,Z1037,Z1037⟩,⟨Z1866,Z6100,Z1866,Z1866⟩,⟨Z2675,Z6961,Z2675,Z2675⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4620,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1283 89),Z5493,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2030,Z6310,Z2030,Z2030⟩,⟨Z2887,Z7094,Z2887,Z2887⟩⟩,⟨⟨Z617,Z4931,Z617,Z617⟩,⟨(R u85 Z1506 85),Z5734,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2305,Z6599,Z2305,Z2305⟩,⟨Z3167,Z7264,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3528,Z7455,(R (R Z164 u2 2) u3 3)⟩,⟨Z920,Z5174,Z920,Z920⟩,⟨Z1751,Z5934,Z1751,Z1751⟩,⟨(R u112 Z2483 112),Z6880,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z320,Z3794,Z7740,Z320⟩,⟨Z1121,Z5342,Z1121,Z1121⟩,⟨Z1924,(R Z6143 u105 105),Z1924,Z1924⟩,⟨Z2772,Z7005,Z2772,Z2772⟩⟩,⟨⟨Z505,Z4758,Z505,Z505⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5564,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u112 Z2071 112),Z6362,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7144,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨(R u96 Z1546 96),Z5764,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u105 105),(R Z6652 u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u123 Z3250 123),(R Z7300 u105 105),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨Z187,Z3616,Z7485,Z187⟩,⟨Z967,Z5202,Z967,Z967⟩,⟨Z1796,Z5998,Z1796,Z1796⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6909,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z354,Z3828,(R Z7777 u105 105),Z354⟩,⟨Z1166,Z5375,Z1166,Z1166⟩,⟨Z1958,Z6202,Z1958,Z1958⟩,⟨Z2796,Z7040,Z2796,Z2796⟩⟩,⟨⟨Z541,Z4794,Z541,Z541⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5634,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2189,Z6416,Z2189,Z2189⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7179,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z693,Z5061,Z693,Z693⟩,⟨(R u32 Z1579 32),Z5795,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),Z6733,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R Z7325 u105 105),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3427,Z7391,(R u65 Z63 65)⟩,⟨Z742,Z5110,Z742,Z742⟩,⟨(R u32 Z1642 32),Z5835,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z6787,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z261,Z3663,Z7540,Z261⟩,⟨Z1017,Z5266,Z1017,Z1017⟩,⟨Z1843,Z6050,Z1843,Z1843⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6939 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1221 32),Z5412,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,Z6270,Z2014,Z2014⟩,⟨(R Z2839 u117 117),Z7074,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z573,Z4901,Z573,Z573⟩,⟨(R u96 Z1457 96),Z5704,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z6566,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u57 Z3118 57),Z7211,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z7418,(R u65 Z127 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5146,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5867,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2471 48),Z6844,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3722,(R Z7605 u105 105),(R Z298 u69 69)⟩,⟨Z1041,Z5309,Z1041,Z1041⟩,⟨Z1870,Z6108,Z1870,Z1870⟩,⟨Z2679,Z6966,Z2679,Z2679⟩⟩,⟨⟨Z489,Z4732,Z489,Z489⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5531,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2041 48),Z6320,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2892,(R Z7100 u105 105),Z2892,Z2892⟩⟩,⟨⟨Z622,Z4942,Z622,Z622⟩,⟨(R u89 Z1511 89),Z5743,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2311,Z6606,Z2311,Z2311⟩,⟨Z3182,Z7271,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z174,Z3564,(R Z7461 u105 105),Z174⟩,⟨Z926,Z5183,Z926,Z926⟩,⟨Z1759,Z5960,Z1759,Z1759⟩,⟨(R u113 Z2506 113),Z6888,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,Z3811,Z7747,Z334⟩,⟨(R u85 Z1126 85),Z5358,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1936,Z6152,Z1936,Z1936⟩,⟨Z2776,Z7011,Z2776,Z2776⟩⟩,⟨⟨Z509,Z4768,Z509,Z509⟩,⟨(R u122 Z1348 122),Z5576,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u57 Z2086 57),Z6372,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u123 Z3031 123),Z7151,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z666 u69 69),Z5019,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1556 96),Z5770,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2346 u105 105),Z6670,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7306,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z191,Z3620,(R Z7494 u105 105),Z191⟩,⟨Z980,Z5225,Z980,Z980⟩,⟨Z1809,Z6006,Z1809,Z1809⟩,⟨(R u113 Z2604 113),Z6913,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z360,Z3854,Z7790,Z360⟩,⟨(R u85 Z1178 85),Z5381,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1971,Z6216,Z1971,Z1971⟩,⟨(R (R Z2809 u51 51) u53 53),Z7047,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z545,Z4819,Z545,Z545⟩,⟨(R u123 Z1406 123),Z5649,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2202,Z6426,Z2202,Z2202⟩,⟨(R (R Z3075 u58 58) u59 59),Z7187,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z702,Z5065,Z702,Z702⟩,⟨(R u96 Z1599 96),Z5809,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),Z6750,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,Z7354,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3434,Z7402,(R u65 Z67 65)⟩,⟨Z748,Z5122,Z748,Z748⟩,⟨(R u96 Z1646 96),Z5848,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z6796,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z284,Z3677,(R Z7547 u105 105),Z284⟩,⟨Z1027,Z5280,Z1027,Z1027⟩,⟨Z1847,Z6070,Z1847,Z1847⟩,⟨Z2666,Z6946,Z2666,Z2666⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3886,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1236 96),Z5416,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,Z6278,Z2018,Z2018⟩,⟨Z2862,Z7081,Z2862,Z2862⟩⟩,⟨⟨Z593,Z4905,Z593,Z593⟩,⟨Z1482,Z5713,Z1482,Z1482⟩,⟨(R u112 Z2275 112),(R Z6574 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,(R Z7220 u105 105),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z139,Z3496,Z7445,Z139⟩,⟨(R u112 (R u96 Z822 96) 112),Z5151,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z5871,Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z6855,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u5 Z303 5),Z3758,(R Z7614 u105 105),(R u5 Z303 5)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5332,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u5 Z1880 5),Z6118,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2749,(R Z6994 u105 105),Z2749,Z2749⟩⟩,⟨⟨Z497,Z4741,Z497,Z497⟩,⟨Z1307,Z5548,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z6328,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2987 122),(R Z7130 u105 105),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R u5 Z632 5),Z4946,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1522 32),Z5747,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,Z6625,Z2315,Z2315⟩,⟨(R u122 Z3191 122),Z7282,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨Z179,Z3577,Z7467,Z179⟩,⟨(R Z934 u81 81),Z5189,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1763,Z5968,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R Z6894 u105 105),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z345,Z3818,Z7754,Z345⟩,⟨(R u85 Z1130 85),Z5363,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1948,Z6168,Z1948,Z1948⟩,⟨Z2780,(R Z7018 u105 105),Z2780,Z2780⟩⟩,⟨⟨Z518,Z4778,Z518,Z518⟩,⟨Z1368,Z5584,Z1368,Z1368⟩,⟨Z2138,Z6380,Z2138,Z2138⟩,⟨(R u123 Z3042 123),(R Z7157 u105 105),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z671,Z5042,Z671,Z671⟩,⟨(R u96 Z1560 96),Z5778,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z6688,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7313 u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3637,Z7523,(R u5 (R u1 Z199 1) 5)⟩,⟨(R Z986 u81 81),Z5237,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1814,Z6016,Z1814,Z1814⟩,⟨(R u113 Z2614 113),Z6919,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z375,Z3861,(R Z7799 u105 105),Z375⟩,⟨(R u85 Z1188 85),Z5392,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1977,Z6236,Z1977,Z1977⟩,⟨Z2819,Z7054,Z2819,Z2819⟩⟩,⟨⟨Z550,Z4849,Z550,Z550⟩,⟨(R u32 Z1426 32),Z5669,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2224,Z6446,Z2224,Z2224⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7193,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z719,Z5069,Z719,Z719⟩,⟨(R u96 Z1603 96),Z5814,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),Z6764,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3355,(R Z7363 u105 105),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3393,Z7371,(R u65 Z21 65)⟩,⟨Z735,Z5081,Z735,Z735⟩,⟨(R u32 Z1627 32),Z5827,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),Z6773,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R (R u5 Z218 5) u21 21),Z3645,Z7530,(R (R u5 Z218 5) u21 21)⟩,⟨Z996,Z5257,Z996,Z996⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨Z2645,Z6927,Z2645,Z2645⟩⟩,⟨⟨Z382,Z3868,Z7814,Z382⟩,⟨Z1199,Z5403,Z1199,Z1199⟩,⟨Z1994,Z6254,Z1994,Z1994⟩,⟨Z2831,Z7063,Z2831,Z2831⟩⟩,⟨⟨Z560,Z4863,Z560,Z560⟩,⟨(R u96 Z1444 96),Z5692,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u105 105),Z6540,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u57 Z3106 57),Z7198,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z87,Z3454,Z7407,Z87⟩,⟨Z772,Z5138,Z772,Z772⟩,⟨(R u96 Z1652 96),Z5857,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z6801,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z291,Z3704,Z7563,Z291⟩,⟨Z1034,Z5294,Z1034,Z1034⟩,⟨Z1860,Z6084,Z1860,Z1860⟩,⟨Z2672,Z6953,Z2672,Z2672⟩⟩,⟨⟨Z475,Z4236,Z475,Z475⟩,⟨(R u96 Z1245 96),Z5478,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,Z6296,Z2025,Z2025⟩,⟨Z2873,(R Z7088 u105 105),Z2873,Z2873⟩⟩,⟨⟨Z613,Z4921,Z613,Z613⟩,⟨(R u85 Z1501 85),Z5727,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2286 112),Z6588,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7257,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z161,Z3505,Z7452,Z161⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5167,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5887,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z6864 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u5 Z314 5),Z3763,Z7733,(R u5 Z314 5)⟩,⟨(R Z1116 u21 21),Z5337,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6138,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7002 u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z502,Z4751,Z502,Z502⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5561,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u112 Z2065 112),Z6346,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7137,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z647,Z4981,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5752,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,(R Z6632 u105 105),Z2336,Z2336⟩,⟨(R Z3234 u59 59),Z7297,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z184,Z3613,Z7475,Z184⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5197,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5992,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2554 113),Z6902,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3825,Z7770,(R Z350 u69 69)⟩,⟨Z1147,Z5372,Z1147,Z1147⟩,⟨Z1955,Z6184,Z1955,Z1955⟩,⟨(R Z2785 u117 117),Z7037,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4789,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5610,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u122 Z2179 122),Z6410,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7173,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z680,Z5058,Z680,Z680⟩,⟨(R u32 Z1576 32),Z5787,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z6725,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z7322,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3399,(R Z7378 u105 105),(R u65 Z32 65)⟩,⟨Z739,Z5101,Z739,Z739⟩,⟨(R u32 Z1633 32),Z5832,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),Z6784,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u5 Z251 5),Z3656,Z7535,(R u5 Z251 5)⟩,⟨Z1005,Z5263,Z1005,Z1005⟩,⟨Z1832,Z6044,Z1832,Z1832⟩,⟨(R (R Z2649 u50 50) u51 51),Z6936,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z3876,Z403,Z403⟩,⟨(R u32 Z1216 32),Z5409,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2004,Z6264,Z2004,Z2004⟩,⟨(R Z2835 u117 117),Z7069,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z564,Z4875,Z564,Z564⟩,⟨(R u96 Z1451 96),Z5699,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),Z6550,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3112 57),Z7207,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z7415,(R u65 Z118 65)⟩,⟨Z777,Z5143,Z777,Z777⟩,⟨(R u96 Z1656 96),Z5864,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),Z6840,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3715,(R Z7598 u105 105),(R Z295 u69 69)⟩,⟨Z1038,Z5304,Z1038,Z1038⟩,⟨Z1867,Z6102,Z1867,Z1867⟩,⟨Z2676,Z6962,Z2676,Z2676⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4632,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1286 89),Z5505,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2032 48),Z6312,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2888,Z7097,Z2888,Z2888⟩⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨(R u85 Z1507 85),Z5738,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2306,Z6600,Z2306,Z2306⟩,⟨(R Z3179 u58 58),(R Z7265 u105 105),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3531,Z7456,(R (R Z165 u2 2) u3 3)⟩,⟨Z921,Z5177,Z921,Z921⟩,⟨Z1753,Z5954,Z1753,Z1753⟩,⟨(R u112 Z2484 112),Z6884,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z331,Z3799,(R Z7741 u105 105),Z331⟩,⟨(R u85 Z1122 85),Z5347,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1930,Z6146,Z1930,Z1930⟩,⟨Z2773,Z7008,Z2773,Z2773⟩⟩,⟨⟨Z506,Z4759,Z506,Z506⟩,⟨(R u89 Z1341 89),Z5565,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2073 112),Z6366,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7145 u105 105),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z656,Z5012,Z656,Z656⟩,⟨(R u96 Z1547 96),Z5765,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2343 u105 105),Z6654,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3261,Z7301,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z188,Z3617,Z7491,Z188⟩,⟨Z968,Z5203,Z968,Z968⟩,⟨Z1797,Z6000,Z1797,Z1797⟩,⟨(R u113 Z2558 113),(R Z6910 u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3829,(R Z7778 u105 105),Z356⟩,⟨Z1167,Z5376,Z1167,Z1167⟩,⟨Z1959,(R Z6206 u105 105),Z1959,Z1959⟩,⟨Z2797,Z7044,Z2797,Z2797⟩⟩,⟨⟨Z542,Z4803,Z542,Z542⟩,⟨(R u89 Z1400 89),Z5639,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2191,Z6418,Z2191,Z2191⟩,⟨Z3052,Z7180,Z3052,Z3052⟩⟩,⟨⟨Z694,Z5062,Z694,Z694⟩,⟨(R u32 Z1580 32),Z5798,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R Z6741 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,Z7327,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3428,Z7394,(R u65 Z64 65)⟩,⟨Z743,Z5114,Z743,Z743⟩,⟨(R u96 Z1643 96),Z5837,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z6788,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z262,Z3665,Z7542,Z262⟩,⟨Z1018,Z5267,Z1018,Z1018⟩,⟨Z1844,Z6062,Z1844,Z1844⟩,⟨Z2660,Z6940,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1229 96),Z5413,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2015,Z6272,Z2015,Z2015⟩,⟨Z2840,(R Z7075 u105 105),Z2840,Z2840⟩⟩,⟨⟨Z588,Z4902,Z588,Z588⟩,⟨(R u96 Z1458 96),Z5706,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z6568,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z7214,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z7419,(R u65 Z128 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5147,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5868,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2472 112),Z6847,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z299,Z3724,Z7606,Z299⟩,⟨(R u85 Z1070 85),Z5312,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨Z2680,Z6970,Z2680,Z2680⟩⟩,⟨⟨Z491,Z4733,Z491,Z491⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5537,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),(R Z6322 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7106,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R u5 Z626 5),Z4943,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u85 Z1512 85),Z5744,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2312,Z6608,Z2312,Z2312⟩,⟨(R Z3184 u58 58),(R Z7272 u105 105),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨Z175,Z3566,Z7462,Z175⟩,⟨(R Z931 u81 81),Z5184,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1760,Z5962,Z1760,Z1760⟩,⟨(R u113 Z2509 113),Z6891,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z336,Z3813,(R Z7748 u105 105),Z336⟩,⟨(R u85 Z1127 85),Z5359,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1941,Z6154,Z1941,Z1941⟩,⟨Z2777,Z7015,Z2777,Z2777⟩⟩,⟨⟨Z510,Z4773,Z510,Z510⟩,⟨(R u122 Z1351 122),Z5581,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u57 Z2089 57),(R Z6374 u105 105),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 Z3032 123),(R Z7152 u105 105),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z668 u69 69),Z5028,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1557 96),Z5774,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2347 u105 105),Z6672,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7310,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z192,Z3632,Z7497,Z192⟩,⟨(R Z983 u81 81),Z5228,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1810,Z6008,Z1810,Z1810⟩,⟨(R u113 Z2605 113),Z6916,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z3858,Z7793,Z366⟩,⟨(R u85 Z1185 85),Z5386,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1972,Z6218,Z1972,Z1972⟩,⟨(R (R Z2810 u51 51) u53 53),Z7048,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z546,Z4828,Z546,Z546⟩,⟨(R u32 Z1419 32),Z5652,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,Z6428,Z2204,Z2204⟩,⟨(R Z3077 u59 59),Z7188,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z706,Z5066,Z706,Z706⟩,⟨(R u96 Z1600 96),Z5811,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z6756,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,(R Z7355 u105 105),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3437,Z7403,(R u65 Z68 65)⟩,⟨Z749,Z5127,Z749,Z749⟩,⟨(R u96 Z1647 96),Z5849,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),Z6797,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z285,Z3680,(R Z7548 u105 105),Z285⟩,⟨Z1028,Z5284,Z1028,Z1028⟩,⟨Z1848,(R Z6074 u105 105),Z1848,Z1848⟩,⟨Z2668,Z6949,Z2668,Z2668⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4124,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1238 96),Z5417,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2019,Z6280,Z2019,Z2019⟩,⟨Z2864,Z7082,Z2864,Z2864⟩⟩,⟨⟨Z599,Z4910,Z599,Z599⟩,⟨(R (R Z1487 u21 21) u25 25),Z5714,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2279 112),(R Z6576 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,Z7226,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z141,Z3498,(R Z7446 u105 105),Z141⟩,⟨(R u112 (R u96 Z823 96) 112),Z5152,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5872,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z6856 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u5 Z304 5),Z3759,(R Z7617 u105 105),(R u5 Z304 5)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5333,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u5 Z1886 5),Z6130,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z2750,Z6995,Z2750,Z2750⟩⟩,⟨⟨Z498,Z4744,Z498,Z498⟩,⟨(R (R Z1330 u25 25) u58 58),Z5550,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2050 48),Z6330,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2988 122),Z7131,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R u5 Z633 5),Z4947,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1523 32),Z5748,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,Z6626,Z2319,Z2319⟩,⟨(R u122 Z3201 122),Z7286,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨Z180,Z3579,(R Z7468 u105 105),Z180⟩,⟨Z936,Z5191,Z936,Z936⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6895,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z346,Z3820,Z7758,Z346⟩,⟨(R u85 Z1131 85),Z5368,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1950,Z6170,Z1950,Z1950⟩,⟨(R Z2781 u117 117),Z7022,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z519,Z4779,Z519,Z519⟩,⟨Z1377,Z5585,Z1377,Z1377⟩,⟨Z2145,Z6384,Z2145,Z2145⟩,⟨(R u123 Z3043 123),Z7158,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z676,Z5053,Z676,Z676⟩,⟨(R u96 Z1561 96),Z5779,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),Z6700,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7314,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3639,(R Z7524 u105 105),(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z988 u81 81),Z5242,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1815,Z6026,Z1815,Z1815⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6923,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z377,Z3862,(R Z7802 u105 105),Z377⟩,⟨(R u85 Z1189 85),Z5393,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1989,Z6238,Z1989,Z1989⟩,⟨Z2821,Z7055,Z2821,Z2821⟩⟩,⟨⟨Z551,Z4854,Z551,Z551⟩,⟨(R u32 Z1430 32),Z5671,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 Z2225 123),Z6448,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7194,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z720,Z5070,Z720,Z720⟩,⟨(R u96 Z1604 96),Z5815,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),Z6769,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3357,Z7364,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3394,Z7372,(R u65 Z23 65)⟩,⟨Z736,Z5083,Z736,Z736⟩,⟨(R u32 Z1628 32),Z5828,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z6778,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z247,Z3647,Z7531,Z247⟩,⟨Z999,Z5260,Z999,Z999⟩,⟨Z1822,Z6038,Z1822,Z1822⟩,⟨Z2646,Z6931,Z2646,Z2646⟩⟩,⟨⟨Z383,Z3873,(R Z7818 u105 105),Z383⟩,⟨(R u32 Z1209 32),Z5404,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,Z6258,Z1996,Z1996⟩,⟨Z2832,Z7064,Z2832,Z2832⟩⟩,⟨⟨Z561,Z4866,Z561,Z561⟩,⟨(R u96 Z1445 96),Z5693,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),(R Z6542 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,Z7201,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,Z7410,(R u65 Z115 65)⟩,⟨Z773,Z5140,Z773,Z773⟩,⟨(R u96 Z1653 96),Z5859,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z6805,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z292,Z3708,Z7589,Z292⟩,⟨Z1035,Z5298,Z1035,Z1035⟩,⟨Z1864,Z6088,Z1864,Z1864⟩,⟨Z2673,Z6954,Z2673,Z2673⟩⟩,⟨⟨Z478,Z4512,Z478,Z478⟩,⟨(R u96 Z1247 96),Z5479,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2027,Z6298,Z2027,Z2027⟩,⟨Z2876,Z7089,Z2876,Z2876⟩⟩,⟨⟨Z614,Z4926,Z614,Z614⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5732,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2287 112),Z6597,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7258 u105 105),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3506,Z7453,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5172,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5922,Z1749,Z1749⟩,⟨(R u112 Z2481 112),Z6869,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u5 Z315 5),Z3764,(R Z7734 u105 105),(R u5 Z315 5)⟩,⟨(R Z1119 u21 21),Z5338,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6140,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7003,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z503,Z4752,Z503,Z503⟩,⟨(R u89 Z1338 89),Z5562,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2067 112),Z6348,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7138 u105 105),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z650,Z4992,Z650,Z650⟩,⟨(R u32 Z1534 32),Z5759,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,(R Z6636 u105 105),Z2337,Z2337⟩,⟨Z3235,Z7298,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z185,Z3614,Z7478,Z185⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5198,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5994,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2555 113),Z6903,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3826,Z7775,(R Z352 u69 69)⟩,⟨Z1148,Z5373,Z1148,Z1148⟩,⟨Z1956,Z6194,Z1956,Z1956⟩,⟨Z2787,Z7038,Z2787,Z2787⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4790,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u123 Z1395 123),Z5621,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u122 Z2182 122),Z6412,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7174,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z689,Z5059,Z689,Z689⟩,⟨(R u32 Z1577 32),Z5788,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),Z6726,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z7323,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3418,Z7383,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z740,Z5103,Z740,Z740⟩,⟨(R u32 Z1636 32),Z5833,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),Z6785,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u5 Z256 5),Z3658,Z7538,(R u5 Z256 5)⟩,⟨Z1015,Z5264,Z1015,Z1015⟩,⟨Z1834,Z6046,Z1834,Z1834⟩,⟨(R (R Z2650 u50 50) u51 51),Z6937,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z3877,Z404,Z404⟩,⟨(R u32 Z1218 32),Z5410,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2006,(R Z6266 u105 105),Z2006,Z2006⟩,⟨(R Z2836 u117 117),Z7072,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z565,Z4889,Z565,Z565⟩,⟨(R u96 Z1452 96),Z5701,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z6552,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,Z7209,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,(R Z7416 u105 105),(R u65 Z125 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5144,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z5865,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),(R Z6841 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3716,Z7601,(R Z296 u69 69)⟩,⟨Z1039,Z5305,Z1039,Z1039⟩,⟨Z1868,Z6104,Z1868,Z1868⟩,⟨Z2677,Z6963,Z2677,Z2677⟩⟩,⟨⟨Z486,Z4676,Z486,Z486⟩,⟨(R u89 Z1292 89),Z5508,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2038 48),Z6314,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2890,Z7098,Z2890,Z2890⟩⟩,⟨⟨(R u5 Z620 5),Z4940,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5741,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2308,(R Z6602 u105 105),Z2308,Z2308⟩,⟨(R Z3180 u58 58),Z7266,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨Z172,Z3533,Z7457,Z172⟩,⟨Z922,Z5178,Z922,Z922⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R u112 Z2485 112),Z6885,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z332,Z3800,Z7742,Z332⟩,⟨(R u85 Z1124 85),Z5353,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1931,Z6148,Z1931,Z1931⟩,⟨Z2774,(R Z7009 u105 105),Z2774,Z2774⟩⟩,⟨⟨Z507,Z4763,Z507,Z507⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5573,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u112 Z2074 112),Z6368,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2998 122),Z7146,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z660,Z5014,Z660,Z660⟩,⟨(R u96 Z1548 96),Z5766,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2344 u105 105),Z6656,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3264,Z7302,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z189,Z3618,Z7492,Z189⟩,⟨Z969,Z5211,Z969,Z969⟩,⟨Z1798,(R Z6002 u105 105),Z1798,Z1798⟩,⟨(R u113 Z2602 113),Z6911,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z3830,Z7782,Z357⟩,⟨(R u85 Z1175 85),Z5377,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1960,Z6210,Z1960,Z1960⟩,⟨Z2807,Z7045,Z2807,Z2807⟩⟩,⟨⟨Z543,Z4812,Z543,Z543⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5643,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2193,(R Z6422 u105 105),Z2193,Z2193⟩,⟨(R (R Z3073 u58 58) u59 59),Z7182,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z695,Z5063,Z695,Z695⟩,⟨(R u32 Z1581 32),Z5806,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),Z6747,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,Z7328,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3430,Z7398,(R u65 Z65 65)⟩,⟨Z745,Z5116,Z745,Z745⟩,⟨(R u96 Z1644 96),Z5839,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),Z6789,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z263,Z3672,Z7545,Z263⟩,⟨Z1022,Z5269,Z1022,Z1022⟩,⟨Z1845,Z6064,Z1845,Z1845⟩,⟨Z2663,Z6942,Z2663,Z2663⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z3881,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u96 Z1232 96),Z5414,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z6274,Z2016,Z2016⟩,⟨Z2841,Z7076,Z2841,Z2841⟩⟩,⟨⟨Z590,Z4903,Z590,Z590⟩,⟨Z1466,Z5707,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z6570,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3124 57),Z7218,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,Z7422,(R u65 Z129 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5148,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5869,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2473 112),Z6848,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z300,Z3733,Z7611,Z300⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5318,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1873,Z6112,Z1873,Z1873⟩,⟨Z2734,Z6992,Z2734,Z2734⟩⟩,⟨⟨Z492,Z4734,Z492,Z492⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5543,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),(R Z6324 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2984 122),Z7128,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u5 Z627 5),Z4944,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1520 32),Z5745,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,Z6610,Z2313,Z2313⟩,⟨(R u122 Z3189 122),(R Z7273 u105 105),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨Z176,Z3569,Z7463,Z176⟩,⟨(R Z932 u81 81),Z5185,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1761,Z5964,Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z6892,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z343,Z3816,(R Z7749 u105 105),Z343⟩,⟨(R u85 Z1128 85),Z5360,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1943,Z6156,Z1943,Z1943⟩,⟨Z2778,(R Z7016 u105 105),Z2778,Z2778⟩⟩,⟨⟨Z511,Z4774,Z511,Z511⟩,⟨(R u122 Z1353 122),Z5582,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6376 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u123 Z3034 123),(R Z7153 u105 105),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R Z669 u69 69),Z5037,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1558 96),Z5775,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z6676,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7311,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z193,Z3633,Z7500,Z193⟩,⟨(R Z984 u81 81),Z5230,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1812,Z6012,Z1812,Z1812⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6917,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z372,Z3859,(R Z7797 u105 105),Z372⟩,⟨(R u85 Z1186 85),Z5388,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1974,Z6230,Z1974,Z1974⟩,⟨(R (R Z2813 u51 51) u53 53),Z7052,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z547,Z4839,Z547,Z547⟩,⟨(R u32 Z1420 32),Z5658,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2212 u59 59),Z6432,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3078 u58 58),Z7189,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z714,Z5067,Z714,Z714⟩,⟨(R u96 Z1601 96),Z5812,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R Z6757 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3351,Z7361,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3439,(R Z7404 u105 105),(R u65 Z69 65)⟩,⟨Z761,Z5128,Z761,Z761⟩,⟨(R u96 Z1649 96),Z5852,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z6798,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z287,Z3697,Z7552,Z287⟩,⟨Z1029,Z5287,Z1029,Z1029⟩,⟨Z1852,(R Z6076 u105 105),Z1852,Z1852⟩,⟨Z2669,Z6950,Z2669,Z2669⟩⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,⟨(R u96 Z1241 96),Z5453,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z6290,Z2021,Z2021⟩,⟨Z2865,Z7085,Z2865,Z2865⟩⟩,⟨⟨Z605,Z4911,Z605,Z605⟩,⟨(R (R Z1492 u21 21) u25 25),Z5720,(R (R Z1492 u21 21) u25 25),(R (R Z1492 u21 21) u25 25)⟩,⟨(R u112 Z2280 112),Z6578,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7249,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z158,Z3500,Z7447,Z158⟩,⟨Z883,Z5156,Z883,Z883⟩,⟨(R (R Z1734 u2 2) u33 33),Z5874,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2477 112),Z6857,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z308,Z3760,Z7618,Z308⟩,⟨Z1095,Z5334,Z1095,Z1095⟩,⟨(R (R Z1892 u33 33) u53 53),Z6132,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2754,Z6996,Z2754,Z2754⟩⟩,⟨⟨Z499,Z4745,Z499,Z499⟩,⟨(R Z1333 u58 58),Z5555,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2058 112),Z6332,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2989 122),Z7132,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z634,Z4948,Z634,Z634⟩,⟨(R u32 Z1530 32),Z5749,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,Z6627,Z2329,Z2329⟩,⟨Z3208,Z7289,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z181,Z3589,(R Z7469 u105 105),Z181⟩,⟨Z941,Z5192,Z941,Z941⟩,⟨Z1770,Z5974,Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z6897,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3821,Z7762,(R Z347 u69 69)⟩,⟨Z1133,Z5369,Z1133,Z1133⟩,⟨Z1951,Z6174,Z1951,Z1951⟩,⟨(R Z2782 u117 117),Z7026,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z522,Z4780,Z522,Z522⟩,⟨(R (R Z1383 u25 25) u59 59),Z5586,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R Z2159 u58 58),Z6386,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u123 Z3044 123),Z7162,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z677,Z5055,Z677,Z677⟩,⟨(R u32 Z1573 32),Z5784,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z6715,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7315,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3641,Z7525,(R u5 (R u1 Z205 1) 5)⟩,⟨Z989,Z5247,Z989,Z989⟩,⟨Z1817,Z6028,Z1817,Z1817⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6924,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z378,Z3863,Z7803,Z378⟩,⟨(R u85 Z1190 85),Z5394,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1990,Z6240,Z1990,Z1990⟩,⟨Z2822,Z7060,Z2822,Z2822⟩⟩,⟨⟨Z555,Z4859,Z555,Z555⟩,⟨(R u32 Z1431 32),Z5679,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2232 123),Z6534,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u122 Z3093 122),(R Z7195 u105 105),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z721,Z5071,Z721,Z721⟩,⟨(R u96 Z1606 96),Z5816,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z6770,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3359,Z7366,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z7376,(R u65 Z25 65)⟩,⟨Z737,Z5087,Z737,Z737⟩,⟨(R u32 Z1629 32),Z5830,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),Z6779,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u5 Z249 5),Z3649,(R Z7532 u105 105),(R u5 Z249 5)⟩,⟨Z1001,Z5261,Z1001,Z1001⟩,⟨Z1824,Z6040,Z1824,Z1824⟩,⟨Z2647,Z6932,Z2647,Z2647⟩⟩,⟨⟨Z385,Z3874,Z7836,Z385⟩,⟨(R u32 Z1210 32),Z5406,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1997,Z6260,Z1997,Z1997⟩,⟨Z2833,Z7067,Z2833,Z2833⟩⟩,⟨⟨Z562,Z4867,Z562,Z562⟩,⟨(R u96 Z1446 96),Z5697,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z6546,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,Z7205,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,Z7413,(R u65 Z116 65)⟩,⟨Z774,Z5141,Z774,Z774⟩,⟨(R u96 Z1654 96),Z5862,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),(R Z6811 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z293,Z3710,(R Z7590 u105 105),Z293⟩,⟨Z1036,Z5299,Z1036,Z1036⟩,⟨Z1865,Z6098,Z1865,Z1865⟩,⟨Z2674,Z6958,Z2674,Z2674⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4536,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1281 89),Z5480,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2028,Z6300,Z2028,Z2028⟩,⟨Z2879,Z7091,Z2879,Z2879⟩⟩,⟨⟨Z616,Z4927,Z616,Z616⟩,⟨(R u89 Z1505 89),Z5733,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2295,Z6598,Z2295,Z2295⟩,⟨Z3158,Z7259,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3512,(R Z7454 u105 105),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5173,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1750,Z5930,Z1750,Z1750⟩,⟨(R u112 Z2482 112),Z6873,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u5 Z316 5),Z3793,Z7735,(R u5 Z316 5)⟩,⟨(R Z1120 u21 21),Z5339,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6142 u105 105),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2771,Z7004,Z2771,Z2771⟩⟩,⟨⟨Z504,Z4757,Z504,Z504⟩,⟨(R u89 Z1339 89),Z5563,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2070 112),Z6350,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7139,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z651,Z5001,Z651,Z651⟩,⟨(R u32 Z1535 32),Z5760,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2341,(R Z6640 u105 105),Z2341,Z2341⟩,⟨(R u123 Z3248 123),Z7299,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩⟩,⟨⟨⟨Z186,Z3615,Z7482,Z186⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5201,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5996,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6904,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z353,Z3827,(R Z7776 u105 105),Z353⟩,⟨Z1155,Z5374,Z1155,Z1155⟩,⟨Z1957,Z6198,Z1957,Z1957⟩,⟨Z2795,Z7039,Z2795,Z2795⟩⟩,⟨⟨Z539,Z4792,Z539,Z539⟩,⟨(R u89 Z1397 89),Z5624,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2184 u105 105),Z6414,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7175,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z692,Z5060,Z692,Z692⟩,⟨(R u32 Z1578 32),Z5794,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),Z6730,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,Z7324,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3420,Z7387,(R u65 Z62 65)⟩,⟨Z741,Z5105,Z741,Z741⟩,⟨(R u32 Z1638 32),Z5834,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2410 48),(R Z6786 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u5 Z257 5),Z3661,(R Z7539 u105 105),(R u5 Z257 5)⟩,⟨Z1016,Z5265,Z1016,Z1016⟩,⟨Z1839,Z6048,Z1839,Z1839⟩,⟨(R (R Z2651 u50 50) u51 51),Z6938,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z405,Z3878,Z405,Z405⟩,⟨(R u32 Z1219 32),Z5411,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,(R Z6267 u105 105),Z2007,Z2007⟩,⟨(R Z2837 u117 117),Z7073,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z567,Z4900,Z567,Z567⟩,⟨(R u96 Z1456 96),Z5702,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),Z6554,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3117 57),Z7210,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7417,(R u65 Z126 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5145,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5866,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z6842,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3719,Z7604,(R Z297 u69 69)⟩,⟨Z1040,Z5306,Z1040,Z1040⟩,⟨Z1869,Z6106,Z1869,Z1869⟩,⟨Z2678,(R Z6964 u105 105),Z2678,Z2678⟩⟩,⟨⟨Z488,Z4720,Z488,Z488⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5511,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2039 48),Z6318,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2891,Z7099,Z2891,Z2891⟩⟩,⟨⟨Z621,Z4941,Z621,Z621⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5742,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2310,(R Z6604 u105 105),Z2310,Z2310⟩,⟨(R Z3181 u58 58),Z7267,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨Z173,Z3534,Z7460,Z173⟩,⟨Z923,Z5179,Z923,Z923⟩,⟨Z1757,Z5958,Z1757,Z1757⟩,⟨(R u112 Z2487 112),Z6886,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z333,Z3810,Z7743,Z333⟩,⟨(R u85 Z1125 85),Z5357,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1934,Z6150,Z1934,Z1934⟩,⟨Z2775,Z7010,Z2775,Z2775⟩⟩,⟨⟨Z508,Z4767,Z508,Z508⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5574,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u112 Z2076 112),Z6370,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3030 123),Z7147,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R Z665 u69 69),Z5015,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1549 96),Z5767,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2345,Z6660,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7303,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z190,Z3619,Z7493,Z190⟩,⟨Z972,Z5217,Z972,Z972⟩,⟨Z1800,(R Z6004 u105 105),Z1800,Z1800⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6912,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z359,Z3831,Z7786,Z359⟩,⟨(R u85 Z1177 85),Z5378,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1969,Z6212,Z1969,Z1969⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7046 u105 105),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z544,Z4816,Z544,Z544⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5648,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2200,(R Z6424 u105 105),Z2200,Z2200⟩,⟨(R (R Z3074 u58 58) u59 59),Z7183,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z697,Z5064,Z697,Z697⟩,⟨(R u32 Z1582 32),Z5807,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),Z6749,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,Z7331,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3433,Z7401,(R u65 Z66 65)⟩,⟨Z747,Z5117,Z747,Z747⟩,⟨(R u96 Z1645 96),Z5843,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),Z6792,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z267,Z3675,(R Z7546 u105 105),Z267⟩,⟨Z1023,Z5272,Z1023,Z1023⟩,⟨Z1846,Z6066,Z1846,Z1846⟩,⟨Z2664,Z6945,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z443 65),Z3882,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1235 96),Z5415,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2017,Z6276,Z2017,Z2017⟩,⟨Z2843,Z7078,Z2843,Z2843⟩⟩,⟨⟨Z591,Z4904,Z591,Z591⟩,⟨Z1476,Z5712,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6572,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,Z7219,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z7444,(R u65 Z130 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5150,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z5870,Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R Z6849 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u5 Z302 5),Z3756,(R Z7612 u105 105),(R u5 Z302 5)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5330,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u5 Z1875 5),Z6114,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2748,Z6993,Z2748,Z2748⟩⟩,⟨⟨Z495,Z4740,Z495,Z495⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5547,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u48 Z2047 48),Z6326,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2985 122),Z7129,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z628,Z4945,Z628,Z628⟩,⟨(R u32 Z1521 32),Z5746,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z6616,Z2314,Z2314⟩,⟨(R u122 Z3190 122),(R Z7274 u105 105),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨Z177,Z3572,Z7464,Z177⟩,⟨(R Z933 u81 81),Z5186,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1762,Z5966,Z1762,Z1762⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z6893,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z344,Z3817,(R Z7750 u105 105),Z344⟩,⟨(R u85 Z1129 85),Z5362,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1946,Z6166,Z1946,Z1946⟩,⟨Z2779,(R Z7017 u105 105),Z2779,Z2779⟩⟩,⟨⟨Z512,Z4776,Z512,Z512⟩,⟨Z1360,Z5583,Z1360,Z1360⟩,⟨Z2136,Z6378,Z2136,Z2136⟩,⟨(R u123 Z3035 123),(R Z7154 u105 105),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z670 u69 69),Z5038,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1559 96),Z5777,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z6686,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7312,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3635,Z7522,(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z985 u81 81),Z5236,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1813,Z6014,Z1813,Z1813⟩,⟨(R u113 Z2613 113),Z6918,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z374,Z3860,(R Z7798 u105 105),Z374⟩,⟨(R u85 Z1187 85),Z5389,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1976,Z6234,Z1976,Z1976⟩,⟨Z2818,Z7053,Z2818,Z2818⟩⟩,⟨⟨Z548,Z4848,Z548,Z548⟩,⟨(R u32 Z1425 32),Z5668,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 Z2223 123),Z6436,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7192,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z718,Z5068,Z718,Z718⟩,⟨(R u96 Z1602 96),Z5813,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),Z6763,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3352,Z7362,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3451,Z7405,(R u65 Z70 65)⟩,⟨Z768,Z5133,Z768,Z768⟩,⟨(R u96 Z1650 96),Z5855,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z6799 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z288,Z3699,Z7556,Z288⟩,⟨Z1030,Z5292,Z1030,Z1030⟩,⟨Z1853,Z6078,Z1853,Z1853⟩,⟨Z2670,Z6951,Z2670,Z2670⟩⟩,⟨⟨Z471,Z4172,Z471,Z471⟩,⟨(R u96 Z1242 96),Z5459,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2022,Z6292,Z2022,Z2022⟩,⟨Z2866,Z7086,Z2866,Z2866⟩⟩,⟨⟨Z611,Z4915,Z611,Z611⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5723,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2281 112),Z6580,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7250 u105 105),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z159,Z3501,Z7448,Z159⟩,⟨Z894,Z5160,Z894,Z894⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5875,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z6862,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z309,Z3761,Z7622,Z309⟩,⟨Z1112,Z5335,Z1112,Z1112⟩,⟨Z1899,Z6134,Z1899,Z1899⟩,⟨(R (R Z2755 u50 50) u53 53),Z7000,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z500,Z4746,Z500,Z500⟩,⟨(R u89 Z1335 89),Z5557,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2061 112),Z6334,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2990 122),Z7133,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R u5 Z638 5),Z4956,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1531 32),Z5750,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2330,Z6628,Z2330,Z2330⟩,⟨Z3211,Z7293,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z182,Z3591,(R Z7470 u105 105),Z182⟩,⟨(R (R Z957 u3 3) u17 17),Z5194,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5978,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2552 113),Z6900,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3823,Z7765,(R Z348 u69 69)⟩,⟨Z1138,Z5370,Z1138,Z1138⟩,⟨Z1953,Z6178,Z1953,Z1953⟩,⟨(R Z2783 u117 117),Z7030,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z531,Z4785,Z531,Z531⟩,⟨(R u89 Z1388 89),Z5597,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2162 u58 58),Z6398,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 Z3045 123),Z7166,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z678,Z5056,Z678,Z678⟩,⟨(R u32 Z1574 32),Z5785,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),Z6722,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,Z7316,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3642,Z7526,(R u5 (R u1 Z207 1) 5)⟩,⟨Z992,Z5248,Z992,Z992⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R Z6925 u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z379,Z3864,Z7807,Z379⟩,⟨Z1193,Z5395,Z1193,Z1193⟩,⟨Z1991,Z6242,Z1991,Z1991⟩,⟨Z2823,(R Z7061 u105 105),Z2823,Z2823⟩⟩,⟨⟨Z558,Z4861,Z558,Z558⟩,⟨(R u32 Z1432 32),Z5686,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2233,Z6536,Z2233,Z2233⟩,⟨(R u122 Z3094 122),Z7196,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z723,Z5072,Z723,Z723⟩,⟨(R u96 Z1607 96),Z5823,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z6771,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3361,Z7369,Z3361,Z3361⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36615 ok36615)
