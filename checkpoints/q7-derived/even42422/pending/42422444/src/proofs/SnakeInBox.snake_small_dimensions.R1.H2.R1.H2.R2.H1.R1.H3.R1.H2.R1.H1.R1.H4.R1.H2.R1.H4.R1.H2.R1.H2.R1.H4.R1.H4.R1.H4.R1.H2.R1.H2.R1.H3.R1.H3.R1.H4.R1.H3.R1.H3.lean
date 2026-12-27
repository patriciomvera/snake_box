import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s26727 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3260777) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 6641584554839210524696) (lf 101716168335497) (lf 101716168335497)) (node (lf 972891882211819716) (lf 1098966828892192776) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16980517037) (lf 7305649328194964455450) (lf 16980517037) (lf 16980517037))) (node (node (lf 1206988891270283277) (lf 963859940656201752) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288719401) (lf 8043555121041219354652) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 765703198936973345) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672231) (lf 909818389160411174) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 417819) (lf 918833290969448500) (lf 417819) (lf 417819)) (node (lf 12416639129) (lf 7600869298665473605672) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 7453124191697502322696) (lf 8120901717) (lf 8120901717)) (lf 3514795)) (node (node (lf 10478164998020239958028) (lf 6198817656675055681552) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516129) (lf 7600977388355065577518) (lf 516129) (lf 516129)) (node (lf 14967070879) (lf 7231889365801174908940) (lf 14967070879) (lf 14967070879)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3211639) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 9371720692151699734552) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813212455051) (lf 1107974028415385612) (lf 113813212455051) (lf 113813212455051)) (node (lf 16174932143) (lf 882790193923768346) (lf 16174932143) (lf 16174932143))) (node (node (lf 6346382602072256233604) (lf 1116982328255512604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686377) (lf 9371927859933582409756) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 93469293297706) (lf 16174948553) (lf 16174948553)) (node (lf 8121131065) (lf 1098971775351799850) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429659271) (lf 1144016570873266234) (lf 14429659271) (lf 14429659271)) (node (lf 12685107355) (lf 8043699242826365239336) (lf 12685107355) (lf 12685107355)) (node (lf 12765570287955624935450) (lf 7305649318299359805448) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3375377)) (node (node (lf 8191210140627843104910) (lf 7527046280379342618640) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 7822347327737772490804) (lf 1548449) (lf 1548449)) (node (lf 729121) (lf 9076897039547911536652) (lf 729121) (lf 729121)) (lf 3227973))) (node (node (node (lf 1188972293469110281) (lf 3359103) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 95119232770189) (lf 7600878297068635340824) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980293) (lf 738678859909857306) (lf 13758980293) (lf 13758980293)) (node (lf 7986913395) (lf 747687701452734500) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938927759) (lf 1144003926154002462) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136882) (lf 9371783745845017919518) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1777877) (lf 108862456250418) (lf 1777877) (lf 1777877)) (node (lf 16913219770) (lf 1107994367903711282) (lf 16913219770) (lf 16913219770))) (node (node (lf 14563877001) (lf 1135020366734786638) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 7527082324569524437036) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 7453367386077380771848) (lf 8389369947) (lf 8389369947)) (lf 3440927)) (node (node (lf 160532187643941) (lf 7600977371862391160848) (lf 160532187643941) (lf 160532187643941)) (node (lf 1026937276964864197) (lf 7822338331533634011208) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9445732885817342951584) (lf 9002749776382260445198) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391821))) (node (node (node (lf 9597722763) (lf 927831143100301328) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 9371900836136794882072) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 1107974029354909722) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641074869) (lf 7453367401470543560740) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849072140) (lf 783720904101576748) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292327) (lf 9298140884738121613342) (lf 12819292327) (lf 12819292327)) (node (lf 1777879) (lf 1107994370789785670) (lf 1777879) (lf 1777879)) (lf 2089183)) (node (node (lf 120407194837147) (lf 5756068777307456864272) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 8043708252224643252268) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 693631311784656908) (lf 14832738461) (lf 14832738461)) (lf 3424553)) (node (node (lf 100617059377319) (lf 8855139800492854706200) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865442438) (lf 725164211529007112) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781959) (lf 909805195020877838) (lf 16577781959) (lf 16577781959)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 828759099802173604) (lf 7600815246673852039192) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 972891882211819656) (lf 738678858970333196) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15369609389) (lf 6272640667264605274138) (lf 15369609389) (lf 15369609389))) (node (node (lf 86321394720907) (lf 734173611149213724) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703085) (lf 7379508363183486566428) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 141298384650278) (lf 7583965261) (lf 7583965261)) (node (lf 140204310323415) (lf 7453367402570055188518) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14295441541) (lf 1116991674574110772) (lf 14295441541) (lf 14295441541)) (node (lf 16711622837) (lf 7822239234749645635624) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 6125012661583527231496) (lf 8120901657) (lf 8120901657)) (lf 3227913)) (node (node (lf 121506572230797) (lf 6862900443329807499280) (lf 121506572230797) (lf 121506572230797)) (node (lf 466977) (lf 8855364992568851546158) (lf 466977) (lf 466977)) (node (lf 17114587343) (lf 9076563773175485513740) (lf 17114587343) (lf 17114587343)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 837764100167843978) (lf 7379481339386699038744) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119860459298954) (lf 747675606019481614) (lf 119860459298954) (lf 119860459298954)) (node (lf 17114456239) (lf 1107970178647736346) (lf 17114456239) (lf 17114456239))) (node (node (lf 7527046286980775231620) (lf 810737553727979550) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 6862963501421172195358) (lf 3959857203) (lf 3959857203)) (node (lf 14698602709) (lf 1157532867782803498) (lf 14698602709) (lf 14698602709)) (node (lf 1153058410315284696) (lf 9002893906963499352106) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 100066162573446) (lf 981894680869027912) (lf 100066162573446) (lf 100066162573446)) (node (lf 12550758555) (lf 7896161319033439420456) (lf 12550758555) (lf 12550758555)) (node (lf 14967070923) (lf 7231871349203642138632) (lf 14967070923) (lf 14967070923)) (lf 3375385)) (node (node (lf 270361) (lf 7527055287578597376016) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 9371909858729212428340) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 693632411296284686) (lf 1827033) (lf 1827033)) (lf 3162439))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611234445) (lf 7527172385566955733016) (lf 11611234445) (lf 11611234445)) (node (lf 13758980237) (lf 765696601867165722) (lf 13758980237) (lf 13758980237)) (node (lf 66528306159669) (lf 9076545771971115532324) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 113811198697611) (lf 819747502097350696) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685058213) (lf 9150485867354883948574) (lf 12685058213) (lf 12685058213)) (node (lf 16443416773) (lf 141300800766002) (lf 16443416773) (lf 16443416773)) (node (lf 14020102025498824769596) (lf 9002902928456405270596) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 2080612379) (lf 981902377450422358) (lf 2080612379) (lf 2080612379)) (node (lf 12685058205) (lf 6863008545114027376684) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 9002902895471056437256) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 125906229502117) (lf 9298086833846011674640) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839556) (lf 9298122893429356281928) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876131) (lf 7231871352502177021966) (lf 1876131) (lf 1876131)) (lf 3359055))) (node (node (node (lf 10403045515) (lf 1080953530431176720) (lf 10403045515) (lf 10403045515)) (node (lf 11879702699) (lf 6420178592157042720796) (lf 11879702699) (lf 11879702699)) (node (lf 14027448463) (lf 765702099425329185) (lf 14027448463) (lf 14027448463)) (node (lf 1117027413064843444) (lf 9002902910864219226148) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 114908697059469) (lf 963864889196724268) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655861) (lf 7600833269868454576168) (lf 3825655861) (lf 3825655861)) (node (lf 1827031) (lf 5682227753418909384712) (lf 1827031) (lf 1827031)) (lf 1056889)) (node (node (lf 102815008776331) (lf 6641512492847125954576) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341855) (lf 9371909854331165917228) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 6125057699778824273932) (lf 6376087631) (lf 6376087631)) (lf 3244331)) (node (node (lf 8486322024707295297670) (lf 6641539518842936737816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 747672307484598280) (lf 5436416071) (lf 5436416071)) (node (lf 8121098281) (lf 7453367389375915655182) (lf 8121098281) (lf 8121098281)) (lf 3473761)))) (node (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 828759099802157192) (lf 6420241640352802766872) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 58829174317131) (lf 765700456734605324) (lf 58829174317131) (lf 58829174317131)) (node (lf 131956697825452) (lf 7453232287984164061210) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 112710479093899) (lf 819744752848519196) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 7527172387765978988572) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 891803990382395425) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371723958) (lf 9002902911963730853926) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14295670917) (lf 963870386754863158) (lf 14295670917) (lf 14295670917)) (node (lf 9150418326558640242840) (lf 7600959370658021179432) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384921) (lf 7305604282303086018568) (lf 14564384921) (lf 14564384921)) (lf 3195149)) (node (node (lf 10551960966121102983182) (lf 7822131135164449013776) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 96718788214909369626001440) (lf 7600896326860307644468) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 1098955282677383180) (lf 778329) (lf 778329)) (lf 3408193))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 9371729699350954491928) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688581) (lf 88520215904270) (lf 51132458688581) (lf 51132458688581)) (node (lf 139654084542638) (lf 9076680874462378754074) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 43432789811215) (lf 918823944785068062) (lf 43432789811215) (lf 43432789811215)) (node (lf 7717969971) (lf 7379508364282998194206) (lf 7717969971) (lf 7717969971)) (node (lf 1786070) (lf 909820588183601185) (lf 1786070) (lf 1786070)) (node (lf 1153058410180837560) (lf 9076689890457726533674) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117659959279750) (lf 1144024267454660680) (lf 117659959279750) (lf 117659959279750)) (node (lf 4094124077) (lf 9298239969427482083368) (lf 4094124077) (lf 4094124077)) (node (lf 14967070875) (lf 7231889363602151653384) (lf 14967070875) (lf 14967070875)) (lf 3490073)) (node (node (lf 1319065) (lf 6863008529720864587792) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9371900852629469298742) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 9002704740385986658318) (lf 1810649) (lf 1810649)) (lf 3293511))) (node (node (node (lf 110511187435657) (lf 756694357259911184) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611185293) (lf 9371846792941266337816) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 1157532866709061658) (lf 14832738445) (lf 14832738445)) (node (lf 68727329169461) (lf 7453250307880231714852) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 927833893154439208) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520925860) (lf 8855364983772758523934) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443482325) (lf 891820487016497220) (lf 16443482325) (lf 16443482325)) (node (lf 16980549821) (lf 9076897070334237114436) (lf 16980549821) (lf 16980549821))) (node (node (lf 6107144219) (lf 1144031964036055126) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 7527172396562072010796) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 6051171644292049518604) (lf 14832853205) (lf 14832853205)) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 6346382606463792283672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1468220762757857351) (lf 9298122900026426048596) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1876165) (lf 9076545759876487626766) (lf 1876165) (lf 1876165)) (lf 3539279))) (node (node (node (lf 13624369291) (lf 756694357796782104) (lf 13624369291) (lf 13624369291)) (node (lf 11745452199) (lf 7600770212876601507868) (lf 11745452199) (lf 11745452199)) (node (lf 13893197967) (lf 882795691481792545) (lf 13893197967) (lf 13893197967)) (node (lf 66528440377399) (lf 765703199473877030) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 97316510998665) (lf 918829992434565166) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639465) (lf 7379481348182792060968) (lf 3825639465) (lf 3825639465)) (node (lf 16577716439) (lf 7305541231908302716936) (lf 16577716439) (lf 16577716439)) (lf 2105593)) (node (node (lf 981871590655615114) (lf 7895891089861657165840) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325179) (lf 7822230230848925761582) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 6272640659568023879692) (lf 8523604055) (lf 8523604055)) (lf 3391789)) (node (node (lf 3288670247) (lf 7895918115857467949080) (lf 3288670247) (lf 3288670247)) (node (lf 4899512329) (lf 88519813251080) (lf 4899512329) (lf 4899512329)) (node (lf 197920146980904) (lf 9002902898769591320590) (lf 197920146980904) (lf 197920146980904)) (lf 3162467)))) (node (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 1342104577880981547) (lf 7527046284777389129752) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486246156383649867) (lf 891801246301208588) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16175128783) (lf 7231889373497756303386) (lf 16175128783) (lf 16175128783))) (node (node (lf 95118293082253) (lf 927831143905607708) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 9298122869240100470812) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 1157536166049300518) (lf 14027448465) (lf 14027448465)) (node (lf 8121147509) (lf 9076897053841562697766) (lf 8121147509) (lf 8121147509))) (node (node (lf 116560313385092) (lf 1144014371850010678) (lf 116560313385092) (lf 116560313385092)) (node (lf 11584834534455804051482) (lf 9371846801737359360040) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885001) (lf 6125057697579801018376) (lf 16711885001) (lf 16711885001)) (lf 3162383)) (node (node (lf 10671579279) (lf 7379454313390888255504) (lf 10671579279) (lf 10671579279)) (node (lf 1564833) (lf 9150485879449511854132) (lf 1564833) (lf 1564833)) (node (lf 1056861) (lf 9002893890470824935436) (lf 1056861) (lf 1056861)) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 7822230218754297856024) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 909815644944941070) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974481) (lf 9002920919765170602010) (lf 1974481) (lf 1974481))) (node (node (lf 1216014783430656015) (lf 981874339568369694) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 31339638579237) (lf 7600878300367170224158) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287651155116117) (lf 1107978974740693025) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 17114554555) (lf 1098986069003108402) (lf 17114554555) (lf 17114554555))) (node (node (lf 10330573028833030774792) (lf 1135019267223158860) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094009373) (lf 7527055302971760164908) (lf 4094009373) (lf 4094009373)) (node (lf 14698504347) (lf 909801896485994504) (lf 14698504347) (lf 14698504347)) (lf 3473693)) (node (node (lf 1400995) (lf 7600959357463881646096) (lf 1400995) (lf 1400995)) (node (lf 178125984563269) (lf 9150566947541339553850) (lf 178125984563269) (lf 178125984563269)) (node (lf 1777873) (lf 738668407570071566) (lf 1777873) (lf 1777873)) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 819744752043212816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189349415) (lf 7822347312344609701912) (lf 26941189349415) (lf 26941189349415)) (node (lf 43435743043599) (lf 1157533966220705818) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781667380) (lf 909817289648783396) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1187857) (lf 1080956280485314600) (lf 1187857) (lf 1187857)) (node (lf 65425170161715) (lf 8043735266125826129950) (lf 65425170161715) (lf 65425170161715)) (node (lf 1540295950055702615) (lf 1107993268392067105) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 2089087) (lf 9076897073632771997770) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 1117024659922944112) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 7600977387255553949740) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 9076437672385918910476) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 1324087980348211239) (lf 7526974227183351070744) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1035945575865450695) (lf 88521021857818) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15369543845) (lf 7453250295785603809294) (lf 15369543845) (lf 15369543845)) (lf 3359063))) (node (node (node (lf 24740957921293) (lf 819744752580083736) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745419407) (lf 9371657643955939688476) (lf 11745419407) (lf 11745419407)) (node (lf 14966972559) (lf 891802890870751265) (lf 14966972559) (lf 14966972559)) (node (lf 69826975031351) (lf 9002776811174164250662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674566190327676371080) (lf 1116988376039227438) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 7895990182247599030312) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 6272532570977943535624) (lf 5973401673) (lf 5973401673)) (lf 3318163)) (node (node (lf 1286173) (lf 6862891436130552741904) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 7600959373956556062766) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 7453232280287582666764) (lf 8523603999) (lf 8523603999)) (lf 3162419)) (node (node (lf 97318121824421) (lf 9297870665461944008728) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 891801246032773128) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980517093) (lf 6125057707475405668378) (lf 16980517093) (lf 16980517093)) (lf 3309923))))) (node (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 97318121808009) (lf 6715371531134182948888) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 725157614727577612) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16174915757) (lf 7453223280784909303834) (lf 16174915757) (lf 16174915757))) (node (node (lf 1207006483456327693) (lf 1080953530968047640) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7583703087) (lf 7379481341585722294300) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 765703206922960934) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672215) (lf 1098969576328544294) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12147990681) (lf 927840490224205876) (lf 12147990681) (lf 12147990681)) (node (lf 16711622839) (lf 7822230227550390878248) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 9002650693891923230728) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 10537361549) (lf 6346391609265000529936) (lf 10537361549) (lf 10537361549)) (node (lf 1056831) (lf 7822338317239982850094) (lf 1056831) (lf 1056831)) (node (lf 14967038159) (lf 7305676342096147333132) (lf 14967038159) (lf 14967038159)) (lf 3424565))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 6641611576436974796824) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410282221707) (lf 725164211931660302) (lf 120410282221707) (lf 120410282221707)) (node (lf 17114652879) (lf 891797393312727066) (lf 17114652879) (lf 17114652879))) (node (node (lf 7526974222789667537028) (lf 1144003926019784732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 7379454321087469649950) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 882798990016725025) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445950812216) (lf 1107978974740758570) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905049) (lf 918844286085726280) (lf 14429905049) (lf 14429905049)) (node (lf 105015911211163) (lf 9371864816135868874792) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853195) (lf 7453223270889304653832) (lf 14832853195) (lf 14832853195)) (lf 3440913)) (node (node (lf 1318945) (lf 7600833256674315042832) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 8043708256622689763380) (lf 2105533) (lf 2105533)) (node (lf 663585) (lf 6051225688587089690638) (lf 663585) (lf 663585)) (lf 3260741))) (node (node (node (lf 1188989885655154697) (lf 3383707) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11611234469) (lf 7822239225953552613400) (lf 11611234469) (lf 11611234469)) (node (lf 112713566560397) (lf 1157515274522755098) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679219) (lf 7231871364596804927524) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124972175) (lf 774711505823563816) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966136868) (lf 7527172388865490616350) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804037) (lf 141300532297778) (lf 14832804037) (lf 14832804037)) (node (lf 17047437498) (lf 1098989367538040882) (lf 17047437498) (lf 17047437498))) (node (node (lf 14564139161) (lf 1144027565989544014) (lf 14564139161) (lf 14564139161)) (node (lf 12685107357) (lf 7600869300864496861228) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 9002893888271801679880) (lf 6241869853) (lf 6241869853)) (lf 3473695)) (node (node (lf 160532187676709) (lf 9150503874056812068880) (lf 160532187676709) (lf 160532187676709)) (node (lf 954875284611965060) (lf 9371864833728054919240) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 942187) (lf 9076536752677232869390) (lf 942187) (lf 942187)) (lf 3440973))) (node (node (node (lf 10403029131) (lf 954852740864573456) (lf 10403029131) (lf 10403029131)) (node (lf 11142112670088899674126) (lf 9298122867041077215256) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14027448523) (lf 1157560354500165658) (lf 14027448523) (lf 14027448523)) (node (lf 139104664330421) (lf 9002893903664964468772) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072136) (lf 819749701120606252) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577388711) (lf 9371927861033094037534) (lf 16577388711) (lf 16577388711)) (node (lf 14564384967) (lf 1157559258209747018) (lf 14564384967) (lf 14564384967)) (lf 2089151)) (node (node (lf 102814874558603) (lf 5829855753602429288464) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 9371873825534146887724) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 7231817308207136849932) (lf 16980353181) (lf 16980353181)) (lf 3457321)) (node (node (lf 127005875364007) (lf 6198817661073102192664) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1157509775756574728) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1098956382189010958) (lf 16577781927) (lf 16577781927)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 792726454291169416) (lf 7822176175558769311768) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 972891882211803272) (lf 1157515273583230988) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16980222125) (lf 747682203894595610) (lf 16980222125) (lf 16980222125))) (node (node (lf 95117487743115) (lf 756694358065217564) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288670225) (lf 9150404801462079504412) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 882796790993436705) (lf 5436448785) (lf 5436448785)) (node (lf 140204310192311) (lf 9002893904764476096550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295670937) (lf 1144013272338382900) (lf 14295670937) (lf 14295670937)) (node (lf 12416524441) (lf 9371765736944066543656) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 6272586614173472079880) (lf 14564384981) (lf 14564384981)) (lf 3293449)) (node (node (lf 14832345229) (lf 7379409277394614468624) (lf 14832345229) (lf 14832345229)) (node (lf 1056825) (lf 9298086850338686091310) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 882782497342373900) (lf 14966972575) (lf 14966972575)) (lf 3506491))) (node (node (node (lf 1171591) (lf 3449251) (lf 1171591) (lf 1171591)) (node (lf 837765199679471754) (lf 7527055291976643887128) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119860593516682) (lf 747686058359308302) (lf 119860593516682) (lf 119860593516682)) (node (lf 139654084739278) (lf 7305793443383040573466) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 7527046286980976582788) (lf 819744752982736926) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 63225878454323) (lf 8043555122140730982430) (lf 63225878454323) (lf 63225878454323)) (node (lf 14631485652) (lf 891806189405683745) (lf 14631485652) (lf 14631485652)) (node (lf 1153058410315284664) (lf 9076680883258471776298) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117658348617862) (lf 1080973872671359048) (lf 117658348617862) (lf 117658348617862)) (node (lf 855787295844155546) (lf 8043735271623384268840) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1827035) (lf 7305658325498614562824) (lf 1827035) (lf 1827035)) (lf 3408153)) (node (node (lf 270353) (lf 7600842263873569800208) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 9150666023434607001652) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 7231817309306648477710) (lf 1827025) (lf 1827025)) (lf 3211591))) (node (node (node (lf 110510650499207) (lf 734170311808974864) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686309) (lf 7600959361861928157208) (lf 11879686309) (lf 11879686309)) (node (lf 14027432133) (lf 765700457674129434) (lf 14027432133) (lf 14027432133)) (node (lf 64329148440629) (lf 765702099962249252) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 113811198697607) (lf 837761900606865448) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702859460773) (lf 7600977379558972555294) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745093) (lf 134151224066098) (lf 1745093) (lf 1745093)) (node (lf 1711438235534327868) (lf 9076689904751377694788) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 32437673631771) (lf 1080981569252753494) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 9150404810258172526636) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 9076689871766028861448) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 9298122862643030704144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 9298239987019668127816) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 7305658328797149446158) (lf 1892515) (lf 1892515)) (lf 3408207))) (node (node (node (lf 11476787339) (lf 1116982327450206224) (lf 11476787339) (lf 11476787339)) (node (lf 11879702695) (lf 6641539521041959993372) (lf 11879702695) (lf 11879702695)) (node (lf 122609439695047) (lf 765702107411333156) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135041811574325428) (lf 9076689887159191650340) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 97316511015049) (lf 1116987276527599660) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655849) (lf 7822194198753371848744) (lf 3825655849) (lf 3825655849)) (node (lf 16577650887) (lf 6051162634893771505672) (lf 16577650887) (lf 16577650887)) (lf 1056881)) (node (node (lf 120407194820747) (lf 6862873421732043227152) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325111) (lf 7379508373079091216430) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 6272631652368769122316) (lf 8523604059) (lf 8523604059)) (lf 3309867)) (node (node (lf 1384489) (lf 6862900447727854010392) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1157516372826439688) (lf 5973286983) (lf 5973286983)) (node (lf 7583899689) (lf 9002893891570336563214) (lf 7583899689) (lf 7583899689)) (lf 3490145)))) (node (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 6641602569237720039448) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 88520081686540) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554572898476) (lf 9002758790178584969242) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 112711552835723) (lf 837759151358033948) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 7896107269240841109532) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 891803996489564198) (lf 14027448525) (lf 14027448525)) (node (lf 1117028512710705334) (lf 9076689888258703278118) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 98966516727940) (lf 1080963977066709046) (lf 98966516727940) (lf 98966516727940)) (node (lf 1531963) (lf 7822320299542938452008) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 7453178234893030866952) (lf 14564368585) (lf 14564368585)) (lf 3244301)) (node (node (lf 10551960982613844549658) (lf 8043492064049366286352) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564861) (lf 7527172400960118521908) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 1107962482066341900) (lf 778321) (lf 778321)) (lf 3440961))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 11068316686594672508964) (lf 7379508360984463310872) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 42336231399437) (lf 882794047180668942) (lf 42336231399437) (lf 42336231399437)) (node (lf 139653413453998) (lf 7453376403172240179226) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 43433863553039) (lf 927831144039825438) (lf 43433863553039) (lf 43433863553039)) (node (lf 7718002739) (lf 8043591150937750011934) (lf 7718002739) (lf 7718002739)) (node (lf 1744981) (lf 909820594022334506) (lf 1744981) (lf 1744981)) (node (lf 17114833115) (lf 9076897056040585953322) (lf 17114833115) (lf 17114833115))) (node (node (lf 1253401) (lf 954875282128011340) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9298275998224501112872) (lf 4094124061) (lf 4094124061)) (node (lf 1794251) (lf 7305676339897124077576) (lf 1794251) (lf 1794251)) (lf 3522841)) (node (node (lf 1319057) (lf 7379517363785671557136) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 9150566945342316298294) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 9076491716680959082510) (lf 1810641) (lf 1810641)) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 774708755769425936) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 7600977376260437671960) (lf 12684992653) (lf 12684992653)) (node (lf 8117504253868195217548) (lf 891797393312587802) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13724936103172250681428) (lf 9076563786369625047076) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7600842271574581174410) (lf 954855490918711336) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499191) (lf 9150512888952648220702) (lf 1499191) (lf 1499191)) (node (lf 16443416773) (lf 1157533969039278148) (lf 16443416773) (lf 16443416773)) (node (lf 2072765) (lf 9002920943954426413126) (lf 2072765) (lf 2072765))) (node (node (lf 50031738724379) (lf 1080983768276009050) (lf 50031738724379) (lf 50031738724379)) (node (lf 9298010295745849426076) (lf 7600959372857044434988) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853197) (lf 6124958620587021942796) (lf 14832853197) (lf 14832853197)) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 6420169582758764707864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 179225630408775) (lf 9371909876321398472788) (lf 179225630408775) (lf 179225630408775)) (node (lf 1876133) (lf 765690005334343694) (lf 1876133) (lf 1876133)) (lf 3391829))) (node (node (node (lf 13624500363) (lf 774708756306296856) (lf 13624500363) (lf 13624500363)) (node (lf 12819226795) (lf 8043492070646436053020) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 882795697723179044) (lf 14966972615) (lf 14966972615)) (node (lf 69827109511255) (lf 7231889380094826070054) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697043081) (lf 927837191689322542) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639449) (lf 7527055300772736909352) (lf 3825639449) (lf 3825639449)) (node (lf 16577650887) (lf 5682236760618164142088) (lf 16577650887) (lf 16577650887)) (lf 2105585)) (node (node (lf 981886983952629915) (lf 5829873768000938803216) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 9371756733043346669614) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 747674507313201164) (lf 6376054815) (lf 6376054815)) (lf 3457325)) (node (node (lf 2751782921) (lf 8043492068447412797464) (lf 2751782921) (lf 2751782921)) (node (lf 99135164195684672269221896) (lf 141296371384328) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 197919609782312) (lf 9076689875064563744782) (lf 197919609782312) (lf 197919609782312)) (lf 3195235)))) (node (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966160048171) (lf 7600833261072361553944) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1486246157188956235) (lf 909804095509110796) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16175128751) (lf 7305676349792728727578) (lf 16175128751) (lf 16175128751))) (node (node (lf 112710479126669) (lf 954852741669879836) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 8855419025868775440412) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1098969579348983846) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393817) (lf 882798990016790570) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 116560313417860) (lf 918836589504331834) (lf 116560313417860) (lf 116560313417860)) (node (lf 11584834534455803985946) (lf 7600977385056530694184) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564270233) (lf 6272631650169745866760) (lf 14564270233) (lf 14564270233)) (lf 3211535)) (node (node (lf 12819095707) (lf 8043537100045640073232) (lf 12819095707) (lf 12819095707)) (node (lf 2105535) (lf 9371846808334429126708) (lf 2105535) (lf 2105535)) (node (lf 761889) (lf 7453376395475658784780) (lf 761889) (lf 761889)) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 9371756720948718764056) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432139) (lf 1098966829294845966) (lf 14027432139) (lf 14027432139)) (node (lf 1974449) (lf 9076707896060143026202) (lf 1974449) (lf 1974449))) (node (node (lf 1216014783430770703) (lf 1080953531370700830) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 64324987412517) (lf 8043600158137004769310) (lf 64324987412517) (lf 64324987412517)) (node (lf 1531287651155091524) (lf 1107978977626996778) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 17047716058) (lf 1107993268392067122) (lf 17047716058) (lf 17047716058))) (node (node (lf 1253513) (lf 1144026466477916236) (lf 1253513) (lf 1253513)) (node (lf 8389107757) (lf 7600842279266732589100) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1098953083654127624) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 1351717) (lf 7822320286348798918672) (lf 1351717) (lf 1351717)) (node (lf 178126521434181) (lf 9298140900131284402234) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777825) (lf 7231862345302922264590) (lf 1777825) (lf 1777825)) (lf 3244363))) (node (node (node (lf 7379454317793297612932) (lf 837759150552727568) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 7896134288639582126104) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104534031) (lf 909811792090505242) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104933028053) (lf 1098968476816916516) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9346855575561) (lf 1116985077504344104) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 8043744273325080887326) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856315822150) (lf 1107993271278157892) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 1720445434923302974)) (node (node (lf 6107389979) (lf 1135039058432458864) (lf 6107389979) (lf 6107389979)) (node (lf 4228341791) (lf 9150503889449974857772) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 6051225687487578062860) (lf 16980353237) (lf 16980353237)) (lf 3260711)) (node (node (lf 161631296618535) (lf 7600761203478323494936) (lf 161631296618535) (lf 161631296618535)) (node (lf 963883583378350214) (lf 93469293944874) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2023655) (lf 9002776797980024717326) (lf 2023655) (lf 2023655)) (lf 3424599))) (node (node (node (lf 42333143965709) (lf 837759151089598488) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 7379454319987958022172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 891802896977936420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13798732086666477846614) (lf 9076563787469136674854) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 7674638256168252850316) (lf 1144009973803499566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 9371729708147047514152) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 639585917232857096) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 10478020867438799962124) (lf 7379400270195359711248) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325167) (lf 7822320302841473335342) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 9002758782482003574796) (lf 14967070935) (lf 14967070935)) (lf 3195187)) (node (node (lf 101716168335525) (lf 9371657641756916432920) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 1157533965012746248) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175112397) (lf 6272631660065350516762) (lf 16175112397) (lf 16175112397)) (lf 3342691))))) (node (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 7379454317788934766616) (lf 101716168319113) (lf 101716168319113)) (node (lf 936859236700815496) (lf 693631310643806220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980418765) (lf 9002749782979330211866) (lf 16980418765) (lf 16980418765))) (node (node (lf 1207006484530069517) (lf 1116982327987077144) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288703017) (lf 7600842270470639566876) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 1157518573862993958) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 1107976775717503014) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14295474329) (lf 963869287243235380) (lf 14295474329) (lf 14295474329)) (node (lf 12416622761) (lf 7896017203845363302440) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 9076437670186895654920) (lf 8120901705) (lf 8120901705)) (lf 3178761)) (node (node (lf 12684861595) (lf 6641539514444890226704) (lf 12684861595) (lf 12684861595)) (node (lf 499745) (lf 7822347324439237607470) (lf 499745) (lf 499745)) (node (lf 17114587351) (lf 7453250294686092181516) (lf 17114587351) (lf 17114587351)) (lf 3473717))) (node (node (node (lf 1122439) (lf 3277175) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 6715398552731947221016) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119860593524939) (lf 738668406630522894) (lf 119860593524939) (lf 119860593524939)) (node (lf 17114652847) (lf 909811792090644506) (lf 17114652847) (lf 17114652847))) (node (node (lf 7527046280383705464964) (lf 756694358199435294) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32439284441139) (lf 8043537107742221467678) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 882798996258062378) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554777) (lf 7305793452179133595690) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429708423) (lf 927851485340483656) (lf 14429708423) (lf 14429708423)) (node (lf 12819325099) (lf 7896134297435675148328) (lf 12819325099) (lf 12819325099)) (node (lf 1810651) (lf 6272640657369000624136) (lf 1810651) (lf 1810651)) (lf 3457297)) (node (node (lf 270367) (lf 8043555114444149587984) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 9371873829932193398836) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 6125012664882062114830) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293509))) (node (node (node (lf 1188989886728896521) (lf 3441023) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 103915460059277) (lf 9371765728147973521432) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832738507) (lf 747686059164614682) (lf 14832738507) (lf 14832738507)) (node (lf 7986896947) (lf 7305658340891777351716) (lf 7986896947) (lf 7986896947))) (node (node (lf 113811198713999) (lf 783718705078321192) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622757) (lf 7600959365160463040542) (lf 12416622757) (lf 12416622757)) (node (lf 16443482325) (lf 111055640870945) (lf 16443482325) (lf 16443482325)) (node (lf 2072701) (lf 1107996566926999602) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 963886879429279828) (lf 12416393353) (lf 12416393353)) (node (lf 16980091067) (lf 7822230229749414133804) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 9076680864566774104072) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 99517413531813) (lf 8043708236831480463376) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 9371873840927309676616) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 23757471850) (lf 6272640660667535507470) (lf 23757471850) (lf 23757471850)) (lf 3457357))) (node (node (node (lf 11476770955) (lf 963859940119330832) (lf 11476770955) (lf 11476770955)) (node (lf 11142112670088899641358) (lf 9371909843336049639448) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448519) (lf 747687700647411745) (lf 14027448519) (lf 14027448519)) (node (lf 1135043461982748884) (lf 9076680879959936892964) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 82209907429036952849055752) (lf 900814494413422636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107989974287311014) (lf 7379472340983537303592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577667287) (lf 1157560357721391178) (lf 16577667287) (lf 16577667287)) (lf 1056895)) (node (node (lf 120407060603019) (lf 6346364587667236257808) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228243487) (lf 9371900847131911159852) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 7305604284502109274124) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 8486285992611741450374) (lf 6346391613663047041048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 738665108095639560) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 1107963581577969678) (lf 15503777959) (lf 15503777959)) (lf 3408225)))) (node (node (node (node (lf 89069703970948) (lf 3441009) (lf 89069703970948) (lf 89069703970948)) (node (lf 828755251310133384) (lf 7895963151853741735960) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663051) (lf 747686058225090572) (lf 1663051) (lf 1663051)) (node (lf 138554573095116) (lf 7231871359099246788634) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 112709673787531) (lf 774708756574732316) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703081) (lf 8043618171436002656284) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 882796797234806822) (lf 7583965257) (lf 7583965257)) (node (lf 135805189939383) (lf 9076680881059448520742) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14295474309) (lf 837769597188259894) (lf 14295474309) (lf 14295474309)) (node (lf 16711622825) (lf 7379535391378320605224) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 693629112761401352) (lf 14564384969) (lf 14564384969)) (lf 3326217)) (node (node (lf 8117414157133615939724) (lf 7526983229984559317008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401441) (lf 8043735274921919152174) (lf 401441) (lf 401441)) (node (lf 17114587295) (lf 891789696731332620) (lf 17114587295) (lf 17114587295)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 7600842268271616311320) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 765690004797399054) (lf 1679437) (lf 1679437)) (node (lf 139654084739246) (lf 7453367395972985421850) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1171471) (lf 837759151492251678) (lf 1171471) (lf 1171471)) (node (lf 7717953587) (lf 7379481342685233922078) (lf 7717953587) (lf 7717953587)) (node (lf 1753300) (lf 891806195512819754) (lf 1753300) (lf 1753300)) (node (lf 9445854497302812229816) (lf 7453376411968333201450) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117659959279768) (lf 1117002669690388552) (lf 117659959279768) (lf 117659959279768)) (node (lf 1548349) (lf 9371900844932887904296) (lf 1548349) (lf 1548349)) (node (lf 14967070875) (lf 7453232278088559411208) (lf 14967070875) (lf 14967070875)) (lf 3424537)) (node (node (lf 1319071) (lf 8043564121643404345360) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 9371846809433940754486) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 7305604285601620901902) (lf 2105567) (lf 2105567)) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 734172510832263184) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686285) (lf 7822320290746845429784) (lf 11879686285) (lf 11879686285)) (node (lf 14027432077) (lf 88521021210650) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867061) (lf 7231889378995314442276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6420178585566483398790) (lf 900812295390167080) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443220149) (lf 8043699237328807100446) (lf 16443220149) (lf 16443220149)) (node (lf 2007253) (lf 891820483057057825) (lf 2007253) (lf 2007253)) (node (lf 14020102025498824769596) (lf 9002920942854914785348) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 50029859676187) (lf 1117010366271782998) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 7527109346167288709164) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 9002920909869565952008) (lf 6241755165) (lf 6241755165)) (lf 3227941)) (node (node (lf 8412526040113757855906) (lf 5829873772398985314328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 47834058006599) (lf 8855419052257054507084) (lf 47834058006599) (lf 47834058006599)) (node (lf 15436906658) (lf 7453232281387094294542) (lf 15436906658) (lf 15436906658)) (lf 3457359))) (node (node (node (lf 13624270987) (lf 734172511369134104) (lf 13624270987) (lf 13624270987)) (node (lf 11879702671) (lf 6862900449926877265948) (lf 11879702671) (lf 11879702671)) (node (lf 13893198023) (lf 90163309215777) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 9002920925262728740900) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 837765199141748782) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 7895981175048344272936) (lf 3825655833) (lf 3825655833)) (node (lf 1761479) (lf 6124949611188743929864) (lf 1761479) (lf 1761479)) (lf 2105599)) (node (node (lf 120409073901723) (lf 7379382255796850196496) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 7527082325669036064814) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 738667308058443788) (lf 6376087583) (lf 6376087583)) (lf 3326251)) (node (node (lf 22542605918217) (lf 7379409281792660979736) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528713) (lf 765686706262515720) (lf 4899528713) (lf 4899528713)) (node (lf 8120770601) (lf 9076680867865308987406) (lf 8120770601) (lf 8120770601)) (lf 3514795)))) (node (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 6862963498122637312024) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979639883) (lf 882794047046451212) (lf 58829979639883) (lf 58829979639883)) (node (lf 138553767592108) (lf 9076545766473557393434) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 95117487743109) (lf 900809546141335580) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702673) (lf 8043699236229295472668) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 891803994342080550) (lf 14027448521) (lf 14027448521)) (node (lf 1144050110474928310) (lf 9002920926362240368678) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 116558702772356) (lf 1116992774085738550) (lf 116558702772356) (lf 116558702772356)) (node (lf 34638576050203) (lf 8043681228427855724584) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 9002704737087451774984) (lf 16711885013) (lf 16711885013)) (lf 3293453)) (node (node (lf 86441664369572614550798350) (lf 9297870661063897497616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564857) (lf 7600959377255090946100) (lf 1564857) (lf 1564857)) (node (lf 778273) (lf 7305793435686459179020) (lf 778273) (lf 778273)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 11068316686594672508940) (lf 7527082313574408159256) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12249052440094493458444) (lf 1157532865903755278) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974385) (lf 9002902905366661087258) (lf 1974385) (lf 1974385))) (node (node (lf 43433863667727) (lf 954852741804097566) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289920815357227335731) (lf 7379517371482252951582) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 64327403610181) (lf 1157536166317735978) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114833083) (lf 891820483057057842) (lf 17114833083) (lf 17114833083))) (node (node (lf 1261038684137005064) (lf 1080976071694614604) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 4094074925) (lf 6641611587432091074604) (lf 4094074925) (lf 4094074925)) (node (lf 14698504347) (lf 882780298319118344) (lf 14698504347) (lf 14698504347)) (lf 3375389)) (node (node (lf 1351843) (lf 9150404794865009737744) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 8043699252721969889338) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 6125057700878335901710) (lf 2105565) (lf 2105565)) (lf 3457353))) (node (node (node (lf 6198790635083801870468) (lf 783715955024183312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6936768500368374268044) (lf 7896125281440327368728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 891801247240732698) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681396) (lf 882795691481907236) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7600842271574581174406) (lf 963862690173468712) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65424767508519) (lf 9298086841542593069086) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 909834887673495620) (lf 1761367) (lf 1761367)) (node (lf 16980549853) (lf 9076707920249398837318) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959676955) (lf 1135026963804553306) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 7822320301741961707564) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 639588116256112652) (lf 16980353243) (lf 16980353243)) (lf 3162407)) (node (node (lf 1368103) (lf 6862891440528599253016) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 9298276037806919712880) (lf 179226167279687) (lf 179226167279687)) (node (lf 16443547845) (lf 7231889366900686536718) (lf 16443547845) (lf 16443547845)) (lf 3424597))) (node (node (node (lf 7453250302387237781643) (lf 783715955561054232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 9150296715071022415900) (lf 11745452175) (lf 11745452175)) (node (lf 122609439662223) (lf 882795695575695396) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528440148023) (lf 7305676356389798494246) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114910844559497) (lf 963865988708352046) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639541) (lf 7600842277067709333544) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 6051171642093026263048) (lf 1777753) (lf 1777753)) (lf 3219847)) (node (node (lf 981886983818403978) (lf 6420169578360718196752) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292319) (lf 7822257252446690033710) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 7231871351402665394188) (lf 8523604047) (lf 8523604047)) (lf 3506477)) (node (node (lf 2751766537) (lf 8855148807692109463576) (lf 2751766537) (lf 2751766537)) (node (lf 114912455614661) (lf 882794046778015752) (lf 114912455614661) (lf 114912455614661)) (node (lf 197920146653224) (lf 9002920913168100835342) (lf 197920146653224) (lf 197920146653224)) (lf 3228003)))) (node (node (node (node (lf 1351813) (lf 3342709) (lf 1351813) (lf 1351813)) (node (lf 1342130966965354539) (lf 7822194189957278826520) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246157188972619) (lf 909815644810723340) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 17114734799) (lf 9002776804577094483994) (lf 17114734799) (lf 17114734799))) (node (node (lf 112711552835717) (lf 963859940924637212) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 9150566931048665137180) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 1157559255793827878) (lf 16174948557) (lf 16174948557)) (node (lf 8121147481) (lf 891806189405749290) (lf 8121147481) (lf 8121147481))) (node (node (lf 12282224793) (lf 963872585778118714) (lf 12282224793) (lf 12282224793)) (node (lf 103916399583387) (lf 7822338313941447966760) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 738665109035188232) (lf 16711884953) (lf 16711884953)) (lf 3244303)) (node (node (lf 14966579355) (lf 6420241635954756255760) (lf 14966579355) (lf 14966579355)) (node (lf 1548473) (lf 7600977391653600460852) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 9002902897670079692812) (lf 729169) (lf 729169)) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686315) (lf 7379517368183718068248) (lf 11879686315) (lf 11879686315)) (node (lf 114912724082829) (lf 1107974028549603342) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 9076897047244492931098) (lf 16174948529) (lf 16174948529))) (node (node (lf 87420906365067) (lf 1116982328389730334) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 9150404802561591132190) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262711230532) (lf 107762944606258) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 17047716026) (lf 909835981346619442) (lf 17047716026) (lf 17047716026))) (node (node (lf 1515673) (lf 963883580894396494) (lf 1515673) (lf 1515673)) (node (lf 8389107741) (lf 7822203208151649861676) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1107960283043086344) (lf 6241869909) (lf 6241869909)) (lf 3359007)) (node (node (lf 29140078370853) (lf 9150485859658302554128) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521466949) (lf 9371927876426256826426) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105553) (lf 7305649321597894688782) (lf 2105553) (lf 2105553)) (lf 3293515))) (node (node (node (lf 7379454317793767399558) (lf 900809545336029200) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 9371873814539030609944) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423588720623630) (lf 909815645750247450) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104933028021) (lf 1107975676205875236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361898509) (lf 1134999476013858856) (lf 44531361898509) (lf 44531361898509)) (node (lf 65425170161703) (lf 8855419026968287068190) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384967) (lf 909835981346619425) (lf 14564384967) (lf 14564384967)) (lf 14093889002893308837950)) (node (node (lf 87421711769739) (lf 1144050655733727352) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341883) (lf 9371864818334892130348) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 6125012663782550487052) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 161631833489447) (lf 7895909108658213191704) (lf 161631833489447) (lf 161631833489447)) (node (lf 1035941177416278150) (lf 725156514947497992) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892551) (lf 882783596854001678) (lf 1892551) (lf 1892551)) (lf 3359067))) (node (node (node (lf 42334217707533) (lf 900809545872900120) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 8043537106642709839900) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 909817295487451172) (lf 1712209) (lf 1712209)) (node (lf 13798732086666477846582) (lf 882796790993535014) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 7674638256168252850312) (lf 837768497676632116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 7379508369780556333096) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 7231763262812585050120) (lf 5973401625) (lf 5973401625)) (lf 3449251)) (node (node (lf 10478164998020239958042) (lf 7600761199080276983824) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325151) (lf 9150485876150976970798) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 9076545758776975998988) (lf 14967070927) (lf 14967070927)) (lf 3277107)) (node (node (lf 92919941079177) (lf 6346436649659320827928) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 909815644542287880) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175112365) (lf 738675004639838234) (lf 16175112365) (lf 16175112365)) (lf 3178857))))) (node (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 6789194545579406164104) (lf 7527028270378879615000) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 972888033719779464) (lf 725164211797442572) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980418733) (lf 9076536759274302636058) (lf 16980418733) (lf 16980418733))) (node (node (lf 1207006484530167821) (lf 1144003925751349272) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288702993) (lf 7822203199355556839452) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 91270270042150) (lf 5436448841) (lf 5436448841)) (node (lf 136905775308983) (lf 7305793449980110340134) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147957893) (lf 981883685752750132) (lf 12147957893) (lf 12147957893)) (node (lf 12416622745) (lf 7527091329569755938856) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 6051225685288554807304) (lf 5973286937) (lf 5973286937)) (lf 3211529)) (node (node (lf 103914386186381) (lf 6715326490739862650896) (lf 103914386186381) (lf 103914386186381)) (node (lf 466993) (lf 8043708253324154880046) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 9002776796880513089548) (lf 14967038111) (lf 14967038111)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3309943) (lf 11208302727) (lf 11208302727)) (node (lf 783720904639398026) (lf 6862972505321892069400) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263389532298) (lf 738678859104550926) (lf 113263389532298) (lf 113263389532298)) (node (lf 15503843503) (lf 1098962979258777626) (lf 15503843503) (lf 15503843503))) (node (node (lf 7527046286980976582794) (lf 783715955963707422) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 6715389548831227346974) (lf 3691421747) (lf 3691421747)) (node (lf 8855378520966094717072) (lf 882798994110578730) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641107641) (lf 7453367404769078444074) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429905055) (lf 963880282359513160) (lf 14429905055) (lf 14429905055)) (node (lf 12819325083) (lf 9371873823335123632168) (lf 12819325083) (lf 12819325083)) (node (lf 14832853147) (lf 747672308289945608) (lf 14832853147) (lf 14832853147)) (lf 3490065)) (node (node (lf 270365) (lf 7379481334988652527632) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 9371900851529957670964) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 6272586617472006963214) (lf 1827037) (lf 1827037)) (lf 3342661))) (node (node (node (lf 1188989886728962057) (lf 3506559) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12684992683) (lf 7379535382582227583000) (lf 12684992683) (lf 12684992683)) (node (lf 121509793849485) (lf 1157516374034399258) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 7453232293481722200100) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 810740302842593320) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 8043681222930297585694) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810645) (lf 111061479538738) (lf 1810645) (lf 1810645)) (node (lf 1711438235534524508) (lf 7453376426261984362564) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 1269787) (lf 1135023665269669972) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9371756731943835041836) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 7453376393276635529224) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 125905424130181) (lf 9150512881256066826256) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276696404100) (lf 9371900862525073948744) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892581) (lf 747675606824828942) (lf 1892581) (lf 1892581)) (lf 3490125))) (node (node (node (lf 13624254603) (lf 981874338628845584) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 6346391615862070296604) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858267791) (lf 747687708901818404) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135043461982617780) (lf 7453376408669798318116) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 79724190736521) (lf 918828892922937388) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 7527046293573482151976) (lf 1515577) (lf 1515577)) (node (lf 16577716439) (lf 1108019659557224564) (lf 16577716439) (lf 16577716439)) (lf 1056893)) (node (node (lf 120409073885339) (lf 6420151563962208682000) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 9298122878036193493036) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 9002704739286475030540) (lf 6376087639) (lf 6376087639)) (lf 3195179)) (node (node (lf 8486322021408760414342) (lf 6420178589958019465240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 1157515273314795528) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098313) (lf 7305793436785970806798) (lf 8121098313) (lf 8121098313)) (lf 3440993)))) (node (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802173576) (lf 9371702677753190219800) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 50033081294923) (lf 765688905285771276) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573095084) (lf 7305658335394219212826) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 95118293049483) (lf 783715955829489692) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703057) (lf 9371783744745506291740) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1157532867514368038) (lf 5436416017) (lf 5436416017)) (node (lf 1144050661371723990) (lf 7453376409769309945894) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14295670941) (lf 954863187500105782) (lf 14295670941) (lf 14295670941)) (node (lf 16711622809) (lf 7527172394363048755240) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 7231817306008113594376) (lf 16711885015) (lf 16711885015)) (lf 3178765)) (node (node (lf 1302559) (lf 7600770206279531741200) (lf 1302559) (lf 1302559)) (node (lf 1056817) (lf 9371900848231422787630) (lf 1056817) (lf 1056817)) (node (lf 778333) (lf 909804095509250060) (lf 778333) (lf 778333)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 7822203197156533583896) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 765700456868823054) (lf 44535388921925) (lf 44535388921925)) (node (lf 131956832059566) (lf 9002893898167406329882) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 25840603766799) (lf 900809546275553310) (lf 25840603766799) (lf 25840603766799)) (node (lf 3959873587) (lf 8043564129339985739806) (lf 3959873587) (lf 3959873587)) (node (lf 1786068) (lf 1157533967294447658) (lf 1786068) (lf 1786068)) (node (lf 1153058410315055288) (lf 9002902914162754109482) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117659959230598) (lf 1135017068199903304) (lf 117659959230598) (lf 117659959230598)) (node (lf 4094124085) (lf 9371909852132142661672) (lf 4094124085) (lf 4094124085)) (node (lf 14967070923) (lf 765686706799460360) (lf 14967070923) (lf 14967070923)) (lf 3473689)) (node (node (lf 1319069) (lf 7379508356586416799760) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 9150512902146787754038) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 7453178238191565750286) (lf 1826977) (lf 1826977)) (lf 3260743))) (node (node (node (lf 110510650499205) (lf 734173610343907344) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992677) (lf 8043681219631762702360) (lf 12684992677) (lf 12684992677)) (node (lf 13758931085) (lf 882794047985975322) (lf 13758931085) (lf 13758931085)) (node (lf 66528305913909) (lf 7305676355290286866468) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600770206283894702214) (lf 918826693899681832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443154597) (lf 8043708244528061857822) (lf 16443154597) (lf 16443154597)) (node (lf 16443449557) (lf 891820489163980868) (lf 16443449557) (lf 16443449557)) (node (lf 2072821) (lf 9076707919149887209540) (lf 2072821) (lf 2072821))) (node (node (lf 3959660571) (lf 1135024764781297750) (lf 3959660571) (lf 3959660571)) (node (lf 16980091053) (lf 7600896322462261133356) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 5682236762817187397644) (lf 8389369885) (lf 8389369885)) (lf 3260709)) (node (node (lf 8412490009117514285188) (lf 6198808653873847435288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1468220762757857351) (lf 9371900865823608832078) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2007269) (lf 9002758783581515202574) (lf 2007269) (lf 2007269)) (lf 3490127))) (node (node (node (lf 11476885643) (lf 734173610880778264) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 7379409283991684235292) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966972619) (lf 90170758414372) (lf 14966972619) (lf 14966972619)) (node (lf 66528440377431) (lf 9076707901557701165092) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 114910844559503) (lf 900815593925050414) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120639543) (lf 6715398561528040243240) (lf 8120639543) (lf 8120639543)) (node (lf 2023639) (lf 630578717978099720) (lf 2023639) (lf 2023639)) (lf 2105597)) (node (node (lf 837756402579759242) (lf 7822104113566684741648) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 7600869301964008489006) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 7305649320498383061004) (lf 6376054863) (lf 6376054863)) (lf 3375405)) (node (node (lf 2751782949) (lf 7600770210677578252312) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 765700456466169864) (lf 5973286981) (lf 5973286981)) (node (lf 197920146980936) (lf 7453376396575170412558) (lf 197920146980936) (lf 197920146980936)) (lf 3539297)))) (node (node (node (node (lf 1155205) (lf 3195253) (lf 1155205) (lf 1155205)) (node (lf 58827026571307) (lf 7379472332187444281368) (lf 58827026571307) (lf 58827026571307)) (node (lf 1486237360290627659) (lf 1157532865769537548) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17114734823) (lf 765696602404110362) (lf 17114734823) (lf 17114734823))) (node (node (lf 112709673787525) (lf 918823944650850332) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686383) (lf 9150503880653881835548) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 909818394999078950) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 9076707902657212792870) (lf 2039929) (lf 2039929))) (node (node (lf 116560313417880) (lf 1135007172595253302) (lf 116560313417880) (lf 116560313417880)) (node (lf 32439015923739) (lf 9150485872852442087464) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368537) (lf 9076491713382424199176) (lf 14564368537) (lf 14564368537)) (lf 3326221)) (node (node (lf 10551960982613844549646) (lf 6420223621556246741008) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564849) (lf 7822320306140008218676) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 7453367388276404027404) (lf 761945) (lf 761945)) (lf 3506497))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672459788) (lf 7600869289869380583448) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493409292) (lf 891801246435426318) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1657395039200477232) (lf 9076689881661633511450) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1216014782356914191) (lf 963859941058854942) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1482805) (lf 7527091324072197799966) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 1098971775351734305) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980336827) (lf 909834881834975282) (lf 16980336827) (lf 16980336827))) (node (node (lf 1261056277933719577) (lf 1117004868713644108) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094074909) (lf 7379481350381815316524) (lf 4094074909) (lf 4094074909)) (node (lf 1794203) (lf 891787497708077064) (lf 1794203) (lf 1794203)) (lf 3391773)) (node (node (lf 1368227) (lf 7527172381168909221904) (lf 1368227) (lf 1368227)) (node (lf 1459212463857270853) (lf 9371900854828492554298) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810593) (lf 6272631653468280750094) (lf 1810593) (lf 1810593)) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 810737552788455440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 9371864807339775852568) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 891797397272313882) (lf 52232104534087) (lf 52232104534087)) (node (lf 13724918087124272185396) (lf 891802890870865956) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7600842271574514024582) (lf 981877088682983464) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638307680295) (lf 7896161313535881281566) (lf 34638307680295) (lf 34638307680295)) (node (lf 1540282755513507910) (lf 1157536168062566468) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 16980549821) (lf 9076897071433748742214) (lf 16980549821) (lf 16980549821))) (node (node (lf 6107160603) (lf 1144034163059310682) (lf 6107160603) (lf 6107160603)) (node (lf 4228341815) (lf 9371846803936382615596) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 7305550241306580729868) (lf 14832853149) (lf 14832853149)) (lf 3211559)) (node (node (lf 30239724216359) (lf 7379400274593406222360) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167328839) (lf 88520082333708) (lf 179226167328839) (lf 179226167328839)) (node (lf 16443547813) (lf 7305676343195658960910) (lf 16443547813) (lf 16443547813)) (lf 3539285))) (node (node (node (lf 1155085) (lf 810737553325326360) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9297870667660967264284) (lf 12819226791) (lf 12819226791)) (node (lf 13893165199) (lf 1157532867380150308) (lf 13893165199) (lf 13893165199)) (node (lf 65428660084791) (lf 7453250308979743342630) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6493974569610265067656) (lf 1080959579020197934) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825541145) (lf 7822203205952626606120) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 6124958618387998687240) (lf 5973401685) (lf 5973401685)) (lf 3252619)) (node (node (lf 981886983952621706) (lf 6715317483540607893520) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325175) (lf 7527172397661583638574) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 7305658327697637818380) (lf 6375989279) (lf 6375989279)) (lf 3359023)) (node (node (lf 89462576903014139050622984) (lf 9150296712871999160344) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119310502125765) (lf 1157532865501102088) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 9076897040647423164430) (lf 7181262891) (lf 7181262891)) (lf 3260771)))) (node (node (node (node (lf 1613957) (lf 3162487) (lf 1613957) (lf 1613957)) (node (lf 1342130966965370923) (lf 7895981166252251250712) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120410416455883) (lf 909804099200434188) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734767) (lf 9076563780872066908186) (lf 17114734767) (lf 17114734767))) (node (node (lf 112711552966797) (lf 981874339434151964) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653521) (lf 9298140883638609985564) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 93461844148257) (lf 14027432081) (lf 14027432081)) (node (lf 8121147449) (lf 909820588183666730) (lf 8121147449) (lf 8121147449))) (node (node (lf 14429708441) (lf 1116994973108994106) (lf 14429708441) (lf 14429708441)) (node (lf 12685107371) (lf 7896125290236420390952) (lf 12685107371) (lf 12685107371)) (node (lf 1794139) (lf 7231862342004387381256) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 12819095695) (lf 7379472327789397770256) (lf 12819095695) (lf 12819095695)) (node (lf 1548465) (lf 9371864822732938641460) (lf 1548465) (lf 1548465)) (node (lf 1056857) (lf 9076689873965052117004) (lf 1056857) (lf 1056857)) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059301) (lf 7527091320773662916632) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 738675003700289562) (lf 121509793849541) (lf 121509793849541)) (node (lf 16174948529) (lf 6272640672762163413028) (lf 16174948529) (lf 16174948529))) (node (node (lf 96216999387275) (lf 1134996726899245086) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325524299813) (lf 8043618172535514284062) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564368581) (lf 141300398063666) (lf 14564368581) (lf 14564368581)) (node (lf 139654889947322) (lf 1098987168514752562) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1777817) (lf 1080977171206242382) (lf 1777817) (lf 1777817)) (node (lf 12685107381) (lf 9371729710346070769708) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 7305793433487435923464) (lf 6241869901) (lf 6241869901)) (lf 3408159)) (node (node (lf 160531650773029) (lf 9371846788543219826704) (lf 160531650773029) (lf 160531650773029)) (node (lf 117111747322053) (lf 7600977402648716738632) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 7453223274187839537166) (lf 1712289) (lf 1712289)) (lf 3342667))) (node (node (node (lf 7379454317793767399556) (lf 918823943845543952) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770743823) (lf 7896161310237346398232) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322848423588720590862) (lf 1098966830100152346) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905641205973) (lf 7305793448880598712356) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82209907356971112272592904) (lf 1144006675268616232) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639143) (lf 9150566932148176764958) (lf 12416639143) (lf 12416639143)) (node (lf 16577667287) (lf 909835987185123398) (lf 16577667287) (lf 16577667287)) (lf 2089207)) (node (node (lf 102815008792731) (lf 1144052854756982908) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 7822347323339725979692) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 6272586616372495335436) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 161631833538599) (lf 8043483061248158040088) (lf 161631833538599) (lf 161631833538599)) (node (lf 1035945575462789254) (lf 725157614459142152) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892519) (lf 891790796242960398) (lf 1892519) (lf 1892519)) (lf 3391835))) (node (node (node (lf 42334217805837) (lf 954852741401444376) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 7379472334386467536924) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 1157536165915082788) (lf 5436465229) (lf 5436465229)) (node (lf 13798705064518622036022) (lf 891803990382493734) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 7674638256168252833928) (lf 900818892459933748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 7527082322370501181480) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 7305550239107557474312) (lf 5973385289) (lf 5973385289)) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 8043483056850111528976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 9371846805035894243374) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 765688905822715916) (lf 17114587355) (lf 17114587355)) (lf 3326259)) (node (node (lf 97318121824393) (lf 6420223625954293252120) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502109321) (lf 1157536164036034568) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980517069) (lf 7231862351899992031258) (lf 16980517069) (lf 16980517069)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p26727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65a7f2c4ff076a0fca7f1c60b1f593f8627e8136830306ac03d854d03013f7e0d3833900f206027eec4cd095d3ec62d28fb1026d3f6e2e9860c9fb31d7c0ee4fd784de08aa5fdcbfb07753f5612a84530c253f4e00b8f6c9fa3005c032800c9f9f005c08c4fcd89da0f7a790c5d31e413ea640987278fda1c9a5f9c28f0922038209cc1a902712ef6008800c95c7041c00646cd834e0cf42a786cd1f512b06276812a954306d45f94a8f907a1cee3f6873a94f3173c2e647478e8e2a84547815914f11d1e5718ac1029a2ef2381c7030e8d2b8e0a9814b15c53f2e1fc80569f9309543074fc780d600327e2c5d9078d3f0e19e854f1f83069c0c04fbf82d600327d1c12100191d8e40887628e5b20ac39647938f260e427afc6f31ebd20b6376862a8e471cb441587228e0306a441687011f451cc63f687309f7b174c3074f9580da3e527ddc4cb078d3ee637986ed0bbe09e43164fa9867a0602669c4d509592fde7d48bf707da334a7dbc6f30dde173c3074fb58e7a1f8a7d9c5a51f631cb441587e68e4b12cc08a46ff8dfe1c9239ec8430e793ebe039800c9f5b17447c64821906220827d5c13b025d3ea61f88bf69f4f019c0064f7d9efa0eea7d2c1b50bae07427c7c4d31f1d3e8e39881369f4300c40064f9f9f360ee27cec3bd1f373df40e04ef780d63bda7ccc00f00191e0677985c485870b0c3c0872a9f2f175c167801d03a53b962e28ee508313e56016800c9f270ee45fdcf7d037d1cde39b88370e55203e37f880e97ef2fec1f28bf68f6b20443da4f91809200327c7c5d51f1b007c1e44f8b806600327c4c3d51f0f0eec7c2cf010f5120d641b88349f070ef47c0c7a70ea6070a7bfccc303b93df63a88f7b8fc21e9264ecc4319391cce38187329ef301a477d479d8b8a1e747bbc82f0fe11b3639d8701107a1b327bac06902ed3dce2ed862a9ee317741f04f6f833205c27b6c06300193c462198f10934310cc11780db13411c16417870498871bbc37686bb0a6e1bd23afc75f18860f527b5c3ad073600d4017827a9ed313b41f04f6780d200327b2c6f30dde18322c4c6ed0b1217027b1c55702ca06327b0c36f02d206827afc6ed0c59058e0b1800c9ea716947a984bc9ebb169436e88410fc5107e0d78557083d3d6e0d7834306d60ec276dc3a5072a3b6a7acc0b30162279a20fc57d0b810fde24a857d1e9a0fdc2e0841f0a260f2260bcc15182e0ec27abc5ad0b5e0ec27a6c5510aa60f227a1c9ef015e28b23c8c79107213b9e2e28ee704350fde24a83f70b812b1656280b301622ab2562cac5015e2de2585cf4d07210fde1fb847a90531c0c3f746fd8dfa20a2577cb0b06ce2bba0bdcf4302f51dc641b87709eab06bc2b0809f03193d4e3f287d3906e1f4a3f5c7010fd616927a8c5a908f51f1e3f687c69e9f0ba433c83910dba3d363c78841908621023c0c8370f0131de16183910f0220dc3c84c0b8a321aba4fccc7718e60ec24fbc9f90c9a27da604cc0b18120ec27a5c299068e071412a478390561e0a7a4c1c51e8f0d1c1684f45877e102a7a1c73b07221c043cb4f418bbe09dc37186329e7f1b8c3164c85990632141d84f3d86d60caa79dc03500193ce60da82c503f6074279bc4191e1b3c3410e47578b8a1d5c0ed4f3581763cce38e87ac9e63176c2e6471d90461c72797c6df0bb61a523c3c8430f0d1b7637286dc9e5b20dc39b4f2b8722203c40887949e53132c25747d98f8220dc40547c990861f623d8c8430f911be637c83d28ed31f843d846f78dee1da277fc25d043d33260e08cc39e2e1d523b6c13b02291bee37d876c997f17dc20e8f0d043d318e78383d298b31bec3af4c518ebe0f5c621c6fb0f651bd637a87ab8bb63bfa37ac1d50de61bbc37685ad075e0ea41d1839b05ca1bd42e3862b0c5a1aec35e832b04ea1eaa38dc8310e351eae0d085bd0b5a14cc23d84ed006604c237ac39b0de61bbc37683a30dea18c435e87ab06551bd637786ed0dea1aea5f1c1eb07a6076c37cc7b10fc21d7237ac53308aa1bd41cd86ef0dda16f42d683a30d7a0cac0dc85cd0bba11ec03586f90202316237cc10118c60b6c37c83d307ca0fb46288f2b17c51be63d886f90eba07740f7802b18862fce00e800c8deb1bcc37786ed07460e6c35d86bd0a3e14cc19581b90b9a177437a86310f57088430746f5998633240dc85bd0b5a115423d806b1e521ee437a87ab07a60f941f68cbf17e63cae00a8ef69e531bcc3778417085a1832789cf130b891eee41187ba8ea71bec3a94f279e2e1d92790c6f30dde3c82088c11100193c96012800c9e4700941074f218486183a78fc5c50eaf1d5c41887f29e3b07bc0e04f1b87ca0f4a77fc6f10dda3bfa78cc01d02353c5e41787488e1f20bc3874ee59dca1eea3bec8070ef93c56073802300c20342789c7f90f7a1072788c41b1e1f3c0c1dc4f0d8ed61ef63f087bc9e170184017800c9e130f5c783cef10f713c1620d83bd1e071edc780c82f0f393bfe277868e9dfb19146644efb8056003277cc0611def008c0064ef580c20032779c7f31de320c43d547698ed20872777c5c51dce087a776c8230ed11fd63fa85c49dd713b42584ee98b8a3b9e3b48ee590461fd2771c7671dc320c43ab4edf8de61bb4138862c97571bcc37885ed0bd62eaa76ec3ad07363b6e0db81b904f5) (q (ReplayFast.packedGroup 6 0xb6c0ee50c386de0caa860c4d5217f12cc25650bd89aa42ee29b84b0a17339f40808e0ca16f0cfc19550b58a6e3baa859c5370d8542c600e81cea15f17741ee4f3f84ee3cfa7cbc6990be93b9e0da8f968cab1a6432a4b7d96fa073c1168ee6906f1fd42e287bb0ed220da3adc8250eb542b66ee83e719f542ae09d8118a1530b4c0ee50a79ef60ee2585cb0b0db5429616281d0858f0b1c7d2507585ca04a2055d0750f7d029e0558003014d428e007805aa1430c0c356509f89da12b284ec3e303d63e4a41bc459106d426e37b874c906f20dc1e950998a3e10b482150978fea17143dd8f7b0836424e28f9092a12b13541ea5093895e424625983bca11f14dc257508d88aa3da2845c4c7095d422626a9084a10f149429585c0a10b147c25850838a1a12b2840c01b078941fe26184aea0fb132c25650058b8a1164802507b8ed20f520c4c171035e06242e050798062079283bc3b9010a1c5e38b87a6a0eb1bec10d507383da06fa838c493078941be28f841ca0db064c3a2878aa0d70b6c0ef506984ba077a16ac2dd05aa1e62833c01f078941963e687e68f031e041ea50638a1e1ab2830c31302dd417e09d905d8022016a82dc3e507a9416612e821aa0af0adc0e950558cfe19ec372836315a72b4c36d505387da0f52828c3f11a21413e0fe81caa0971a6432b4f0988b23c2420c43218642412a421c5d91085413624f80fca0970c9c1d850498a3a0462823c2c903a541162ef826b03f2079280bc0db01093ffe1f383d49fe331c43cc4fe583ea06fa7f0c27903c93c9e79381be9eb33c3c20c4f4f8df606fc10d81eb04ae07927a1c6990fe6208433f4ad38fd6211a421c02103a520de20c83e3085a0f12418c063030605d21fcc3f90052015a417c6330a3e3ffa415c45907ad208e0c180170235206631b880f0fcd20561b18f4e82f7069c0bd48119eb23d0a403cca915a51ffe038901685071bac1414145802205123f6c4871fc91f860d48fe0886f151421b47cf8dce3fc20bfc1a702fd05f60d3817c8db71b9436d40df8356037a351c6e90d4503960d580e481c306ac0704137835204da09ac1a902691b2637386c88d8f1b9c36346cb8dce1b2a31bc6eb0c6d1e363f687ce8e8b1fb43a2477f8f1a1dfa38bc78d0e2d1c363c6870c8e2b1f8438a470b8fc21c2a3e6c8110f991f1640887c48ee720443b947db90561f6a3eac82b0fa91f7e41b87de8f8320dc3e04789906e1e223eec8430fb91ff640388188e27208c38947f990621ffa383c8310e0d1fbe41788148fd320bc3fe45c58ff217122d2c7ef0b491f9e3f485a48fcb1f9c2d247e38fca16923cbc7e30b490e463cb83908f2b1e541c8482d8de6311c4164191834a06420c9c1a5032506560d2819481c706ac0714197834a065a605c6f118153fde0d98ff69fe706cc7f94fc580423f125f9c1ab17e53da60198f689ec706bc7b14f61835a3d827a4c3051e913ce600e8f3881ff06cc07f40f9836603e207bc1b301ed03f60d980fc81f706cc07d418d835e0632112c1b90449410e2fb841a83cb06dc0f246b18de21ac20f3c1b703cd07a60db81e88d5f1bc435746ad8de21ab2355c6f10d551aa637886a8839f06d40e741d1836a07420e5c1b5039507360da81cc83a706d40e941a1835a0682114c1b9045108ae0dc822a844f06e4113502b80ca40aa203c1b3080d3d561a68f54a08301cc2154edf8bbe3b7a7d5c0251f551d864158760905318d422a862e8f330e442d288290f311e3e3c783908f370e443cd8798a07f177423b802f07c140f60f781dca00301a4800503b89660eea77bc1b91ded40e613188090eef210c3bb503780462ef281ac3d320673bc43a550318e9206fa3f8c7f10b8940be00f800c9faf06e40358fd6a05b147c789502b8372092411450299f0a0f52813c04d01993c1e783841ca04b00c40985023837209bc01681e8a0430f9480fcf8707a540767c283b8a02b003c7b64caf87ca0eda654c5bd0dda311c379862b0b5a18b413a90148e3f1e3438f4baf80223c923d2c7e10f4a0ef2569ccaf07ca32a24e3cad3015e271a55ec011040d0ebe1d785bd075a03f400780fa936b2ebc55e80b11369406e34c867ea03307cc0ee50178a6a10aa80ac47b20271bbc37685330d7540461eb867f0f5e20964038824a01f07cc7ec4bd5804e00325bec1eb0ead2b2622c8bd4937b2b245be80af1379311e2ef8c469eef070c3a4c5c51eee1d22623d0070dde1bb435e83290dea311a37cc6f903bd4036770879ea0171e741de4c8980563222804c2570c61401e37686ef0d761af41d1839b0a6e0caa598c6f30de21bbc59850058ed20f5a644c19902611fde3fb85c4988f311c0808c88a0073c7c0ee50018056066406b4fff88aa10725eacc5103bd1fee3fd85c48fe71fcc2e24bcb89aa0f5a598cbd5166217b45e54ffd801e3c9279bc5f71e6d27061f283b8935326a44e080b5131925fe03f897e935b3ff44c980b513593ff605880b3155d3bce2e28ef307a53fee227860c9ff32b144dc405f8bbe09ea02ec05f000201727fbc29b01f505160a28118880f129415180fc880b10142dc84069feb126c2a985c09fe7128c07d4283850618da7f8c33d0d953fbe39e87289fdb17441e24feb8ba20f227f4c50d0b0612542e04437876a121c21b4fe7805603327dac5a51f6a) (ReplayFast.packedGroup 6 0x74a8a3c0db0089451600981fd2279450e01685df04f207a28a0d137008944fe2ac85c0a27b073c1a381d0a27700d41f05139875e07f42e381e6a09f004c82751378e1a1e9a89ac3e7077144ce1858128a21f443c2fa512780d609bc01685df224e3f5a898c533096144be29185c0a25b143477e512b860629e43585129863e08a2893c1e5224b089c1b582ff22354486115911b044d443613885df224644341b78f61044e00c40f481e505be446a886c2710bbe448c886822b06ea4482891c58b0b1a18ca890c06f0341447e22a80d901a144763bb876ea2370a641a083b0a22b00b488a5119836606c4013801303fa015288bc1b3035a445613780cc9f6f17847db5113803e0452888c3e50be60f4c887c7691005443613885df0456001c0f45107802217442658f8d078e12b425783ff0af63bf2882c0251ed94286285909b8b061702846c5db0dbe1a3a388c085008a1c1c38850878a6610a2840cee11de20f5433a81dc966303fc07c82951661404e31580c50c591a1e34390a0a013143c357500789de12b27fac30d0d613fa61ab82e90f213f6e2a78835906a1b2a7eac2890c6d3f460dc8fd094ff29fc03d807f133d29fe53f807d12f53f2615180fe996b07cc2fa8cb503b93ee600b81129f6f00cc87547378e6e04da06ec7450fd603740ca4f9b8b0e3d827c5c51d0d613dae29984ae9ecb09c487d4f5f889e42027adc065044e0db41144f218aa6156425741898152028c14d80fc819303240c44f0f8192421a190c0c906413bf60648ff49dbf03247f443f781920fda20fc0c9083d3b760648f5a8b8303242e043b181920ec211ec0c9044e07940f4823d05fe0ec254fca9f15c132a684d81c2993b3dec40d4c999f360eea647c5e90381318e804821a988f15e41b48f5c98870da436d4bb58af20da43cc4aab90821b6a54aca95159a052c5da4aa98a6e05c20a9ca671556054c5544bff8d7605b435e4bf7865208a25f5c17f17e61ce637f873897cf07cc0ed4bbb87c60f4a5d5c4f305c92a7e5dd814b153d2cce03280a4966301ac1134ae3a11a10724fccf7b077520b603181830151201e00b85c91f151eae0f5825721b91cd6038853508511bd603982288de701cc11546f180ce110c21346ef899a12b2376c45918c516f601a83de8b6b090400c81ce875f004c40343ad837217321d4c73507471cf40c9439b8fde1fc2065c4d3078d03268038ca9037203248098f5f188e1bbc37685bd0b6a441c35e85cd04460ca42e886f508a6326400b8f3a8193032462387ab07c63d7c0658f6b1f99032e7af80c9105a11dc76e8c470196041e2e885cc8197441c79083ad07523d7c064882d08ee3b743d590130b7a16d41d1839b08a6019406589f907e23e645f340cba20e10b476f86f1020e032c6218c8e820f2ffc64e40cb9e020ef478b87ab1e420eb41d48edf0412032c7af80c9105a11dc76e83e30b7a041c32880fb01fa0ebc0e080650052016c5718baa8de320b422a87b7082e147c88241078f563c841d683a91dbe082406580c907c63c5c78083bd0ca207045f58bab00520164083805c8b5b07bc0ed40cb87c61bc43778b310bd6179c59940c98f5632a406485d30ba22fdc7ea800f105a1eac1f190131ebe16f42d683ad075211ec06286f30196082402c40c981921bcc416480783fa073a379d0130b7a16b47dc847a819332a43d58f5f04ae1bcc37783ad07460e6c13d882d1eca032c3078455019210b411680ab100e3f24227825500420032672c7ad07a5338e32085c497ff404c37986ef0b7a16d42e78fb70c1a092422947ab8f562ffa055c5f70155330e0f781bf1986076a66bc1db196b31644024bff97fe310c80386ed0dde1aec28f8c470372441c2e6842d0ba2311c37986ed0c563b7c22a8c8f1e1e105a63fc5f71ddd2ffe8098ce51dfa404c7ed8cd719ca311c37786ed07460e6c62186bd0d7643e464c853718fe06dc2e685cf19c62ffc7bd83b9085a441c1954bff8d3206dc18990131ebe095c623876b1006206c41385f503d607d45ff80270022079c00682d3044619fc65a84d5043212b40de84b320953f6e37786ed0d7a1bcc37785d10c1e3d7c62382211f921732055c0ab08313e660148f989fab404c37986ef0b7a16d42298fdb1fa944260388535221210a2885c3e51de519ee34c867a9f033e041dc5109885a0ee2883cf5f0de61bbc376861304421af2882c6ef0dda1aea80dc6412035440e259909ea20300a41ef50ff80522ef287ec0111ded43ee1248065044d43e60da85d30b993c9e793821ca1ef066406650f5906a1f8a879c4b321e31e741dd50ef89aa19fa876c06f065208aa875c4f307c143a67bf81bea1cf1fcc3fc85f498c7318c20c4ffb8e1a1eca7e4c5d10de61bbc7fd86f30dde0eb41d181b51f9143960fe90dca1c71cb409c4fd58de61bbc2de85b5075a0e8c7ea50e187ca3e4a86fc0670892109a86ec02703c940c61179030a03b0f9480e4f859f0a0f4a80ed01d07a52fae0fa81ef17d53d7e6238f5ea1b70c0c357438783561f9c3f286ff0e5a038c1c38138a1b3001c00180fb01f20a7c02d50d7831a0d2408c50d58aba0d0c0c650d380420f12868c379034130d66198c350b81433e34c85f0a19b0dcc865c30105c9432600981d28def1bdc3d650c7906a1e425bec25d16f9021e0a98086a18b))) (q (q (ReplayFast.packedGroup 6 0x3e3462f85bb074e06cc1cc81b901ba10b42198c4f0ba21ac42098229044a1844035862118463cc46308699189a0b9416d89b4882706b40d78173188a46c41d381b3075608b41218c41041207bc0df8f170fe2104c53e807b1335037606e881f8dbe1b0a2a1c7ef103d03761d385bb1f1a1ab40d681af02e631845d98213188a317c1cc8c4d05ca0b6c361897701ba1a6454540dd835a01e42a180dd0ada15a455c8aa7156e188c30483ac81bb0e9c2dd86ad18c2084c62f8bd9035a06bc1d081b101ba090c16881290002044a4bbc1b3035a06bc4d8898712ee0ccc2b6835b20da0c6a06ec079035a068c5a58aa701ba2d225d9c6c30dbe0e9c2dd8f8d0d5a06b40d7817318c2311462f8399189a0b9416d8699176546c60d681af02e63e3462f8643189945fe035917ea35f13bc2584b87836606b456789c5015e2e1a8d6c5db14f146ae27584b080bf0eac1cc805e951f0a3c31b417f951e05fa40cc28f092220628d4c067089210a28d3c1ad03663f9a8d2c06700da301c06d8c228feb19143fa47259ef61c941de47398e7203928d1c5410a411e2e02a8be08d3715b41d440dd86b60ccc34d80dd0f160c6a8d0c459233f0974055519d81a6308a0bec3910e7605f2621c5791885466e2818136a3271cc42839192956716ec0d682f705e62a9455986611fe946562dd83a7035a212441f86dd0cda1ab4323865b232946662dd83a70d061aba8cbc1ad035e0d5c1ae8abb0e8e1a162dd83a70d0a1aba8cac6c915c1464e01d813894e7055453951918fca13663ed84d895bf1ccc09b4a9d953a052c56f518f8296153c57049f3835a06bc0d889f30296277a8c6c6ff0f29462e8b585c0a31308bc0df5159a2a645623c0c3e50f012fa60fa81ef17d1461e13781e4a30b155c0c650a381f6428c07e5183853603fa8c0c441085145fe13a822a9ee33dc489690aea2fb0b8c8a1515387be12541f04ca98b8632a28a0cff70932129431850a1869e0a4412a4f879f0e0f427e0c429092610aa7c6c6cf0d813dce1f881f51fca17cc7b7c7f90e953c362ec8ef989963e3261ac0031edd30862e99152982b124c79084b1214212ba604c3b908220f4a5eec00f1df12eae0d981af0032028a560c3a7035a0e640d8803302522eac0954abd8dbe3dca55ac05d00ae004c1044aad8b6e16fc2d785bb186a01dc007840b17be0fc40884a838bbe09c431741d9836606c400781d900ad29ee01580ce94df14d461141d9805216ec0d985bf036210040ec805c948f0f8c02b49b383da3e4a4d7c3e7022125ee0d681b115811de665683e717dd1cde82185f71e190ea61d4817c83b30e9c1d58211004e0822088c017022105ee2bc8369032904460d981ad0222262c0ec8abd156a05ec5278aa303c22ab40008003019a300c059801f182a29bc7788001035a06c439b411194f600040d681b100222f744bd8a830222291c39bc12b09aa0f442768c18822300445ee897b157a076400e817b000a000400181b3228226bc08889bb0a92140c60981b313660e641d583a707423024610877b0ef21c1c78b804503860bdc19c87371f8145060088bdd003e305400e81af03620adc08b84b322fa45041dd517d87320eac1d383a122f9308615a864505c6308253dc3a703660e841d58399036229ec0f5805d17ba00748bec1f5181129ee778801f182a29be1d383a107560e6400e8a6f1811293e0d981b103d600e402e8bdc82f706c40ec8abd147a0b8c0bd4a478002000c0d981ad08aa02c40678c0282f706c40d789d7035a27b45418a47036625b40ec8abd147a29ec51481e1140a0a2c6098a4f17ae000461086450256135435c8a5109da0da460c83d50f5e1df415a8101066e0bc40bd4a83800606b40d78313029605bc6034a6f835e06c43a5879f22f9076600f8c1500020e9c0d981ad07420eac1cc81b1181a29bc02e8bdd003a30240f68999154629ec8bf8a8303b145fe0d781b10eba1d547bd8f1722fb0eec0e084b3056e045a53dc001000606cc0d68a7a949f06c40d689ed000606bc0b88a4f029a301a55ec001035a06c4541c2d3025129ee12b80af019a300a537c3a70756007455e497b806e0e9c0d981af075606c44bd89d7007229ec5378a8303c200741034a83836206b4000812894df06bc0d68a6f036625ec0008003019a2a0c0578c02a2f70fc41f28bf8a2f30c040f35177860a0bf40f3516787e21a641dd91670be9035600c825103a5034e069800701a945d602a805b09463fda83bc43320ed45ce17e85d303a145c602d80550a1a128c2e0472382721c8c071516f85fe0a4c0f0820ea2db0dbc0d084e90b0212c28b5c5130a160f7a8b4c24f04960ec28b3cf7b10053f8601685df1fc13f8e36786bc8ccf3f8c33351658bc617328b1c471084d458628786a8a2bf1c14022515d80620b840f4515b8032112412880a499cb1c74672515988160f7a89cc37d0b1a0682827c027209e0bf489c5157844e000c00381e50b8e073a2dac2410b693d6e18183b08b6b089c1148f5b0b6944b62bd912ca2a310cc1dc51498b0e43422dac019048216d48a4915103a5455612b8226a2a7001c0008229044e073c0e98719067e454a8a8c33f22a1454e1b6915185260ec28a7c7070f3e0eea38cc1d3060a073a387c70f0e314536009820503a1452e1f883b8a293090400c85b5060a) (ReplayFast.packedGroup 6 0x193c2fa423583de0aec0e04217842e2b342fb81ef07ca2d6c563878b17f60afc1af8234842f37640f783e516b62fec1dd82170f392ed66df8db715b317dc3c084d5217e2b625a4c77d21f6095c5a44bb38b5a0aec6644b5b87ca16b45a5d00d07752d261f28b31156e0eea598c79f1de23b841ea81df09aa0b4c797477d8efa36d2570c4b3095a13543c0477d9b8e0aec55b83e507761b7c3d185c70efa1ff432c86570d8a1a5c35e869106260b4c15a4add8576371a56dcdc51b9a2b662fb8acc959f095c2d64acd87ca43c2563c1ef07ca326255fd09509592aee86f84551e352ae60d881af022d2ade2599006848b09148944447888e1702559c53323512abe23690de847708ec1348226955b17dc5be423584fe08d2553c6e5176920563728814903306ac40c4aa5834a311a064c06301910ba61ab82e8953f006c5564a9d865e3fa232ac6410ca92a6e320904a8d0b0a3c3424a9785fe45ca54ac00f22092a3e8c18b30841b00b48c340cb8baa007c065420b841a0e941054a8d84863082416c01710592a2e033915a9503449c8a14a7d80d6445a539c1ad221929b6035911493e7177c79f49c38bee10623e7c54f0f9d0dfe018837e862b174c18a497b806625ea4dac5e5227503562e980d48b7b17942de49b18a323fd24cdc30f1f151a1e2878686932f12947e449878ba23d7a4bfc06f17ed25e61f2883fa10217d23e3c3f107751e2e1f281dd0eba3b843b48f7b0fe60f4c20883b68e8f126407d471f80e610a237ac54508691a1624880e11f522a3a27ec00702763eac7cd812886ff178c17181e884c70a4413d423584c6447411a4315803209440e742e9865e0ba43ca418185260dcc0f0827a82a7178420040b98172054c0ad8153017205440c042ed827212f43e9872a830302e40a981ad035e055c53641739f6604e20a9c1af02a62a3405c81ad14e5054e05c81ad0f1627cc0a5818109fa0bb41bf919702e614240a986f5231e1f3c41c872d027202e43c5814b035a06cc4c989f3030213f41768359155e0d5c3428aba82a702e43c589f30296060427e82ed232e05cc28481ad035e0d743a38359155e0d5c55d83150366264c19981a30c3e1c7c248883f02a6182c566807b0a9a25e440987270f8e1fac070843508b618a45674979836606b44c9897789222a3a41fc49100f208d43ba872701ca1a1601b803922de2a9227ec1b3035a02e43c5814b132606bc37586e70e3e2b842ff8601159a029c03d8bd6830306cc0d680b90f16052c4c9828f0e3e06bc14381530c062b34300918f0dea0ccc3e7883d0e760602176c1ad01721e2c0a5833313e6068c0d782ed0b22165c27e85030a122b6c56c817323322acc3a3879b23290bb60d680b90f16052c4f9883f05da0bec55d81730d0a1b0a41fc1b3035a02e43c5814b13260ccc4f985bb034606bc2df87950f361e441c8880f107e3cb43989193158e25dc4bc87990a9a152454a813915b200dc7a2497981721e2c199858f0c6e1c7c4bc86cb0de925e60d981ad01721e2c0a58993035e18047ef815292ef06cc0d680b90f16052c4c98333035e122c2488a950e3e17fc7ed86f48f1702e40d68149157d1c7e0d681af1536052c56e4173817205cc5dc46f5817206b40d78a9e8de7090c1124173835a06bc54e40b9835a06bc0b980b9180e1b0425784b30d8a40ac62591a918ba17dc8d88f8d18be06c400b8113056e1fc43f78658882706b40d88001025503760338428817302e406e86c1035a06bc0b9841318ba02e40db8f8d18be16ec1d381b3103e318435685df0b9a17443038699189e10cc5ad89c300f22a5a209c0b9082610a42128003000e1b0c0db85bb074e06cc2df83ab036218a42ef846d0b9a43e40f285d10422100402b44138172037636081b70bbe18142e640b9835a06bc0b980b901ba312c82080730de61bd4214860b0c521afa06ec0b9035a06bc0b98c4503660eac1cc81b10426037462785d123021104001800700da10941e28c2304f611541f1825d08263f2c02a8be318a9104e62283a703660eac5f0820f03e646944cb40dd81ba104c21683bd0f3e3bc4770871f085611542368f1b18a91c7e0d981b10006001c210871f03b607ac0f9878a882710a4212845508260eec3cf8ef107a611b462a4413800e000c0d981b107c60fc402b8be081bb12cc25740b9835a06bc0b98c5d01ba312c2fb80b9082646c47724413835a06bc0b98c5d01ba312c2fb8c4500ee46c47c68c5f082608b41178c410fe61fdc3fc87fd12ee207c6304977836606c434c89770c6a17bc2f883e303d607cc02e8be092ef174c2df85b70c22183c22986c50042415c32a4413835a06bc0b984550bee46c477484128e3f06cc0d6825704ba4672209c1b3035a416410d8c2304ae034a05cc1ad035e05cc62e80dd188a06b40d781730866313c2e8842d189617dc03b91b103660e841d587fb0fe61bec77880b9045a095482c821b21a6308c12b83e301a6115423b83d318a902e60d681af02e646c42fb87f31de21fec2198c4f0ba210b40d986110172103c209807d12fd104e0d981af134a01ec54040b98df606b40d781730ba210b40d980b91846104c10d825701a611dc62a83d307c6419a209c1b3035e01f403f897912fa0854310897481731bec38f825d017201f482c40dd835a06bc0b98c5d188a)) (q (ReplayFast.packedGroup 6 0x12cc263810b0afa17040d98c2700aa11460f58c98887b12cc64c43d988a217020c4c1f12206085c0f88189056e171c235858907b200a40f78c9907c63f321ecc1ef193207047c587510e9e3c5c7bd87fd0fe217dc1f88d0319f22a6c12483d909d634120c4c0670892437c21e8c3b08c206bc54f81888b130adc6158dcf087a313c6e687f10bee2cc46e2446b842e07c415b85c71b6a3704613843d1b7e3d6c67a8029187613740328ddb1b6e17dc3f887ef1536370c275868f095a12c41f091530aa2162221ed0df2352148c84f846b098210f27c5c3f11a013d6e0f983f10f8e1e7c38387f9008a37ce34285f2887b019c21e85c108c2109a61dc5c91f3110d61de8c9d0cad0286050904d015107c610b81f1086a12cc25680171876171c00391771ebe37c616883490229376e18486b09853184c20380a497730fc45dc479d8f3a1f1a5dcc1f51931201e0d781b3014112d61a483471eb60e7c1a4834701fa028222bcc4f0fe108ee19f82d083e3085c15b81f10476115c6de8dcb1bde07bc0e0874b1e2e3b843f885f7100e375a22bc457096612b426a82b7096a07bc1f281c120660f52553c30702291fde0d28aa6896b12cc8478ab688af08ec25984ad095e147c26a8c291856373c6e684b5096e401c2708dd11e1e1a6423e844d08ae17dc6e28639049240ac35b861288af1fdc789882508ae415256dc18b022908ee2598f6a83e3085c15b81f11b7a372c6f88adb1bde07bc64c8f9d03820fc4216874f1e2e33fc3fe87f1001e2a6c32b85f71be61a5c6eb869100ca0924815823b05fa3b740544adb986e019c12241f1842e0adc5dc81f1158e2b6c598c24912fe2cca0f8cdb51b8236fc0f883e5159a17dc6db90fb04ae2cc41dd46918b8e1a4210bc2171bb612cc2e38fcf1ebe12b27adc0a9093e0282223c36b076110f621e84469bb7085c6ed8f5a9ee30fec02b44dd8b8e13748b584ac9eb7085c21ac5c9002e00c45fb8f6d1fa2019c7ad84349ebf00c409d813d0246079c0f48293042110d62e28f7b07760f9421a4f5b99a636be0808daf0bee369a7a2c42b1f82426a79fc03105be44cc0f34f2d8c7218aa78dc6df0d753c0e10081e69dd3171c31585f90d753b9601390149beb06c46fa4ddb802e13b46ed4df5835e044a6edc0350b8e12b44da91530962131c8b5857d083e17040d881129bb30a5407e42538f4e0ef2126c253049a0ec2669cde10bee374a627cf171e021fbc0e083bb0bda195a348c6df0d2130ee00b8bf78b923e82567c0310b8e0b8c36f8f2f03ce1a442728ff4900f2b3c87d47d989aa40b4258465387ce0eea2acc6970cad11ce2a885590851085e10b87d9220612cc00b811b030610d66d683b78202377a10bc4350fb20edc10b85c70ca6201c61d8472900f085c1db84350fb2194c5fb8c4f09da201a627c5c7185611ca625c5150d512fde2e38c3d08e73da401984ed1dd6119423984ad0aa2462a403c8070b8e001c1ef83e307761e7c3fc81ef1f2d2f8e2fb841c95730eec781841c955f0b6c80d46539b9637bc6f88df303de1a648b38cff15c601946eb85f70fee1fec3f9900b0ffa1d4c3fc842d0ca606fc86786c5045a18d4309475b8eb6406a21acab90fb20edc10b843517ee2f8c5578df097c7171c5f1846d1ed12f8e0338ae317c5311e2708c21898212b25fbcaaf1be52f8e67f81ed22cd10d60338c2b086a372a3ecc3b7042e1f645f18ab90966334c2598c21188e2fdc0328fcf027634042fb8cf8988f0f9c0f683d50f521c1402381331f9d308625985c50ed21ef41ea83e7076a12bc28f8bf70006106c8558d00982b1c344024ab989662ae460a84ad095e15ec270912e982b019c231843d084d301e3d483d497ef172400b84ad1f4604625f1c4b3002e046c0c18b339b4a04046e347d98fb22ccc0f783e507761e7c3fc89789773437c22a9020976b0f947cb4b339bee2b1c15d8de495c717247fe4add83da41cc0ed8abb845a45523eccdd11b9e0f941dd87a30ffa2b7454d43b7842e37041db8dbd220636f45578dbf0fb217dc6db902b06522ade6d181011b711f662e28f7b09da2ed221ac46d084e10ac0198f70876f36d46e183e50d3207c425990bf002e135408c83d50f521fa409d85f503e633d20f8cdc30d320f946da81f11b7e0eec2e3879f1ef63bc43fc85c507aa0f4c2f785f709aa115431a8db70c5640ac35c84b083e30f942068abb0f523c043f487ef076e17d42f7865303e2122431b854b0fb210d2122c533210e305421542179566085c5dc8ab70b92171c1228ae3166613cc797908d17b344ac5d9c51509592d6e2a885c0966737bc6f88dd70bee07bc3fd875303820aec6ef4ae3a1f6092412b8b3304ae2b8a599cdf103de2ecc6ef4ae389d60f6480685ac848b171c6e68dcb09d62d6c3d087bb048a37142fb84b10a3e2b8a122cc2b04890f66032823b0b8e0ef41dd842d07c60f7c1ec80010052119407e8b3296b7171c3e383bb16b633da5dccdbf1b7a13ac85f8bb91b6e17dc2e28f7b17692f5e26385c0977313ac613824580ca08ec87d827300ca3cbc1228f5b21192ed62e387c7077633d45adc3e322012d2601983de842f2acc10b8dcf1bea37040f783e51692095c87d8ad91bb52b865708acc96931d5c0ed875d0efb1da47bd8c08842f2acc3be8b49176a2adc10b478b8382) (ReplayFast.packedGroup 6 0x1e160808c488c9b069c0d28785020a29ac53b864d14e91e160d481a513ee27a2262c4c5095d0bbe0f783e5203a44441e9901f09121ea43d98f170fd231640e085f503ba076c19a82ef0c9e0a9c160878522af203c141436586ca0652223c2fd088d09de13b915ca27f1c2c7bd8047077604cc2aec4b3023109ce08981190aba0632134c27304d144b6018812891ff13a4258447388e623fa7e6c3070251323e0fc8c8e8f1f0cbc3c74f5b8ac606326edc56103191e3e178878e85470a8c07d4c8f8472099c8ab4c838cd6199428c83090d5d23fe2858f44879f23fc1e74c078aa2142c2bd85c08897128430843e9820239c21e7c1b71ce20f3c32290071cf50f3e0db844b1ce20f3c29383ea879f06dc2e48005190612b42a08e7309aa0fa43a587511e2e3bc47bd83cf09da39d21e7c1b700160f944e087f1079e10b422a8411084e39da1f4c1b71906112c256857b036a38fc1f48009000a07040f581f51a4a04ec8b84bd789320f722a0c541078d241e28786a78d4a1a9a481c43308350fa615b83e90b92445c47fc4cd07d11a9e353851d025e04ac2aac37505c9112e7ee83e88857161436143e9836e112c739842b07d2320c00285c9099615061e4912d095d112e1f4842b0a1a112c0db8c83036a00142e48541096612bc2bd912d0b82155c2aa811502360c1c16883470c2915060db81b51c7e39c473c83e907c610ac286844b0576190c64183bb0f4e1e8c3a987fd038619642a084e917ad1506362822d08560fa40db8c830b9212bc8968614885706dc2258e71190612b425884c70982170429683eb820238221f4c1b7001200142e485cb1bb60f7473a83e9078e39cc1f284ad09aa301c0db8e71036a38fc73c82bb0012172c6ed83dd1cea172400283e9078e39cc1f288ff227e3c5c78081c1038627040f5822d085a323a1f4c1b70012172c6ed83dd1cea44fc2258e71036a38fc73c82bb190600142e484b31eb623fc7e683eb07d210ac1f284651ce510ae0db8e71036a38fc15d89030c86002c2c285870af6242c454842b120e39dc20a87f10fde196454d8541154944fe0db81b51c7e082c69283ed03ea23327e6c8ff12060f344824ddb8b9200140db8ddb1f7639ca7adc009000a06dc0da810b00ae016c14f8f5a9bb7376c0db8fcd1cea115473c83e5227e1ea41e9513f836e06d471f8e710576190c85f8c4e9bb706dc7e68e7508aa112c0da8e3f1cf239c415d86431906002400285c909aa160c2328e7307ca23fc1e787a91e2e3c043f48c4f0382070c4e0878b03d608b42168d25191f016c183861506960b42232c3c7078a142c89f444ba2ca06dc2dc81b51c7e39e473882bb0012172c23283dd1cea4654216849d089639cc1f289c111fe24ac3d38ddb0ea6323c4965195836e00242e5846507ba39d48ca8e771ce206d471f82bb0c8600142e483c51ce60f94491892508223ddc11686390c2111960db91951cee06d471f8e710576190c00285c90926125c1e286111ce608b40e18f770e961d447788f7b08ca39d48cbc3e518114656005843b08c6109a8b2c1b7093612542508e790b921844306822d0d8a06dc0da8e3f1ce20aec0e1874f0ffa2af432a8e7a9f9b00242e58fcc97ab06dc5ea4fa5859e3e920c4c077031120562b8881490331bac40c4aa58dca2a9289dc5cf2275449e0db9164a1a7009c8694f7180523dc233dc6410cf51b3637386cc9e070094781423f803a08fa7c5c01d1f153b960db8ee487f300541fc4a8180de449a53eca81005a29f28c9c07100e638228c7c72701c1462e18382d09f5f06e47d7518784e2177c0f2426984d20ec28c0c341065545ce36786baa2df0fc40fa9146a2b73f9403e8044a1d307bc874420d805a29f410645b580ca16d2106c06b04193e560db8f94a2ab1b3c30a514585b641a289dc6cf04921852897c2430d9e183a3c3c22d0c290c6e3c3831a85870b0c09c512b87ca07bc7ec4abb98b22aea894c6cf0c19449e123831d0451449617f82e4a23b016c02b829f0411445e367866aa22b147c7c6510d886608bc39b510583d60c52881c7c909b544063228e96a1f708b412b8cc2847f08fc82350d3a232434a872c6dd1093065c381c7031091434e8a290e503fa0ebc0f381d105220dcc8bb83b085970b2c0e9509f8612402284ec3e307b53c0e16f8f02a137181435d50958c823b121ecc44d07b1421e2e78de2a103173c750447588ea119c2e0506d84ba16b255dc1ef1575419e30386c0a0af173c75f504d8b9e38d2816c1891aa9408e13d862ea0430dcc13d4fe98ba23fa280ac3030d613c1e22c8f07105540362e885d31cc13ff63e287e69feb173c7454fe98b9e38ba7edc5d30b9e39b27ebc7d509713f262e98fc89f9709d40684fc98ba237fa731c5cf0ba2398a5e5c45517953f060f791889f673e6c3f84fa980aa3fcc02d4f359e6a0f4a7d1c4b308c13e6e78089c09f0b0f9c7c24f9983de1d443ae8abb837e2aec2d64f8b840a0b140e544e581b2015a137c4e5211908362e3826f204608348928fd69f0b3e1489a4f5b860a082261dc1e503d20bfc1084b3183e639023c5c1f50f152a7e2e88d1e936b0f9c1e9458983ea3e4a235c057213a0152230c3e7203d085e14a83b083e3115480f4189842e07c40c4801709da00d426e82b70766171c2de89b5095a12c48a9915907c6)))) (q (q (ReplayFast.packedGroup 6 0x3ec3a38ff30b56127c4ed83db13ae06844ec83cd00e205ac66e840f13bd014e01281a9034e012443681a5139a014c02580bf001a06ac4b0821301d6128c04680fb073e0a544e9821513aa05a479e408d834e06a40d5804912c2009443681a5139a012c05f800d06ea2a540468067034227642c0858b13be276c2078c5b02023312075c0250352069c024886d034a2734029804b024e277405f800d0356258410989d700b60a7c0c089d3042a27547b085ab0b02162c07d89df13b60f6c0468067079a27642078cdc817f069c0d481ab12c2003c026804f0546273c4eb85eb13c1012e0d381a9009221b40d58961034a273405e8bae809301241ba804b017e0d240d182fd07620e2407585a702ba085c14d805304263d5c1c081a9004a21ca2d3c1a10b4e06321c4c011070201241a481a90356014c1098f5706ea068c17e83b107120a4c2d1c02500a90e262d18650817f0e040248053035206ac1c48025101a06dc05f83430f0621bc32880c7177921be3c180bf068621d23c1c0bf06860e7c1c4880d036e00941c0804b00920dd40298213035206ac43781810ca203ec02685ab0f0621ee0ae81a090df0e040258fa900062ef2406c38100960124437880d10de0e241c0804900a606a40d5834310ea212c32880c7175d21d601283890702012402981a9018202f4439c0110f0521be1c483810096014c10981a9035602fc1cf834306a2408432882a301f6061e24f8612817f0124437802507120e04025837500a606a40d1919d0fba0ec40ae8011017e061c14a829300a921be0128381009601241d2839d05fe20340088fa8901b06643eec01104e51e0e05f8187830e0032328c96712ca08544b543898702012c024837500a6084c0d1834d071200442d1c02514e916862e3860c87130e9412a8013152d0e0608e804883971274229404b80920474012800f035206ac02580e700c2212c006404b80920dd40d1804b01320224078809b03960ec41a88ae30c29072e02982130092012c7ab80890132009400781a9017e003476d818790e6085443a40bf90f60032025c025001e01241ba8053042606a40d181ab234a01544b282ff0302259c10a896b02be3b7489c81a10542162c318404980a6084c0d481a30356069405f813b12c6012c00781870132039c07889e50702009c81089e7042a27ac2238049034a06a44f489e513c6072c6124381835204ec0d2804b017e018c007886f0019012e0d481a50276012c0098a970356258c1c089e50536068c1a683b106ee085c43780bf1ef245021c0c04b002606ac0d281a90276258c43780bf00a6084c1c0804902c627ac1c48dda870308b4025801300a62a5c0d581a5035204ec4b1886f017e068c0e58349042e279c10a838113d5012e05f818500950e2602485a30301012e05f813b034a06a41c480110356258c43786511dba058c17f804b0b4227b2328c053017e04ec0d281a904260e242ca89e5002206ac4b1886f034627ac10a89e7042e0bfc2d089ed00963fcc2d1c1651ee916860d281a913c606ac4b183e30bd6016c4fa8023054516561a68254871306ac0d281a90276258c029829b052a27944f3821513d6004405f81a5035204ec4378381804a058a10bc373042d0b0614d825482cb059400640bf827602fc1c081a5035221bc81b40bf8702014c0d481a30356069403082c10276258c07580bf13ce08544f58343088e4662160c38100c2014c0d481ab034a0e244b18983069a3d54160898c87130e04030800300a6084c0d180eb07120d3412a8f63031a2a5c2b18edd07620ddc35f4389834a06a409d89e4870304ec1c04385915a0032160c213035606948c2818d020604144c98563130a26444ca82c11e7a2622160c6510b42166c1c483850b2a06ac364883310721f743c187d5058212f418b83b5180a41dc8d14381835206ac0d2896307020d3404c8ff70b6606321c0c1ab034a06a44b180530426168c1c68389070216540d1803713ca32dc4f5821513ce06041b9829504f6278c0ea8c3f07620d244f481bd03ee1d84422880d0db63f544fd861f13e930fe0d281a913ca014c17e904f13d206f461f831718d932de0298213196d43661a1832a984b06f4612825d18c93fde04c8ff69bb708544f3464d8136376a029c64d02764654037806500d646a48d881a5035206ac4b182a3000e000c02990d90b66127c0c6834d06a2184a029c1a5035206ac4b182a300a63fcc8ba839f031a15842b18612a36346a4326919500d60194037800302760dd489c81a10b4e160486b818d21aa0d4435f51a98c9a4654035806500de04ec0d481a7035606944e6896106ea44e40d082a30b56162c07d82950c61469602a82ff14e946760af9199a1aa004408c51958c9a45960dc8bae8547129415151118472080c0e74a75869a0ec414c8a749eaf057c65bc3431e7929d614d805490ef1794869464d804a21dc53a8c9f002204ec08c8113098e133465b82bb18d206d455091110c9a0dd48b2818d17ba022404781a100aa3e2c1018f56a2cb00441a685d303a519360898119035206ac0d2896302560224343827306a21932888c1a9034a058c0ae82a913d521de53a8c9f035206940088101189204ec43b811313d205745d74a7789de42ea53ac1a9034e06944fb813b14d6043c4e68127217529ae84789f7993e) (q (ReplayFast.packedGroup 6 0x71404e469b836606c45878a49007226da12dc06902e1072612d917b199d07162ef90f880bf0274055805f223207240e28c3917fa168c34d41c98156027488c8c2f17de168c0e441c58bee02ac04e805f038a000c88c85af0b7e25ec23d87370b7644642df800712f610240d881ad02561354001869f0b7616fc204825b03b230f461986450f011cde2dd85bf081230dc0ec917b199e1a7e2ec8fba8d3725ec66f41c992f632b202fc05f000602740da8df50392173210dc5f704351a3688c8ef10d1a414c5ef468da23220ac1ea83ed17f90716003822d035a06c46508cc7186217dc09584d5038a095c10d87671de225ec4158cc0838b30c404e80ab22322fc400380030b4633042f281c503c9168e2dd85af0b7e0f2c1f6847b08120762055c0ab000e02741d381ad073206c4094812b05ca1a3487c441b88b230aa130c6991969096e8bd83ed17e908661d381b3075606c40f5820f148e3f620d1c5f720b205467719068815706cc0d680ab1fce1f8c313886e81572b0404e822d0732098c0d180ab19be325c61c825d04b631740a8876704320c5c663415184ba06cc0d681b102a1096e0558c390346325c12e822d035a06bc12d90610431096e0558c390346325c12e8ac119be0e64131809d036606b40d8876702a33bc4770906903b60b4c0f5815117fa04b426a83d5007e00f44b34151836606c400985a28157068c56085af0b7e11ec1cc8263013a06d42dd80ab02a210b45d58c030ba610cc34f8c3282a30274560839904c616bc2df847b034602ac11681510a3e1cdc189825b18460c5c618425b835a06bc0b74151835a06bc0a4c17101720e841cc832a815717dc11681b3035e02ac22c8c9320b209743b587bd02a225d412d81492085096e0da85bb0b7e10b45d58c190ba610cc34f8cce82a317dc82c876b0f7a097422c81ad035e02c45348149083610b403d8bab1831052628f81ad035e05440b88c54815717dc11681ad035e052412f82611e6e02ac189825d029e096a130c25f036206b4408822d085a2eac03d8c0d1832416412e87671de23b844c2425f835a06bc54280af14e105262fb822d036606b40d789ab131e25f412e825f19260984216854d175630342e98433191a00841e283e307a61eb477687bb043a10740a483330d3509860d681af1e6e0c4c0a5825b82de31120d1cac10b5e16fc23d839904c602741d383a1075632cc6428cad185e20d44058251195a11640d981ad04b609840da85bb0b7e30442e981a3135210cc652869f80420f147928408834706bc0d9897d17b616ec1d381ad0346182c30189c90c5e0cf42a785db0d5e32ec4e386cb0d3e431a405c83508b206b40d780af14e20944608807b1596182c3018ad510162b4241ac45904a220d24c4c02500ad20d60d989ab035e2a14608807b1702182c3018b8b1712202e19e854f12ee20d4405498583b62eec5274873835a06bc554486fa1f202761d083ab04aa02743c185d10036132c1e447838f0602741d583a104aa01dc11685bb074e06cc0d785bf036221bc43980a3000e002c03085cd130a015c02a84010bca08224c2c05f0b7616bc1d381b30b7e0eac108840b0bba45ec23d81d9184e2f7c7b981f50d0a26624b7c1b3035a26b45c3487387560e8400b825490df02741d583a104aa06cc0d7886f0b9e000c439496b84ba330a439c3a707420b446fa4783813a0eac1d08255045a31cc66a8ca50bee21cc001800712c602e4189821d0eca3c5c3c14963835a06bc0d88961825621d6254811490e706cc0d7886f802e028a04ec3ab0742095404e886d874e06bc1d081b11bea045426682d08e4b06bc0d887251be920360088bd48fc706cc0d68a7a8fbf12cc7ce4725856e070c39287508f07070c15b8df48ef300fc4b746098202308a0ecc1b3035a07622c4c699137907160e28df48127094404941d9958a07644d380b5131507660d981ad1ff1024e049809d03b210b4224858883b30ecc2df85b7081a114c04e80930c120762325c1b3035a00b413c80cc8c1306dc7d042ab8b7616bc0d683a10b7e0e6405c80c9065507662db85bf07661034229809d0c06182c304824904a208b421683990fc6098c0ec84550556319c635919f184d0aae11683a707420eac1cc87df055632143c18bee855717dc79b89c306261edc05c8f171e02147c0e183bd1e2612cc15b864b055619ac66541d9876616ec2df862f0bba10040ec880d0ef217dc437821d062602e428f90430f6e3c04436486f8ed63dec436d17b077120366338c6b184e468463d47e38b6e16fc1d9840d08a6024c0d981ad14f610b42df85b707661034229825104920274049822d08aa11dc8d38257015631ac3ef8779874e0e841d5839917de32143bc89b28fbf08b42354589845a31f42358c7d0fbe06dc79d8bfd19be0f9c2c4446b836606c4012846a8fbf2ff463e8c970f070fc44d944cf827e133c08a47478f8e327454d4651861a169e14c820e8abf1454824455b87ca3e22290c6af20122eca22fc55b0d750e26288851709590e062008409002a3faa10bc50b0ab617020b4c375025d03ae0128128817f124c229855f0c1d0236207853f0fc6022e3ef852080a70f3422f404982760122025c5d3039d0126024804b034e06a40d289cd024e277405f837510da06ac4b08025001a014c4e8829b0116) (ReplayFast.packedGroup 6 0x17dc117821d0eca3c5c7f2409d82a205240e3809d00be16bc0d981ad0b7e06c401280eb002a0fe4095805508f613540c08ca1186233042fb825f1e1105460e3805f198d05262db85bf038e01dc2298111013a024c05c805f036606b40d783a1073232841958cc7197a31bc6188171134210cc117800308d62fc2088c1c7012602e402f85bb036606b40d783a10b7e16dc1cc8111029244641958cc705562fc465e8c1302e201a422984331862036c20583f1136d05260d981b102920094009815100a9052604981ad035e05240da8003038e024c05c805f0b5e06cc1d085bf07560e64650832b198e0aac6438ac117e23de4609847b198230c413d845904ba036c4d54111838e027401085d9039e06d404980b900be06b41d0839903620444094832b1ef20604618815122322fc42d1897b1981054602f83a70756321c560820f04323302088c3a7075600c479140c98f5e209480d40ab82a23bfa053c5bb0b7e0f2c088409380be328428f897b1982029c0498533130a331c6098cbd0866410c7cd87b6814f17dc2998cc68127017c0538c6f130a017c65e80ab013a024c0338baa8157006402f897b1982147c0d681b1100e001c03380610256331c61884d51e0d029e03b805f12f63304650851f0b7616fc05580c917e2029c00d8cbd0223100c4d740a78376261465e80a7085a1c92053c1b3035e029c05180670f0503260d681af0362009400789608157017c0d981af045a029c2168449089e331c65e90430f6e3c041dc83e307ce2fc4007821080bf25ec055805f0a6e064202fc0ab12f6032465681c719be17dc02f80250222446463d81b1035a04ac34f80b905560c4c60c822f043a3bb43fa41c787420e6429980b90656263443940c9815625ec08081c880bf02ac4bd81ad03620324018912d05c604ac0e3810118aa017c18985370171017e0808c55015a2fe42d781b30b7e07246568873000601c402f806319be11ec60c85f701b6076420d81e318f608bc10e89a30ed6103c38a901683c71cdc0f190f8883706cc4d2896f045e078c87c8c7a83b3000c4ba41c998aa14dc4c541c7986e06440348872819325ec0558bf9192603240e3877b1dc240620e3c111000e25ec0558c93019225cc3f181ad035e040462a8df502de0adc18982b48323040462a4111874e06b41cc81b112ce04aa064c0ab035a06c416982db0d3e04b2055c1ad035e06c40558111019216fc2dd898512f610040888211039207640e38031005616bc23d8101074e0eac107839905a60b94336900709661334380819117ea2ff45ef822188b2407a0c8c1b3035a06c4110841b03e632d44cc8a0515463f6435087e1016215cc7f781908837106c64b4221836606c44dc8a4b00722c42108c1b3036226220ecc5330155071e08889630155044600189730c9602ac2df85bb130a25ec20081c70a6a00440e4801d02220e9c0d983ab042204045378be11882036c0fa8998838f25ec4c281c7002207220e3c97312f616bc2df847b000a16ec4c284010b6e044403b8453038e177c2e6886f0bfa2a0a0e3c1b3035e29fc54889b700f22d42064c875025902ae4c2897b0b7606cc2df81b1080202ac012801100ad02ae1d080b90732032419583ab015601cc820871f038e25cc0ec82270c4e18a484d83ac83b3090c43641c78062177c1388faf075a07940e38c3a815725ec4c281c90b7e16ec20083a101720e64064832b096213bc4c984af096613542d781ad075606c4304847b132a00c489680ab03b230ec346879e815706e40d981af0b7e16dc0f0822104460034088807714fe114c34d80ab17bd26561cc83a10172032419584b109de264c4bd85af0b7e11ec4c281c9095e12cc26a83d50f521ecc7808c5903b2095c1dd8cdb20d632324c9c3a7036606b41cc81b1005629b483a460992f626140e485c70b7e16ec2008399074202e406484af096612c427784d5065616bc1d381ad035e16dc1d581b108f60f543d48f010c1225cc1728129000e076430d82210142114c30841d9839216fc2dd840103b20eec6194609835a06c489681e303b21822064c3a7035a06bc1cc81b102e2001c095812909de0b942ef81ad035e05c400181b3000e06c44bd89850256264402b84d500de12bc2598071013a16fc2d785bb019201a44c985b70b7e114c2d7847b039226546198bdf1872300c219869a932b16dc2df8453074e06cc0d783a107560e640558a7f182e307422c8f86932706b40d78171000606cc00381b112f626141d3899100ae0eac87c8210932316ec2df8400931b0e841cc807100e60caa4c5c1ad035e01bc0b84985835e06c42659112930711047f64975835e06c443a4973874e06b41cc81b10002104c4b3c12909de0b9241ac06f044d08660d981ad0362009400980eb0256015416984d504311c0664d85bb074e0eac0d886b1106a300410783ed03e6281458b850905f61c043514835874e06cc1d581b1004a2ad2408c011036606c402a8057101707ac1f18fd88fc7190c32287e319ce1334322908f020231823f1c64309de401c26690bb0202317a34fc97b09de338212fc1b3035a097c34f87e300fe260c05a899c8fc706cc0d681af12ea02d44b9469f835a06bc03e80b100f6299a12fc69f00f6097a34fc1b3035e268c03f897c815706cc0d689b7158602c45df409d8156))) (q (q (ReplayFast.packedGroup 6 0x2eba0e4c4ed0391099e13381d8838f071c25849ab92fe0ca429b90669353132c84749a589de13b476a49a387ca40a44e049a1899a423a4ced0d7022926560b28114932717141f6907a883714d4038841b095d26460378bae930b144408a41c9839212c22b1c5711309058e1a28563031a00440b147399fbe01e439c498fa1f20952391c6df0c59014e2408052871f0a5407d438b8c1a42843084387870e0e2c1c78722931b13fc1da8f529317196c35847e18e5a1f824c4c02b002e3bd24c2c6730db915de32d86ac85eb140417a4485834a121405885771f6925f661a8f7892f7147418786ac8913122431b40538ade014a4bac1a90a121faa341c68320c516de24885b68d931b247eb883892e706f463b496f9362173c335496789ce12c24b1c33f06da076244fc4332039157600081c107760adc2ae489b8bba3da2437c303061e21bc44d817906060c3c4b181e312ce0024277812e90fb227c43e884a82f7211c3a2817a90df21bc43649678b721aa24b1c30f00120c0c287812e92c300ec46649558b9218424a3c9250946218249cc1f5166121f601e887c8f0f10b42e48786924707bc69483e51a5523f669083e51a3d227e01c803f10b9226e0028309061e133408c48998b0a1aea447c87310eb34d41f28d3690e70fb41f88eb490df00242c3812890db00240974811801204a21d4c895113a0f3444c43338666052c1d44807818a3b6a3facb290a8a2c7a3d7c1b705fe1eba3f1c1b722491c0e0c987030db91a8e2b9857912a10bd632782f50d451f761b590ca8f87070415687f28f6f04fc0f147af86ee0b923c1c1791842078a3bdc29304f51d96359860c8ebf144c8414737801206dc09590cd02611c96256857b095d1c7e12e86848e033df40e146f7836a10140c586f71a3e34841f286cc8def06dc0da818b03e6390c1f886cd925a1a862f4892a8317236446d85e7119905a60b481a082f317240da81b902f215842b1860d0c2a0a740c585948d3f06d40dc834104a91a6e00281128d1b0bcc09c445d88fe103c22e465f857623f20bcc179000a131c08d41799e4205e22fec14b02f905e62e481790bfa1852325c0af111d17f62fe8005036a0d2c2b186d50c4f2a9c168453b80f201ec47341798a761b540bc453b868e17f400281b503723d1c1d2830715b609520bcc5fd02f2147c257440b8b9618ba0bcc179081615842a9889e88170d1c2fe85c90c8e189c29d800500160f24304818b0146045444d88970816197c44a4179868e17f42e486470c4e14ec002800b02f204543258955128e154c7a689390c12028c205892f0cbf13fc1da8437097a1f543e1440b8b6616c4028840a8c1317240da81b90c11192e3668627868e06e403b81b504aa0a741d282d10daa1724790860c8c13183414e82548bfb1544845408d88fe02322e0c36f216d16fe00281188b7707cc5f245b7851e038a25fc01f0996017a190c27114fa29cc2ef822b044e07948ae8f3f0641042601881b705c613bc803812f026212c40848fbe87ef15f40f1408f800604ec089808f069a1f72108c57d0aa212fc1fb81e3042241c22dac02b033204aa2d7c3e708b22ae22d1c22f0385162e25984d50ab5150609d812a89a307fc10081d88853132402f43fb873a0c1413940c38b16030c24c81a107260e541cb837501fa03ec7d583fb00ce13b423d43fb893203f401280fb08522a841fd4429893203ec07e813b002211ec2148413022a138420f43fb827600441fd818b0226045426882d08853106c214809b02290fee09d8011004a138c87f81e30b960fec5eb8f7080bf017c25644dd98a2076a23ac49509422af2239c9230b9911ae00285cc88cb07cc8b3405f80be1502134c05f04d1111e02f8464842f017c10b441b80be11ca20bc05f1e89104e02f8c068807017c22343d980be0f621fcc05f0b690fde02f8474848b017c122424d80be09321d8c05f22d10eae02f8a8c874f017c8b843a180be441a1ccc05f22410c8602f911a847b017c11e42ab80be3c3a12fc05f0641096e02f8efc8433017c76f421180be0fda0f1c05f0b81076602f83b0839300cc0e3c05f0b8e0f842be9153095a13745ad41b38b8e00c417181e70d260c3432f85150d6106c619a879a835f13ac85d41ad800e015a0c8c5cf22a905460369162829b08b437b414980220452088c433208502763df89c281270f8c7e2404b8486012a02fc05f02222fc44bd8cc1013a024c0a4904108aa261465e8fa3095d0526299809c8223024c04e807322c9029e3af81de813b024c02f809d182601940888cc1014e092440340a79826003c00d8bf1014e32f2088c05f0126027460980b980663f4204ec05f0172027461840b98172017c663851f00be25ec660845902221eb441583d309aa0f8c1f6841304222fc2088c05f12f6330422c87bb082e10cc4c28cbc817325ec0d6805f0222321c0d9809314da30c44c58c4d198e16bc2df8cc108f6116405c80db17e200444c289910421044602f80931316313466385af035a16fc0d881d51582330404e8c3108f6116405c80db17e20094075812b05a6135440840b9836606b40d7897d131e05344e2409d812606cc0d6806b04ea3f9a049c05f012602741558c12813b024c05c83a10732027419581ad035e096a04ec09d02a2044404980b90626017c6508c6f17e2) (ReplayFast.packedGroup 6 0x1724254899482d705ac25840f58b9e17241918baf03761fbc26084b300d2004409d8a95004a02140c481c9082a07a41d980f503d6070464c874f0ffa42ec1f28ed30346412c4d240f580b601547d480f508010c8e0428189082a07a42e790bb09aa0c8c22b8d4d0c86106c69183e507aa1ea421e8c4e88af0c8c85d84d503d20f9c1ea87a91e0210f41dd438f83ea0702191d0bb010a062420a81e90b9e26940e484151a8e3b4c2e3823d21f2399a11ec69909c902862e98e6e810b021453b80a082d717240128baf02d61502042c645010a07a411e83e5087a407a11ec3e513aa171420883b90f3e3bc485e83d4814307a40508433010a173c85d908f09aa12cc1918da10c8608f2191d0bb0b92018c7e9818304cf0494554423d87ca1e04208901e8143021419181e8810b06240e481e90b9e068c0508085083608f46b781ef03821d2c78b8ee10fe216b42fb825721da360a11ec4330392425c2fb89ab1c9e07bc3ef908e810b02842e781c9034606240f485c721f207242e485c7010a08b411e81b3071e36746cf8d6f0d3213946788f03175e099c3f78d83096617dc22b44e587e207d40e084b59ede17d21c7c22d039210cc1c790970bee393c1388834871f10cc11681c9045e0e3c303897f1a650e3e2e48baf071e1fbc0f587de847b17246bb8e45086608bc3038e75132234aa042c1c9047a35dc72284330386181c7c087511a560f8c38a8025027600442728084847b07242e38031096a35bc7bb85f71b0609dc0378a8104e208f225ac1b3096a07243a8881b038639a4735843d153512d62198f7b077a10f6259908e8143171c87c80a0863b0b6c13041a38c8a190c53b8ed6814306240e481e90b9e0c7432185cf03d207240c4831d0142068c2e48189039207a42e7843d05a6172454a8063031207240f485cf05b607bc0e087510e9e3dec3fe84b50966189c7e944b58cae1a5c34887c71a95068e05085c903923f4c0188e4505b629dc73540a18b922a5403181c90b9e12d44eb8fd3002e060c40c802b006202846de8e45045a09240d18e4e896b17240c481c903d2173c4e4843d9362172454a80631a563f4c01584b507e207d421e49c983de26ce7bf81c0863b172454a80631cd20c747e9801717ee00ac74884b503da12cc1f88c98831307242e782b71366062420d89c913af17247e980170306044c09090ba939335bc15d8d9c8313171c87c81888443147c7824189939226cc15682a7056e07a42e7822105760f940c489d50eba17142fb8d87207a43b41388d7a844327244d982ad056e07a42e783e5031227542e285f7135635aa0c4c5c91fa6208c01584b3044206224eac7691ef627364e683d49393072420a81e90b9e106c4e389c8939f17143c08f7b139b135485f83ba9367173c20a81c91366106c4e489c703d1272676982bb1ccd271e85d858b211d2716259855a93670ab40f48433135626cc4e285f7212d27160e485c721f20c8c72749c389aa268a4d9c9ab03d210cc15481c90b9e0aec85d84d5138608bc4d949c393463aba4d9c4330bee443410e851f0ed612bc7bd9090935f04940bb481d88b240720bac06f211e14dc194810d02e90c8e85e89a2863b2ebc6a4426780de08a41138323063a099a40cc39f074a0b423f7c0110276045408c818502ba0b4417e80ea8d270ca48bf44b58306005c25a88228c4f005c4118183005612d625a86268a4f149c09b460787e207d47cf460588aa10b480e45598eba1d543b4870b1ef61fa41e983d5008a011c1dc83bb0bea17cc2b785090a8a20622a1c1f50e0a3c5c8ad441b8b8e43e20f4c5d1082a07a42e785c91d9a106c80682bb0a5a35045d78a9500de365c753822f038642ec847874f09de12cc3fe8a9b1d9d14b60fa83ed03821d2c77887070ff20f5402380450be617d427d82fb026e25dc293c80f0e5d106e0e48ec6882b14d420d84b083d3174429b85d303d217dc4d985cf095e12c425984d509de14b44bf85271c9a3aa475586050bf20aec54d8817103a3bc43a983d507ae07042f58411082a2f32296c5d30c0e149e35d86c10db20ca47268ea91d560aec54d85430cf50abe2e287691e2642241eb41e98b9e26bc2e985c90fe21fec3f987ef18b220844e18e6303d2390c15785272032399454f84ef175e00942a0816b09610abe2e382d305b60a9c73284ef200e1a4c259855883d3174c4d983cb0fe21fec62c87f31042270c73187e90b92171c01881b31cca1a6429382d3055e079c0f481eb04ae17d477783ed11fa264472645278ba6398c34c87f3104217143de85c7203619f426a86d9096212b428f852d0a4e130420e81e308aa3cb24e1c7ef1e2e26cc2e785c913860a9c15d903d1d1600c47e98d991e2e1c144e28d4303ea0fb48c480451d52036c1068dea938b36642e48baf071e01bc0f591891d51270e0e181c103d607bc0fa89c51386350c1c78e8a938b172400b8063152a2fdc69449c38b92270c6948d75175e08bc0378e729387171c01881b303ce0b4c1c78d45153626f6860901a871f171c83c80310b92004409d838e9367173c2e485c70ba2072476485d30c86397c15d89b30fe23c5c0e081eb03de07d47438d3f006241e4008813b152a0e3e7bc80551f5203d41c749b38bee26ac75249b180623f4a4d7c6450c8629dc76841b389de06cc80349ad80d2)) (q (ReplayFast.packedGroup 6 0x32c402f8c0f0082328c0d58459185a039c5ee8859193e0ee415884110fe5010e0208ca3035206ac1f380430e0e1e7c38287a91399105e86083d482830f9c60483d1083a135428f83bb096612aa041c05f181e010465181a9035606940418bed07ce010c384871d0282115423880b7185905060d48041194606ac1f380430e0e1e7c0338427085a44d2041c05f181e019c024800f004a020c0068c9f02f204046248535082e12c2041c4e1028204ba02fc9f70106017c2778cb880bf020c84784d500be30b40208ca30e1e2fb4011804900d206a40d38011101a00346408c9f05b621e408288908e270664075c13b01d51c3e1f389a48107327c85d878480bf27dc38784b30082328c02f8cb1034e06ac39a842d01061c5c1de470f8082328c02f8cb113ee14d425584d50ffe11544ca405f834e06ac0d2843308b2020c38780b6808301042658c9f002a021402f404197da1c4c2ec8c6903ea010426a907c8e271c4c60784cb0036113c1e4471397da06a40d381ab13560f8c02187090e26020c2168ef89357132c00f83c6934b06a40d583d51ff6010a4cac1ab034a02dc79983d6808306a40d590531ff601024c8c0491f5520d68a78042818b1264062481b957a18cc14b9020902f178c87c44498ba6437c2248251151611c420386108fdf40045e58c888fbf16e47a847c98b024342000c0010bc213ac3e1c4b1095a15461f091530afa15448b581e2854b0cbc1528a9d0f120c621c8c285066a0e423d1c34302ce3d6a201c33f0805135e3cb87c909ad1dfe2be849303c51c6614983a5072e0e62380c393073e09ea36cc5db0e451b161f2869d88b20f4a348c4df03c503160628dd88cfb190434c90e6843708bc10d465985fa0b941c982d08caf00747d240f7853e03da114c06f0486012c114822703a61c6414989628c0f0b6c80c455984d2089a2abc3ed206a3f922a1c97f21f643b2293c4510b5a0ab4664448385620ab44d9445183de10f63f987f11dc23c5c3f781dc8837024486b42e182320bf40d142b983d63e5a15ac3e50ab10a9e3a587c283e313bc8984085883602120f0c1f32032181c2fa41879ff6011a08ec6450c8638f2063d15d05c20de489640858392155c018843d010a173c2e48101018e0adc08e83e302d600445d7813b03d2023c08980570982131c15a808909d209cc0f18351094a061a08ec0c7055a0a9c2ab81b3039210f404285cf0b8e040408e8e051c02381c34c89d51006209c2f7901b0cfa18d426a86d9095a12cc0f8862a823b031c15b855703660724018843d076602142e785c702020aec15c904d1c7a27543a88803023a3454008813b03d212cc26083bb203e0c8c3cf845503d63bc42f983d50c6a13547d581e10c5d04760fa8fe50be617d434e811d095a12cc1dd901f0f3e120c3838fd50a4e011a08ec4d51ebe0f544d187a91e02150c1dd8d6709663f3a063c557039200c421e80850b9e04040638e05209a0f9408e852d1a29031e2ab81b3039200c421e80850b8e040432180c71c02381c1f2869913aa200c40d88270bea195c0f584b303ce12b416990ee818f190c0e48557006210f404285cf0b92040406383e302d600445d7813b03d2016c02b84b30982131c0f58f9d038210b43a787fd0cb21b1415a84e903c612943098f49011d0ad609d84b10a8202f40bec58102d105ae1f29050818f07242ab803103aa10f41d980850b9e040408e8405018e05ac11e8d10823b0ecc008813b03d212cc2608c9903d60c8a063c6430aae06cc018843d010a173c2e485c70202114434880c71ebe25ec25684b3020a042c64c83bb0e022e6454481eb0f4e1e8c14286e905f2069c19c81e70efe1ff4169811d0cb20ad4558854f06b605f2348c1b3087a021408080170a5a275468b8ce910361a442598a9a8d2312b426a89a308663dac68940c78062003406384b3031212b2063c03119320eec0f5879f03ca3bc41ea84d5096204ac2c080c702d11146008813b03d2016c25984508c4f009482f4557887a0ecc04281010392189c6fc8e0107ca27543ae881b0d2212cc260855703ba40640f587c71a0d155e08080850b9e381432182d3054e0b6c32b85571c0d1a4621e81010392021470085cf07ca27544138e05095a401c26a8aaf1c0d189e2e7843d0202021431383e513aa1d444018691095a07a426a83d50f523c041dd87df03de44ac3f7c2a703811f7e709878b1a111a4621e86270202173c04283e513aa1d743a881c9076612cc26086911c260aec29681c11a1207ac3e3c025002204ec1914691958e0a9c81e46278202173c04281c91c6a383c32182bb03de03d40e08e370e961d3c8038ee10ffa12cc0ee86570c0f0b4c2abc6970d2106260188f5f023204548bb8188887b0214080843d1f91115e0398244887b04042e780851fd2190c15d8fe903921744715843d0a5a343a21ec1c903760094008813b03d212cc260832303d607043a5874f1dc21ff454d86571c621a5c0d9869121523832191c05b00aa128c20041e98276004401284af095a046408a84e90692155c1688305074d068e6f8811883130d24168416b8392383c0d98e3681eb07bc16d89b281430fc418e4085810a062420a85c9064600945d7813b002201a407a816b09aa13bc0d184af09663f6c0508a9b102e208480d867b05a61b6427e86c28347) (ReplayFast.packedGroup 6 0x6f451d8a370dca15d43e2807700fa03fc4b441638a8a121c27f8a131442286c17886e506ce15d44c682bf0f31012632d865d061e01740248a13143228745108a1b05e2121c27f83b50a8a1b941b3857503ee1f143cc8077066e0cbc07d89d1142a008c0b140498cb619741878049147228ec51a8a37076a1b94243857503ae1f140fbcc7103de322a0ebc59b00b9012618782f1066a06f441a81d704ca07dc5308a4314b21b941b3830300921e6c3c890090fa21dc41198a5e84cb075c0de833505e20c3c52b8a53147e1b941b38303009216643c890090f1a1dc452a823380a6097411941f789fe0c3c24383b50a8a31c472f8c7503ee291452e8303079a402453241f786ce1fdc4ca87990aea296c520812713dd06c610785c70bb6197431d8601039a0e0432d85ff0782177c2ee861b0c2e186413f830f0d2e099401b84b705e20b0c0d88a29142e29345288a4b14920cd40de85450aea11fc0fb8c65009216ea0fbc3670dca0c3c17687990ec213d40fb90db0b77075c51e42c3850a0a0459b41b183520c3c32e865b006e12dc17881b117822d445e18b770b3e0cd439682ec836306a4187865d0cb600dc25b82f10b76167c39681b116f22f145a9833505d906c62cf87330a8a140c0d4847f036216945bf41b18b3e1cbc3b1850303520bc40d885a516ae06f416181f70c8e075c35583031759169637285750b4916ee02e8b550b76166e03b80fb004641720d8c1a90e66166c2cf8bc716aa0d9c0d8459f8a061a322cdc59f0d1912de5cb8a3317362e545c9850303520bdc372847f02e715d42a2817284cb09945cb8a3316d62e6c5ca8b930a0606a41b386e508fe15d42a28ad2870f211c36d42658c6a09942f88387050a12da1c3cb55133e2d5c59b8b5316a2140c01c80b308fe15d42a28386896f0cd40de8679096e34842f788030ed22afa25bc1a905e21de401c859b0a0626fc4d389b9136e12dc372836708fe15d43cc46799a3e07cc72145f1932e01dc2f882850b7517c60d482f116aa2d5c5a98b510a061b9423f85750a8a3ec22ddc2f1066a06f411b87750ee61cc42dd919b178d16ee0d486e50f2a0d9c5bd8b7716f2140c2a2847f0aea1faa132c2f11452285c5288a4b14920a041b38335037a1b942f8896d132e101c03b80ad046e1dbc3b887770f2216ec13245f188fe0a0417881ab016601f48c783908b370bc401c89bf134e267c3728367066a25ca2ccc2f114ae28645158367072114f60b4812a87e70bdc09c42ed8dca0d9c3c942c385ee0cd40de82c285ab06ac0d4896912ca25b40de8be507da07cc63c85bd18c90af63728b0a84ff176c187865b041e0e044d2865d0b8e18d430c85ff0c02185c30d85dd0bbe0f040e682ed0a1e14f415e8b2d15ee2c0c5758b2904fe0cd440a8b090606148215ec30f0cb614f43fa865d0d2e0af457f8af3140e2b9c5918b1f05e609fc19a86e506ce1f843c942bd890e151415e82d5165e2bb457c8b05164a1b941b385750f090b562a2848707e60b541e68ae9164e2bd4580833504fe0bcc4ca42d5876a397c7658e8719a217c4402875318b20b521f9c56f0ae22c9a16ac545076a121c3e287e7037e1ed40e0833504620fcc16a9018857b15141da8487140228244fe8a0f13fe28342ba827f066a1b941b383cd0fca1e6472f87d5057a12f229ec1a91412282c5038a0d076a0f3466642ed861e196c3fa865d0d5e1aa486d82e70c8e1b540f189ab090e0bb429e81a50352166c4f18a031416283c2c383b50cf22832176c6e50b322cb450783b505da0fb4668453d890e15943fa88790aca26445968af716062bac19a827f0a7a1e623fac4ff0a0e282a29ec5450a7a2c242bd88150fe926ae2b28991163a2bfc5798a0716362b9c5838b2309fe06a4240827f066a20543728799163e15ec29e43818bb6196c28c85ff0bba0e02107c5db0cba171c15086010bbe083a4d2c9a50bfe2c3a4d2c5db061e281432d8b130a0606a432e85450c32180430b861b1349196e32d8c4a8cbb0c2432e86aa861f147418786ae841f0c3410790c9041126965728b1116322bc457e8a050aea11fc37283670f0b09fc1798784932b1b941b385710f312646577836306be2bea4c6c48710f315144c64859866a06f47f847c58a8a13fc3f387c5086d20d672183e51c891e1619a87988ef31e143bc89ba8f0b00f401c8a4c8ebf2cb40eb8bb08e73001c097471d8bf2173238bc6e506ba2aac3c7453d8a7a14fc2a28b2a8a7b2c8429e8b1c8cf315c437283630cf233647ae46dd86121974168468786d21b72279c49d03c510e621c81e28423173c88b4043a11a46b479886871e5d00067db84f30bc2000480381c91dd608440214651859e3b9c32b86510cd11a1e2e485c70d0e2f62387c1831f711c260368244873719041cd8a9a8a6b0a1c39c441f8baa12fa20ec5c70cd10bb628182ec816f17342f0840881070f944e64043806645ac8ac40418086328c0418bed008206a40d584ad09660fc441a40838082264202fc1c9097d010e2658a6a808301042768caa8083010465183e500862fb4024805f0f3e3bc41ea84d51f55017e02f8ef100822734651405f8106010c5f6805f181e010465181a7035602dc61680e717ba2174430884d083a12543af841e816f06ac0d28ce5016d107681d84ae8107010c5f680490106))))) (q (q (q (ReplayFast.packedGroup 6 0x25ea0a9c1530b961a3c256800902561474437898a82a7172c34786950cda05e400486bd0d760dac095851d046e1dfc1f0834102ce054c12d8331034e24bc4a788bf128213e41e681630d0d0cc6444889d04b60ea444a868709f2058a0b3c1b902ce436212dc58f04b5069e1a085cb001205e435d868f0d2a1af41b5812b0a3a08dc3bf83e10cda153c0a981a704b7164c2b885750662249a0d3c5cb0d1e1af435d869506d60024095851d046e05e43bf83e102a6153c0d383410dca19b40db81b904b60da434388470e8a065c056881a84b722dc459833b115d054e43785c90372126c12d853106560cfc3588153077e19aa1a0c5cb001205e435d868f0d2a1af41b5812b0a3a08dc3bf866d03722544460895f128615cc0d286e706820cac1a188a30a9e0cec498849b05550cee27c83cd09020cea1a0c6e702f21dfc4a1853102ce096c0f188a3126211f42a784f9079a0cee8818796866f1a8c1b4870286130c244784331927a22cc4a184f915490c263c388e0847706d411d42378b92172c347886f0d7a1a541b582370c290af623481e2846f0d04126860884230a1415e412d801204c205bc6eb0dd2256204fc6cf0422173c3328309016e0d1c04f829d03b208dc1b89173025a15f424b86190b9a06dc0048179120e078a096c09f042202dc14e85cf0d9e1994184834703b208dc201836f0d9e084405b83470b9e1994184809f053a0764187812c846f1b3c11b430f86f60db435e412d816e027c2e78211068e1b3c3328309053a076437186330bb60c3c84f812c8607248c47e42f78d8215fc35e42ed834a06ac4c042c386d60b9204fc6cf0b9e183410886650612401c357830f213e320c898809e857f06dc2ef85cc813f02dc06582bf002e027c08a42bf8b6216e4229427f8af2439211bc6e30d7908ce2a9857b03c5054e28c8400816f173c367860f0cca084418480b722e63e341b8833f046d02de2e781530b9a05e400481b7016e13541d6846b03221b3c307849d0cca084411986bd067e09fc1958f3d06de04c213fc53102ce078c28e811484cb0db4319423389aa173c0c886cf0c1e1274332857f0d4e078a0a9c6cf02a609fc35e41538b9e1b3c33285cb02a63cc41874153816e054c1b7836b09aa04b20a9c211067e173c36786650c1e0c2411b40b78322173c367860f093a19941088309046613d405b91730dc21abc0f1868102f2173205bc2330b2e164427a8211059a06442e786cf0c1e127433283090c8e154c0f1857f0b0215ec05b8bd115ae2f4c363883310821abc3368686816f127427a855303c614bc2bd85810a621dfc2ce85970612191c27f8503016e1b1c41c883b107a1f5437f873b09760ecc22980771f86054c081864d143e27c452d897101620a1c0704153913a2a4c2e68153181502de1848bc916ce253c5318c0b016e040c0288037153214d44e54233846606442e786cf0c1e127433282650aa6078c28784ac84ff173c36786170c1d099610882cd0b9e1b3c3078665061245cc7c68371046f18ec0ec423384661b848b942338b52173c367866504220c24323857b046646b43574233928a253c474833b0a8e1b2210ac67903de34a2107c02f0bc243aa033c533084900660338019036a0c547c88a8a83ef174c1fc41d7864a07620e6c2cf1e3106f601790ae83631c1478b8f01008e04cc2ae41178276045a0d6c00302e717542144163908a1f6c26d413985e612e456f87d6822f000c0d640498182452201fc03f036a012402ec34b0db9012601f80050abe05e40f1886f13161c9201fc71d0b8e176c32e865b041e0e0413f863b0c3217fc30086170c3617742ef83c1039a06c402481a905ee141c01f816300ba045c5a08b47168a05cc5a141178cba196c0eb803f05ee141c0d4865b0cba0c3c08b81390e521cac397872d0e6621043e087d30f6a06f45ae8b6316ca0ed42a287ed097a0f34323916116d106f61b382ed065e06f40fb8b4d169e121c2a285a483ef1b941328b59090e151421b87e500ee15ac3d18b60837b09945af405d82c6197432d81d7007e141c17b81a903ee06f419a883511fa017410a90e305d9085632d875f179e0c0c80486ab17a61b5c1e681d906d608945db82151c9d07de01f850705ee196c32e81f7174e2e841b3857502722aac39441f7807e141c17b81a90cb6197418781f70e521cac397872d0e6621043e087d30f6a045c119836705da0cc411b8b9d04cb15d436d42378dca121c2a284370b4a1f9403b8b910ad61e8c5d14233973e2e941da85450fda12f41e6864722c22ea20fbc03f0a0e0fca0b1c65d0cb6075c01f850705ee06a40b181f716e62dc45b68b6f02e71b94243817283ef00fc28382f70352196c0de88fd00ba2e0c5c78b85090e15d409c86e5066a06f439587310e5a1dc41c887e5046e0d7429f854d00ee2dd45c687a3150d0176187805d066a06f42cf872b0ee2166c11b41638a0e06a40b141d7807e141c0d482850502058e59e8b3916762cd459f859f090e151439985a480930c3c024828505022842024c65b0cba0c3c0248a2f144628c45158a11145a13fc17886e5090e0ed42a2857510b207dc3e2836306ba01fc5128a2713a60c0c76e40498cb61974187804904662fa40eb81bd1432058c50e41d79472075c51a42338cf20fc447e41d7890e0ed433c81f702c6) (q (ReplayFast.packedGroup 6 0x11f4145831900ee2fcc49f82eb0ade09b218cc42d0b9206d40dc838a85bb0e741d281b50372252c5f9807700fa0954474428b836a06e427d85090a02252c440894517e601dc03d807d020a095444640538502040a01ec3070512081c081837d054a0e741d285c90372172c16e803d11ce24d44c7860d00ee1ad43598685015a20c489c403d90261c9c40487b108fa172c249849b0c5e3b6c056803d01c6014c46a40e3801200140db81b5063100f61ce83a5036a06e414580e101c601dc01e825511c90b7640987270512040c103839d0b9611f40bc81b7036a0a1c16e8493093618bc76d80ad01c2038c03b8079006e082c0cc818d111600f444a405391a2014c466431b82be1b02183c28902060df41528207060e25dc0048005036e06d449a849b125617b446c83198616015c105430785124214216897705d717243b2895285bb172411686108513081c43780b702060df42d582a5073a0e942dc847d0b9206e42e5886510d221ac27d828910a6263c1ec860d10be1acc43385670a7e0b74409848905060e3442a85e71db618a44a380ad04d90b76437886b016e11f44ba884b06160b661618850851321a423e85c90b9608b414486110c6e124c24d88090c5e218442e87b11db602b402942a5894a172c24c8259018218ba146c3570549081e0818207050342ec89c4259836e06e42e58499026218ba103c5b90d5e06dc081837d05ca06d4056846901de08240ec832d046e095c30f80c104b2081c4a688d50bd2252a103c0b70502081c48a895910d60c1c33b81ab051a0bac00585eb125a126c21383190f2a0d5c16c82dd036e06e41e78c7f1d010c664078976860f06dc1838e8502023852183c1ab051a0bac0da81ef03e639742db82d785ae4632103c2c3040e17a449f42c38bd221a2103c20709360a562f686a0840f081c2f48934840f06ac2b784fb08fa09b414a86b3058619d44898207122d0b0e27d91910a9617a44ad42958bd2254a140c0b708fa236c46888d910a213ec2b781ab0316126c467820711ba09b435988d684db117429f906484b30664081423788d2002400585cb01a2129431740ef88d20024005826d01de0342103c54b0dd643d436540b18162229c059884e816302d40588854834f002400284a5094201620c9c3cd016633fa0b7c0090016033424c80d682c7151c2a5893282a7172424984970c1904c614a827a8257002400281b7036a4472081c103001204c40db837702560c0436f82e4825b06dc0da81f303ea36d2081c103034e04b44a8836902c61a8c0a98009026204ac18082c303262472081c1a7025a25441b4816f02c61a8c0a9800903720f3c16d891102560c0416186bd123a040c1548904820706dc18082c3123a06d432c81030cc622744a28549066504b63778153036e04b439b816f063219cc47d800902560c0416189210dd212b435e83890aee0b941cb8355060e069c0d281b50cb2096411b8207020a0cbc46f828111450c660a984ad025a00240db812b06020b0c35e83890aee0b941cb83550e6e05bc18381a7034a06d448f895d11f21b94377865904b208dc1038105065e236c450828185021e3c0a5831a860f054c004813102560c0416186bd0d9e0c1a0c9c31703261d141c34307836e054c004813102560c04172839706aa0b0c39b816302de069c35181a5036a25ec32c823704b2081c18c86e50ce6247c47c88db062e0c1a18cc1a5124223ec4ae88df062e1ba4183c28107461e3a12cc0090a8108de48586731211058e198800902a6069c0b78307046e04c40db81b506321964095830105ca0b0c0d286a30e6e0e5c0b185c9217644c425684b30a8212fc0828207066e39046fe82591242052c4514337836e0cdc7408e831a4e39f42fb8ce307ce27e219bc1a504b2248445188df029607b468642598ce6247c47c88db1212096438b4331836e054c004816f060e04c4095830105ca0b0c1cb8163036a06e41e78e4b0a82081c69781ed11be19cc46d431982a60024095813106020b0c7f1416382c61af211bc30702de054c0048737026204ac18082c30d7a1b0c11b831911f619cc0b188f8863306dc73f81b91d3a05e42e5825d1bbe18cc23c84690f6d0c1e0048307027e04aa183c1530e6e069c47a895106d21a8c0bc8307016a02bc49e88650932078c621857d108e25243a2815703250c1e4a883690d462124621427f860a08ea0b7c00902de04c212dc4a50c5505be0a981b904b63a8c0db8e85034e002439b812b06020b0c172835502de055413f416f836e0024095830105ca0d5416186a3001638a419b819302de248439f81030f12242c1978318846f00242e5823684b7096c256423787be146c11b425b801204c412d86bd034e054c00481b702560c0428b82e50aee0d54080830684ff2484476825d04fd0c1e3518337032625444ae874109f6136212dc15304b50bd61b68701065508de0bc80090b96454c1fb83e0834f069c45a88c1116e15c40a980090e6e04c409588a70602145c1b382c30d7a15dc45e867309f6158c26c8844834f054c00482f5034e08dc36142f582a6096c35e42c3836e0b0a12dc009046f06dc11b87dd026108de004812a834f22dc4608009000a002c35b838506ba069c45e86730ac6211437e82f5115204ac1a581b5060e1b3c16841a78012054c09581638d9e) (ReplayFast.packedGroup 6 0xf42c38039007601f424c80c103c6026c06e80df89c61f7a060c1e30a22039203ec0c1007200f42c3817900fa2ffc1be80df054a078a06fc0c100fa00f4071811f0a1606a203ec03b00fa00e435a80c101be20c415140df80fa00ec01c837d01be102a03ec6c3007200ec1b780df00f9039607d80f9053e0e9a06fc1b7037204c2060c03b007a161c0d0913906de1b0a01dc03d09c200ea052c1b503720d3c160408d8a22142c08c407d8b9618ca01dc039018200f42c38179046e078a01cc03d023e00f42c38179036a00ec03e8349021e00e4437850f011a01740f180e50d7a0df489c80ef03b100e60da807d00760d2401c8395013e0b4201cc03900fa00ec1a4817901be057c072818d0d7a029408140df807200f42c3817909c2423c0f181a1046e187c08140b7836e354c6aa82db1ab10296002800b0c0217fc052407d800a046401d80df02be0df40938351007201f401e8587042e04bc05b886f0d0502de004800500ae040c0db81b50c7e02dc0ec412f8d9e049a03fc07f094d037e01d812706a200f40978f5b1f9e04d41be80de826b00f42c3812700760d447ad8fcf042e142c01c81a107b218e423484a6824f00ec09385be825f0dbc1754127807a038c25486bb0d820df4175403b8016001401d80a3007a161c0bc81a90a1611340f1403b807a05e4002803b0d3603944ce812709521b02093c03d0b0e05e4002803b036a1a6c4ce850b03c600e402e8639020503960dc85c0816f082c1884079807a05e42e486cf013e0644307850b09e500ee002803b011a044a01dc147001200e4002805700fa049c05b82e90012001402b819d11b62324466887110a2222c37482fb0076123c03c812f118501e60db8339050e01e40728ced05ae33ba097c6010c062374467854b067a1f3c03d817e816f049c0048039000a015c2e485cb10fa02dc09785ed112a217403d807908e6180c472412f90d6228403d8079126e180c47541278072040e14081b70012001402b81b50416062a05bc1b7036a0b7201cc03d0072161c0bc850d03c6128410c849b0b9206d40dc85cb071618ba01cc039007a047c00581790b0e14340f1849b000a028c052834d016e057c1458fcf01bf12a436140b7800a002c01e858702f214340f1849b014a12842e4860d00ee037c05b811f033a11f410c837d0d66040c0d080ad024e04d43428959110624fc0978934826b0674435884b10c2217c097c5090ad209b2093c8670d0a254a081c37d036e06e42e5819904c618ba06fc03d02f208642c3850d03c612842e5862b01be21bc01e81790432161c28681e30942172c341862f01de268486840df90de00e401e85c901be0df434181d90da2133433540df807a161c0bc850d03c6128410c85cb0c5500e601e858702f214340f1849b007212842e481b500ba1832046c1b500ba21bc01e8bff011a1a0a01cc03d023e161c0bc850d03c6126c250847d000a172400581b50372040c30681610c220d2c40c8f471e9209541ca82e700ee028c0d0810f015a049c01c81350e5e1bfc06f82d910d500e601c816c824f221443885e9110500e628181370e5e203c01c885112ee236201cc039058621aa081c03d0b0e05e428681e3094208642e581990372066c0db81b5020620648114103807a05e42c3850d03c6126c2508160811b00140da866100ba038c08a407d824e00f60bc8005036e06d4081803d00fa02340f1812f0a3a1454436837505aa0b92097c03d02f202340f1807d0206423409742eb800a06e41958343067e044a174c1b7036a082a16ac6a50345050e2e581430c5906a60028114833b06ac0d4884a8287180414e825f0d7904be0a18009027e04ba0a1c1b70aa9023608181b90b02163417586bb06de0d140ce832a80fb023403e803d020605e40a1819d03c5064e43e885112c221c203ec07d011b040c1ce828b05d600f43c1407d801201f4046803d020605e4002819d03c6144c08c416d90fe234c01c8862811b0e741d280090372172c09782fd011a1c3c4c7408d90de002409782fd007a05e4081819d03c613d41d282e90332428c0dc8395036e09ec2e5800500b60f7c183816d0c66023443888d5119a234446288510076064a046c147020600140da82d510fa02340718112811b00242e583df000a17240db81b50bfe1acc1e28303124e24b42398929124a15bc374808c82db00f4081847b0c3a1cd42ff816c860f00241d290a303720e540db827b10de172c002805b031621f4317847b130606dc37b89230d990bae2c0858d0d850ba600482ff025d0b7667681ef19d505b61ce839503721af435d816d06550a560da918a807b18e401e407d85fa04ba029c07d00a6239a145c1b9218505862e4912882bf05840af86c2807b00f42e58103036e06e4316862b08d20de4249826312a90a2681981be85030a544ac85eb125900f636f803c80ff124c4aa405380fa014c446407d80fa01e403f407d909a01f444b420791b2232446588c70dd60ba2071c161063501fe42f80538a7601fc429403d8c72040c01e80ad050100f6103886f007a2564144839d074a06e42e5805311d6263c03b868480a7081c437803d12b20a24081837d054a014c49b849b125a038c2f5818a80a701f4342403d840e0a2418388130e4e00f402980ad05ba08dc234842d035621bc05b839d074a))) (q (q (ReplayFast.packedGroup 6 0x250c4ae8957123211fc13683010a12221a03dc8b111ce24ec46781a5066a0da41084059807a014c2868179009217240f1849b0895014e029863b00b201ec01c803d02f2172c054809b8b061614315405980a60e942dc863d0d620302029c0b71336030407280b7019e00f4288839302f202340f1805900f6266c0248039001206dc00581b50372172c252849d092e037c13d86330136014c25485370d660c2407380c3025a037467a40e79192233445288db11a22374428835f0a0a1ba40b1848480a7002c2578177020a014a072c03d016e1444067808d02f2078c1ce8049007200141a2825f0686046c25486bb01ce187407240e78b92183a02cc009000a01640d380ed04b1033e01e80b70a2205e42e580e703b21b8c07981e30b06033a079c6e301c503be31680e9892e18ca073c13d016d0396252849d0c3e014a071c0490b92172c31c862b09261842067c265014502de03d80b6811b02c41a280a280ff0d44046407b807a05e400281b50b9601fc1ca86e306e60dac35e862d0c66028c24b807a80ff00f40028123023200f428585cb009200e40bc8009000a06dc00581230226038c25480e505ca13a40f1807f0c7218bc0738edb093e033a073c04912a901fe24c8493092e01fa072c00b048a012401e81790b9206e42e5868b09ce3c6c40f81e306a20cac31c81830c5602fc30840e38b9212fa070c579032d031601e81b7036a206417e865908060b44345834b0d7902de0048039025102a60f18511102102960808da6814700f42bd842a80a7001400580a90012035c04d80531aaa04046a740998016002406b800501520a8c04d8053016d01f60f180518a2204a2024c039007a05e4004800b0372012403e829b0132028c10c850d0946078c2bd858501621b0c0b8834f06563cf41b680d701fa014440840a3801200e40628005014a016c051812a818b012403e80a501e6039c01e81790b9614440f1858301620384300862e814b029403e80c501c201240748099007a05e400280e30c02187c05886bb03c6104c4c240e3809201f40748099007a05e400285cb2026161407140a580fa0294024807d013200e401e817900120014005816f01ae160c071c1e3019b142c4c240a58536172c20380fd093218ba051c2ff025101f601c80090016029412b80cd007a01f428680050a22015c2d485c90b72111c287850b036a06e42e582e90326038c060860101461994301863307ba109c04d86df19f233fc67e8cf51a02340c68283e503de17dc33e40e3807a01f4288850d0012001402b82e90326143c01c800b014a095c06681b719ee026c06080a3807a01f42e4850f000a14442858049001606d4300861d0cca180c35d86bd0146059c1ca81a281830a040c540a5801200f403e850d000a144402b850f0072002c17480e3014a03041408621019e0382071c03d00fa14342878009000a144402b82e90072002c22a80cf018203860db81b90b96098c18786e30c0218aa060c8ef11f217b446240a591a22314310818a80fb00e400481b7036a01f414c820905fe44ca03ec0a500fa180401c803d02f200240db800b0372172c06080df04c618bc316872304321acc257865b0501037e067847905790306052807d0c0200f40bc85cb072a1b8c31586cf04321ac414040a580fa18040248077007206dc0da81b905da214446c828f014a0a44367860b119e1224342880f015a098c76d902106da3d1c10340a591b212441478039114a231405780e10e42210439e80a50d6a1acc46588d70ada05641b240a59886237a03ec1790162078c31c80b100fa0122046c6bb02ce1af203ec5c907b21832024c03902f200240db800b0372172c02486030c1602c403e808d03c6054c067862f061e098a046c1b9036a00f42858511013e02340d488190b290236002808d007901f60da81b905360b040528595068e01f2058c03d0af62262052c0490c1605e414d849f0d3e0bdc0f1407d807a0014285811a809306e40da80490c020a74304869f0b2a0d1c360803d000a01f2024c1b9036a00f42e485cb071601242c1862e813702c44598861015e23ca024c1b90b9606d42e4860d069e263c1d28161007a05e4002804900f7078c10b8511034501260da81b902c2172c2e4860d069e263c40c829904fa0e5c01c80090716002c05280cd02f211f40249181031a026c060807b01be038c072884f10d2215c0d2835b0dd603ba072c039016200f40bc81ab01ca02bc47b88f3043217ac47740e5807200f445d88a90dd61a6c14681231155038e07281ab01c622ec45388a90dd60d64077c2f1065e3cac31b40e5909e052c42640e38296192a06fc8ad10b602bc476407b837206d42e4860d069e05e40c683972302029406180df1aa236e46db83171126216c03d891a81bf06d440c812d01bb06e467d8cf91a060c5c32f40c3836e06d46d28cf303da368a060c8a510a2231446788d9118e232c44580af065e052c2a6807b17d5026e004803d02f200142e58059043218ba03ec4a9023501260da81b90b961724306834f131e0e941c581430072002c35a86b302ed00ee08f899c8073026c01c803d0076012429b807c8093172c02491390c65026e01c80c302f200f42c38039007612640f1807d0a72037a03ec039007a161c0bc800500fa12640f1850b0a220454002800902f2) (ReplayFast.packedGroup 6 0x132c0f440c99f2e3dbc0e0405f9c4a021415f805e812700142e6405f89aa38440e38e25019238b411d8e03043238e402f80351c66406c41387690996024c1ea4219819238b426a8e11038e389411d8e030bb200d47198219085108ee01a8e3303de3f641f1801f099602141e340c9838e00d47198e1109aa0f948958fd91c0607ac32b8e390192017a10cc0130042344c71683f1201d071e7088e2505b6017e2778e3a80b3171c25f4035806a017c7164035876608ec10c85e5006a13b42de81c700b2456428984ac843308ec70884ed04aa178471d86ef1c723894050821884ab1bbc71c803316920f8c12a8e3b200e15448d542559c4a19b416d826104330864689423b9c06389411485e50bc238442768e3b0dde38e411bc2bb01e908ce32485f4845313b401987c2844313b481f4219839213b402c8fab00ae0dd41728217858a453210ac0851bf9084629284c481c70014071419787fe065a103c5db0dbe423428a81a683ff1ecc62c87a90fd207cc80c86710be906f60ee83e5169502462b08091031903c6078802703fe01520dcc005001901e6423874500f106de15d84cd1c3906d6254899c8357177c0db8a78835300ac0358aa0834f1a3c80a8694819b109423180cc834b007c83e84cb04320f0a07fc52320fd025e60a8044809b0a7c24f8097009a03fa0d0c4cb0955067624d84008337006c7d3419787fa078a0cac43f0871064e2bd85830849063e34c84b48317176425f41878ba212fa0bfc1e3055623fa0bdd00709de12cc11084b082f308540fa867882ef11b444d4171888a10ec0f1416f83e617ca0b6ce9b020238620b3c1011bf1058e12e8be682c307e40fd81d882bf08bc3a98f4e818716e42d580c282b3004c0e74131810a04c42e390f91ad90326064905a8263072409841538fd23c5c1f881f50f16459a0a4c13b029104be34c812f0be9052e0fa9166828707bc12e875682730e3c09bd03320a504c604285cf1b2204c409b80851b2504de09383b3010a1a646c683e513aa200c2fa81eb03ea03f4677413583ea0fb48879052826306cc095412f900620047bd8825137a0eea095c085025635ca096c1eb01f904ae04281270b9e07bc6c88d8d07ca04ac3a5879f03820eec327910f010504ae77081db04ae1fe477885c707ca0f4c41485f2824f17440428d8a82471e9c3d983e507a60f544e08c09077615bc23f86f50a8a13dc7fe411f896607a202dc13b004a045c02d829f017a08241ca830510f6044a08dc3f103ea1d5c3fd87f30b8a1c343a98c590ff23dec022804720e640642f9914b050e122c179833522ae0d7c3ca411585de155a085c4b31f11041600f88368207135428f8f0681fb311c3e340fb8c8a1fc207cc0051e6103ce02186df157a137c7748639055503be0c780ea81cf171c3a8876b23121eac10d40e58ea21d7456e40e3801e3e9a06bc02b01ad03862b783cd09f2135a06fc4d121b9037678f9068819f0fc48a340cd88de078a062c30b22f1030e1ec861281831d4c55d40b785760e3a058c0050bba29e2054c3ed03e61fe441f40a383da26ca04cc2e3204902361f28417195d01fe3208f4280fb140c09c407b805e3f1a03cc36901c101762e9822880b3004c43b4057804a1502029c0132221014600990d2809311dc0de403f8bbe09da01eca7d14e500e680d8a9b0d32433c32a867b0bea12342a3836309fe0f5c2ba8ad2801706d41d5800c80130fb40f9818720a500160028009009216a403c4009800a01240c8800b000a00f40bc8008801700f40bc85cb0016026c0f1400b8b5600140248078801312740f182330b0a45ca002c03d000a0024287826e80130024028803f0072002c03e4009800a13c401e400580ba0144004803f007200f40db81b50372172c04c800500fa002c2b285830af602c404d863305420db413d85ff0412014c1954009872601fa002c03d0a1a1444028803f001200140db81b50b96082c02c862b0256015c403862c80b300fc01e851100720a84046881080a300fc01c80090dbe1ebc899803d0dbe00fc3d78585007200240288179036e06d42e581e300f6016204cc86f20c5002e0bc80090016172c0f180a301de06dc0dc8098814711a412d80de81330db43bd405d807e017413f8005022600fc0db81b50276082a02ec03d000a0174066807c811b06dc0da808b85fe082203ec0a302f2038c0f1405d8072028c01f803d02f2002437186df0fc601f40bc81b7036a172c02e83a500f718f4149862f0416086409d812a80bb1f8c004913300b306dc0da8208807f012401c803d02f200240da803f018a016402e82d104760cb41a4834b0d7a1b7c34181290a22042c0f1807b114a22f4455808b0bd222ea03dc5c900f6183c045c61d0c3e127404c407b834a238c48a88c9121a224448782850dd20be41ad85490bf9017601f80c5007200247e64059836a206401c803d036e06e42e585650b0615ec2c280b10146023404d863300ba258c14a836d04f617fc1758053815a051c04588b1127605ec621403f809200e401e8179036e06e42e58053043201642d585650af6161405880a3011a026c319836d052e17fc0ec832b04f600fc1738147015a022c03d89008117022c05481950e861d143e688470db6250c22e8956811722cc45c853f08ba103c04587ca815306941c1836906c2)) (q (ReplayFast.packedGroup 6 0x38da07ac1ef01ea431415d875d0ed23dec8cb82e682370b6c71b82e31c7a0aec2968ac7023e345a07dc1ef1c52388c13b83e50e961e7c3f983b9037e104417740598b8e0bcc2ed8dfd0bba38040ef8e0704da0b8c70280a104fa341a02ac05b001a03ec02a811b00b208dc17b42858b8e12fc710423785f2176c11b8091050a171c3228287897e38c2142c64705d6388211bc5f703de0bc40a190310b8e12fc1684055801a016c07d811b0b8e0ba4006805b01f6046c17c80550b8e179417640558b8e01542f082e880ab0bf402a41b78bba38da02ac5c705d217dc0198eeb09da147c29284ad1e2611541ed851302fe0fd402a411b823606dc11b85db0bee0a142ef825a846f046c0db85db07ca0f2c11b8091050e0bee15682b113910a1e71482770f3e40ec04f42378bee0f94119845903de0bc4143900320620b6c11b41b7836e177c70441b79c2e176c70f821901ea06dc04f411b8bb60bec08d83018bbe1774707411b82360bf62ee8e230c8a38da08dc1ef0bee050c3f890311e2e3c7417e8c5718a6046c13042fd8bee00cc77584ed0a3e12b478984b308aa427487842fb9c3e386c2f28e0905c6086217cc5c7097e386217bc5df1c190b461688d0e85e317dc2e287690fe21fa438281f507da0114818869d1be50a161f285c5159a1da4259869d095a135482985df1a120a146d240fb80b600342ee8e0101f6176c70340fb9bfa37ec2e380fb03bf177c6fc40fb8bee19143f98ee10b8a1da407d8f0105b602a48a281df1a0e368c12b82f105e712fc6ff42f1a216115478a8d5b011b10cc04642ed897e3832175c41f1c4d0ba625f8e2a81bb191416d80dc84b7096c70a42e79c6a0b8e266809e85c3007c15e413f88b24042028c5d5003e032c26982c100a20f2424d84090b6204fc20d84ce84b31a640fa85f4826f135408ec1371fc90246048811d1c51016e083805a847b0c7c06f405b80b606cc11e4233a03e0f4c25987ad095e1eec837405b80b638a410ac085012508360fa8751100608cc1c7418f8a4a422a02dc23d001a024c02d818f012608a412c8085041a36a422c8f65203a0786219813080b7024c0c78093001a08a40f085f700b507860de809101261fcc77887f1042a09940f08153010a388c362823685bb11644da406180c2005c0dc42d99dc23bc436f81dd03b60b4c12b8f2f179618ca16bc44f1f5902de3a480b685ab15fc0d342d19b560a646b1419b8532357a002c00503350b0e0028fa68583001481742bd800a3bea152c0051359010e0028042854700144c4429d800a25f203dc00500f505960028164853700148d64299800a2f7214bc00515290a560028f66852700147bc4291800a3db2146c0050dbe010c07984d509be115426e828d04ae1b6211ec23d051f00142778042851b17e424b82ab0d7503ce00280f284db01ac0328da304da356a02dc0851c2d00d601a80eb1f56161c02d428b8266267211ec23d020f0014083428788a238a2142c00517ba09946ae428187ca1df213fc06504f908de002823684fb00145d7407d871e07d403e804684f70fc41c781f5056e44fa13bc7f91c4607bc4bc426f88662702130c00504c109b6219881c84cb10cc84b426387ca04ba130cdad1a222f746b2425b8c8a382a11ec229047a38dc7038e151c6238a41f281bd1c7a275415d87511e3908f6114823d1bf2383c70683e51c1606f4064ce130d320aec06484e503d603f46844255885a10cc89d8d60847b08f4002818f0b9908f6006823d037a096c12a821884b70eb412c81ef07ca27543ae8803218a3e5c7134259810a388a12ac0910bee1fcc3fd87f11de21d4c78080831c6a08d471142198432387211ec005042a173202ac00503de17dc0a190311b5601546b142379b5234345ee8d60843308dc70b41e1810a389a0dec00514f1063e0428e20812319143208e268117000c032813b011e044c08c90d50449017e1678ee709a6199a02ac0171e15014600285d5002a04ec5d784d307921db408c8349012100e60e0874b0e9e3bc43fc88210ffa00e201ac1170c4e0a7c045400d80aa062c02a818f001a389401a8e110bc602140284035806a38cc716818f001a017c80384b31f5603f416981eb0379063e006818f036700142f181b30b99063e02a8d13031638447168005001a401c25980351c660f9c1dd879f1dc21fe40f08f30801b01540c58055031e00d400681fd01f900360028055031e004c012800d00be3eac02b837505ca0b140478f8a831f095471d8d131c5a389402a805f003a1bbc71c818f0966459c3a381eb056e02140e8418f80be12b202ac00500be015425684b31c4a380c01a8e330dde132c71c8e2d05762b1c70885e3010a173205ec2bb1771015602a8e2d083e02f402f8088817b380c7128e3b00aa38b420f8e39057600d47198d1303ea0e3c1f6818e80ab38ec71280551c06017c01a8e33076602f41f282591c720aec06481eb1f560b7c00887c7027613040d140bd9c4a38ec7018d1304b238e415d823c8147091c112408982763eac265821880ab380c7128e3b1c22028c16d82591c720aec02f89b303d60014012801100ae04ec5d78fab06ea015432c82e5017a044c1d280891f51096602f86ee8147344c12c8e2500be1bbc71c82bb0145096616d8e2484ab389411dc085097d086600f82e0838f) (ReplayFast.packedGroup 6 0x8bc2198f828247120c21e40af80d60b8201cc0e500723dec0574115831e05fa07dd0951d8502ee22a80d91f9502d622a89b4816317dc13240638c863b6201cc2551ffd00d616d875b22890006000823b0069000603180c90002015401a8039016200040648055008202d432280bb14ee356205dc22f05660ab465440b58bee1142059c3e321e60462058cde9216a271c6f7406380720324000805500c6150c6ea40638192000402a89c70192000402a8015216a375a01cc0c90002015401c804180c6005c0c190bb04ce0a4201cc0350192000402a8039008217dc12e81ef0a4d010612e80fb1b2e307c60d81ef0b5a3b8462c82a7024614dc7758d9a807303240008055007200546c08d85051242d46c14039806a03240008055010a02c401c8015865201bc29b8015217500e601a80c90002015402080b3194e07bc85d89a109da13bc26a8ea91d4a3aac15d803881670a2421990bb211e268425983bd0f3e1e9c770875309da08d413b40b1810a02c419490ed0a6e0eb431286c281633a9c85d908f09da1354259855b1d5901e62ed86df105e207a01ac0c90002015403c8537217600d484784b32176135429b81ef1ba6334c0588de30166379427580f9051a377a059c1ef0c8219f481883e31aaa3bac14b8987215a377a058c0b1083e377c2ad8ddc80f301e4064800100aa150c05a85db020e02cc12e85f70b5a1d64776821f062614dc40f40b3835e02ca05ac0bb04ba17dc4b580fb028616b4116875d0eb21ef4776821f062602d429b81150c8220c46c941159062364205dc537211e3bac26580b2816b3e3484c8190802b05d400a40b39d360a2474e40798192000402a8de10a8607bc1688e9f0eba1d544b580fb1ef63c5c1168d8f03820adc4168823085a113c25983bd1d6d00d60ba806f065200564d781b88003075400a8001006a00dc10580790202377426584bf095a401c2ea84d51bca378c34c813480f307b401b83cb028e0ecc1f3840500f22a8c89c916d022a063c623845502fe1b0c3e486390c6101e60aa8157161a2c5435c8b1900f2310a057c4d5217e194a01ac001002a051c080803519f500a6860905a8003005401483b7006e00040e484ed097e12b437784b3036e04046f184651bc900a600a802902d233fa014c015028e00a41db4015802a051c06481d50202065c11481ed0166082c05a81870796063c20288730d3a1ea43d9870518b2011402381db03ba02bc099825705a62a8c89c916d0d8608ac0018065036a1ce205ac459017607b408083ed05121a7474d87a9099612fc2ea87e9200e3a842fa86991d4502ce0648015032e08a4080818f028e0754623817f0416061c1f681ed0796101475b82b5022a16b422a80b3016a095c4cc8aa3094a44e43184229820234e414481871a69065e00a81d5041605a40cb8101030e07b42028873188e0b8c1478ebf1d821aa434c8b16818718e40614197820234dc0b4c5dd045103ae3208eb881d31b7c2ed80e90db100560808014806b063c00881d5188e09f4075803502fe44e424a84a10b5643443184015802a065c0a3818f0022009409d8c4701d63f444ce817f227245b42d586c3095205a20cbc015032e116405d828907423a6a144c1ef08b20f9417782890d39065e064801505a21d743b48f7b0742020c75b40eb83aa015c07582d909d2065a075c0110796075402b827d01d603f426a803505a6202a161c6411d7d0056161801484a710cc12942e784123ea200ac015028e0754012827d0022063c7e8813b006a311c0bf899d07fa1334139c0fd07f608240bec39f103209ca00ac2c3002900a6014817c858700a40a3817d9dd613b409d817d09da015a00ac2e7002a0754794818f0a56065c16142e783aa3a7412e8011031e07bc4b5827d006a311c0bf85ad045a0f8c0ce84750eaa064476087e91f2e3afa16cc01f058700d413e40bb84ba0b0c38d80bb02aa055c65f42c38bee1d9c3dc82c31dfd064e0f7819285a341b474f42c382b62f8a13bcebf01f207bc8628ed6843345bc0bbd1372295032610c8533019212c425782450a1601c40bb82c31bfd05de1228071019205dc1438e00843304040ef80c904320a1c72a421982ee395c064c7091566105413b80c905a2032413b821901f6077c6b142d183be36aa161c4c30882033210cc0c904ee14cc22b84b1095e386427784c90432387a13bc277050f14cc258858b095d09de20a8177050e032413b42878192115c0bb8e1a850b44c403384e109d205c2140d15f0f5109de6b280fb1b5903be37c8f3505a603ba136c1f3019d09563b480e4846f1c7c02241df8a663ca20dbc1011bb9064e2ed82d8823f005c1614023804600440dc411b8d9e18642d040c9819244c47b5850b023614cc03380cd0c46117a08dc70908ae44c47b5850b028e07542998171032611bc37086c30d7617fc17a863081f708bc4b540c98a66024c04dd1311ed6142c84580cd02e217ec04d405b80d609d411340598bb606da02ac05b0b8e003402a805901ea03242ef82ec8193176c2ef85dd0602385470583e507660b8c06440f580b6176c006805b00aa016407a81ef0b8e0a1414385c705b626cc15d84bf05c638ba07ac05b001a015402c85dd01ea024417d8e291c4609dc1f2879f04aa0ee207ac0590bba03ec08d81ef08a2077407a875d0502)))) (q (q (ReplayFast.packedGroup 6 0xc40d98fd11d8a042c6c74117803e00c408b81b8823f0fb412c4005835608540438d2f00ee3a840028e9b07ce00c404c811f1d4635fc085c1f522de30547cb40979ed6042c8984005810e08547508d2f00ee00c404c80051d4635fc06d83ed03ea025c7cb41178006132c0d684bf095a171c0c440898022177c265841f03120222083c0310641030e018811e810f00c4039c073064101de10a807702d2395a03bc21502d2061c75a807701363af42fb85df057e415c0838117007e3c0c6238087031e09340bf86d30185045e0d582bf1a6e223c0fa867d159e3b02083cebd1bbe084c6c68203020e34dc259908f00ea2032083c5f7040608040138d36813714cc2ef809b057d037e07c8ec08037006c0b94077842a05a474e81871bbe395c75a807708ae3af41018f651b1901de69b80150bbe01da04ac1011c01021e09d8f03012901de1389079007a3cfc01f83990392037c0458225059a3d1a036c01508ae0152030c43321c1013e08584ae809b45f4016ca7d009a05a403b802d1cae3a7476085f71fc20afc0f5804f006e06d4818864120ad013e15f816900ee00b47608d3720ae1904026816900ee00b474e85f7045500b603b811700c200b414c81170b8601dc026840d0bbe3f8415f81eb00da01540978107009e04c411780e70e2a1ef41188433010e240a118cebb0c8206ac75c412f9cba19040de8e5a813b364c3208d90805b045c03b802d00c33a8c3209081057d00b608b85c300ee01340b4802d04f2177c7f082bf03d608d41188c3b054218bc22a806123121d2c778809d025e34d211ace5d0c8206ac72d412f90e60f4a08bc077022e3a8c8a18fe1057e08c416981eb1d360f940974117822e0a6403b804d0bee3f8415f81eb046a40c409842358bee1fc43f485df1cba06ac0838e5b176a395208bc077022e3a8c69791431fc20afc16981eb04623a6c1f3812f825e4202118c5df020d045e0268077022e013415f8fe103d617dc016903100c3018409841179c9634742fb85df043a041c72a40ed831e05fc0768116845705a472b802d03ea40c40308d8c80ef0134206803b00db3f8413c802d00d208640368199204d013602680771d8a05a475e81ab1d86177c8a18fe1020e0b4c0f582631d6d01de0268076845304046af4227a176042c84742158bbe08520afc769041902760af8433013908060af825283cb12cc0634151845e0472068cf4b011d01360268f94818b00440629177040241740a28513064501b67f085df04f201a40168c3b053e43da026c5df00da11c413c8151005a034402681e48443174c1d8861081c7009c071421f89322a3a0a0c7b30f7e1e9c0a0421d87ce273a04cc4ef06fe46bc3e4809882171354085421b80e2203210cc02d052906760ce8610841f3964104c0c91c81081e1f68ef2840710cc10c40ab85660ac405541ef852637b20eec22f043906de0db8e7283b709a419286f283930c94138823c82fb00440be82e701763ea2063c13b0022068a051c271007e028c06f4095818e02540ec40a3863e028a0e3c13b0022131c0d141c1805239520dbc0291c9905661018158836319143208ea080c7018c76241af802a065e080800c832719140c940b78c8602da0c9c6411d85060e0808e8082eb07d41f881b082df0404718415b80de00ea0abc1011cb100066e680011b7d053e0e885a703a504ae3208e5a824f076413580de80bb007402e40eb81d63aea079c265205903c632286431bed03968a38d9081c3081c25640d98c8a190c74c40d3802a3a6a044c6ef0111030624080e081770c2c1fd40ad8b9e44ba04ac00f01e1006600c8448805306ec014407b8bae1942027cf27045e04c2024c1f307e22f9c11b816e805f177403d8477009201ac13a802f0c5e034411384a1009e02548c1402980520004040c0c900ed01e6080815680ef04040724051802a00ee0808054807303cc07c402980f200a401c8001019200ec1518d8b024e12fa01dc1ef079607541f282a31b1e17dc09582e3032d00a601c81ef000200ac06480771f8208bc3a587511e2e43a46618ef10e2a1ef416982570fde01540c7802900a217dc3f88f2702b6053c5f1808108aa036406880d3000602b4265803b20f902b60c98ebb05c603aa028c00100560f2c0648eb70326014476281c7015234e2014c1ef07ca00a45fd4039800202b401582a31afe01ac16080231b1600e467740ad830e0004056802b00ee07bc1e581d51d3601ac0ba80c11f32223c69a87b30e16011405d83d2815b01dc0f78001015a0f940c78c4702fe11f40c1843304de3e4c3cf82311dc21fe481e85ad0be60d7c81c828283070ecc1e580010192075474f806b007205d469c40e58286015203cc169030600040f780e50bee06bc2fb81ef1f8208bc81887510e9a3c9c3de8eed0626086c12b80791d82190475f81b7083e3ad20dbd11502210396000802b1d3a03947e88d8c836b363414c8d36835f063c0158c47054605fc6c6846709da083c1ed86ef1b260f8c0cbc67d1b2103960158e9d00d6008c1608d371d6a223c0728433214d060e00080c904423af20bac01100d604ec0c1871902e9060e09d80110f8e189c2d8850d0a2616d44ce417584120fec17f87128257364c09580f882af1a4c02a415581f23aea0a3c4330f49050e29b810da11e0a4c086829c826b) (q (ReplayFast.packedGroup 6 0x8c02b83d507c6039a02bc4d500ad01fe04780f903aa01ec84790bb0b16135400e8187012e17dc05282db01ba01fc1498dea81bb097456440a5955a07ba04bc1871d9a3b3c06e8035054a37a2047c0f9011e2b640cb408f83aa01ec0b48187032e17dc0b782db020238bc0309003025a0392046c1d501f201ec0b48187011a3a747568ea51d623abc16d8699011e423c85d84b309aa010433f8d83028e209a047c1690202386a046c1d501f201ec00e80e9011a025c74f8ea11d461a641f280a50f52416c34e83d309aa334c20884ad057a12cc21a8465056e34bc0e980f3011d029678087e922a23e5c8828d7e812f271c0ea80f900f6063c0b4801d030e025c0808e1d1c3e01846858c4702fe0a8c15e80ed0c7203440ce40979b5e065c1f2869d0f521ecc7808c5922a2025c86281eb062a08a204bc0f9031e3624623817f04a218e42268610811b075407c807b01d21fcc2e28ef11ef603cc0528e9f00ea023404b40f3a176135482d40a58b8a3dec3f98ef1043a065c03a80a50202342c046819a80f7133437782cf0cd201ec0a2900881d3061c74d80f91d560b6c7538ea90d32018469880e921760a9426a813f1ba903a60c3816c81a305a406880fc81cf311c07640e58202343a071c2cf003a42ac03d40dd9d9e3b340308d4081a708fc029821703b1015e02b8fab033e0b92065c199005604a2063c6df01d218cc3ef847b0b06069a062c1011c55030e01480c91cb102d61f6809a811705a404540a781fe110c0d286f0814704f408c409b81b60a0434e40998202025204bcdd3054635fa04ac2970019022e0cb8ebc81072df46ef405f89a63b9c06586571f1e0b3c02f860b12dd018e0c9806280a30134002402d805a0012000c2e300a2000400a8ab6800301440b48dbd1b8200146da80c9000236dc2fb80831b760f946dc80898c86273a041c05102d236f40028db50ba203e46e186410fe602a41d08cf480cb17dc725406187da0c72028c18700c205a40288e4f1cae05a400a809480a3018400280510192115c71f405180c2019404180511c99020e03283e5044e00ea032ce5500c2392c002820f08b20f9480e901f085a10cc2598d6d05c612bc0f4902b00ca092400b86b7185101de62c802680c30014147816900c2391473580c91cce17dc06e8e5680e704ac72e406180c2097406480730bee083c7308e6f07ca0b6c08080a7217a03d2039c061019201cc10780dd1cdd01ce03a845904ba02ac72e8e550c820f9472d86f9013e19dc4e240619c82390c724864500c217dc723841502cd0186885878108b213548988e46808b190403a400580ee001410a8db900c2396422c804500e601f61f2823280e711642fb8e4b1eca227c6b6406180ee0a1c022c005042a045c72a40278f4e1ecc04140058366011403e82151bba001403b8de5004e026c6f08cd30bbe024c84381bd0c8203ca013c5df004e01cc8c38271064207246f081eb044a019411680611aa901f6022800500ee085403e821b1dca00540d590bb211e1354259855b1d72362c74d8eb70bee01d441586410ed23aec073912680fb0014051807d0bbe01dc10a81ab008a022c1f289d5100602242e2809708aa116401c80fa811301dc1f280270796031404485f71d86026407e82b91d89022674f84590111028e04580050356038c01380730bbe009c03b803f1e06049c1cf80110276031c7d484b30ab6135402b8fab0a7a0604891408b800a011410a807701463adc04580991d3608c42fb8074814701dc00281ab008a177c01383cb00222034062813b038e068c299828509821084066409787ca407c259809f03d1022e2ef803f1e06049c01382710642091c045833f044902260f2901e810f01bc13e407d8bbe028a022c089000b001403b8215008a01f485682271bb9011610a800500ee01f40228459010e0f2c85d908f09aa12cc4478f86810f06ac22c8d351d720f2c85d80d309aa21cc1e8815f05e1011603e8077042a00140d58087012e0f9c0228ec3016a07d44ea875110061e2c2f9901f0c6a115455e40b5835601147618ec5211e12cc0a54097882a3ada043cd351a721ffc302873480fb26a4002407588b21f648024045808a1e7c77880b50ffd01161f39108807b1bbc0818fdc800b06ac002821500ee00f40228cfb1bc637840d980971bc9011601e8005042a01dc0228075010e17dc03e809703663aec1f3821d13aa083204bc64105e101f622c8eb907ce3d640a084310e1a1d4c03e901e810f3b0c75b81b31d8a0f9c4ea8803023d01d669c8d3b0bee11640d98d3d0c820aba022c03d000a084c022403d818601dc10a800503be00f41e591311ed61354259887300ea3e1c22a828480eb05446c5403d879634d443a8096800b08540028dd3035601dc10a8cfb1bc6021c6f08117215a377401881b31fa237946aa91510f3e1fe408f40058356001403b8215007a3a7c6978ea108b201d474d81b31d4626d40a987a880eb001401e804580620b0426582d700e900f603b8215022e042c22c812f04e200f42ef80e5079603dc22c81410e1a0f9c15f82710bbe00c483c8fd103d6011406d813081ef00c40d98f3f20f2311c7e88ebb0d5a03dc20288730b11039622c8eb90bbe09c41f38141006241e43868fd103d60392097cd3500623f4444f8cee821734e47618eb707ce) (ReplayFast.packedGroup 6 0x10c01280d1063e030c11c80d704460c9404080dd00a605a42e385d7018e0b9427e40dd804a034402183290012349c0808d0881af156402140d181a2041c02140d3848607dc2e9897f00c503460218025000e03440fd918681a3010c0128c8f01861bcc138804281870c7c0eb4081808606a40124065830601b2012c043042600940148065005243f400040258086030c0408015004903260808e7c804b0b8c0088ef7004a04ec13f817c8103010c06180811a4d030e53e80048103010c080806c80cb348c01a8d1c8087010c00480290102019404080430012030a040c04300520024040800080f300a400480c9006a3942021c079008502ee0b083b1208d01e62ef90f900a1010e03c85f7009234b42fb804307423a22021c5f7017603440218e9681a317dc0b48e8f07ca0ecc17180fd1d2a07ac7cb89d5100502ee2778e9709aa05a474783e507660f543d487e905c603f415c8e94813f040473f40799a4a01e41f4919304f901e673b8d25074239cc0b48e7507ca01e46e2869d0f523c043f491511ae20eec259809f1cf203f400781eb1f2e39ea03ccd25053205a473a8d25074239cc73b83e51ae210cc8a8879f0ff2268c26a80431cf60b8c07e82b91cf100d601a805902d202ea02cc009005200042068078806b00a40048001081a01e401480090002061c0c782e3006a394c2ed803901c201642348690806b002472683cb0002075416d80351a3600441528299027609ca062c1011c1d02ee00480291c9d003e09d8025001e0a4427791af0a5614f2056c2bb083e3a52055c41f020a373a050c16900e700a403980091cad01ce014800903aa082400480010546002472c8073014217147bd826f1ad901ce03980a980120296151800080e700240ea8209014200246b680731cb210cc4e186ee80e7002403980c901f239640f0817a8147002401480008143002401481871ca9027622a8038812f061c0048e5480ff45cc1b88f8c8027004c04b85d700fd023e259808e80ff0ec4165807e80af066402b409b848602b410881cb0321025e10282c6811f1164230408d8a3e013a045c1d90c760882041cfbd0d6a18c203fc5d300fd016602c896680ff07641d88158809f013c258407b80fe3b9c7ee807b049e461203fc01d099a0b3c7ee86ef00f60464090816480cf007416280a280c7007416280bb03a101662d4857b05a9015e03580d7043e3f9a004c5d30011011e1f880cf226e4542004c009030e07540b4818f00ae016422b85331ed6130403180471d7e19048d78ec0808f018c89884d51ed612cc2e180470ab603aa023d13109aa3dac25980470ab63a6a031c70903e2190c32285c31d6602ac078405983aa002402b81690b86061c02c83f900ce018c75a8ebf1d7a3634320843302f63b02031c06700b20fe40ea800900ae170c0c380f900c603ac03b809c80cf002402c801503aa015c07c8101012101660ea800900ae05a402c80670586037a033c00903aa015c02c80670b86061c07c806301d60f9403b809d00fe19040458d3b0532020c6f1408b87ca00d40ff86771ffd020e22c825d01dd01fe2e1818701d601dc04e807d08b20a8c6f2407788660f944d190891e21019e0d880f91d4501867bd87bd012d016600486430c8a170c07c8eb3015604046fb81430121015e26680e280130024024c533048a3dac260818f019a10841424047812644c426a853312ce1a240f186c302e20c4c0338455092e0f5c0a68610806b01dc80c40098ba605a40c3803507f200240238eb51d7a363421981a91bbe020c69b817704d9011e0048035008e05a40c7801507f208fc0c6807b075a020c0808e3500b202846884047801200d400a8169030e0312004c18f006a00541fc823f031a01ec00e80090092015c0d4806108b2378c07c808307ca009c6f2804719f501861fc818f002a08fc0c6807b003a03e4041889f1b22364c67783e70282011e386804680af0fe46c781a91bc2009c386826d010634e2024c009006a0fe40b481871d6e362c0d48ddd010634d444781f3013500260c78035002a0fe411f818d00f6015c02481a901f2020c00481011b6236cc0308cf2801300540c78169003a1164080816b0d3a407c3d484b31e0226742569151026613540048ce880f713340e64057806a005407c8083030e075403d807f00ad020e11f821703b6034a03fc1011c5e01846874057830e05ba024c1af006b05a400e8187011a015c01a8eb51d7a17dc3f985c501061c1c77087f91ef61ef404b8049036900d602b808d01f205a400e818700fe00d42fb8aad0fe617140808ee11ef61ef404b808b052605a40208d56811738dc3038260806b061c00e816903aa03e403d808d00ae01fc7698ed50142351c04590bb054a135401a8dee8117015c045407f9d8e17dc5be81011bce0a4c7154057811a075407c807b003a01fc02b80a5138e023a052c08d00ae024c2fb87fb0df61e047d9910b09aa10b422a84ad0962130415586390c22168411686b318c5025e21990930221023e07c818f02d2061c7618ec507ca311c0bf808f1bc20a8c15e80270e1a18e40238d3901a20674076404788ca07cc259828b008d023e1f28169030e09740478d3901fa07ac66b8f96811f07cc15a816280af023403f81d501f200740c381551d6e17dc55687f31bba3bc40548d35042e))) (q (q (ReplayFast.packedGroup 6 0x190c6ce40898262423c05284b3075e0224678404b815639140c38e87082a423c00a8537217643e400884b31cea01046bb8433015a000c8b986891d26191402540ad8c8602c2055c1871d0e10548478015002212cc73a80ab026a01046bb40ab85760b8c00140a5a24e00b2012c2930049028679c825e80af005c2658f29095a135428f805680cb03e40328e8480f307b403c409f812a39fa00dc09f1c1d000e00181691d21000e7418101010a384c07c80d901423a2c00d801f00220a4c00140a1810a03e406c800a81330a8c00b4003800602aa04ac003014101ce001807280ef000c03b403d800600f203ec00300f901160018044811f000c802408b8006081a03ac00300e90226001879c810f000c0ee408380063c42040c003016d01fe00190f080f7000c13240798006048a038c0030735019e001890280cb000c67140638006114202fc0030b5d01760018acc80af000c783404d80063c12025c0032015011e0018f128087000c376403f80061fea01cc0030fe100ce00184188037105470981011d0500467408011030e3a22008c033000605a474783e50022022474a40118022391c080800d217a006a019c0330022391a019c00302d23a3c74080331d120f9403d8e950c8643c42598101211e0032019c05f00063a040b48e8f1d2a190c080800d074234b485e8992802305a47478e81007200cc3778fdd099a13bc74b8645007e004409d827d029204641a48f6280733a0401986ef09de3a5c3228099007d00ce7408033008635e41178e77020200e4043800c80873a040808095007100ce74a80330006010c3a981bf03d6070c15b803f002204ec05986268087000c74a80330ff500fe001821d1a5900e601c8e971a5a00ec3228e808077000c10e403985363a540018d2d1d02190c10e40338c863a0200dc00302d23a3c740801b1d1200cc88087808067175c07c402f80061712015c01d0ba63ce4021402780061fca009c07f0025005e00b8025838a001200bc0a3002e0094051802703e23732013c003014600940b48dcb013a01f2012c1690146372c6e88027004a373a013c41f014637446e4800302d2028c6e583e5139e19146e340258146190400580179b92028c4d48b3280172b84001c0490006002c0128009002e0152012c049007e002c001803300ce009200bc1010099002e0058029002d00960248003032d005e0018049002e0034005800902ad005e00580090426005c0c38035004e0004015806b005e016c13a822d0002009472b8e551ada0f9c2199077223e3e12013c02900170124001800b0076005c0c380490006174c0318243047e09a437983250186022c31d80bf0105002e0138017007e061c02480251c8239f46b98e81003a002c025806b03d6011c6e340278092000c0dd8055007e061c0648049000606ec02a8027007e005c02b8101004a0f9c6b9843322a23e143cf84550ff20b8c01c8e831d0a24e47cb4057807e015c0b48e7e80af012400181bb0075009e02480030376015401f8182802f00fc0248071002e009c03c8064804f005c1248071004e00a402d8000804f0094013801701720924038803f0092000c02a805b000204046e38e7f05ba1ea40ba8fd0804f00fc0c380032172005c1098071030e00d40e0401780e200fc0c3805d0bee06dc02e85f7007e01e400b81691ce9005e01f805d0bee01e4024807100ae009400b83e705c60a8c0138e791b8a1d4c22c827b203e200c3c5407980e200a4052405d8006012400680710546040402e4071807e0124001800903ee00cc0cb8049001200fc0fb80330006019e2fb83ea807f01bc033801700e23ce401f407185460012033c00300ce01be2e9805080cf0144031801d007d015e72385f71c7d00fe2e9803f008700c4021913c806300c4822803f03b20b7c2ef803f02c2079a001c415000601e4014800300de01c40008e470bee38fc0338249004a00dc13a805680e3000c037808100ce05a41168015004a01c473a408180ce08b42fb802502d23a3c038c1372175019e001802500ce105403780710bee020472381691d1e42ec84784d509660fb409c8f89015a3a22040c003005201e60a1800080e30094001897f00ce10544d4806f00f239cc73b81431b8a05a473a808f211d01be084802c80cf10544bf8003009b01740338029009a00ca033ce4b0bee396202ec005000200a4019400783f242c2001c0030062001c2e9803f208a0ec40ec801d208d000e00e8003000e174c01280370372053c85d908f024a043c5544003a1f2000c00385d300ba073c12583b104be1b8c859405d8ba612fc2ed8007038a009401b85d30006053c037800900e207ac16785dd2176423c26a84b3018e17dc74a8e9722ce3a22021c5d301750086369824f059206141a940078042000c54b8007058a04f4089815d025100ce74085f71ce100860048025008607ac0fd830505fe0c2c06a80cb082a017404080670bee35c40238e73004206e401980b51ce9019e06a8009004a35e40688e8907e2033c383879f077612cc03340d1804a03540048d7901b6008442181b9045a00cc74783ed0e2210b478640438ba6010a063ce750ab639ca040cdc50bee3732021c01d2149009602184570049014e0808d26804b014c01280d30085014e012804300a6090c37982690da63ef430d90f880a7) (ReplayFast.packedGroup 5 0x192006c7090021002e0028025010a0404015800d003a007c004800b057e383200fc00d020207c47b584cd0121007600e8f0d014e03fc265801f133a3f14211851b034213a40ca400d8202003410a802b004a0024080818b217201dc03e8d5d0063116404c402d83fa062c019402b804a0214080816900120afc70740258202001402a80250e120002012c08501f201440808005000e009470f8e090c8a018a012c0510202001402a80291566096c6ae803f0ea61bec2d182a9010d008e0258d5c8043175c26682cf0cae024c07c841d061a148200ac169013d001e00a8029000e005402c8021012e0052010c015000e016400a8009000201ac0118021004a001c68e802d1ad900960b480150012395c1098035000d00860548014800f115c00a8029030e008400a80091cb239840038e6d0c86002a003c01504260a6c003800a8043115c0b48ebd002a00240ad845702d2008413e8d46804305a422b8ebd002a002403c8e66802b00540108025072600aa012c03100290086028801582d2008473f81690042040400a8e0e804300e40378021004a115c00884590115008601b8003007a00840274039804a00f40108e43006e000c0408e7c806f00f401086471fea00f40128037004205a422b801101f2024c746840507da0104721820b02f200e4116805b002e11640218b11085a046a01cc3ed037e04743a58f170ff200e433785f480830fe422b8040807b115c00880af00ad009622b8011004a015c01280170042115c008803d000601d4027c6431cf9009601090fd030e34a2010c02507ce008400b805b08ae0044027851f010601a40dd806d020209246b940258042005c035802300b6115c00883e500a63464120802519d9014e010801700d6008c0dd805300d901be0d4801680d309241218d688043115c0108010809704046b9401f803e03fc79484cb082a14a44ce8389032a06942134041883e026a018c03100a100ce0b480fc805b0f9c012c08d0105008622c807c800f002432280351cdd00160b48007030e10540128021000a271c73e40258a6e04340514021809639fa003c06f014a001c050802100620292010c0210149001e1258006800b00440a18017000a42ec4d084d50006190c047400582d2012c0168187004a001420a908f035601a40118e671d8e3b4c6a384b30179009600e8024805b00b404280a5081a00ac00e83270dc63d044f986010c721afc298821908f500b6020807108660afc2e9802d211e12cc1de87a10f7602740194071830e06ac764908f096601c404280a480e3174c40b801d1d96074c15b80708083061c04480411b29022602081ab0112)) (q (ReplayFast.packedGroup 4 0x14003851f0a66004400780210006007401780150f7a005c03382990045001e000800b001200140098003000e006414c8011002e00548d7801c802b00240b480750035001e25784b3000200240058013000600340028169235e0074003805d0189001e0008009001a174c0038015050e0042005c00f05c6003400090f90012177c001801d0016349c01d8014801f00042ed90f8801b0004004800521f2177c85c400182d2014400f8027004a003c00f800100a205a472280770019007e147802900a20b8c001801d0052014400f800f00f60124008401f80a200a400290b8801f00ac0148051001e0014064801e8057003c0288169004f390c0058072801f003c012c00b0129003e007800100a20a8c6b4400f80a20014014801f001e0b8c0018025096244c4256851f002212cc013802b1afa00c403e402b8052011400b8101054635ca013c02900220134218842f02d2324464a8e931aee19041518027008e01fc00b882108b6030434c83ef20a90096028802909d2138408a85b3004a004429981710199009600280510052007c00782e300960a8c00b802900a2000c0808015008a3a1200fc05515663572007c051001600a400a8d7315660a8c80391af0022005c00784b30a3e017c693401d8c8619047424007800e39c473e8d7300c2) (ReplayFast.packedGroup 0 0x61c000800b005a0004005800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26727 : (runProg 6 (evenMask 217) (s26727,get4 s26727 0) p26727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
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
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h89 h105 h116 h118 h119 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u121 := (R u125 (R u113 (R u105 Z2936 105) 113) 125)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s26727 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z4939,Z1023,Z1023⟩,⟨(R Z1865 u116 116),Z6018,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u118 Z2775 118),Z7402,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z4098,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5097,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z6401,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3030,(R Z7580 u89 89),Z3030,Z3030⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4434,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1445 96),Z5344,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6740,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3337⟩,⟨⟨(R Z697 u10 10),Z4768,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1630 32),Z5551,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2431 112),Z6972,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3852,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z4965,Z1070,Z1070⟩,⟨Z1901,Z6094,Z1901,Z1901⟩,⟨(R u119 Z2823 119),(R Z7434 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z294,Z4178,Z294,Z294⟩,⟨(R u96 Z1245 96),Z5186,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R Z6450 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u52 Z3067 52),(R Z7640 u89 89),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R u75 Z547 75),Z4550,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u125 Z1502 125),Z5385,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R Z2319 u61 61),Z6797,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3392⟩,⟨⟨Z774,Z4804,Z774,Z774⟩,⟨(R u96 Z1650 96),Z5625,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2467 48),Z7034,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3880,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1127,Z4994,Z1127,Z1127⟩,⟨(R u118 Z1956 118),Z6294,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2895 49),(R Z7490 u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z334,Z4250,Z334,Z334⟩,⟨(R Z1330 u10 10),Z5267,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u105 (R u74 Z2166 74) 105),(R Z6498 u89 89),(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨(R u125 (R (R Z3156 u117 117) u121 121) 125),(R Z7703 u89 89),(R u125 (R (R Z3156 u117 117) u121 121) 125),(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩⟩,⟨⟨(R u75 Z600 75),Z4642,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1547 96),Z5434,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z6840,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3463⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4868,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u97 97),Z5754,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2487 112),Z7092,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4018,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1165,Z5041,Z1165,Z1165⟩,⟨Z2004,Z6342,Z2004,Z2004⟩,⟨Z2988,Z7523,Z2988,Z2988⟩⟩,⟨⟨Z377,Z4314,Z377,Z377⟩,⟨(R u75 Z1403 75),Z5305,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6594,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,(R u125 (R u119 Z3251 119) 125)⟩,⟨⟨Z648,Z4733,Z648,Z648⟩,⟨(R u32 Z1578 32),Z5483,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R Z6935 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3510⟩,⟨⟨Z967,Z4917,Z967,Z967⟩,⟨(R Z1817 u97 97),Z5970,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2615 113),(R Z7120 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u116 116),Z4944,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1869 u116 116),Z6046,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u118 Z2779 118),Z7411,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z275,Z4122,Z275,Z275⟩,⟨(R u32 Z1216 32),Z5117,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R Z6408 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3042,Z7589,Z3042,Z3042⟩⟩,⟨⟨(R u74 Z500 74),Z4458,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1452 96),Z5356,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6780,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3353⟩,⟨⟨Z706,Z4773,Z706,Z706⟩,⟨(R u32 Z1637 32),Z5562,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2435 112),Z6980,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1093 u117 117),Z4969,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6117,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u119 Z2833 119),(R Z7442 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z298,Z4202,Z298,Z298⟩,⟨(R u9 Z1260 9),Z5211,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u105 Z2110 105),Z6456,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3099 u116 116),Z7649,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4570,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u125 Z1512 125),Z5397,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u105 Z2332 105),Z6808,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3432⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4817,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5642,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R Z7071 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3642⟩⟩,⟨⟨⟨Z173,Z3886,Z173,Z173⟩,⟨(R u118 Z1131 118),Z5012,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1960 118),Z6301,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2950,Z7499,Z2950,Z2950⟩⟩,⟨⟨Z342,Z4266,Z342,Z342⟩,⟨(R u74 Z1350 74),Z5274,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u105 Z2170 105),(R Z6504 u89 89),(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R Z3181 u61 61),Z7738,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R u9 Z619 9),Z4674,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1557 96),Z5443,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),Z6853,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3488⟩,⟨⟨Z927,Z4881,Z927,Z927⟩,⟨(R Z1763 u97 97),Z5777,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2510 113),Z7097,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u119 Z1178 119),Z5059,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2013 119),Z6353,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2996 u121 121),Z7536,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z383,Z4346,Z383,Z383⟩,⟨(R u32 Z1414 32),Z5319,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6716,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z658,Z4738,Z658,Z658⟩,⟨(R u32 Z1582 32),Z5498,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),Z6946,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3521⟩,⟨⟨Z988,Z4924,Z988,Z988⟩,⟨(R u52 Z1824 52),Z5977,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2646 52),Z7129,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3830,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1041 u116 116),Z4952,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1874,Z6054,Z1874,Z1874⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7415,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z282,Z4142,Z282,Z282⟩,⟨(R u96 Z1229 96),Z5148,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z6413,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3047 u121 121),Z7602,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u74 Z505 74),Z4490,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1463,Z5374,Z1463,Z1463⟩,⟨(R u112 Z2275 112),Z6784,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3373⟩,⟨⟨(R Z746 u11 11),Z4777,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1642 32),Z5600,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R Z6989 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3615⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3868,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1107,Z4978,Z1107,Z1107⟩,⟨Z1929,(R Z6126 u89 89),Z1929,Z1929⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7451,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z309,Z4218,Z309,Z309⟩,⟨(R u9 Z1270 9),Z5237,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z6461,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z3104 u116 116),Z7658,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4586,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5413,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u125 Z2337 125),Z6819,(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3437⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4838,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5692,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),Z7079,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3649⟩⟩,⟨⟨⟨Z185,Z3986,Z185,Z185⟩,⟨(R u118 Z1140 118),Z5020,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1970 118),Z6312,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2965,Z7504,Z2965,Z2965⟩⟩,⟨⟨Z349,Z4282,Z349,Z349⟩,⟨(R Z1355 u89 89),Z5288,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2181 74),Z6535,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u125 Z3191 125),Z7766,(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨(R u9 Z625 9),Z4690,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1561 96),Z5464,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6887,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3495⟩,⟨⟨Z933,Z4906,Z933,Z933⟩,⟨(R (R Z1787 u3 3) u33 33),Z5841,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7105,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4058,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u119 Z1187 119),Z5065,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2019 119),Z6361,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3003,(R Z7567 u89 89),Z3003,Z3003⟩⟩,⟨⟨Z391,Z4386,Z391,Z391⟩,⟨(R u32 Z1424 32),Z5330,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2234 75),Z6722,(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z666 u73 73),Z4745,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1602 96),Z5514,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),Z6959,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3528⟩,⟨⟨(R u52 Z996 52),Z4931,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u52 Z1834 52),(R Z5986 u89 89),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z7142,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4957,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6066,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u119 Z2819 119),Z7424,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z287,Z4158,Z287,Z287⟩,⟨(R u96 Z1238 96),Z5181,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z6420,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u52 Z3054 52),Z7630,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4510,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R Z1489 u61 61),Z5381,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2285 112),Z6793,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3382⟩,⟨⟨(R u75 Z761 75),Z4789,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1646 96),Z5614,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2463 48),Z6998,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3619⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨Z1122,Z4984,Z1122,Z1122⟩,⟨Z1951,Z6138,Z1951,Z1951⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7465,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4234,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1309,Z5250,Z1309,Z1309⟩,⟨(R (R Z2159 u10 10) u41 41),Z6485,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R u125 Z3147 125),(R Z7694 u89 89),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R Z590 u11 11),Z4614,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1533 32),Z5422,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u125 Z2341 125),(R Z6831 u89 89),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4860,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5744,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z7084 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3663⟩⟩,⟨⟨⟨Z190,Z4002,Z190,Z190⟩,⟨Z1149,Z5029,Z1149,Z1149⟩,⟨Z1990,Z6316,Z1990,Z1990⟩,⟨(R Z2971 u50 50),(R Z7514 u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z353,Z4298,Z353,Z353⟩,⟨Z1373,Z5293,Z1373,Z1373⟩,⟨(R (R Z2212 u11 11) u41 41),Z6561,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3211,Z7815,Z3211,Z3211⟩⟩,⟨⟨Z634,Z4710,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5473,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z6899,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3501⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4912,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1812 u97 97),Z5895,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2558 113),Z7110,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩⟩,⟨⟨⟨Z261,Z4074,Z261,Z261⟩,⟨(R u119 Z1193 119),Z5072,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2023 119),Z6365,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3018,Z7575,Z3018,Z3018⟩⟩,⟨⟨Z401,Z4410,Z401,Z401⟩,⟨(R u32 Z1431 32),Z5334,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z6736,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3326⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5543,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z6963,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3553⟩,⟨⟨Z1016,Z4935,Z1016,Z1016⟩,⟨Z1848,Z5994,Z1848,Z1848⟩,⟨(R u118 Z2771 118),Z7398,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,Z4940,Z1027,Z1027⟩,⟨Z1866,Z6030,Z1866,Z1866⟩,⟨(R u118 Z2776 118),Z7403,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z4106,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5105,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6402,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3031,(R Z7585 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z497 74),Z4438,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1446 96),Z5345,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6745,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3339⟩,⟨⟨(R u74 Z702 74),Z4769,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1631 32),Z5552,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2432 112),Z6973,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1082,Z4966,Z1082,Z1082⟩,⟨Z1906,Z6110,Z1906,Z1906⟩,⟨(R u119 Z2830 119),(R Z7435 u89 89),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z295,Z4186,Z295,Z295⟩,⟨(R u96 Z1247 96),Z5198,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6453,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3075,(R Z7641 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u75 Z548 75),Z4554,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1506,Z5389,Z1506,Z1506⟩,⟨(R u105 Z2326 105),Z6798,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3394⟩,⟨⟨Z777,Z4805,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5627,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2469 48),Z7068,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3881,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u118 Z1128 118),Z4995,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1957,Z6296,Z1957,Z1957⟩,⟨(R u49 Z2902 49),Z7491,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z335,Z4254,Z335,Z335⟩,⟨(R Z1333 u10 10),Z5268,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u105 Z2167 105),(R Z6500 u89 89),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u125 (R (R Z3157 u117 117) u121 121) 125),(R Z7709 u89 89),(R u125 (R (R Z3157 u117 117) u121 121) 125),(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩⟩,⟨⟨(R u75 Z601 75),Z4646,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1548 96),Z5435,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z6845,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3464⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4873,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u97 97),Z5760,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2499 49),Z7093,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4022,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1172 u55 55),Z5045,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u119 Z2006 119),Z6344,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2991,Z7528,Z2991,Z2991⟩⟩,⟨⟨Z378,Z4322,Z378,Z378⟩,⟨(R u75 Z1406 75),Z5306,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2224 75),Z6620,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u125 (R u119 Z3252 119) 125)⟩,⟨⟨Z652,Z4734,Z652,Z652⟩,⟨(R u32 Z1579 32),Z5487,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),Z6936,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3512⟩,⟨⟨Z980,Z4921,Z980,Z980⟩,⟨Z1818,Z5972,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z7125 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u116 116),Z4945,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1870 u116 116),Z6048,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u118 Z2780 118),(R Z7412 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z276,Z4126,Z276,Z276⟩,⟨(R u32 Z1218 32),Z5135,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z6409,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3044,Z7594,Z3044,Z3044⟩⟩,⟨⟨(R u74 Z501 74),Z4466,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1456 96),Z5362,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6781,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3357⟩,⟨⟨(R u74 Z715 74),Z4774,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1638 32),Z5564,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),(R Z6982 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3861,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1094 u117 117),Z4970,(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6118,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7444,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z299,Z4206,Z299,Z299⟩,⟨Z1261,Z5217,Z1261,Z1261⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z6457,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R Z3100 u116 116),Z7650,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4574,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R Z1513 u89 89),Z5398,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u125 (R u105 Z2333 105) 125),Z6809,(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4818,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5647,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),Z7072,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3644⟩⟩,⟨⟨⟨Z174,Z3974,Z174,Z174⟩,⟨(R u118 Z1134 118),Z5013,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1962 118),Z6302,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2956,(R Z7501 u89 89),Z2956,Z2956⟩⟩,⟨⟨Z345,Z4270,Z345,Z345⟩,⟨Z1351,Z5277,Z1351,Z1351⟩,⟨(R u105 (R u74 Z2171 74) 105),(R Z6522 u89 89),(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨(R (R Z3182 u54 54) u61 61),Z7739,(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z621,Z4678,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5451,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),Z6854,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3489⟩,⟨⟨Z930,Z4892,Z930,Z930⟩,⟨Z1765,Z5784,Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z7098,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1181 119),Z5060,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2014,Z6354,Z2014,Z2014⟩,⟨(R Z2997 u121 121),Z7537,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z385,Z4358,Z385,Z385⟩,⟨(R u32 Z1418 32),Z5320,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2229 105),Z6717,(R u105 Z2229 105),(R u105 Z2229 105)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z659,Z4740,Z659,Z659⟩,⟨(R u96 Z1599 96),Z5511,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),Z6947,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3524⟩,⟨⟨Z989,Z4926,Z989,Z989⟩,⟨(R u52 Z1826 52),Z5980,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2647 52),Z7134,(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,Z4953,Z1042,Z1042⟩,⟨Z1879,(R Z6058 u89 89),Z1879,Z1879⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7420,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z283,Z4146,Z283,Z283⟩,⟨(R u96 Z1232 96),Z5151,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z6414,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3049 u121 121),Z7603,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4498,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1466,Z5375,Z1466,Z1466⟩,⟨(R u112 Z2279 112),Z6785,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3375⟩,⟨⟨(R Z747 u11 11),Z4779,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1643 96),Z5608,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R Z6990 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3873,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R Z1117 u54 54),Z4981,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1931,Z6130,Z1931,Z1931⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7453,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z310,Z4222,Z310,Z310⟩,⟨(R u9 Z1273 9),Z5242,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2136,Z6462,Z2136,Z2136⟩,⟨(R u125 Z3134 125),Z7685,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z565,Z4594,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5415,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u125 (R u105 Z2338 105) 125),Z6820,(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4839,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z5699,Z1712,Z1712⟩,⟨(R u112 Z2478 112),Z7080,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3651⟩⟩,⟨⟨⟨Z186,Z3990,Z186,Z186⟩,⟨(R u118 Z1141 118),Z5021,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1972,Z6313,Z1972,Z1972⟩,⟨(R Z2967 u50 50),Z7510,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z350,Z4286,Z350,Z350⟩,⟨Z1360,Z5289,Z1360,Z1360⟩,⟨(R u74 Z2182 74),Z6536,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u125 (R u118 Z3193 118) 125),Z7773,(R u125 (R u118 Z3193 118) 125),(R u125 (R u118 Z3193 118) 125)⟩⟩,⟨⟨Z628,Z4694,Z628,Z628⟩,⟨Z1570,Z5465,Z1570,Z1570⟩,⟨(R u112 Z2376 112),Z6888,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3496⟩,⟨⟨Z934,Z4907,Z934,Z934⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5842,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7107 u89 89),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4062,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u119 Z1189 119),Z5068,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2020 119),Z6362,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3005,Z7568,Z3005,Z3005⟩⟩,⟨⟨Z392,Z4390,Z392,Z392⟩,⟨(R u32 Z1425 32),Z5331,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2235 75),Z6733,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z667 u73 73),Z4751,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),Z5520,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),(R Z6960 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3531⟩,⟨⟨(R u52 Z999 52),Z4932,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1840,(R Z5988 u89 89),Z1840,Z1840⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z7143,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1065 u5 5) u17 17),Z4958,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6069,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 Z2820 119),Z7425,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z288,Z4162,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5183,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z6438,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3055,(R Z7633 u89 89),Z3055,Z3055⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4518,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R Z1490 u61 61),Z5382,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u112 Z2286 112),Z6794,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3384⟩,⟨⟨(R u75 Z762 75),Z4794,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1647 96),Z5616,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2464 48),Z7001,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3620⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨Z1124,Z4990,Z1124,Z1124⟩,⟨(R u118 Z1953 118),Z6158,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7466,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4238,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1316,Z5253,Z1316,Z1316⟩,⟨(R (R Z2161 u10 10) u41 41),Z6486,(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨(R u125 (R (R Z3152 u117 117) u121 121) 125),(R Z7695 u89 89),(R u125 (R (R Z3152 u117 117) u121 121) 125),(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4618,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1534 32),Z5423,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,(R Z6836 u89 89),Z2348,Z2348⟩,Z3456⟩,⟨⟨Z883,Z4861,Z883,Z883⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5745,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z7085,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3665⟩⟩,⟨⟨⟨Z191,Z4006,Z191,Z191⟩,⟨Z1154,Z5030,Z1154,Z1154⟩,⟨Z1992,Z6317,Z1992,Z1992⟩,⟨Z2984,(R Z7519 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z354,Z4302,Z354,Z354⟩,⟨Z1375,Z5298,Z1375,Z1375⟩,⟨(R Z2214 u11 11),Z6562,(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R u9 Z637 9),Z4714,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1575 32),Z5478,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z6932,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3503⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4913,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1813 u97 97),Z5907,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7115,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3719⟩⟩,⟨⟨⟨Z262,Z4078,Z262,Z262⟩,⟨Z1195,Z5078,Z1195,Z1195⟩,⟨Z2025,Z6366,Z2025,Z2025⟩,⟨(R Z3020 u51 51),Z7576,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z403,Z4418,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5339,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R Z6737 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3328⟩,⟨⟨(R Z692 u10 10),Z4758,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1607 96),Z5544,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z6968,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3555⟩,⟨⟨Z1017,Z4936,Z1017,Z1017⟩,⟨Z1851,Z5996,Z1851,Z1851⟩,⟨(R u118 Z2772 118),Z7399,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,Z4942,Z1029,Z1029⟩,⟨(R Z1867 u116 116),Z6041,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u118 Z2777 118),Z7408,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4110,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z5107,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),Z6404,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R Z7586 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z498 74),Z4446,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1450 96),Z5346,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6746,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3351⟩,⟨⟨(R u74 Z703 74),Z4771,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1634 32),Z5559,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2433 112),Z6974,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3568⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3855,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z1090 u117 117),Z4967,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6113,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 Z2831 119),(R Z7436 u89 89),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z296,Z4190,Z296,Z296⟩,⟨Z1255,Z5203,Z1255,Z1255⟩,⟨(R u112 Z2076 112),Z6454,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3081,Z7643,Z3081,Z3081⟩⟩,⟨⟨(R u75 Z556 75),Z4558,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u125 Z1507 125),Z5391,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u125 (R u105 Z2327 105) 125),Z6806,(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4808,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5631,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),Z7069,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3883,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1129,Z5001,Z1129,Z1129⟩,⟨(R u118 Z1958 118),Z6298,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2908 49),Z7492,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z336,Z4258,Z336,Z336⟩,⟨(R u74 Z1347 74),Z5269,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u105 Z2168 105),(R Z6501 u89 89),(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3158,(R Z7710 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z605 74),Z4650,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1549 96),Z5436,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),Z6846,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3465⟩,⟨⟨Z920,Z4878,Z920,Z920⟩,⟨(R Z1761 u97 97),Z5767,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7095,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1173 u55 55),Z5046,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2009 119),Z6349,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2993 u121 121),Z7529,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z379,Z4330,Z379,Z379⟩,⟨(R Z1408 u89 89),Z5317,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2225 75),Z6624,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z653,Z4736,Z653,Z653⟩,⟨(R u32 Z1580 32),Z5493,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,Z6937,Z2401,Z2401⟩,Z3517⟩,⟨⟨Z985,Z4922,Z985,Z985⟩,⟨(R u52 Z1821 52),Z5973,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2617 113),(R Z7126 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),Z3828,(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨(R Z1039 u116 116),Z4946,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7413,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z277,Z4130,Z277,Z277⟩,⟨(R u32 Z1219 32),Z5143,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z6410,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3045,Z7595,Z3045,Z3045⟩⟩,⟨⟨(R u74 Z503 74),Z4470,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1457 96),Z5363,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R Z6782 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3359⟩,⟨⟨Z721,Z4775,Z721,Z721⟩,⟨(R u32 Z1639 32),Z5567,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2437 112),(R Z6983 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z4971,Z1095,Z1095⟩,⟨Z1924,Z6121,Z1924,Z1924⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7445,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z300,Z4210,Z300,Z300⟩,⟨(R u9 Z1264 9),Z5225,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6458,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3101,Z7652,Z3101,Z3101⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4578,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1519,Z5402,Z1519,Z1519⟩,⟨(R u105 Z2334 105),Z6810,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4821,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5671,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),Z7073,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3645⟩⟩,⟨⟨⟨Z179,Z3978,Z179,Z179⟩,⟨(R u118 Z1137 118),Z5014,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1966 118),(R Z6306 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2959,Z7502,Z2959,Z2959⟩⟩,⟨⟨Z347,Z4274,Z347,Z347⟩,⟨(R u74 Z1352 74),Z5280,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z6533,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨(R Z3184 u54 54),Z7745,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z622,Z4682,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5455,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),Z6860,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3491⟩,⟨⟨Z931,Z4904,Z931,Z931⟩,⟨Z1770,Z5807,Z1770,Z1770⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),Z7099,(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4050,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1184 119),Z5062,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2015 119),(R Z6357 u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2999,Z7543,Z2999,Z2999⟩⟩,⟨⟨Z386,Z4378,Z386,Z386⟩,⟨(R u32 Z1419 32),Z5321,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6718,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z660,Z4741,Z660,Z660⟩,⟨(R u96 Z1600 96),Z5512,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),(R Z6948 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3525⟩,⟨⟨Z992,Z4927,Z992,Z992⟩,⟨(R u52 Z1828 52),Z5981,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2648 52),Z7135,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z4955,Z1044,Z1044⟩,⟨Z1885,Z6062,Z1885,Z1885⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7421,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z285,Z4150,Z285,Z285⟩,⟨(R u96 Z1235 96),Z5160,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z6415,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3051 u121 121),Z7609,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4502,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1480,Z5377,Z1480,Z1480⟩,⟨(R u112 Z2280 112),Z6790,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3378⟩,⟨⟨Z748,Z4782,Z748,Z748⟩,⟨(R u96 Z1644 96),Z5609,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2460 48),Z6992,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1119 u54 54),Z4982,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1948 u54 54),Z6132,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2840,Z7458,Z2840,Z2840⟩⟩,⟨⟨Z320,Z4226,Z320,Z320⟩,⟨(R Z1276 u17 17),Z5248,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2150,Z6464,Z2150,Z2150⟩,⟨(R u125 Z3135 125),(R Z7688 u89 89),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z4606,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u32 Z1530 32),Z5418,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2339 105),(R Z6829 u89 89),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4846,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z5720,Z1723,Z1723⟩,⟨(R u112 Z2479 112),Z7082,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3656⟩⟩,⟨⟨⟨Z188,Z3994,Z188,Z188⟩,⟨Z1142,Z5023,Z1142,Z1142⟩,⟨Z1977,Z6314,Z1977,Z1977⟩,⟨(R Z2968 u50 50),(R Z7512 u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z351,Z4290,Z351,Z351⟩,⟨Z1369,Z5290,Z1369,Z1369⟩,⟨Z2189,Z6538,Z2189,Z2189⟩,⟨(R u118 Z3201 118),Z7774,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u9 Z630 9),Z4702,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1572,Z5466,Z1572,Z1572⟩,⟨(R u112 Z2377 112),(R Z6890 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3498⟩,⟨⟨Z936,Z4910,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5869,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2556 113),Z7108,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩⟩,⟨⟨⟨Z244,Z4066,Z244,Z244⟩,⟨(R u119 Z1190 119),Z5070,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2021,Z6363,Z2021,Z2021⟩,⟨Z3009,Z7569,Z3009,Z3009⟩⟩,⟨⟨Z398,Z4398,Z398,Z398⟩,⟨(R u32 Z1426 32),Z5332,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z6734,Z2242,Z2242⟩,Z3320⟩,⟨⟨(R Z669 u73 73),Z4754,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),Z5535,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z6961,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3533⟩,⟨⟨(R u52 Z1005 52),Z4933,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1845,Z5990,Z1845,Z1845⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7149,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3849,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4959,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6070,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 Z2821 119),Z7431,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z292,Z4166,Z292,Z292⟩,⟨(R u96 Z1242 96),Z5184,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),Z6440,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u52 Z3060 52),(R Z7634 u89 89),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u75 Z544 75),Z4530,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨(R u112 Z2287 112),(R Z6795 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3385⟩,⟨⟨(R u75 Z763 75),Z4799,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1648 96),Z5617,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),Z7006,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3632⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,⟨(R u118 Z1125 118),Z4992,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R u119 Z2876 119),Z7486,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z328,Z4242,Z328,Z328⟩,⟨Z1322,Z5255,Z1322,Z1322⟩,⟨(R Z2162 u10 10),(R Z6494 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u125 (R (R Z3153 u117 117) u121 121) 125),(R Z7697 u89 89),(R u125 (R (R Z3153 u117 117) u121 121) 125),(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4626,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1535 32),Z5424,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z6837 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3460⟩,⟨⟨Z894,Z4865,Z894,Z894⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5746,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),Z7086,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3668⟩⟩,⟨⟨⟨Z192,Z4010,Z192,Z192⟩,⟨Z1160,Z5035,Z1160,Z1160⟩,⟨(R Z2001 u55 55),Z6318,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2985,(R Z7520 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z357,Z4306,Z357,Z357⟩,⟨Z1378,Z5303,Z1378,Z1378⟩,⟨(R u105 Z2217 105),Z6569,(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R Z3236 u55 55)⟩,⟨⟨Z646,Z4726,Z646,Z646⟩,⟨(R u32 Z1576 32),Z5480,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),Z6933,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3505⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4915,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1814 u97 97),Z5954,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7118 u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3733⟩⟩,⟨⟨⟨Z263,Z4082,Z263,Z263⟩,⟨Z1201,Z5083,Z1201,Z1201⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨(R Z3021 u51 51),(R Z7578 u89 89),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z404,Z4426,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5342,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6738,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3333⟩,⟨⟨(R Z694 u10 10),Z4760,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1608 96),Z5548,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),Z6969,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3559⟩,⟨⟨Z1018,Z4937,Z1018,Z1018⟩,⟨Z1857,Z5998,Z1857,Z1857⟩,⟨(R u118 Z2773 118),(R Z7400 u89 89),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1036,Z4943,Z1036,Z1036⟩,⟨(R Z1868 u116 116),Z6042,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u118 Z2778 118),Z7409,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4118,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5108,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R Z6406 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3035,Z7588,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z499 74),Z4450,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1451 96),Z5354,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6779,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3352⟩,⟨⟨Z705,Z4772,Z705,Z705⟩,⟨(R u32 Z1636 32),Z5561,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),Z6979,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3856,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1091 u117 117),Z4968,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6114,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u119 Z2832 119),(R Z7441 u89 89),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z297,Z4198,Z297,Z297⟩,⟨(R u9 Z1257 9),Z5210,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2079,Z6455,Z2079,Z2079⟩,⟨Z3094,Z7644,Z3094,Z3094⟩⟩,⟨⟨(R u75 Z557 75),Z4566,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u125 Z1508 125),Z5396,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u105 Z2328 105),(R Z6807 u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4816,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5637,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),Z7070,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3885,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 Z1130 118),Z5002,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1959,Z6300,Z1959,Z1959⟩,⟨Z2946,Z7493,Z2946,Z2946⟩⟩,⟨⟨Z340,Z4262,Z340,Z340⟩,⟨Z1348,Z5272,Z1348,Z1348⟩,⟨(R u105 (R u74 Z2169 74) 105),(R Z6502 u89 89),(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨(R (R Z3179 u54 54) u61 61),Z7733,(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z618,Z4666,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5442,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),Z6848,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3467⟩,⟨⟨Z925,Z4880,Z925,Z925⟩,⟨(R Z1762 u97 97),Z5773,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2506 113),(R Z7096 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1175,Z5058,Z1175,Z1175⟩,⟨Z2010,Z6350,Z2010,Z2010⟩,⟨(R Z2995 u121 121),Z7531,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z380,Z4334,Z380,Z380⟩,⟨Z1413,Z5318,Z1413,Z1413⟩,⟨(R u105 Z2227 105),Z6702,(R u105 Z2227 105),(R u105 Z2227 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z654,Z4737,Z654,Z654⟩,⟨(R u32 Z1581 32),Z5497,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),Z6943,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3519⟩,⟨⟨Z986,Z4923,Z986,Z986⟩,⟨Z1822,Z5976,Z1822,Z1822⟩,⟨(R u52 Z2645 52),Z7128,(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u116 116),Z4951,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1873,Z6053,Z1873,Z1873⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7414,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z281,Z4134,Z281,Z281⟩,⟨(R u32 Z1221 32),Z5147,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z6412,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3046 u121 121),Z7597,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4486,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1458 96),Z5373,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6783,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3372⟩,⟨⟨Z724,Z4776,Z724,Z724⟩,⟨(R u32 Z1640 32),Z5571,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2456 48),(R Z6984 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,Z4972,Z1101,Z1101⟩,⟨Z1925,Z6122,Z1925,Z1925⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7450,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z308,Z4214,Z308,Z308⟩,⟨(R u9 Z1266 9),Z5230,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6460,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z3103 u116 116),Z7657,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4582,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5407,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u125 Z2335 125),(R Z6818 u89 89),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4828,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5684,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),Z7074,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3647⟩⟩,⟨⟨⟨Z180,Z3982,Z180,Z180⟩,⟨(R u118 Z1139 118),Z5016,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1969 118),Z6310,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2962,Z7503,Z2962,Z2962⟩⟩,⟨⟨Z348,Z4278,Z348,Z348⟩,⟨(R u74 Z1353 74),Z5287,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2178 74),Z6534,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u125 (R u118 Z3189 118) 125),Z7746,(R u125 (R u118 Z3189 118) 125),(R u125 (R u118 Z3189 118) 125)⟩⟩,⟨⟨(R u9 Z624 9),Z4686,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1560 96),Z5456,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6886,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3493⟩,⟨⟨Z932,Z4905,Z932,Z932⟩,⟨(R (R Z1786 u33 33) u51 51),Z5822,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7104,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4054,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1186,Z5063,Z1186,Z1186⟩,⟨(R u119 Z2017 119),(R Z6358 u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3002,Z7544,Z3002,Z3002⟩⟩,⟨⟨Z389,Z4382,Z389,Z389⟩,⟨(R u32 Z1420 32),Z5328,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 (R u75 Z2231 75) 105),(R Z6720 u89 89),(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z665 u73 73),Z4744,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),Z5513,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),Z6950,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3527⟩,⟨⟨(R u52 Z993 52),Z4929,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 Z1832 52),Z5982,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z7137,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3843,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1046,Z4956,Z1046,Z1046⟩,⟨(R (R Z1893 u5 5) u33 33),Z6064,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 Z2818 119),(R Z7423 u89 89),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z286,Z4154,Z286,Z286⟩,⟨(R u96 Z1236 96),Z5162,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z6418,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3052,Z7610,Z3052,Z3052⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4506,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1483,Z5379,Z1483,Z1483⟩,⟨(R u112 Z2281 112),Z6791,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3380⟩,⟨⟨(R Z749 u11 11),Z4785,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1645 96),Z5610,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),Z6993,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3618⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R Z1121 u54 54),Z4983,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1950 u54 54),Z6134,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7459,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4230,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1307,Z5249,Z1307,Z1307⟩,⟨Z2153,Z6481,Z2153,Z2153⟩,⟨(R u125 Z3141 125),(R Z7689 u89 89),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4610,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1531 32),Z5421,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u125 (R u105 Z2340 105) 125),(R Z6830 u89 89),(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4859,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5737,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),Z7083,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3661⟩⟩,⟨⟨⟨Z189,Z3998,Z189,Z189⟩,⟨Z1148,Z5028,Z1148,Z1148⟩,⟨Z1988,Z6315,Z1988,Z1988⟩,⟨(R Z2970 u50 50),(R Z7513 u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z352,Z4294,Z352,Z352⟩,⟨Z1371,Z5292,Z1371,Z1371⟩,⟨(R (R Z2211 u11 11) u41 41),Z6540,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨(R u118 Z3202 118),Z7794,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u9 Z631 9),Z4706,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1573 32),Z5472,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6892,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3500⟩,⟨⟨Z941,Z4911,Z941,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5879,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2557 113),Z7109,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩⟩,⟨⟨⟨Z247,Z4070,Z247,Z247⟩,⟨(R u119 Z1192 119),Z5071,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2022 119),Z6364,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3015,Z7570,Z3015,Z3015⟩⟩,⟨⟨Z400,Z4406,Z400,Z400⟩,⟨(R u32 Z1430 32),Z5333,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z6735,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3322⟩,⟨⟨(R Z670 u73 73),Z4756,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1605 96),Z5542,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z6962,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3536⟩,⟨⟨Z1010,Z4934,Z1010,Z1010⟩,⟨Z1846,Z5992,Z1846,Z1846⟩,⟨(R u49 Z2700 49),Z7170,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3850,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4960,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1899,Z6071,Z1899,Z1899⟩,⟨(R u119 Z2822 119),Z7432,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z293,Z4170,Z293,Z293⟩,⟨(R u96 Z1244 96),Z5185,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R Z6449 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u52 Z3061 52),(R Z7635 u89 89),(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R u75 Z545 75),Z4542,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u125 Z1501 125),Z5384,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨Z2295,Z6796,Z2295,Z2295⟩,Z3390⟩,⟨⟨(R u75 Z767 75),Z4803,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1649 96),Z5624,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2466 48),Z7007,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3633⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨Z1126,Z4993,Z1126,Z1126⟩,⟨Z1955,Z6293,Z1955,Z1955⟩,⟨(R u118 Z2882 118),Z7489,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z329,Z4246,Z329,Z329⟩,⟨Z1325,Z5263,Z1325,Z1325⟩,⟨(R u105 Z2164 105),(R Z6496 u89 89),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u125 (R Z3155 u117 117) 125),(R Z7702 u89 89),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4634,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1546 96),Z5430,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6839,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3462⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4867,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5753,Z1749,Z1749⟩,⟨(R u112 Z2485 112),Z7087,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3670⟩⟩,⟨⟨⟨Z193,Z4014,Z193,Z193⟩,⟨Z1162,Z5036,Z1162,Z1162⟩,⟨(R Z2002 u55 55),Z6338,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2986,Z7522,Z2986,Z2986⟩⟩,⟨⟨Z375,Z4310,Z375,Z375⟩,⟨(R u75 Z1394 75),Z5304,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 Z2218 105),Z6570,(R u105 Z2218 105),(R u105 Z2218 105)⟩,(R u125 (R u119 Z3248 119) 125)⟩,⟨⟨Z647,Z4730,Z647,Z647⟩,⟨(R u32 Z1577 32),Z5481,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),Z6934,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3506⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4916,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1815 u97 97),Z5958,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7119 u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3735⟩⟩,⟨⟨⟨Z267,Z4094,Z267,Z267⟩,⟨(R u32 Z1203 32),Z5092,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z6372,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3023 u51 51),(R Z7579 u89 89),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z405,Z4430,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5343,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6739,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3335⟩,⟨⟨Z695,Z4763,Z695,Z695⟩,⟨(R u32 Z1628 32),Z5550,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),(R Z6971 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3561⟩,⟨⟨Z1021,Z4938,Z1021,Z1021⟩,⟨Z1859,Z6000,Z1859,Z1859⟩,⟨(R u118 Z2774 118),Z7401,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26727 ok26727)
