import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34114 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8043591158634331406380) (lf 1138821) (lf 1138821)) (node (lf 11745452175) (lf 7453376395475658784780) (lf 11745452175) (lf 11745452175)) (node (lf 1522266157846528083) (lf 1098986069003108374) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684412239320891446) (lf 8560235117180634153034) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 113809185431691) (lf 9395339272) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622809) (lf 7231862345302922264590) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 8560181047596826542106) (lf 1777753) (lf 1777753)) (lf 69827243663455)) (node (node (lf 1270064574955225115) (lf 909817289648668680) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1515681) (lf 9076870019049658892302) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 9224480012531250675748) (lf 6376087639) (lf 6376087639)) (lf 3195187)) (node (node (lf 125905692565637) (lf 1099009158747635720) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058124478226456770) (lf 9002920916466635718676) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846282987) (lf 1126008766681628722) (lf 16846282987) (lf 16846282987)) (lf 3342709))) (node (node (node (lf 581641) (lf 9298113875234985246772) (lf 581641) (lf 581641)) (node (lf 11879686313) (lf 9224317869750525509644) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 1107996566926999574) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 9224471026222716846154) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 792721505079378060) (lf 9529573384) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 138001260044443) (lf 9002776797980024717326) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711884953) (lf 137449289236506) (lf 16711884953) (lf 16711884953)) (lf 1056881)) (node (node (lf 1286173) (lf 1125993373518610440) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 1098959680723664916) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827037) (lf 9002893906963499352106) (lf 1827037) (lf 1827037)) (lf 3178821)) (node (node (lf 15637815465) (lf 9076437672385918910476) (lf 15637815465) (lf 15637815465)) (node (lf 936861435992506508) (lf 765696601867108374) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485263) (lf 16778215474) (lf 140203773485263) (lf 140203773485263)) (lf 3506557))) (node (node (node (lf 11476787339) (lf 891794098737430548) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 7748299121773691174926) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 1108019656671526934) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727731871803) (lf 9224480053213180903534) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99516339626117) (lf 1071938082556772360) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 9002893891570336563214) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 891802890870865956) (lf 138003676356819) (lf 138003676356819)) (lf 3277077)) (node (node (lf 8117414157133615890572) (lf 1071964470836232200) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117661167575234) (lf 93468420816916) (lf 117661167575234) (lf 117661167575234)) (node (lf 1925315) (lf 9224281857446180896810) (lf 1925315) (lf 1925315)) (lf 3227987)) (node (node (lf 837765199746654346) (lf 909804095509020684) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131405532717255) (lf 945846087204503574) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818464106941382832) (lf 115461874925636) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 6862900447727854010392))) (node (node (node (lf 95117487743109) (lf 909835985037639750) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437512784544570728470) (lf 9529638926) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 47834326425623) (lf 8781415875692177211418) (lf 47834326425623) (lf 47834326425623)) (lf 9372081034555501134010)) (node (node (lf 5838725143) (lf 135247849242632) (lf 5838725143) (lf 5838725143)) (node (lf 12819292335) (lf 8560235084195285319694) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 8781541981979301953572) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 1319069) (lf 1098989367538040840) (lf 1319069) (lf 1319069)) (node (lf 1044949476249747652) (lf 107762072190996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835899593) (lf 891820483057057842) (lf 136904835899593) (lf 136904835899593)) (lf 3228003)) (node (node (lf 6936768500368374268044) (lf 7305676342096147333132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465229) (lf 1125993373518610454) (lf 5436465229) (lf 5436465229)) (node (lf 1675407238955171892) (lf 115462009143366) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8855247889082935050268)))) (node (node (node (node (lf 1597579) (lf 7896044227642150830124) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 9002902897670079692812) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953392339) (lf 945864778902454294) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672183) (lf 9076743951245441122378) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198697611) (lf 1125976880843948040) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638576115755) (lf 8781388847497343172622) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 9224263834251578359834) (lf 8120901717) (lf 8120901717)) (lf 140204578889919)) (node (node (lf 120407194837147) (lf 1098968476816801800) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630403) (lf 9224480000436622770190) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 945849385739501610) (lf 8523603999) (lf 8523603999)) (lf 3326259)) (node (node (lf 1026919682362613892) (lf 1126034055449444360) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8634058124478159274122) (lf 127553281785876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 1071967769371164722) (lf 16846250155) (lf 16846250155)) (lf 3309943))) (node (node (node (lf 1677860873) (lf 9371927876426256826426) (lf 1677860873) (lf 1677860873)) (node (lf 16174686377) (lf 135249326424076) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400518164) (lf 1071972167417741334) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775554777) (lf 135254024044626) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 936845490254913676) (lf 1125977980355592200) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1126003273486385306) (lf 891790796242960398) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 67626072694859) (lf 9224480007033692536858) (lf 67626072694859) (lf 67626072694859)) (lf 2105585)) (node (node (lf 85837127663781805736230924) (lf 115454224252936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7822338331541218279556) (lf 7305604288900155785236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810649) (lf 7748524317148222898218) (lf 1810649) (lf 1810649)) (lf 3293509)) (node (node (lf 1044936280432255140) (lf 7748299120674179547148) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1695823) (lf 945840589646282774) (lf 1695823) (lf 1695823)) (node (lf 1080995317913600174) (lf 108864805060676) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 981891933633462330))) (node (node (node (lf 13624500363) (lf 93467145748502) (lf 13624500363) (lf 13624500363)) (node (lf 103915996881045) (lf 9002677718788222386190) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 7231862351899992031258) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13946306041455445753914)) (node (node (lf 6641530511650192507012) (lf 84664140349448) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980091037) (lf 8560181040999756775438) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356763) (lf 1071946878650040356) (lf 138003676356763) (lf 138003676356763)) (lf 3375385)) (node (node (lf 105014032031887) (lf 909835981346619400) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 9224137730163476873236) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 127554758180906) (lf 15638241477) (lf 15638241477)) (lf 3391829)) (node (node (lf 1053944579064422538) (lf 1071933684510277644) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405532717199) (lf 1107975676205760534) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 134153572876356) (lf 16443662547) (lf 16443662547)) (lf 8855247886883911794712))) (node (node (node (lf 112711552868493) (lf 15973228654) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515577) (lf 6051225688587089690638) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 891797393312727066) (lf 119311441748167) (lf 119311441748167)) (lf 9372076526007534436538)) (node (node (lf 13745439023113) (lf 84665750994952) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 9076743918260092289038) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 7748542328248197529636) (lf 8389369885) (lf 8389369885)) (lf 3260709)) (node (node (lf 1315079681447624741) (lf 14093533192) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1663051) (lf 7453376399873705295892) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 13153894450) (lf 136904835670185) (lf 136904835670185)) (lf 3211625)) (node (node (lf 846771849111306380) (lf 9002776796880513089548) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448525) (lf 115454224252950) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 8781695123058330501190) (lf 136905641074869) (lf 136905641074869)) (lf 7600815249972386922526)))) (node (node (node (node (lf 11074117765) (lf 9150539918246993887276) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651726) (lf 111060070252556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8043744303020015894674) (lf 1098987168514752534) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 135805995245751) (lf 9003056054142271029322) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 927837190414786698) (lf 738668406630367240) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 67623924883483) (lf 765690005334343694) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384969) (lf 115459056353306) (lf 14564384969) (lf 14564384969)) (lf 9445881521099734106334)) (node (node (lf 120407194820755) (lf 882798990016725000) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412161093) (lf 81367216078868) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 1107978974740758570) (lf 14967070879) (lf 14967070879)) (lf 3408183)) (node (node (lf 1425576) (lf 6272532573176966791180) (lf 1425576) (lf 1425576)) (node (lf 114912724082885) (lf 135249863294996) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 14093533234) (lf 69826572574799) (lf 69826572574799)) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 1318920) (lf 40134926016521) (lf 40134926016521)) (node (lf 168229171789875) (lf 9224479999337111142412) (lf 168229171789875) (lf 168229171789875)) (node (lf 134705007206611) (lf 1071984262045827094) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641238745) (lf 135255500439656) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 115459056894099) (lf 765693303332175880) (lf 115459056894099) (lf 115459056894099)) (node (lf 8389107765) (lf 1071934784022134798) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 7453250307880231714852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3482023)) (node (node (lf 121506572230797) (lf 134148203626504) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 7305649324896429572116) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 9002902914162754109482) (lf 1777825) (lf 1777825)) (lf 3457353)) (node (node (lf 1342130966160048171) (lf 9002677717688710758412) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 61028197556239) (lf 1098962979258581014) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856913489) (lf 9224263857341322543172) (lf 62129856913489) (lf 62129856913489)) (lf 7822122127965194256400))) (node (node (node (lf 42334217707533) (lf 2105366) (lf 42334217707533) (lf 42334217707533)) (node (lf 846777897163456660) (lf 738668406630432782) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9003002017000365523092) (lf 90170288537626) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139105067163867)) (node (node (lf 7822230220957683957892) (lf 107756703105032) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341879) (lf 9224263827654508593166) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 7453367401470543560740) (lf 138003407790235) (lf 138003407790235)) (lf 3293467)) (node (node (lf 999903581619609754) (lf 1071965570347876360) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 99135754527527676485877768) (lf 945837291111596052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 134151828045866) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 24741897609229) (lf 6272586616372495335436) (lf 24741897609229) (lf 24741897609229)) (node (lf 131406606491791) (lf 891806189405683734) (lf 131406606491791) (lf 131406606491791)) (node (lf 1126035163149394130) (lf 9224444001326417690692) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 6346391615862070296604))) (node (node (node (lf 7526974222789667537028) (lf 738667307118723080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639145) (lf 7748326143371455447054) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 1125984577425653786) (lf 135804653068499) (lf 135804653068499)) (lf 139105067245757)) (node (node (lf 118757994471572) (lf 1071941381091704840) (lf 118757994471572) (lf 118757994471572)) (node (lf 1564861) (lf 9003056021156922195982) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 9224281854147646013476) (lf 14832853149) (lf 14832853149)) (lf 3244331)) (node (node (lf 160532187676709) (lf 1071984262045827080) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486246157188972619) (lf 8781541973183208931348) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117020815994978472) (lf 1126007667169984562) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3244399)) (node (node (lf 11142328850567662002190) (lf 909804095509250060) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027432137) (lf 134148203626518) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513076) (lf 135253218738246) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 8043591150937750011934)))) (node (node (node (node (lf 13221798021) (lf 8043618184630142189620) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 9224281840953506480140) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1044946171204288534) (lf 1744981) (lf 1744981)) (node (lf 1117028513516011702) (lf 137452510462026) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 26939175837705) (lf 891790796242665480) (lf 26939175837705) (lf 26939175837705)) (node (lf 138001394393243) (lf 7748398200965493506062) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885013) (lf 9224416956638909235226) (lf 16711885013) (lf 16711885013)) (lf 9445881518900173848766)) (node (node (lf 8043618172539944263826) (lf 11408850952) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 117111747322053) (lf 945837291111366676) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 7748515309948968140842) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 57727112224777) (lf 7748272099076415275020) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849485) (lf 9076897043945958047764) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521126143666798638) (lf 1071984262045827122) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3342715))) (node (node (node (lf 10403029131) (lf 10805690382) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 666610813532012558) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319253) (lf 16778215446) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302006923448) (lf 137454926381166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1243039680132481045) (lf 909808493555515400) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685107373) (lf 7453367389375915655182) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139083) (lf 9002776810074652622884) (lf 138003542139083) (lf 138003542139083)) (lf 3293453)) (node (node (lf 6936696433977169445004) (lf 909834881834975240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1468220762757857351) (lf 7305676346494193844244) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925349) (lf 111062083518506) (lf 1925349) (lf 1925349)) (lf 3293515)) (node (node (lf 96218878664843) (lf 765688905285681164) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405666967751) (lf 90163309215766) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789224625) (lf 8781560013969997512772) (lf 132506789224625) (lf 132506789224625)) (lf 7822320286348798918672))) (node (node (node (lf 95118293049483) (lf 1071946882073083940) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098981675319459988) (lf 891790796242731022) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 52232641470535) (lf 7305676349792728727578) (lf 52232641470535) (lf 52232641470535)) (lf 140204578857147)) (node (node (lf 47830836387863) (lf 127550328324104) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325111) (lf 8781559984283183562766) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 7453376408669798318116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490077)) (node (node (lf 270365) (lf 945866977925742600) (lf 270365) (lf 270365)) (node (lf 128107132035271) (lf 1107966880112853012) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098120) (lf 9076870034442821681194) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3514795)) (node (node (lf 95119232770189) (lf 7748326142271943819276) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 11408850966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 8781560015069509140550) (lf 66528305913909) (lf 66528305913909)) (lf 8043555121041219354652))) (node (node (node (lf 7527046286980976582788) (lf 891789696731021320) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622745) (lf 9002704740385986658318) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101266) (lf 107762474844186) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1153060609606779068)) (node (node (lf 32437673631771) (lf 765702099425329160) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 134149948997646) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 134151425392676) (lf 16980353229) (lf 16980353229)) (lf 3457327)) (node (node (lf 99517145063557) (lf 15972810760) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314784459) (lf 7748542319452104507412) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960491) (lf 13288128562) (lf 7449960491) (lf 7449960491)) (lf 3441009)) (node (node (lf 131403519221931) (lf 1098955282677383180) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399313) (lf 909834881834975254) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040562678857908) (lf 9224444002425929318470) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7822320299542938452008))))) (node (node (node (node (node (lf 1204357) (lf 9150395803058917769260) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 7748524300655548481548) (lf 16040452267) (lf 16040452267)) (node (lf 185823237144659) (lf 1107993268392067094) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537855774774) (lf 115462277578826) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 96217938927759) (lf 1071933684510195720) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 7305649321597894688782) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 108861986488346) (lf 5973401685) (lf 5973401685)) (lf 69827243663423)) (node (node (lf 1270064576834273307) (lf 945846087204503560) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1450145) (lf 9224443971639603740686) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 882798990016790570) (lf 8523604059) (lf 8523604059)) (lf 3227955)) (node (node (lf 810742502202318980) (lf 1108016358136594440) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8043708269824413548682) (lf 9076707892761608142868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 945866977925742642) (lf 16040943819) (lf 16040943819)) (lf 3211639))) (node (node (node (lf 188431) (lf 9371900851529957670964) (lf 188431) (lf 188431)) (node (lf 11879686289) (lf 9003056020057410568204) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 1126010965704917014) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440295481) (lf 127557442535506) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 936836693155233932) (lf 1071934784021839880) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 855787295844155546) (lf 9076563774274997141518) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9150562459341049888920) (lf 9076870025646728658970) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2105599)) (node (node (lf 15944730714125) (lf 107756703334408) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 1125981278890541076) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827033) (lf 9076680883258471776298) (lf 1827033) (lf 1827033)) (lf 3195205)) (node (node (lf 15637881001) (lf 9224011624975863758860) (lf 15637881001) (lf 15637881001)) (node (lf 990906280989769868) (lf 84665750994966) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773255855) (lf 1126030756914511922) (lf 140203773255855) (lf 140203773255855)) (lf 3383707))) (node (node (node (lf 13624270987) (lf 9932382228) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 8559955861018387841038) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330671253) (lf 1126034055449444374) (lf 121510330671253) (lf 121510330671253)) (lf 69827243499579)) (node (node (lf 117108525670533) (lf 1098959680723648520) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091061) (lf 9224254820455253835790) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 909817289648783396) (lf 122610245066907) (lf 122610245066907)) (lf 3293461)) (node (node (lf 1302559) (lf 1098986069003108360) (lf 1302559) (lf 1302559)) (node (lf 117661570228418) (lf 8781415872393642328084) (lf 117661570228418) (lf 117661570228418)) (node (lf 1990851) (lf 115460130095146) (lf 1990851) (lf 1990851)) (lf 3277139)) (node (node (lf 1053944579064430763) (lf 945832893064855564) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 113813078204559) (lf 11006148630) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011328954544) (lf 9224317900536851087428) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 7822176175558769311768))) (node (node (node (lf 112709673787525) (lf 1126008766681628705) (lf 112709673787525) (lf 112709673787525)) (node (lf 16577405111) (lf 1071934784021905422) (lf 16577405111) (lf 16577405111)) (node (lf 65426781003799) (lf 9002776804577094483994) (lf 65426781003799) (lf 65426781003799)) (lf 9372081034555501002938)) (node (node (lf 47832447049751) (lf 137447140933640) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 115458251046926) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 9002902910864219226148) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 1319065) (lf 1107996566926999560) (lf 1319065) (lf 1319065)) (node (lf 1044953874296258756) (lf 8781532965983954173972) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835899561) (lf 909834881834975282) (lf 136904835899561) (lf 136904835899561)) (lf 3260771)) (node (node (lf 846773498580123812) (lf 7453250294686092181516) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436448841) (lf 107756703334422) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 8781596043866528170054) (lf 139104664576213) (lf 139104664576213)) (lf 9297969746852769595420)))) (node (node (node (node (lf 1597587) (lf 8043618180232095678508) (lf 1597587) (lf 1597587)) (node (lf 12819226767) (lf 9076689873965052117004) (lf 12819226767) (lf 12819226767)) (node (lf 118211795902611) (lf 1044943972181000214) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775308983) (lf 9224317903835385970762) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113811198828687) (lf 666610811518697480) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439015923739) (lf 9002749776382260445198) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 111061009776666) (lf 5973385241) (lf 5973385241)) (lf 140204578824415)) (node (node (lf 102814874558611) (lf 1107975676205760520) (lf 102814874558611) (lf 102814874558611)) (node (lf 1663171) (lf 693635708220522516) (lf 1663171) (lf 1663171)) (node (lf 14967070935) (lf 11408916522) (lf 14967070935) (lf 14967070935)) (lf 3375413)) (node (node (lf 1026919682631049348) (lf 1126035154961088520) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1679437) (lf 9076843000750429503508) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1098989367538040882) (lf 15772246187) (lf 15772246187)) (lf 3408249))) (node (node (node (lf 4899151881) (lf 9372026973210245202010) (lf 4899151881) (lf 4899151881)) (node (lf 32439284441139) (lf 137448349712396) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311307530437) (lf 1098993765584617494) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554745) (lf 137453047332946) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 81365337014280) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 909805195020877838) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 50033349713947) (lf 765702099962249252) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 86322065875085) (lf 127550328553480) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 84672327663636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810641) (lf 8560181056392919564330) (lf 1810641) (lf 1810641)) (lf 3342661)) (node (node (lf 1400875) (lf 8559955859918876213260) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 1044919782924828694) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788145326) (lf 8781541999571487998020) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7822104113566684741648))) (node (node (node (lf 7453250302387237781643) (lf 108860308766742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460773) (lf 9076464695083194810382) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 7305649328194964455450) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13946297033705294348346)) (node (node (lf 7822122132367603810436) (lf 90162369576968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9298010295745849426076) (lf 108861181181966) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003407855819) (lf 1107975676205875236) (lf 138003407855819) (lf 138003407855819)) (lf 3490073)) (node (node (lf 122606218076303) (lf 945864778902454280) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259986953) (lf 882786895388885012) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 8781695107665167712298) (lf 15638241445) (lf 15638241445)) (lf 3539285)) (node (node (lf 1417261) (lf 1098955282677153804) (lf 1417261) (lf 1417261)) (node (lf 131406606491847) (lf 1125990074983677974) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846348531) (lf 135253084520516) (lf 16846348531) (lf 16846348531)) (lf 9297969744653746339864))) (node (node (node (lf 112710479093893) (lf 666609712007053320) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655833) (lf 6272586617472006963214) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 945840589646479386) (lf 135804250415315) (lf 135804250415315)) (lf 2072701)) (node (node (lf 84628054252200188107210760) (lf 891797393312530440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325151) (lf 9224317870850037137422) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 111061680865316) (lf 14832853205) (lf 14832853205)) (lf 3309861)) (node (node (lf 1315079681447624741) (lf 1071972167417741320) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 50033081294923) (lf 7748524305053594992660) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449416) (lf 1071964470836232242) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3309929)) (node (node (lf 846773498580074636) (lf 9224137725765430362124) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448521) (lf 127550328553494) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461525) (lf 9003056051943247773766) (lf 139104664461525) (lf 139104664461525)) (lf 6862963501421172195358)))) (node (node (node (node (lf 13221601413) (lf 9298113870836938735660) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 8781559983183671934988) (lf 1450033) (lf 1450033)) (node (lf 8929188018558074372242) (lf 1107994367903711254) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 130855440597066) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 927837191354318991) (lf 765690004797243400) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 94905178124558541550600218) (lf 7231889366900686536718) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885015) (lf 8781596019677272358938) (lf 16711885015) (lf 16711885015)) (lf 9445881521099734106302)) (node (node (lf 120409073901723) (lf 891806189405683720) (lf 120409073901723) (lf 120409073901723)) (node (lf 178125984563269) (lf 882786895388655636) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038159) (lf 1125993373518676010) (lf 14967038159) (lf 14967038159)) (lf 3506487)) (node (node (lf 1491112) (lf 7231763265011608305676) (lf 1491112) (lf 1491112)) (node (lf 114912724082829) (lf 137448886583316) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 1071972167417741362) (lf 62129856700463) (lf 62129856700463)) (lf 3244411))) (node (node (node (lf 40134926082057) (lf 2105352) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171806259) (lf 666610811652964366) (lf 168229171806259) (lf 168229171806259)) (node (lf 121510330785941) (lf 15972810774) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641238713) (lf 137454523727976) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1220629) (lf 81367216062472) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 1098956382189010958) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 7748398213060121411620) (lf 121510733439179) (lf 121510733439179)) (lf 3514795)) (node (node (lf 121508719730843) (lf 135247849472008) (lf 121508719730843) (lf 121508719730843)) (node (lf 5302198343) (lf 90169885884436) (lf 5302198343) (lf 5302198343)) (node (lf 1712289) (lf 9076689890457726533674) (lf 1712289) (lf 1712289)) (lf 3162443)) (node (node (lf 1342130966965354539) (lf 9224038646573628030988) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 61028197523471) (lf 1107970178647539734) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913457) (lf 7748542345840383574084) (lf 62129856913457) (lf 62129856913457)) (lf 7822176171160722800656))) (node (node (node (lf 42334217805837) (lf 130852689133590) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 765690004797308942) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9003002018649834291348) (lf 9224110711864247484442) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139105067163835)) (node (node (lf 7822230220957885309060) (lf 108856348950536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243487) (lf 7748542316153569624078) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 107763145932836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326235)) (node (node (lf 8191210140627843104910) (lf 1098987168514752520) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614661) (lf 9932521492) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 135251339690026) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 97318390292645) (lf 693631311784656908) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 909820588183601174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 9224471022924181962820) (lf 2007157) (lf 2007157)) (lf 6641539521041959993372))) (node (node (node (lf 7527046280383705464964) (lf 765688905285599240) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639129) (lf 8559982882616152113166) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 7305793443383040573466) (lf 135804116164807) (lf 135804116164807)) (lf 139104664395965)) (node (node (lf 972878685320454292) (lf 1098962979258581000) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564857) (lf 9076842997451894620174) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 115459727441956) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 99517413531813) (lf 1099005860212703240) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 9002902902068126203924) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 909835981346619442) (lf 1925227) (lf 1925227)) (lf 3260783)) (node (node (lf 11142328850567594852366) (lf 945832893065084940) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174948557) (lf 135247849472022) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618382004) (lf 137452242026566) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7822257243650597011486)))) (node (node (node (node (lf 882795696851353733) (lf 7822320306140008218676) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879702697) (lf 115458116829196) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 13556596758) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371592886) (lf 9003083075740035301450) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 82209907429036952849072140) (lf 909805195020582920) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015911211163) (lf 8560054940210190172174) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 130852219371546) (lf 14564368537) (lf 14564368537)) (lf 1056895)) (node (node (lf 8043618172539944263818) (lf 1071950177184858120) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907840344261) (lf 1044916484389912596) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 8560172049193664806954) (lf 14966972575) (lf 14966972575)) (lf 3375425)) (node (node (lf 11879653541) (lf 78074720927756) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 9224470996535902896148) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538449985582) (lf 15972810802) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3375485))) (node (node (node (lf 11476770955) (lf 1107963581577830414) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 7231790287708884205582) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 1099009158747635734) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854496202495295672) (lf 135256305746036) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1243039680132513813) (lf 945837291111350280) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107357) (lf 7748515294555805351950) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 9076563786369625047076) (lf 121510733373595) (lf 121510733373595)) (lf 3326221)) (node (node (lf 8117288054694580748428) (lf 945863679390810120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393167559) (lf 7453250299084138692628) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 8781559999676346351658) (lf 1990885) (lf 1990885)) (lf 3342667)) (node (node (lf 129204361732267) (lf 76969169567756) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858267791) (lf 882795691481792534) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731804368) (lf 9002920942854914785348) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 7600977371862391160848))) (node (node (node (lf 112710479093899) (lf 1071950180607967274) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 909805195020648462) (lf 1499191) (lf 1499191)) (node (lf 65427317907539) (lf 7748398207562563272730) (lf 65427317907539) (lf 65427317907539)) (lf 140204578791643)) (node (node (lf 3691192343) (lf 180232) (lf 3691192343) (lf 3691192343)) (node (lf 12819325103) (lf 9002920913168100835342) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 7748524313849688014884) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522845)) (node (node (lf 270361) (lf 1044946171204288520) (lf 270361) (lf 270361)) (node (lf 128107668906183) (lf 1125981278890770452) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598065704) (lf 9224443987032766529578) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3539297)) (node (node (lf 103915460059277) (lf 84671790792716) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125265038) (lf 1071950177184858134) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 9076707920249398837318) (lf 68727329169461) (lf 68727329169461)) (lf 6862999529118679597084))) (node (node (node (lf 1171471) (lf 909804095508938760) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 9076491716680959082510) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068102) (lf 9224254827052323602458) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153060609204125884)) (node (node (lf 50029859676187) (lf 90163309215752) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 135249460641806) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 135250937036836) (lf 14832738461) (lf 14832738461)) (lf 3506479)) (node (node (lf 125905424130181) (lf 16375513096) (lf 125905424130181) (lf 125905424130181)) (node (lf 120410282221707) (lf 8560199058696801173524) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266891) (lf 1071965570347876402) (lf 8255266891) (lf 8255266891)) (lf 3482023)) (node (node (lf 11879702671) (lf 1107962482066341900) (lf 11879702671) (lf 11879702671)) (node (lf 8855378520966094717072) (lf 945863679390810134) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 9076897071433748742214) (lf 2023543) (lf 2023543)) (lf 7527082324569524437036))))) (node (node (node (node (node (lf 1597573) (lf 9297969755648862617644) (lf 1597573) (lf 1597573)) (node (lf 105015105904783) (lf 108861046964236) (lf 105015105904783) (lf 105015105904783)) (node (lf 185823505580115) (lf 1126007667169984534) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775538391) (lf 8781596046065551425610) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 113810124972175) (lf 1098955282677071880) (lf 113810124972175) (lf 113810124972175)) (node (lf 33539064487979) (lf 7748371179367729233934) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401625) (lf 8781541976481743814682) (lf 5973401625) (lf 5973401625)) (lf 115457138711701987074490430)) (node (node (lf 1270064576834289691) (lf 11006148616) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9445588753034933305504) (lf 9076897040647423164430) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 891806189405749290) (lf 6376054815) (lf 6376054815)) (lf 3277107)) (node (node (lf 1026919682631073957) (lf 1126030756914511880) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8634004080183119200394) (lf 9224281845351552991252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 1044946171204288562) (lf 16040943787) (lf 16040943787)) (lf 3252619))) (node (node (node (lf 581647) (lf 8855419042361449857082) (lf 581647) (lf 581647)) (node (lf 16174686381) (lf 130851279847436) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 1044950569250865174) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 130855977467986) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850316) (lf 1098956382188716040) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261226) (lf 9224137726864941989902) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1794139) (lf 9076897047244492931098) (lf 1794139) (lf 1794139)) (lf 2105597)) (node (node (lf 85837127663781805736280084) (lf 108856349179912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840311429) (lf 6272586620770541846548) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827025) (lf 9224254835848416624682) (lf 1827025) (lf 1827025)) (lf 3227973)) (node (node (lf 128104984289445) (lf 7305577262904345001996) (lf 128104984289445) (lf 128104984289445)) (node (lf 990904631520952460) (lf 882790193923571734) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144046262788374734) (lf 7453376426261984362564) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3539327))) (node (node (node (lf 11476885643) (lf 1098966829697499156) (lf 11476885643) (lf 11476885643)) (node (lf 101716973625493) (lf 81373390077966) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 1126035154961088534) (lf 134705007206549) (lf 134705007206549)) (lf 13946306041455445885018)) (node (node (lf 117110136348821) (lf 1107966880112607240) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 7453376396575170412558) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 945846087204618276) (lf 138003676356811) (lf 138003676356811)) (lf 3326229)) (node (node (lf 17044242358287) (lf 1107993268392067080) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 9002776801278559600660) (lf 1646665) (lf 1646665)) (node (lf 133056612303042) (lf 8781596028473365381162) (lf 133056612303042) (lf 133056612303042)) (lf 3293523)) (node (node (lf 1053937981860438154) (lf 1044912086343401484) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 131406606491851) (lf 1071946878649925654) (lf 131406606491851) (lf 131406606491851)) (node (lf 16577896691) (lf 127556503011396) (lf 16577896691) (lf 16577896691)) (lf 7379508360984463310872))) (node (node (node (lf 95118293082253) (lf 1126008767151816774) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577454263) (lf 1098956382188781582) (lf 16577454263) (lf 16577454263)) (node (lf 65426780905495) (lf 9224137733462011756570) (lf 65426780905495) (lf 65426780905495)) (lf 9372081034554964132026)) (node (node (lf 5838921751) (lf 738675003700232200) (lf 5838921751) (lf 5838921751)) (node (lf 17114325175) (lf 8781596013080202592270) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 9076689887159191650340) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 1319057) (lf 1126010965704917000) (lf 1319057) (lf 1319057)) (node (lf 1044953874766045382) (lf 9076680871163843870740) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108474212521) (lf 945863679390810162) (lf 128108474212521) (lf 128108474212521)) (lf 3309923)) (node (node (lf 792728653582860428) (lf 7748398199865981878284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965257) (lf 108856349179926) (lf 7583965257) (lf 7583965257)) (node (lf 134706483601589) (lf 9224317901636362715206) (lf 134706483601589) (lf 134706483601589)) (lf 9371846795140289593372)))) (node (node (node (node (lf 106662426919044) (lf 8855274919476792344620) (lf 106662426919044) (lf 106662426919044)) (node (lf 16040583343) (lf 9224263826554996965388) (lf 16040583343) (lf 16040583343)) (node (lf 120410819158163) (lf 13288128534) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204310421719) (lf 127556905664586) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 783713206245908618) (lf 78066802081800) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67623924949035) (lf 9076536752677232869390) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901657) (lf 9076707896060143026202) (lf 8120901657) (lf 8120901657)) (lf 140204578824383)) (node (node (lf 102814874558603) (lf 1125990074983677960) (lf 102814874558603) (lf 102814874558603)) (node (lf 1728707) (lf 738671705165316116) (lf 1728707) (lf 1728707)) (node (lf 14967070927) (lf 1071950177184923690) (lf 14967070927) (lf 14967070927)) (lf 3506485)) (node (node (lf 12282355881) (lf 639588114377064460) (lf 12282355881) (lf 12282355881)) (node (lf 44535388921925) (lf 130851816718356) (lf 44535388921925) (lf 44535388921925)) (node (lf 1126030764498567338) (lf 1107996566926999602) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 78067540279304) (lf 22541666230281) (lf 22541666230281)) (node (lf 1378133375436881971) (lf 9224443970540092112908) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704738771155) (lf 1126015363751493654) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775456473) (lf 9224444009022999085138) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161191059) (lf 693635708220506120) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 945833992576712718) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 7231889378995314442276) (lf 67626072694811) (lf 67626072694811)) (lf 3252619)) (node (node (lf 103914386186389) (lf 409608) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670170696942895236) (lf 8781343814799604269076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 108863060230186) (lf 1810593) (lf 1810593)) (lf 3293511)) (node (node (lf 32438747504683) (lf 81373255860236) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 10334978070) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144045712696787118) (lf 9002902928456405270596) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 9371630615761105649680))) (node (node (node (lf 1155085) (lf 111061479538710) (lf 1155085) (lf 1155085)) (node (lf 134702859460757) (lf 9224038647673139658766) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 7453223280784909303834) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13946306040904549089338)) (node (node (lf 7822230220957885309074) (lf 93461307113480) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228341815) (lf 8781541969884674048014) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 1125990074983792676) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 855771900802187406) (lf 1044943972181000200) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 57729259970569) (lf 891794094777843732) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 9003056036550084984874) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 26941055131685) (lf 1107962482066112524) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609439662223) (lf 93461844148246) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880275) (lf 137452107808836) (lf 16577880275) (lf 16577880275)) (lf 8043618169236979400728))) (node (node (node (lf 112711552966797) (lf 76967290437640) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639513) (lf 693632411296284686) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 10335174682) (lf 135804250415303) (lf 135804250415303)) (lf 14020102025498824769596)) (node (node (lf 84628054252200188107194376) (lf 945840589646282760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9371806279240076607646) (lf 127552879132686) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853197) (lf 8781559996377811468324) (lf 14832853197) (lf 14832853197)) (lf 3326245)) (node (node (lf 160531650773029) (lf 1126015363751493640) (lf 160531650773029) (lf 160531650773029)) (node (lf 1486246156383649867) (lf 8560181044298291658772) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117024664621449384) (lf 1098986069003108402) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342697)) (node (node (lf 1433647) (lf 882782497342373900) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 409622) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 130855172161606) (lf 139104664330421) (lf 139104664330421)) (lf 8043555122140730982430)))) (node (node (node (node (lf 11074183301) (lf 9298276000423524368428) (lf 11074183301) (lf 11074183301)) (node (lf 7583703085) (lf 9002920912068589207564) (lf 7583703085) (lf 7583703085)) (node (lf 8929206032956583854226) (lf 1126008766681628694) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144050661371822294) (lf 134153975529546) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 927837191354310794) (lf 78068681129992) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 103916399583387) (lf 7305676343195658960910) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384921) (lf 9224317877447106904090) (lf 14564384921) (lf 14564384921)) (lf 9445881521099733975230)) (node (node (lf 6862900449933387776138) (lf 909820588183601160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 178126521434181) (lf 891794094777614356) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587351) (lf 7305793452179133595690) (lf 17114587351) (lf 17114587351)) (lf 3359035)) (node (node (lf 1491118) (lf 7305550241306580729868) (lf 1491118) (lf 1491118)) (node (lf 121509793849541) (lf 9003083046053221351444) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438094895) (lf 1098993765584617522) (lf 69826438094895) (lf 69826438094895)) (lf 3277179))) (node (node (node (lf 9740205152083657228297) (lf 666610812391161870) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 1482805) (lf 5682263785514463297550) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 16375513110) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302812360920) (lf 134156391448686) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46731190542357) (lf 882786895388639240) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 1125977980355887118) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 93469494558756) (lf 138003542139091) (lf 138003542139091)) (lf 3547567)) (node (node (lf 103914386137229) (lf 137447141163016) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839069255) (lf 765693303869227028) (lf 5839069255) (lf 5839069255)) (node (lf 9445732885817342951584) (lf 9224263843047671382058) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244363)) (node (node (lf 1342130966965370923) (lf 693631310174011404) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 114912858300615) (lf 1125984577425457174) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161131920359472) (lf 8560199085085080240196) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 7822230214356251344912))) (node (node (node (lf 1207006484530069517) (lf 137449758998550) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1098981675520925844) (lf 78068681195534) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1761367) (lf 765696602404110362) (lf 1761367) (lf 1761367)) (lf 139105067032763)) (node (node (lf 2080579607) (lf 111055640641544) (lf 2080579607) (lf 2080579607)) (node (lf 8523341871) (lf 8560199055398266290190) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 8781532974780047196196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391773)) (node (node (lf 999903581619609742) (lf 1107994367903711240) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125765) (lf 1071938082557018132) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 137450362978346) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 97318390292621) (lf 7231817308207136849932) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191291231262545068174) (lf 945849385739436054) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 7748542346939895201862) (lf 68727597867093) (lf 68727597867093)) (lf 7600815248872875294748))) (node (node (node (lf 7527046286980976582794) (lf 76969169485832) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622839) (lf 84671925010446) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 7453367395972985421850) (lf 135804653068487) (lf 135804653068487)) (lf 1153060609606975708)) (node (node (lf 118759605141657) (lf 1107970178647539720) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564849) (lf 9224416950041839468558) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 9224317882944665042980) (lf 16980353237) (lf 16980353237)) (lf 3309867)) (node (node (lf 95119098552453) (lf 1108013059601661960) (lf 95119098552453) (lf 95119098552453)) (node (lf 129206509478091) (lf 9076689878363098628116) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255299691) (lf 945864778902454322) (lf 8255299691) (lf 8255299691)) (lf 3285391)) (node (node (lf 11879702699) (lf 9395650572) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 137447141163030) (lf 14027432081) (lf 14027432081)) (node (lf 9150688575524852891828) (lf 9003083073541012045894) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043618172535514284062)))) (node (node (node (node (lf 122889) (lf 9150485879449511854132) (lf 122889) (lf 122889)) (node (lf 11879702673) (lf 8781596011980690964492) (lf 11879702673) (lf 11879702673)) (node (lf 51132995625029) (lf 1071967769371164694) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050111280234678) (lf 9076870052035007725642) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 97316511015053) (lf 945833992576417800) (lf 97316511015053) (lf 97316511015053)) (node (lf 138001528610987) (lf 93468018163726) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 134150754304026) (lf 16711885001) (lf 16711885001)) (lf 1056893)) (node (node (lf 8043618171440365453450) (lf 1098971775351734280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342661) (lf 9932292116) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 107763548586026) (lf 17114587295) (lf 17114587295)) (lf 3522881)) (node (node (lf 12416524453) (lf 8781289767206029213708) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 9224480003735157653524) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090799) (lf 16375513138) (lf 132507192090799) (lf 132507192090799)) (lf 3391869))) (node (node (node (lf 13624254603) (lf 1125988427059118094) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 7305577264003856629774) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307415701) (lf 1108016358136594454) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 137455329034356) (lf 2056315) (lf 2056315))) (node (node (lf 99516339626131) (lf 1044916484389896200) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091067) (lf 107761669537806) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139035) (lf 9224137738959569895460) (lf 138003542139035) (lf 138003542139035)) (lf 3293455)) (node (node (lf 8117414157133615939732) (lf 1044942872669356040) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583378350274) (lf 7748398204264028389396) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1876163) (lf 9002920928561263624234) (lf 1876163) (lf 1876163)) (lf 3162451)) (node (node (lf 102816082649227) (lf 882782497342144524) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967695) (lf 891802890870751254) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731804336) (lf 9076707919149887209540) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 7822338300747308433424))) (node (node (node (lf 112711552835723) (lf 1318962) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258007) (lf 945833992576483342) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641470487) (lf 8560054946807259938842) (lf 52232641470487) (lf 52232641470487)) (lf 140204578791611)) (node (node (lf 5838675991) (lf 130849265860616) (lf 5838675991) (lf 5838675991)) (node (lf 12819325087) (lf 9076707889463073259534) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956382669815962) (lf 8560181053094384680996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359007)) (node (node (lf 270353) (lf 13556596744) (lf 270353) (lf 270353)) (node (lf 128107132035269) (lf 7305793440084505690132) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 9224471008630530801706) (lf 132506789388489) (lf 132506789388489)) (lf 3162467)) (node (node (lf 97318390243469) (lf 9224065668171392303116) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092016033906830) (lf 1098971775351734294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675407239156768820) (lf 9224281872839343685702) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 7379508363183486566428))) (node (node (node (lf 43433863667727) (lf 945832893064773640) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 9224065669270903930894) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101254) (lf 7453376403172240179226) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2089087)) (node (node (lf 50031738724379) (lf 882795691481792520) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548449) (lf 137448483930126) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 137449960325156) (lf 16980353181) (lf 16980353181)) (lf 3522863)) (node (node (lf 99517413499013) (lf 16509747208) (lf 99517413499013) (lf 99517413499013)) (node (lf 129207314800843) (lf 111060607123476) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 1098987168514752562) (lf 8255266859) (lf 8255266859)) (lf 3178869)) (node (node (lf 16040468655) (lf 1125976880844259340) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 13153894422) (lf 1728595) (lf 1728595)) (node (lf 1684415537923154006) (lf 9224471024023693590598) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 7600869300864496861228))))) (node (node (node (node (node (lf 1204363) (lf 7600896322462261133356) (lf 1204363) (lf 1204363)) (node (lf 131404458746027) (lf 8781541968785162420236) (lf 131404458746027) (lf 131404458746027)) (node (lf 185823505596499) (lf 909835981346619414) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775538359) (lf 9002956974950468698186) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 113811198713999) (lf 1107962482066030600) (lf 113811198713999) (lf 113811198713999)) (node (lf 33539064487963) (lf 90169483231246) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385289) (lf 9076689881661633511450) (lf 5973385289) (lf 5973385289)) (lf 140204578889967)) (node (node (lf 102815008792731) (lf 1071946878649925640) (lf 102815008792731) (lf 102815008792731)) (node (lf 1614019) (lf 9224470993237368012814) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 909820588183666730) (lf 6375989279) (lf 6375989279)) (lf 3309875)) (node (node (lf 1026915284316102788) (lf 1108019656671526920) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8634058123378647646346) (lf 115458653700116) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250187) (lf 13556596786) (lf 16846250187) (lf 16846250187)) (lf 3277175))) (node (node (node (lf 581655) (lf 9298140900131284402234) (lf 581655) (lf 581655)) (node (lf 11879653521) (lf 134149814779916) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 14093533206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 134154512400466) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 936845490254913678) (lf 1107963581577674760) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1126004373065261210) (lf 882783596854001678) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 51133398278171) (lf 9224470999834437779482) (lf 51133398278171) (lf 51133398278171)) (lf 2105593)) (node (node (lf 85837127663781805736280076) (lf 111055640870920) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172896167502018) (lf 693635709831168020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826977) (lf 7453376411968333201450) (lf 1826977) (lf 1826977)) (lf 3260741)) (node (node (lf 128105521160357) (lf 7453151215494289850380) (lf 128105521160357) (lf 128105521160357)) (node (lf 990906280989720716) (lf 909811792090447894) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1144046262788374702) (lf 7748524331441874059332) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 981891931754414110))) (node (node (node (lf 13624369291) (lf 1125988427461771284) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025317) (lf 8781316789903305113614) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 738675004639838234) (lf 134704470204565) (lf 134704470204565)) (lf 13946306041455445884986)) (node (node (lf 117110136283269) (lf 1125981278890524680) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091053) (lf 7748524301755060109326) (lf 16980091053) (lf 16980091053)) (node (lf 122610245001371) (lf 11006263332) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 86441664369572614550765582) (lf 1126007667169984520) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 9076563777573532024852) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 9224317886243199926314) (lf 16443580645) (lf 16443580645)) (lf 3342675)) (node (node (lf 1053944578930204810) (lf 9395421196) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 122609439694991) (lf 1098968476816801814) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846332147) (lf 130855037943876) (lf 16846332147) (lf 16846332147)) (lf 7822230218754297856024))) (node (node (node (lf 112710479126669) (lf 1126010968322555978) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252682408119) (lf 1125977980355657742) (lf 135252682408119) (lf 135252682408119)) (node (lf 103367511432038939215052822) (lf 882790193923768346) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9298289549712696230074)) (node (node (lf 10256777044239291973655) (lf 765696601867108360) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12819226783) (lf 9002956941965119864846) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 9224263839749136498724) (lf 6241755165) (lf 6241755165)) (lf 3227941)) (node (node (lf 1351717) (lf 1044950569250865160) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045380) (lf 9224254823753788719124) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 132506789159081) (lf 1044942872669356082) (lf 132506789159081) (lf 132506789159081)) (lf 3342691)) (node (node (lf 846773498580123788) (lf 93467883945996) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7583965201) (lf 111055640870934) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 127556637229126) (lf 139104933028021) (lf 139104933028021)) (lf 7822338307344378200092)))) (node (node (node (node (lf 10000375941) (lf 9371783753541599313964) (lf 10000375941) (lf 10000375941)) (node (lf 16040452239) (lf 7748542315054057996300) (lf 16040452239) (lf 16040452239)) (node (lf 8929206034056162730178) (lf 1071965570347876374) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204310421687) (lf 8781695125257353756746) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 927828394321764490) (lf 693632409685573640) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 67623924949019) (lf 9224110705267177717774) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 9224281848650087874586) (lf 14564384981) (lf 14564384981)) (lf 140204310257855)) (node (node (lf 102815008776339) (lf 93461844148232) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 765693303332192276) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 1098971775351799850) (lf 17114587355) (lf 17114587355)) (lf 3359031)) (node (node (lf 12215238824) (lf 5682236762817187397644) (lf 12215238824) (lf 12215238824)) (node (lf 42336231399437) (lf 134150351650836) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1126010965704917042) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 93469293232136) (lf 40133852274697) (lf 40133852274697)) (node (lf 168228903354419) (lf 9224470992137856385036) (lf 168228903354419) (lf 168228903354419)) (node (lf 121510330785989) (lf 15570108438) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456441) (lf 130857453863016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 738671705165299720) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 9529868302) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 7305676355290286866468) (lf 67626072629275) (lf 67626072629275)) (lf 3350935)) (node (node (lf 121506572230805) (lf 130849266089992) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172895966150788) (lf 6272631656766815633428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 8781541985277836836906) (lf 1777873) (lf 1777873)) (lf 3424585)) (node (node (lf 10994736881380318609451) (lf 8781316788803793485836) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 61029271330891) (lf 1071941381091704854) (lf 61029271330891) (lf 61029271330891)) (node (lf 1974385) (lf 9076689904751377694788) (lf 1974385) (lf 1974385)) (lf 6641530507245635469328))) (node (node (node (lf 24740957921293) (lf 1318934) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 693632409685639182) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 7748371185964799000602) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204713140467)) (node (node (lf 7822230218758660702340) (lf 3355623432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228309023) (lf 9002902898769591320590) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 7305793448880598712356) (lf 138003407855771) (lf 138003407855771)) (lf 3277083)) (node (node (lf 999887088878043278) (lf 13288128520) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 99135754527527676485877828) (lf 909808493555761172) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 130853293113386) (lf 16443547813) (lf 16443547813)) (lf 3359067)) (node (node (lf 33538124898341) (lf 1125976880844029964) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532684431) (lf 882798990016725014) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 9003083072441500418116) (lf 16846315731) (lf 16846315731)) (lf 7822320290746845429784))) (node (node (node (lf 6346382602072256233604) (lf 693631310173929480) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639157) (lf 7231817309306648477710) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 1071941381091901466) (lf 122609976631495) (lf 122609976631495)) (lf 139105067245789)) (node (node (lf 101165808427156) (lf 10334978056) (lf 101165808427156) (lf 101165808427156)) (node (lf 96718788214909369626001440) (lf 8781695092272004923406) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 9076707901557701165092) (lf 16980353243) (lf 16980353243)) (lf 3162411)) (node (node (lf 160532187643941) (lf 15570108424) (lf 160532187643941) (lf 160532187643941)) (node (lf 1486246157188956235) (lf 108861583835156) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1080992018976014504) (lf 1107993268392067122) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3211631)) (node (node (lf 61026049810447) (lf 891789696731332620) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448465) (lf 130849266090006) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513108) (lf 134153707094086) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6862999530218191224862)))) (node (node (node (node (lf 13221666949) (lf 8043618181331607306286) (lf 13221666949) (lf 13221666949)) (node (lf 7583703081) (lf 9076707888363561631756) (lf 7583703081) (lf 7583703081)) (node (lf 8929206034056095482002) (lf 945866977925742614) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1144050661371822262) (lf 135253487173706) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 9346855575561) (lf 882783596853706760) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 7453250295785603809294) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368585) (lf 127553684439066) (lf 14564368585) (lf 14564368585)) (lf 9445881521099197104318)) (node (node (lf 8043492070650799079562) (lf 945849385739436040) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 178126521466949) (lf 909808493555531796) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038111) (lf 7453367404769078444074) (lf 14967038111) (lf 14967038111)) (lf 3506491)) (node (node (lf 1384489) (lf 7453124193896525578252) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 9224443974938138624020) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584177088541573166) (lf 1126015363751493682) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3309947))) (node (node (node (lf 9597722763) (lf 725160913396727822) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 6272559595874242691086) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 16509747222) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302812229816) (lf 135255903092846) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243022086335823893) (lf 891794094777597960) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107381) (lf 7305793436785970806798) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 8781415881189735350308) (lf 121510733439131) (lf 121510733439131)) (lf 3293449)) (node (node (lf 121508719730837) (lf 891820483057057800) (lf 121508719730837) (lf 121508719730837)) (node (lf 5839118407) (lf 7231889370199221420052) (lf 5839118407) (lf 5839118407)) (node (lf 2900074) (lf 7748542331546732412970) (lf 2900074) (lf 2900074)) (lf 3260747)) (node (node (lf 102816082665643) (lf 738667307118805004) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300559) (lf 765702099425329174) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191877809) (lf 111063828348996) (lf 132507191877809) (lf 132507191877809)) (lf 8043618164838932889616))) (node (node (node (lf 1207006484530167821) (lf 891802896977936420) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1098979476296204436) (lf 882783596853772302) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106587159) (lf 7231889373497756303386) (lf 48934106587159) (lf 48934106587159)) (lf 140204578857179)) (node (node (lf 30238650343447) (lf 115454224023560) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341855) (lf 111060204470286) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 9224254832549881741348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473693)) (node (node (lf 270367) (lf 1126008766681628680) (lf 270367) (lf 270367)) (node (lf 128106595147973) (lf 1098959680723894292) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 9003083058147849257002) (lf 62129453998121) (lf 62129453998121)) (lf 3473761)) (node (node (lf 103915460059301) (lf 7305604284502109274124) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781587041621250719886) (lf 1044928579017981974) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 68727597867061) (lf 111063962566726) (lf 68727597867061) (lf 68727597867061)) (lf 6862963500321660567580))) (node (node (node (lf 7527046286980775231620) (lf 882782497342062600) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622761) (lf 8781343811501069385742) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176198) (lf 7748515301152875118618) (lf 999917878962176198) (lf 999917878962176198)) (lf 1153060609606975676)) (node (node (lf 1269787) (lf 1125984577425457160) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 130851414065166) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 130852890460196) (lf 14832803997) (lf 14832803997)) (lf 3326251)) (node (node (lf 125905692598437) (lf 1126027458379579400) (lf 125905692598437) (lf 125905692598437)) (node (lf 113813212455051) (lf 9224263830953043476500) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960523) (lf 1044943972181000242) (lf 7449960523) (lf 7449960523)) (lf 3342703)) (node (node (lf 97318524510351) (lf 1071933684510507020) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948553) (lf 891820483057057814) (lf 16174948553) (lf 16174948553)) (node (lf 9298262528114529304756) (lf 9076870049835984470086) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 7600896320263237877800)))) (node (node (node (node (lf 188425) (lf 8855392017465150701620) (lf 188425) (lf 188425)) (node (lf 16174686383) (lf 9002956940865608237068) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 1098989367538040854) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 9224444004624952574026) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059469) (lf 1044913185854963720) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001528610971) (lf 8781415869095107444750) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564270233) (lf 135250265948186) (lf 14564270233) (lf 14564270233)) (lf 1056889)) (node (node (lf 8043618172539877081226) (lf 1107978974740693000) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377215173) (lf 1071938082556788756) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 8781532978078582079530) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3547567)) (node (node (lf 15637749925) (lf 9002650696090946486284) (lf 15637749925) (lf 15637749925)) (node (lf 990906280989769924) (lf 738675003700232214) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507191861423) (lf 16509747250) (lf 132507191861423) (lf 132507191861423)) (lf 3416479))) (node (node (node (lf 10403045515) (lf 891794094777704468) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412501) (lf 7453151216593801478158) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771093) (lf 1126030756914511894) (lf 134704738771093) (lf 134704738771093)) (node (lf 69827377979451) (lf 137455463252086) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117110136316053) (lf 9932275720) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 8781532962685419290638) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 882795691481907236) (lf 122610245066955) (lf 122610245066955)) (lf 3457297)) (node (node (lf 8117414157133615939724) (lf 13153894408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113263121064130) (lf 8560054943508725055508) (lf 113263121064130) (lf 113263121064130)) (node (lf 1990891) (lf 9076707904856236048426) (lf 1990891) (lf 1990891)) (lf 3195219)) (node (node (lf 129205167055019) (lf 891789696731103244) (lf 129205167055019) (lf 129205167055019)) (node (lf 122609439695047) (lf 909817289648668694) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731607728) (lf 9224281871739832057924) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 6715326495137909162008))) (node (node (node (lf 86321394720901) (lf 909835987185123398) (lf 86321394720901) (lf 86321394720901)) (node (lf 65425170161687) (lf 1044913185855029262) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426781003847) (lf 93468823470106) (lf 65426781003847) (lf 65426781003847)) (lf 9372081034555501134042)) (node (node (lf 3691241495) (lf 134148203397128) (lf 3691241495) (lf 3691241495)) (node (lf 17114325179) (lf 9224281842053018107918) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 108862657576996) (lf 6241869909) (lf 6241869909)) (lf 3490079)) (node (node (lf 1319071) (lf 1071967769371164680) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 7453367392674450538516) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 9224480015829785559082) (lf 132506789388457) (lf 132506789388457)) (lf 3195235)) (node (node (lf 103915460010125) (lf 765688905822715916) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1107978974740693014) (lf 1712209) (lf 1712209)) (node (lf 1675405039931916340) (lf 8560235114981610897478) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 8043591149838238384156))) (node (node (node (lf 9961593105864873607183) (lf 1044912086343319560) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 16711622825) (lf 6272631653468280750094) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951430) (lf 7748524308352129875994) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 69827243729007)) (node (node (lf 50031738740763) (lf 891802890870751240) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 9003083042754686468110) (lf 1515697) (lf 1515697)) (node (lf 9298154428528259072156) (lf 9224443983734231646244) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3162419)) (node (node (lf 125906229502117) (lf 16778215432) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509461643) (lf 8781559987581718446100) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 1107994367903711282) (lf 7181262891) (lf 7181262891)) (lf 3309941)) (node (node (lf 12819226795) (lf 107761535320076) (lf 12819226795) (lf 12819226795)) (node (lf 50033618231379) (lf 1071964470836232214) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537923153974) (lf 9224480031222948347974) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7822230229749414133804))))))
set_option maxRecDepth 524288 in
private def p34114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c31c46378d4e18da31ac6a70c69053e0af814e82a7057c0a946978d461a5a34ac6a30d291a4e35186928d231a8c34846798d4a19e233bc6a50ced19d635286749d8f0b1477f475580923b1a38ec2330e0a06ca177c2ef0a3e1d5438e471b8e360bba76bc233036a1c1676b870486870c241e783429f4715ec2be8d389f4315e46aa4f9f88be3e762548e4586e21dc6766840687bb14dc722877087af0f7429283d69f3715dc1b64f718aea3dc27ccc25b04653e5e371816c9e5701047954f5980823d627cac4ab1cd13b2e2528e688e73193476587389f2708040ca4f918082025235ec7510d793e3e31086009f1b13341c447878eea1e1a3cac7750f29399e2bb8e669d073a0c1184f2d80c207aa371c5371e5a1b8a7c5c28f1f1319fc25688289f0f129420347858f0a1dc27c2c5750cfe12b47254f838aea19fc7254f818cfe19327bfc57b095e0dc2725c64d0f27392c3c94f7d895a3dd27bdc1d103653de60f68e4e9d83193476084069eef096c73946f78dee193438c87989eeb1d8c2034f738afa393a7b8c67f0b351dbe3c8876e9edf0ea41b847678ece14da7b6c57f1ed9202e07d880a9cdf0a447374f6d87161cc22f5c4af0bc715ec73045b58bc617ac2a242178d42085c2ab85b4828314c429482c1028117fe287869886c7165c2aa85fe86c30d8429783629ed70b2433c4f6987e213b429a4f6782c20502069c1b71e210336069800301993d96290852507453d8e248851307d614d278ac0151e293d8603682c51e21138e34e84e30bb619b27afc23d04822d327aec5c9061a02b421c84149eb700f41c14f598402072279ac00f1e693ca601c8f289eaf17147aac5470a893ade2a78eb68d67056415a86b29e57080404a46b389d23cac3594f5381563aba3d0c7a10db31d6436c4f518b8a15127a7c54d0a893d3618485448dc30c641d346b58d6a1b827a5c29103653d26024800c9e8f0104006432d8aa20cb27a2c00f01560032387c7a30e1d1b5636a81268d971d643654f438086003235fc0ab1e411ace15a81288d6302b420940ed8d66056c36580ec8137147c04d87570d621afa36ec7a30db93d0600b832e9e33005c78c4f3f8c063cf638087838f221e0a79dc28f1ce53ce62018e8f045d3cde2a785f0866b0cd418a4f2789523c9a799c53f0bdd39e62a781889ca33ccc0b746ad8d5a39423c6c721062d1d763ae85368e6314dc73c836c8bf31dec39845f38bf214ec2f9477980220032397c72f0f1a1de279ac03b00191e7e01e800c8f17011c0064625856a13a4312866d0f161e763cf879c8d5714dc355875c9e671bac394c7510e513cc62e485449e5f0c4c390c5370e423cb63c7875c9e571b6435987a10cd93ca6057800c9e4f0a347484f25807e047a72cc38f1cb13c8e0578f21807e003278fc24102e13c760e58e469e371a8c28c8534821b0c241a1410b821a042c0064f198a920cba3a4c03900e510a628f87490851046e0b084f102353c5e0b082bb05b20c1278ac54b03113c4e2e385449e2308640f3411b8a1a14d208cc11b000e0462781c30707d614347868f030a6a0dcc24b832e8b871aa41fb85c29e1f1aa42e14f0d89d613b41974f0b81560322723c5371c8e06c2781c3eb1e0614d2784c37307453c1e183832c9e0b05cc0d44f0386aa0f52780c30900191d6e01c806e8eab1ad43ad46d58a3e1b543cf87549dff058427d806d027d1d263aa879f0e913bf61b984d499eb33d42558cf09df7127431c4ef9820a3bde3a086cd8f0a1b3277ac28f1a053bce29483669de315241964eef8ad218ea776c5690bdd3bae2e585449dd316242a24ee78aa20e7a077c16301dd05360af814c9dcb125c1f8831906cd3b8e27c867a9dc31a342d34edf85d21a1c1084edd85b20a8a76dc245033a0622761c3071d853b6613e8ed49daf1dd43794ed589363b3a769c57f1681399673281b29da313cc22940f582c6127c07a4ecf82c603d2766c7350e813b2e3a887969d9316142a24ec78616162c1c447158f461c52762c5810a890cf6184833c8d0b1a6c3424ec3886e1052760c7411d7f1e143c94ebd807607640374ebb8a9e151275cc00906851d363d1874c9d6f093c0c5475f8ebe14da75ac01303d51cb63a8872c9d670ea473446af8d5e1bda758c57f06e239940da4eaf802a003239ac7850e691bc6378816d0d5a1b9a376c6af0dd93ab61c583169d570c2c0098397065d1aae35586e302e13aa674086ee9d4f1014752c3171d47395c39e4ea1883e101274fc01700193a7609181029d3711542034e9984623a3c20247458ea21d123b1c7630a6d3a5e29b84050ec71d8c3a1c7750e853a561ab856a9d270a2c7394e91880e08cc747c7450ea21c1a739c5371ce608ca746c01501a13a2e09180ba9d131d8c29b4e87847a39ec742c1711d071bfc740c78f0dc539fe73d8e7d9ce614da73dc23d046139e672287349cef08fc73ac537046239ce3b18e718eea1c12737ce49036539b601b80909cd70e2c7304e699cba0dc2733c53707561d9473183709cb30dbc72c83129ccb1bd4731c7510e71398672e836e9cbf004c7294e5d9c961cd272dc36f062e39663998e578f1e1c8272ac28b0465394e01b800c9ca31bc40d94e4f8a6e391c0da4e4d8f0a1bc2725c6ad0ec31d8429b4e498a6e391e3788e458f0a1d82721c5790369) (ReplayFast.packedGroup 6 0x16fa86bc2110436064a86ac497091e0cf24dec877003e26f2869c5cf099e02bc20a50d1812a023c7f2c21d01513dde0f68fe4835b07b40d68f76a19f145423c50cd833e425c0c9818904de432e1708266a1930d141a050c78292082c04a50c588c6100a861c419094a1052860c25b032542fe0cf8192a17b007c53150bb803a42e601188dca16f07b412d8ed6a16b00844974f779eee0652859c92f003e2fba858c4cf015e413a857c22103cd42b612e82329e530c347944f23861a3c8a855c151012942a615f82190609287e19f849108f126a64d48425143d3b862c0820d1dc1429e310855aa14b171c2f68666a147107c2f045dd8c421772850c52d0a6605840b2839f00e1427e24d80f2a13b08942df509b875a0db284cc3ed067d425e0cf8190a12b12ac3b085370e6a1d147f050939ed61d62848c4550219423e248851708f1069e0d382471cf1423620c84a50809422e8098fad8dea1c1c7d65087879e421a844c0111ca5421e19f85c30b5142162019083868a11541a0508187160cba817d02f0e753e667cc8194a0fb41f447e507fa0fe336a3bbc6af0eed41fe0138bc09f873f0c1b8468d84e21a3283ec01f177501e60f681b480eb01e40008074a0f7173c20a841308d2416a83cc3b9205517fe333866105ca17fa83bc6690cbe0af433d5075858619ea839c2750c6d419e8338070a0e30ee4837c359067d1a363468266a0db009c5fd46e7803e2fea356c6ad0dcd41ae0d990698e0a08c2833c2c503c5419612e8e729d27097474950638b9e0d641ad905b209e105423784310a69418605684330829417e2a68435065d156631085589eb70d147ad505da0a2105282dc4b5098214d282cc6670cf60bc434c50578a9a0caa82ac43520a7104c828c003065d413e2e78416a09b0274037504b83460642824c5812069411e1f985bea08b0fb42df504386e23b367668404a083009c01088caa07f16047d7503d83fa40ee0d08190a073007452b50378846100a81ac5c71ea93f762558fdca0673b341b8503184ba4052817c6af036140b613682eea0570d4c19f502986ae0cfa332c67d0cc7199429f8662a04f07bc0d850258e86100a811c3ab067140861d4814301293d167a28788a03f0d5c1a0501d8716106419750098a92402429b501b892618da804ce630e8a0db41c59009064d40661418114a02f0c1c2a48544a02b08f4117501380321d1473184ab1dfe10141c584191f4140461b3852508f1403e12d81970325403631085dea0173d1429b4971803a25c2804c4190805401e3b08e891c9a39c47d65005832a06440a4900384e2099a800c4ab1cc10a7e14c829e9fff091c0ce8e789ffb08fc1174eef8aa23bba7fdc3f5014d0a7e14f83049ff309240c54ff789fa0b247b34ff583fa3fce0cd81909fe315440088fef873a0cba7f6c2350be93fae22f846317793fa61f68fe89eb73d6c19f4fe984523c3a7f3c19902d93f9612d81949fc71d8472681b103da1d747408191032e05b27f0c75906e23dae22a8f6a9fbf12ac19f8341075211547eec3711d9a1d627edc19703213f663a286ea9faf083c0c84fd5879e0cfa7e9c2c70cf53f4611d8fba9f9f108c11f8f389f9b096c7e0c195032607b40cb8fc09f973eec0b8825b0dce065472681ed03613f26255875905161d047488fc79c9a3f1612d81b503da06527e1c3a9067d3f0637881b09f7f10847524fbd847a3eee742822e9f73007446c4fb782da3ed60d88fb3832e07b40c84fb18072004c183800c9f5f0c1c2e38f4e9f5b0a2c7d5c231036608d40e5818a9f5318847d3c75f0f0618027d2c2b903cd3e862a8832e8ab317f42ac867d0b5e16927c6c55100320cba7b5c3a902193d6e1d4836c9e8b1d142014f418ec61d62777c01903153aee766836e9d4b3a9420147a38b8e3aea3c8c039015604ac08e478f89560a2c1b8877d84661dee384873a8eeb12ac1b84769846a05c23acc4ab080d1d4630184070cfa129433446258d3a189238fc0471f191c6601c8f448d4f1a9c777412782b2049a092c159024904a60ac812881d7056c075466d8d3a19b237ec71f0df91b6e38f86da8dbf1d6436f47098e321c22369c7190da51b1638c86c48d771c6435d46d18ea21b42363c7510d8d1b0e3a886c28d731d4435c46b78ea21ada37cc77b0df11d3e3d1874e8d9f1dd436746c18eea1b023b2c7910ed11d5e3c7877c8a6f1d9429b451f8eae147a3a9c7530a3d397e1838e5e828f055c0a346a38aea3e8210bc3e5042d17fe35185fe9df71a9c77d46a58d4a3daa196c0190659138e1858f5a81a70ae406942b18562138a75bc0151d6d3c661838f409e1b0c1c78c46b1861a1ac2778c3071e193af60088ebc9dc70c1c7784edb8d4a3b8a354c0151db502a60b280a88147059405140a182ca0282053c165014d04f60b0813c86570c1c19540a582ca029209dc161027504e60b08138827f058409f438586160e120aac15f02a905460af81508b831aa42e045bf8d5216fa2dec6a90b7916ee35485ba86530c1c194432f860e0cba209c30d082510461868410881f0c342074eff8afe0dba193c307064d0d061848340867f0c2419f4415861a105220bc30d082d0e06185838087130c2c1c440f182c603c2079c16301e50e0e1858382870f0c2c1c3467b8d4a19ea31dc6a70c751a6635186988c73)) (q (ReplayFast.packedGroup 6 0x496628e8154a4af12b42025255892e123c1a052538a4214ac1ec41dd83ba077c15552518806493e7518314a49b0b9428a86130d31492e1dd83cd248a0c141aa8340a49300dc105808d05c606523b5c7290ed5491e02183c307094916184833b2402437c279832c8b5704342d485ab0b024602921c5c321323c3a920c33f021a12441b3523f8b060f241c2523d892618d291dc6c50e5548e61fc80a6a46f0fcc86c45bb87da16ea91ac19305c209bc41952338aa20622918c1d9038d48be33b867b0a4213bc34c8668a45b0d9c1a041bb8a7206ec0c25221a44248b41d883b31ae548b66c483ad1af548ae2778678a4530b9434b417982f20642779c3f11de60e9a913c273032547e690f81f5036e47e2912c1c70392075c0e9922383fe0aaa910cab115520eac555521f833e152c00081870372425a90ec19f04ea064a90dc1b7212d47e60cf81c5038e42fc8bb81ff04de47e28f6c1d923d9465e1f69197038a074c78752198a961faa90bc54f1ea147b60e281c722ea47b2052c21d010e029290ac521074d484e2c582e905be44d2908c49d09320cb2907c2e921c9483633186690b8e19ea8f7c0190aa201242c591e70316061c0e382b723dd482e28c82e50d294826024858b1f420e92903c5a5240b16b410f8f0ea407142c1828491091e0cb2900cf170a260cb424783049f4300642a88fa1070e437c24b850d09d60fac18251ff8b160e943aa91fd867e04348e0c50b238147ee1c78312a3db00440ec912d23c647b40c551f9856e0aaa8fbc4a9208547d62548404a3db0adc8f651f38b0a07128f8c2a1023947be2c59139038a0b6c8f6c21b055547ae27d8f66a3d313dc7b351e7831609dc0c351e5869a0c4a8f1c1d9002244b413b818aa3c31b4c39d45c187ee17028efc20f0329359e6bb83491acd47762798304a3b7061c15f8188874b01241c243a1874a14ac1d051d98582062a8ebc6170c3a124c31d51d58a321a5a8e9c3490625439628c90e4a3a314342898416a39f01041008585236b46d47ac51cd858e0aaa8e5c4cb209d47260e482b90389471e0038049008a104c8708416a38b07d41148190a37b46f427e8118a38716142d651c189223d8a8dfc3b106e146f602285890542198c33481c70b8e3f4a879c589040643ca8ddc297038d46ce0c891b3039146e61ca8355060946de024858b226a46d60c891b3838a0b6413891a4a36307248d281c4a35f0b8c8d6c51702a9469e2c282032352469c8d5c2dd02a9469e2c28203235246540e482e3234d46a628d851d0b59469e0228152a273162c89c51a584420ae415551a3895e19328d0c4250629467e0cf8570a33b10143628746a33705940af9199840202328cbc3ed0b3e087c2e05195840606528c9c3f70b75464628b814ea31f123c8c6c513060943f62be90fca3171a1c30a4fe98b4e16b47f48190a313132c1c3518785ba144408981509e5b088c796514d8152028c10e914ca30b182c8395183892618e2353c27f0d4d460628a9180a1db024c048851705c643b28c0c2e50c261a528bfc2c70cf145f609a917b801e03228bcc4a10c7545de2a58184a2eb00ec0e282db038d45ce27684f3082945c603b80710446029a8b7c0d1019609e476750a9834641ee1318192906720cc85450639066418a82dc83320f53da6419905a853f20cc14f4f6390663da278bc8331ec53c0e4198f02823720cc08d453590663c5a182c8330a690aae419830485530a341488b2684b30aa417882aa84af096417c825690430b0412a47e38dbe1c4a3e5c8210f9602d43f1516d8b1615128b5c28d1ee545a60cb8f968f271e4c32551678e1208c2728ce5106293a6e2528e9aa2cb1b8c7f3516388463a5a8b0c41f1d49457e28482d705dd457611f90f48fdb173c77447eb8b963ba23e8c7d10fda03f43f5515b8b120a840e3515988c6402a7ccc1ed1f3121463b287830ab6403c30048339066007c42851578032061a8aac74506e20ea474d810c9d671154759810ca2a70a440da51518b1243ca761c0ad1d85453e740816ea29b01040e2514b895610128a4c345062943de20f83148bfb43dc2fe51479ce208ba8a2c039025601da8a1c00f025602ac0684f75894a3dd28a0c043012944fe33f8ec0a27b118c7ba513b808e13341c351398092071a89bc063015144d602481c8a26700f41cb83848673115419c51318e520c52897c45f201544b60ec8011030d3e9e12e8fa6a25708f487a46d5864e004c1d142b382b20acc02986d48bfb19fc2fe47578eae1d72894c28d0369449e2e58478a24b09040b7512383a23c7a890ce4d035d447e2bf8ed6a05f15fc817511d88c63e3a817d02f06d90f761ee8f70a23715d429b5119839605b288bc3451e5d1bde37b81b4a22b1e54379511384ce064a888c38b0625443e22a910d883e402a885c7450e52442a200c41f0801442e20f831521061002884c38f0e611bc637881b2a20f00fc08a805f0119441622a90f8a2071c8418a5101871610647c650ff8ae639ca87ec28d1ce543ee2548406a1f312a47ba50f78f0e3a2287ace7d045d43ce02282a1039143c62bb8730a1df1d7c3b2855aa1db00fc0a84fe383a23f8a875c1d11f2d43a6146871ca1cf0d1c79750e58b461a62871c13b027e0b0406750e189d6136286fc0190655437616281e6a1b7068c0c950d9843e) (ReplayFast.packedGroup 6 0x1c240728232a6d3007c45253679f82096c38e511385ea0bfc0d091129dbf0e7c8b845638a76064c0ca81a10ac63b7c30b536385d2185a9abc39f00ed4bb603b83f500dd4b6e0038539268a080c96d819503921fc616c82aa87330e4c1cc47ef832a400c0c844a381de128a3efd2e325d91f6e16c93568fa70bc417d82f904ce06a40c940fd8a764d8a07dc0fb0fb61f4c07e87f08fb703fc3ef40fb8fb6206407d87ee9fb71bb40f68fdb02dd4d96295925324814d8e234925508254d8612e90f4a6bf29449aec01f11214d6e1458fc58ece39cc3578fc4a6b30a2c73f518da31a2b642bc8a96a31b15dc2bf8a9e9dbb0e24943918c85473b74151935785b606529aac539041a065417285aca6a714842918452a6a31a1c32f47c794aa294c1458a4e81e303c43e3534f85ce05529a6c21d014d4cde27b845295674cdc524823b15654d2e234835b0681451e0b786e9a28e1ba29a4c2e90d2d4d1e0908076a68b080c8e453438692227a9a0c67d0c2d4cfe0e5828322714cf6376870921814cee52d857f14a54ce61a2924ea66f08f41208a38a66b08f4860533395964cc60138a60a65f12ac1458e98a65b12ac1b7532b8dd61c1c860d0c102dd4ca629d86190c2e125428a8476a183065c860822ea64f1c2493d4e559caa29fa545ca8b083e2a12992caf7264715d457e52fda5fa2b8a990c469068148a630a92290c314c469888340a61b15dc986531f89d613cc1c3531d8afe0dc298dc57f15394c661e0810ca62f28fc2bf8a36a61b14dc394931126194c568fe8388a31f132c8c4918f07114c4e2758304a5f34be4086531188aa402a987ce810dfe39ea986d0c9062911468a786fe889f1144294844e9d9b3b341b7530b854219a2984c23d02dd4c1e0568f34a60b096c11653038af615fc552530195fa15ec56b52ff895215ec74b52fd883e2be2756c707094a1ca47568386a5f708cc326825b0cfa187297cc5a30c394bde14784ad1d210e661cc8304a5eb08f4979c28f095a3a62978c3c125df0cfc086838523820e22976ca41084a2b9a975cecf01ea4ba624a833ca5cf2a742be8afc9dab032476a80d0a5cb0e141c4838b094a3a9a971c41f08422922970ce970f1a4b7e252838b070d4b7605d8f1f0242072c03b52db83aa07e40e2502d82b640b28afc69b22bd492e2a8924a8bfb15d42fe52d985b2099a159c4e705651bde2be86f68f1f15fc3c752a9807a4aa293fc30724fd49162a89244a3f306fc8fc5203860e480a900c307240146e61a991b8a36746cc0ca4fa19f420e12961c3e9258513762e484dc88ff09c423f4eb58a9a3ad296bc5811dd54b560ff8190a29b4a4c8a651b7a36e0652969c1f51fe5208605e8820a0ab153482a52d18a9a005c2238f06a4d31614934526b8b0249aa771c35f1dc549960219264a28b003c8a2527d807a49f28e7d1cf23bd46262c39188a33701048cd5199808246628cfc54b233d462e2e5918aa387080c8e152cf8afe0db238fc30d0e3d4b262c592c8a59b0b8c94a45e9893217a2947c041251d057e021815ea4b30bac92c46a7893a1a9a8bcc28122f148461839210a30b124c8c2515b808a456a8bfc4f922fd44d62c59134a1bf154486f46a589fa1a928b6c30b22d94b2e1a68314a447064c0ca819d0336488a964c049070d4b1e16392c589ea19e28ddc58923754b0e295852f07d60cac194854d0899137621a841300063c1a26dc4dd0a42136a387c2ff05f60942364c0eb04c21c3c364466d89d219b2960c5cf0a891f7e07c87de90a3188442846ab83a21aaa95fc2f70602099a872c6670cc6172c87243dd8aea0f7295ec5cd08e6105a95dc3c924dd3dce14681ed1ee540b6246902ca57319fc30152b78a8e189c2b552b584060642959c5470c4e15b23b8c77106dd4ac62548e60a55f0ec40f7902ea55b162433352ab8a660c0c2b38f0ea5530e5c0099133070e491c781832aa54f117c81b52a5800e161c2659189081e13cc951d25506094a8610c81eaa53f0cfc086834508aa494294ec1d102d948b6946922ca13f142c23b40bf84f202fc84f529b8402064294cc5850b514a5e278813ea52b145c0a843a58b160e922f4c27b0bd218ea949c22301514a4624d8448887710ec2208304a51f161410481c8a51b0d041f5810ca5170afc1285289a4ba12b477c5287870e0fa41c4528589da0e8a941c7030e8208c4202823508320342940c5790a6d49fe276832d07e2480a102c30b015e1c7c266853f082d07de10281f705553fbe0098feea4fb0e5c1c1527b847649e60b8823103960a0c0e352778b0e41da93ac3551e0d463e1f485cf22e6173c827918f08293b8e2158ee2a4e71084202527188e60432937c58307110cb6183832c8d831b043744eb5858e13d427c832f1f1a3ad2936c3570a9215ba3e1c16502c20bf4299852d06060e7c03a81e302ca058400880708f67118c89f402f8f6600bc3e1526b8d0e1692934c2030b51100620f924f0801499e2318e90a27f15d489f415f82ca057c932c3c3011d3a1674282309ceb08ec73a5263847608c2930c6270be1399677f857f1cc9197632e8696814b0fbc052525f84ee09bc0c9402b8d861ca405c802b06291dae1a68621062a1dac2ad525d895a101a92dc11503d313c47b341e583ca0bec0f4447f85fe0be413781e7030511ee23f852308f5))) (q (q (ReplayFast.packedGroup 6 0x48bca4c83c9298d4eb69e2841f275a02ac6418acb1af234b46f78547294637b4a64c57926b5531e9408deca98b008ca61d3c527de2b2aa60c5392727001c923538fa71e131425c9392a97f007c49346f9803e225236bc6f90dad52f61468232a1db0d0c1e7820f23be3f5c9ff90eca51f2ce40558c589f1f4a3c10483cf021e3e427a2c46304ba3d147c747898e8a1e229c7c389271e0e1aa5dc01f113d216e011885aa973051477c54b78c42118c7d34ef99df21012923c15f248d52d60558a78a9672d140558c62a963001c1e092f10a66490275ec3c302be47fa0b2c52d0a6605840b28ebd074d52be0118afea95b008c56740bd83b245d405e54ab8e8e1cac84254a988424e5a988c421262251faa53c02326b9526600387290e8a50b618b92df08094c461a29310a143001c1a1820f23be0f3c96680949513000c00392db214250b242cca8910b25262a52c0231505216e42d9247153d528e29c8007041e0f247f49355012a528628e8150a93f0a3c69a549d8cd617caa4dc007079e4a3c1a18209012a0b7494a4cdd99ba151c6715499878647faa4bcde90a8e37d2a39c02328e54a8e29c80072545525630c949385ca47528fec37323f9524612e92b8a91f0d6c98ac46d06814a8e98f92a2a48f491c1e19314a83711b4a0d548da3520542a45c423080952265f480af1745383e70d85471c1d170e5e080af173d16de93592050b6e170aa43d3591c05403e3b390f50dda403aa42cbd5015a2c3aa41cb0f01562e827e8cfcd1fa14d662bf9358a903317c0558b40a8e7291c0558a76a04307b48104c5da8e62df259fcb3f01563172382c28b27f21c1473d52dba5b650b2708d4811c2215246dd54818a8e15346da547f8842440a5d3cc17015e2e9aa3ec15902b602daa30c4a5081d5146a3080ad28a151ee2bf9479895614dc734874528ef0cdc3ac5475962e02ac5d354738156322aa38cb1d015a309aa06d40d171151bea3780af015a2caaa37cb8701563242a36cc9701562e22a35cb3301563142a34cb8f28cf02ac64e53fba7f62f0aa32cc27015e2eb2a31c74526555186585945f81ee02bca28545d985e151c61a545ba7de2b5aa2cce0d0a8e385275dc4ab1d76515e20f914aa47748ec745500fa01e5072a2ac02717a5334e669854d19f1270e01389c2a8a737042a68e26a8a32c640558ba8a89f146c0a8544d9d025072a25ca7527de317aa24c2c72559511e3438668a88b331c2a88d68a88709046ce544182720aeca1fc2c5038d50de29c8007286d50b629c8007285950f60138bb6a85f1084a17543b8842107c5c75439844a3c3a4d8c421083e26c2a1bc203038a05dc0c84e8583a23a127dacfb5253950d634382031fd150ce11e823b168950c607b80b08e9f152461744b18e9e12c2a17c41f168950b61019345038a064411081eaa85704143688706a853009c5ec542784b6477aa12c4d10ccd4d360138bf0817b001c00181d927064b4c7fd80bd026a060c0ce82aa810f021c9a6542389a20e22a10c027179d507e589801f1169507611d816ea83714ec3148614a8332f8ca0bc01f124550560138bcca82700844965411804e30e2a07c02717c150360568e22835b06d40d681b2a4f31d9c11d9278a64f14e43769326a7df001c9f7540b804a4cc2a04cd2518f60a2c6b854079a3a15e46e3540584764caaa01c02111a105ae0e5816aa5b74b6c1019401832a09c40c853ff844e4faa9fec28f25114fee2a78c34a7f30a2c0d950b7832642dc0c853f784c606529fac539240d4fce5d693f181562c729f7d19b27db14e48dac201236a3e4a93cc6ed0e1249e29f5c19127d3065413881a8a7cf037c7484f3f84ba3cfa9f2c021112d49e6003853924f14f8e25d80b0a7c3009c5ea53df804e2f8a9eec23b21e91b0636080b8a7b708fc05c47998e121e629ecc74708094f5e9e293d5929e007c60653d381d20904211819901721b0489253d1803e2c525decbbd003e23fa9dfd3bf18114f3e4a4801f180d46861a491a0a79b008446d53cb804e4f2601088d4a78f109471353c580424f0e01388daa783148429583d2a47748ec18b53bf803e252a49dcbfb003e24ea78fce811e3d4ef60138c26a777009c6164edb9db6199a9dcc01f12a94ede60a93b5803e255a9d9c5751bd94ec625685751d2d4ebe6f685791a594eb62108b6ea40b14e4343920524d54b76001800704824b729d5c41f08422dca9d4c02716254e9e0138c34a74b009c58e53a3804e2c7a9d0c2e702a14b968208cdea45f001c29c92e48bff48bc2ff539f891e112a9cec5210a5211da9cdc06f00e613ec09e50e18a1a43829ccc6eb1eb71ca47318f5b06254e5e3948745210b421418a5373800e14e49b982bf056e071a9cac12b01954e4e01e8399060a0ed41c2539187120e1428584ed09ad4e3e1df83989ff701bc7fd8076a71b09ec31d538b84f24e2624a8ecea70b0d349c253878e424b2a981d30315be15f454b5385833239429c1c16102ca01ba9c0c57d0eb94dfe0908102a6870d1c9a1537d868e15f48814451832e11429bcc1fd031d4bb616082bf25da4de29bdc53d00194de617d82c1057e029c0374453891e114a9bbc1a105553b362558ecca6eb14ac1ed5373a4be094a9b8c2bf056e44e298dd31b15ad457e0ab915e9d1f3a3c201536f8af21d9a9b6c28b26d7) (ReplayFast.packedGroup 6 0x1f0a9fdc6190c2a524c086538f8b0652c29c1c2df0d314bc627c83a6a58347b40ec9382a4f3008c44e5231879e083c2d591dea223509c1194f778496062a3e1c189030e476c0c9819124be08640f382e10f8607726f5c00719c7466c8da4cdd8bee17bc13d9182951b161c9c74a859782008c5424a8981ee02cc0584839a30617d2411c58325e11ed60118b028e9742840118adc8e37008c54646cb8cd61b2a38bc25d21f91c561a291108db3161c96046cb846a17da362c28f1f0518fe0118a988bbf008c621452d99e21fac6774099a78a20e404c8c0c891b30240568b14855f33742a7854b1bd50a4e11f8ce284a70074493417fa126366a04cc09910722fb205ec01d11a9026641c80bd01324fca0b1cbb101562c8204cc0991f2a094a075c38b259102660038839017a02cc1298421253e058c2e9823f29521dfc85183fd061e113ca8786c5017602e4a3e87090462177c1368ffd059a123404c8bd904a6058c11f94a90efe02cc210929f2a1e1c247fe82310bbe001c41c80bd0ba6428c1fe830f089e1b1405d80b928fa09b4166848d013203ac2bf931081d71dfc851866b07fa20e4141853b0a7202c45ec9281051a03ac1e08c1a81d73074a128c3e81330a0c27482af0d3a14e40d581c9038e05fc04c82930c7a18fc41180a585d2168c8ea40998e2e1c5436586d90e3603ac0938099009a02943da417f82fe095a129c0bd1072519205ed51d0a5a02f411e82530956442c99540bd8a5a547441c825307fa12aca2b841f22161d0439e929f29b61cd472b83a9062e0dc41c7857f01ee14e40588bd90e9601ec5e180bd138d094e12995188a5b094ca8e83691072058ca8c90930a5a2f642bf9094908b15fc14584ab1f92115408683a90f1e3ddc758452d9072059c187852c8e9730cc7c78a608a5b2a246194253aa3a094c145857f1cee5474129857f051639d40b142fd88e60d02129c25302ce54741b48839061e2f6454492791865094ea8e883902c6109411f923b17b22f0c4e385390006001c0ec9231050608c438386c30e5202ec3a5831682c720e49fd416182c614b417e8161060214c4422844904a5547e00e88beaa3b20e460d94c12a37298400e88daaa3320e4a385517950e153c57c551592c2007456d48cb803a232aa89c4071d460c4aa88c2830465543e21094aaa7df008c5654839a7de20e4a7b550d80462a72a85c023155d538e1a086a70c31534e00f8952907353bca698839015e53b496d54d3a9c6008c41c8539000e534c92394c6a9a702bc56b8c8b29a6361aa84c5791c25541e0118a94a94b4fb4a5250cfa7ea481486748399072541600f8968a9fb0e3ca7e549b803e240a7c7cf8f2935421e2a585391fea083c8435503871e286aa80c01f12b148ee1c7923aa9ff007c45954fd9eb6536aa7dd3c51af153e600f8928a9ef007c48c54f5803e008c45054f38afe1d9a99ac6ed0e124cd28a7c197229d53c62bb8766a9df007c49654ed8afe4d6aa26c231216e1bfc0cb944ca4f315dc93c53ef80464fbca6354eb860a3da4218840ea9d30664a0e54e7a6e24d1e92f82509c8707bc721474b87164d1a36dc6db0e95533e6f385471bdd530e1e683bb0609528e23a83cd0219512e7ad8536a54b0434946853b077e4a92807c23b201d50de11d857f201d50ae53c801d11e5501628b808ea64f31540558b3498c7318c055942ea12712ac849530d89de1352849c577212548bea1582329f2b52a4a024d9d8aee0ec473448399b3a538c94f83a91072008c91783691f2a02cc055930d095610143a0873506e215dc2bf932729d24c6a993d3ef286e2bda986d29f298a0f3c9868c9aa5fb15dc2bf8d4e9f2b538c6ce929f245e008ca5588391f2a4bf41e787090d8a007c99394eb117d4c9e5c694cf1b354bf638486c5148a533c5574f958a9e2e3c57c94a9079e536c71a4d9d9072153c011922f07fa4f1420f943b25fa37bc0558d9d193a4fbc6a894cd0afe530a41cd4a3264e02ac011922f06d220e47ca8577263615fca744f95a89648bc9938023294620e4a6680ab29ce4284a768f950752043422a87590e8a536aa76d4e92986366aa74d0a11a9d539e55794c31539533625583690e8e1cec3ac8455021a0ea41b88577263615fc1a18d4ea8974c9c05592db803e23ba41cd4a3264e02ac011922f289653342bb93ef10724b6c57b54cda7de12ac41c92db15ee424ea6d8745212639a2a25c1ab2895530e9b68fc8a94748bc9e293270156320c6bc8023298634b42bf8fc926da1d9a993d3d7004648bca73929f29561b1438493270356007c45f94a9299a2abc1e794a2a99b533411d8a87079e536c67b5327a7ae539ca55929f004648bca7494a9264e2abc1e78d9b29d715dc9885327a64e501465a5327800e4c9c9f78a86a9d329149f78b40a9cf1084a72c01f117d538e9e294e1803e253aa6fc47529bb0f2c08654db8aee14daa6cc4d1070d535e0118af8a9970ff4a2dc02325f948be91780232996516aa6ac5792621516ea2d8ad71b0e34e4a6b929f079e384c2bc931129a9535e21094d596fa02ac64594d3a142532470954d1895a3a5aa67c23f299b02e406d822ea9975304a63c01f1141531652280ab14e9094e12980cca947342c9408d9aa75b02ac5be530ba41e1344985522f804653149e28dd7275a4f1429c8acb1a5a)) (q (ReplayFast.packedGroup 6 0x7c0155085883e4212759c5950c9939d665080ab1725299664d80ab1719214e04c830f0006001ca12474d89520a34758402b8056309a320c23d2af1058e1468e748057058c04c800b10a615142e285cb005619043bf8c3488cf1d34233477f883e4bd2320c0071886107c11e933d0e8e1caca2b8405062e4b7c61141638132002c42985450b8a172c0158eb30efe02cc05581630c822ed23bfceb314ca3e540b18641883e08f4a4c933d0e0e1dfc3a38231214619042024eb3a21602cc055947502c63acc5da510b94ca3e54a3a81631d6712a420f823d28c61012532cf951645214e53288532a6215cc61c8c1b095a3aca75dc4a91d673acc87c48538a7e15cc04c800b2a6e3ba45d38852909b30d460d884d068a3f7a751c0071872213c9f993110aea15ec61988231835305e27b844a94cb15cc429d31127e5213620f924f28ad00ae01580992b1e30ba359c23f25e500ae015958d0d66213461688d714ca305c9c9885294cb235c2bd935b17aa37ac429c01d14b9213601586b30aa65634187884d2962214c7518c3290ab15e42be8c3e90a7563401586b3109a026400585450b8a4b8420f8c34909b001c429959d0b1e299442a857b10992996422857d1845214e04c800b0a8a17142a995872556442c6f588530a6e1d145328c23183e107c92b4a658956515c6ce8a6490a702640038bc5183a30ec429838f1d75442e5ed8bd317ba536c255910aa5571714187858f2b3621345ee92ab1fbe107c99c55878132000c4228bbf1846307c256910b1f591ace07b958d016254c43598c26aa6314fc2b9809922da562a359c5730ece14dc744935b0da6398c3a287950d66306ca2b8c34a5572f4ca2b8bdc8d6702cc2b985d30d662f0c60d8eb7265a0764424c38f138d1ace5e9884917c212ac996828f0c960e3c3598102985330cc2c28ba7983621145ec402bab1a56240158099001615142e28ba901622ed45d880b3083e54c496587270e861014254947527260074527402bab12563404c800b0a8a17142a9830f005652c45d39451185a30ac61484250aea4e1c46b4ba7861e154ca589393174e556c751c57518712e9eac380ab25562c82015c099001615142e2802b1d462e9ca288c2b18521094a6d88d70e524b2a751d59d26223a8aaced59d0af615d460e559d984615dc61f5597ab262f6c2bb8bd2ab2715e42bf8c1c805717142a9830f2b3600ac75195972a720f3cacc857d2b2500aea288c2d18562f541468425047e235c118802b0e0d565e751950f2a720f3cacb9598ab37001caa291950a6218449165599a8fa294a42ac8552a8a2f82acbc7090d5e564cacac28d1f31564e5339591803a238a751c0ab164651d459084a9083e54c42028ea3259556262b99588835b0a340d650438752410aac7c0031786213c91a558d8132002c2e585450ae63ba4ac4958ba6b62f62ac4d3f326225192360c6c102dd561e21092e0ab0b10848ac55838046308aac0c5150d2d446688c81c08c7f18fc5ea40eb884210140758316a67f1bb43848171267e08c28dec58b054213448de90e4aaff189ca9a85f109ea112aabec23b25363e4c0cb825b0dd31ba4a0e556baad63d5aabdc5850c1e3d32abcd33d0ecd2a460118a90aaef12b4148925d2aeb038408252ab883e4b8274dce9b0705183e00391950406551495f86110c1e06442d392ab068155ce13282aaaae30f0c086484d909a2f4a7f6d0f51f4e10647f652e3a5c6456295fc0072a8a4afc8ca556588325592652c01f114d2e665cc80ab194955be1ad86310ad555860119560a5c7008c971556d973a02ac65447938cd61e4aaabd5571685544e19f810d068a1154a894c65969202ac63254b5a96a2922ab5c53f256e189c19d9495a92a1852971c41f296a4b8a95bc627256e15c41149044aad30f3c7eb90ed2acf48c42b3833eaacb187c2fa52e1800e4b82ab1c41d08360bbaab0ca4b015629ea7f6c61f1fd91b1625686c481d71294075555f9d121e1c95c555da6e204dc98f80cc8a6706540c983c32946082c19f86970c2e15a42994ff989ee45c20b2d1ff02ca0e927a2c41f1e890c0e445802311550bde0eb8ff882bf002c0018007246a425c17b830302be449c1084533800e0cfc920852b0a4a14cc1f892ef0706161c26b555b94c6556600e88dcaaaf02ac63055558a5614941f884d70705554e00e8a5a909b001c60e884d2a89544612d95109d1f118c74790acaaa302640058ee90b8e553e00f8960aa9b007c4b1554b804629f2180c0030601552600f8914aa8f007c4b24f138b023c4aaa2c2030b0a46caaa1c5c52a69550673194daaa7f0a3c119553d9f264a6c10082650d2e05448cc82270c2a15a49f5553b86763caa35ac685028e1ad43d2553988424a7a429c85323da2722a9bc5871dd554d631385f4a24f0f042c18823021a15149c885270a62449aa99c13122e154c645580ab1191323e64780ab1709323664680ab170554be0ec818aaa5b189c30a552b8b120722a94c4af06dd4b1e2fa92c70be1549e1ac85be83ef0aac0fb952585360702a91c399060a548625d83829f333e640da551d852a076c0e04301833e48d40c98189030e476c17b85330602095484e92b304cd546600f8982a92706248ed8254a46b425c0cf8189246a061aa3ec01d119920ce92f8832a84f16243d15425833e) (q (ReplayFast.packedGroup 6 0x26400585870a8a4e4c2e3870d80462a2a385c28701ce00aca35870d0e16520238bc5752abd1c2e385857914c91c2e2988099001621a42a2870b27261dac2e395610e2e21323b5d2e317311c2e04c800b0a6221a42a2876b0b8e216c12e84630e1521a604c88538a7e214a42dcc8d1d7655b2429c62328d220de8ac825d08c63fb2386d48100561c3441b870d10a6188a41bc0990016001c9c99127015620da429c46304ba026400585450ed6171c385484d804629340558a7c8e171c2c73a476b8a6251a2386c5830b0239d4311825d08c61c2e7938c5c8c472e440558c9e850f0a1c299c0e71f2a2f0a143c28727e6039c5ec85330132002c9ad85730af221542a28bc50b8e14c461d4533800e160c1e0926f070a12941c595128a63107c99a94aa850f306c5ec884527e5059677b8e9c81cf14cc0738531016602c4187858b1d7a00ac04c916d02ca0efc001800725a6213414391b303fe483c0aa91bd0ba23ffc9128295055514c6298853301ce0c3c01580991d7a162c001800725a6213414391b303fe149c05880f7249d14c6015853301ce162c29880b32a7202c407b83bf1d7a162c003884f1d4646cc0ff920f02aa46f2298c02b01320c3c001800725a6213414391b3163a07fc293c2f70d520aaa143c5270a6211e49164243a322053c0afc3bf0219039e015853301ce15cc9c9815f050e1c2c38685750c46057c29980e70ae64e4c015800b04863d140118aa50f462a82386c00710b51c2e2bc86c780462bda143c02b01320c3c426938e82bf14cc07385732726057ca9c83c1050e5662311c91f003a2a8a281c9190963007454e42878af2556a0afc53301ce15cc9c9959901ce14cc2bc8099061e4fc40af938f1865039e98880e681db161c9c940e78ed6059c015809910a612c474980e701d9090e04c884d00462a6a076c84d1a91039e231825d22b252dc83285371f4e43d420d82870d8e1d143118407048603fc386801f01da039a258c76b10a6118c12e85330056026418784b1109a4e3c59f955722b252dc74490f51f4e10646318787046a187c2fa92b90b8e3192258c76b10a614cc1b4816700560264258884d28d912c6231825d22b252dc83285371d1243d487e8fa7083a0a143a287870c46101c30182430a0612c438548538ed600aca12476ba6221daa3e1c5870f451dae04c8ba68c1f542469c45338c1e14cc015876b0ae656823b5c57301320c3c0058003000e3e8c70b884d0f861e8c4ae8e0d032e385420f876a8c1f14cc2b9802b2a62214c04c800b0a8a15dc43480b32146543c05894270e12456c0ec860f04ba118c7fe8fbf071e289a307c60f1c6d21a601585332a62214c2bb85730132000c003955101ee12ac05882f72aa6097423187591d221d1c1418709039208bc11a8189031a4afc4349222aaa74afc71b5551a57e2992429c57f0ae6002c7d18d5310a635243d18f451aa154c62998573005654c4a9c95512aa656866f5959792ba007456b5553ab2e23541e79552aaa314ccaa88577013215cc00585452b17183c61955518a6600aca9885330aee15fca9c8bdb079e5662a98d3f3183621142bb8bd9257e30ca866c4ab22791e2625492b90f12101a5d3c00327e6401c5ec4533a62202640158533109a2e9c00f896e974f00ac29990cd257e2e9ca988c8b1c2e384ca5b86c52aa23862a98c00b284a118ca5b85370e8a1d642038c9d0952509c73a5425803e25f2866d0cd0a654b8600f891ea19b2e9ca1292da974f03dc00f92e0909b000c8664533a62214cc015800b18664fcc61b8ba70d8a30e4a13884c8a6700ac988853327e54aae45f801d148914ce95f8ba680574aac299800b013254c4a9b802b2b4215cca9c93930782562aabfc5c52afd42de99e94f088a342dc2288230aa6354c49554fc7851a1d847e390fcaa63026400595312b4103c605980e901e156869888532ab3f567c6a385751a89567e2be85791c595676ace8d370af6351aacec57d0afe382aacdc02315c5563e0118aeaab1b1c24a58557b83a24a7475493f88a6714cc955d505005514ce9558533000e002c04c80f72af6449c2b993930132002c2b985450b9600acac5c023264956262be85791c7155eeabd8532ab0f35042ba8d3aaaf7026400595318ae615142e590a3aa7a428c7d1d5311f463552a9ed53d0af615dc71c553d9c3215d470955318afa15fc70c54cd803e2472821c023160d14ce2999042a1470264abd50438132002c2a285c50b9600ac821939329e9410e00f897b12fe257420f90428a6714fc95590a30b064d6c04c916d001654dc6aa828f01ee00ac1878e730046096c2998a9ca98b007c4bc50a380564aaca6290a2a93312b41478e891ce61b3ca4c4f998e0e1bd41458f98a20b1b44aba50a381ee00ac05890a312ba14fc011953102ce53342c28fdf01ee25fc45094a3220a54f2a66c02309565334369870929620a2cab9c28f1aa954c601180992672000c418890511420bdc96986a92ae63e4aa62c53f0132002c7749424a96308cca4cc0df0209509600f895d2673211448c52eda5da095297ac41f295520de0038836a53f12ec1c348379046008c41b50438952410c94f52e1917e02ac47752dfa2aa536a955d2ab0156428c47752aba14622fa8aace6322a939961c781d11cc9493e01194c4a21712a40728406a147) (ReplayFast.packedGroup 6 0x52d206dd3b1094e02cc07b84030e8e1c2401185f915be3774a51948f262242a40a880f30a5a09646a0828b0466036c06f87c08a5b0c242fd82012afa425c29645f988061cf472b8315068a1d149d8830b0bf2402c94085731eae51ca2fcc19f233e4ed41a0860b0325147e1e1833e894f211c253936b2a8d129e2a9936b249e0d4622a8351021a52ac1e1802326da2a921a8c45d08ae21944318d3526da1d1c3958405062e0c5425383e30a3e17e400f8350a49f45b42e291bd8b1603dc7c08049061603b40118ad1149a3abca5591bd249d4dae147925726d61d1a8ded33f004608f4583484781ee100c3a28537250215cc2ba88472b0e008c8de8f8180823e02423c57301da0c2c7a89473108e248475d801d248e2a92a39c57328e63aec9238023154951ce2b99472a9ab005491a484780923abc8549097108e52d68fc9224a48f010c9235473880603dc0248f8128e6008c02487470e121d0436680f7249e12b4930547388061d1c38487410d9a3a9499f8023071608f49648b07094a498614794b0a047171493047318aee0eac29b900b0e5a408c1888730914f009401088a6a04b107c812546d803a2492355c5790d5503ae3a3872b01d54b062c492c0a8d7466c8e7469b8aee51e2076c69b279a03b2a34d19b04023d6494d81c5053a068c8d2544d8e8e1caca11c41f28594ff62c394d8a7e3161ca114f3d8af237b2300cf3d0c014e4e2108334a71f108497f40ed8d3603b46065335891e1862993c189031606740ee531184ca082c0ca469d9a5a162c6eb469b804e03b4a7043f387e64afa323c69b0d3a191a985c53f032a185c30c851526914b8e2b892bf845216fa933cc8301562dba643cc8701562dd2927cf81151d46f6581857715bd45662c18f50a24f117c89f46d78b8a45b2094c6d7025143365e890a3803e244a850c953003e30427f6c01f12491e4e3c98fe18b8a189c2f74ec98b8a3b22365ce710f2a08c4365864a9f0308048e48f809f7f39c4a584fa7924a007c5f24f9984ba499a7c0cf591f260b641534f458e821b34aba4f138afa1d8474486cd0e8655da77bc57d29a10cd63ae900b1cae0cd2774cee91bba15fc69a4ee98afa15ec6934ebb9d4637e42bc8d349d4715f42ba8d2e9ceb009c5f34e41895a12ac6ee4deb895a377267dc57b0aea217c56291cf1bb133de01088c881db0ff40764c29a61645420bfccf10aea33b2076c02b01da2fb40bf80231bd62aba0bfc5730b1616140bf8d86974f15dc2bd8da29733007c49a4a9180462b5a0bfc17f185105a6754816890bb15dc86640ed8056342c0158b9910ba2e9c5488d9b1b0e4a043688745004655dc55780ed1b412a4642e802b152132d611380a698cb14543484c638b8a189c9fd4c29a62231925d3c02b10ba30a484a8a91974e319242ec02b10ba2e640158c63196a03dc8508a90996b4c9ca9c83cf1521318e5cc802b0afe42546314c8d89561d1c39d8fe098cb31b40558b5298c731b40558b532a720f3ca8546f78cfe1bda62ec3f906cd30a62bf85771a192e9e6cd94d51a152e660158bec90bb001c42e88231b0d2a2e00e896c951300744b548538af61d9a3c4c01d14c11c6e00e8a988c4708ec145944c80571c6c311802a8e97007448b46239512188a015c02b28c9188e38d86228e7f15dc2bf8d448e3700aca824623805651c2299c2eb0d310a1e2bd8eba81cf171c774402b850e14cc311802b01ce4afc7ca873f000e02cc0588deb0e36108423184030e8e1c248568283039207fc0e3825d045e08d439e8e570132002c2a295391d4a0c54907838b068a0d04289847902aa14bc92a849307b24b248de85d10be60b1c915473f8b16162467d8cf719d633f412e84630f11188e01582870a661cfc29886230e9637ac429825d08c64bdc0118a8b15f92cfe00f88a89517008c6f58099001615142e38af890a700ac6f5883780462bea3a5c0990ae614fc2c4874b04ba118c97b88371c791d2e2c58e172126554a311c73f0a6200ac95f80990e96188c12e846310a637ac38b947290a715cc42946238056188a434c5b10b661a0c34082ee8e9739d439f85310132002c2c48ee90b8e37ac01194b48e7f039c015946b0e7e33ec12e846325ed1cfe0738cfd0b12039c6f594a68d8b1cfc20145338a661b12385c5751f011b16143870b0e961b149f9485b803a299a362c0990016216c2a286c52b15216e2c58c290d8b1b1461c470b8e1614c404c800b1dd2171c61a474b805630da385c0e717850a1e073802b050e1c2c7ca8cb50e963e5412e84631f9e108420187470e1242b4146885b0e8a4a0467b485b813233e467e876b80163c4a3a5cf9519f51c2e143870b0e961daa426c0df27f91d2e01585310e96354c12e846325ee008c6aa80f701322a74850885b01da213469e485b8956216c6ab85772279216e2e392fd106d1d2e29880f70132002c00388450e96097423192f70046007ca64885b12ca449c71c485b8132002c003885b224e161c2a293930b8e2bfa42dc09915ae428470d884d8b8e183c41b474b908a14c4015874b109a216c7cc857d0af2390242dc6d10e8a55dc71f484d8132002c70b8587272615142e3802316091d2e07b802b0132002c00391270e951dae385828701ce32d4073802b108a0a2c67d825d08c642b497b87070e8a007c2018ceb121a))))) (q (q (q (ReplayFast.packedGroup 6 0x211485689650e1241249b7895e90bb118c12e92f7122a248442e9049123521961fe846304ba4bdc01180ed061e215c4328b3e905f20f442f87b500f203b41fe830f10ce219400f825d08c6224420f85311f9e3a3c145882f11f222c42a594d491232474422896090cf008c42cc01f11262164452483d90be118c12e92f700461ed4184807901da20f4433854701ce2cfa433c0ed00f21ed441e885f08c60974011801f114a219c298921f1121219e18480ed114a14c47e788911d5e222a42fc02310be1ed403c8867003e247c422896290cf01e43da80ed07fa0c3c6528865aae214b402183c3067e0d641ad84790a42142c28b838324ca018c1d3485f80f21ed40768837107b0c2494d82011f2601040cf81a3001a099c17887db05c60704796808c8f6b20f43da846310be007c4a4891310c715fc7e4485f8f6a118c12e92f710be4ed442bc30b10ad217e3da883d003e254c4898859883e0a2c74748578b0e40d241ec7b5004620f4231825d25ee151c00f895701ce002444c88478b1251a241ec46304ba4bdc011801f12a6107c7478957050616247ac88988f6b01e49dc47a7807647b22aec7092a7d03ce2c5855c80f31e9c2a380f300f2007c4a783090fd64ce23d3c0f300f2538400f830912f614c4482921926711dfe145911e81e701e407984a70c93007c4bf44a789560a3c2bd8c8d0da65632157cecf0a5204fa079c07901e612ac2a9877f055e534c2e2864908321084a9a84a719ce093c5bb44a78af6129a324c64927691dfe25594570e821d1c00f86cd0e1249844ab40f380f212ac1b4877f29a603cc77487a708324ed4253c547051e129a3d3c3691dd2151c2558649080a34d41458f451f9103ce3bf94d30a8e03dc07985411f024fba3bfc77f1be503ce31385c507fa3b2407984192a6a3f8416186790a424e7491440f38c9237ca03cc07901e61c3600f895c8bf34cf4a55456580824fb22b1c0052469058694d8201262246c2079c3fd0b0e03cc06d854b0a8e0584923856304b6159438694ab0e12008c72a45658b0e491c1fe85652956161c923945a8acb1c24011822f046608f41458aa082c3152c75e94a71d7a01242a3854b0b0e172c1fe830f2152523c2b28421083e058497791b7077e0ed40fa81ff060a0aac25c91bb052e51222b2c587004615749b440f38aa6036c2a580f30b0e533c2b285f919bd1e6618b8ea526da1caa2fcd3ef0b0e010c2fc8793851634b22fcc23d1d323ab473d45658092157442b94a48abb012411e933f06a31d1c395942c81b7161c1858eea80f301e406d83511c3214e46f983c1021a0cfc2b2855d0326184c2d2435181b601e4aa3858306a237ca075c3c1080a100c25284551d7249ba06dc07901d6151c2fc85470a96036c1e0833f021a159422a819304b64bda079c41f299d03ae14784ad00f203ac2fc85c501e60c243248419094e15cc2a246498c4e171414784ad24ae4bcc3a08747046a3afc3849023046619ac12d93410c9103ce2e280f707fa136c14784ad10be03cc20c84a70ae63ba42a291cf234e33ec0a287a681e70a3c92b80f30e8e2b1438491108bf317e4147925701e61d043a38e4d0e1208cc12d91df032a465454b81ed0f8117e620f954e8ac3067c78a40eb8616160c7a8858301d60d461e08f4d067e0434308860d0326159c2d240eb81b6067c7eb835125e603cc11a8acf1e2a08fc51e40db8b0617e406d841f1e2634c206dc28f24ae03cc3a387090466096c8ef8a830efe2b3a03cc0f707fa036c29c807901d6387c6fc87930f6903ae03c80db1c32151c29c80f707fa37cc3c980eb0d4638f4887853b068215849fd40eb81d6107c82140eb81d646f23c9c04307864e44ab8407981b6152c2a9879900f2383c3bf8cec80f3151c2a585390aa601e49238793107a107c423483d81e62bda3c9c79301e6007c20f89808f271e4c42c407980f2107ca4b479981b6154c3cc883d083e516241ec57526d63df23ccc5470a721e6492394cb27611e661a893b08bf303dc7c094ad083e1dfc0798a8281b7036c2fc801f130917e606d84ad051e17e46ec83090f32495c3a087470d9a56323ccc419083e218c70d45f9851e12b418585f90f32106420f883d108e218e7a88573094d211e7898d56907b17e43cc841f22da3af42e294ae8f330c2c147925701e61d043a38e4d0e1208cc12d8193032a067c0f687990f8232dc41e877f1aad20f6313930b1ea11f062be81b48f3345b475e88590b8a1e4e3bf8afe8bf30a3c25680790832107c2fc4079851e495c07987410e8e2b3472687090466096c7c981951a5e3aec03c45f99bea1714253916d1d4503ce14784ad2971036e06d84190842107c07985f91bba219c71083090b8a189c7a895351fc242a498582c304ca0aac0d08191043e4aca2fcc0ed061637cca4790a91c7a1714a9a8fe105861a94ab58679245613e476783830002007c06588c681e7036c20f8419095a0a3c2ba80f32a9e129e2e295351fc208d433582310f32192a079c41f01e61154253957118c6535a296c30b1e85129e0798455051e12b420f8419094e008c2ba8793159d129e20c931106a2171431395351fc2185416186970a4219e21a8c41f29a503ce2ba8f7c81b7129c9d880db2a8e154c1a880eb81ee03ac024858b1f02008c376870924f62a3c41e91b32152) (ReplayFast.packedGroup 6 0x20c47d050639062418a82dc83120b53da64188f68853f20c414f4f6390623d8a78bc8311e2d3c0e4188f029e3720c478d430590620c12155c83105554c4e418810d0a1a4a3420980fd26251dc62bd84a90ee14aee02192ba80d301a494953e7807e052c86850e9906213ac2258473251a43a408650018aee40029d8c3070a9a3d428abc55122ad4e361ab8326a71308d477753778b9e103a9a2c3ab1efd213e0019344881b000c206832e906320c4427523f808648fa356c1d10d5a4a729b6c38f1dfd3e762bd8f9c8e0b074438251f3840647ca891d12303a21ab29b5c5cb0c314d7611e9146a4a3108492847758aee1dd29a8c421201539be0e88e6e8dd308ec3745345864610529a0c1eb038920c600f8830a67f15fc0d850278af2409a888c0050a891eae2e59110806700cc3d5532781320032986d30b1fde49d4182530b887a110c18252e9a4221a9c1ab938d2375473600c91bb0316066c8e652c18a2611e295fd2110c714a96930819505ce0aaa72dc38f1cb549fe00c91bb234a062a93dc6392306126420952618326086c0ca46778cee48ac8ce8678a49f125424d8412a46b089c054505782e605dc2fb4deb87d60cec1b24c4785220a346234c7f8896415c2264c7d98fe31f46f58dd498ff48d46f284af18fd48d625584a919111e2e185878aa467036c34c41e1858a0782914c551030d48660b08266a3db0b140e051dd807607640e0406780ce0e9a86ec22121b9473e27b844c9ecf0b047b3519d8862463a139c27327111fc613787f09fe70a2c83493f89f1f07ec7f94cf58846467474546b388461aca3b9cf710cfe1dca63dc0c9019e13dc09f4c7780823e3c0064a7192ca007c611420794e22b4c2578aea81bf081c06f4c5398a631d663a84ab095a36fa63acdc3095e36ca629cc7b18ee12a463a4c4f8b0a47142d34c4d99ea314c62784a9189933d667a84af095a33a28ded46b07da4afc94d51bb803248ca8dac0490b16489276ed31f1db9167e1f6859f21b146ce276837309b146c627684d88ee719343ca8772a337466c26d51a7808a50fc08a4a1f9de2135a23dca1f08f5466e26b84ed0749465e111806503d51e96046944f01211bf637e87a4a31f172420a427b8b8e17dc2f7849d04f618e28a9c0e90171447e2e4843508253b762478edca22316049a8510f89d6123c2858304a1ff43fc783510d871e0dba883d2871e360e2216ec2a505ba045a87fc32f23821052874c50d060942760cb9146a133144c1ec50559e0e0cac24791dca0870d6484c856aa0470454288811c9fc30e5c1954c29985233ea73cc24f1cf13f2694384fb074d3e0601c952283ef00fc0fb4f4b8b9e53aa614c58918513d2600893269e8b0facaaa4f43a54a472a796c003220d3c562be90e8908f01044234f1380764b02307d2fd0c1d1b6618586d89d73161c8c74eada4fe3e320b0c04102c1158e2a585629d47151c8114e8f8afa3d2a72ac5471fc1394e01c951c85ef005417b47ed861a1fb271ec5852689386e2be915289bb153426e4e0f8b9241526fac04727f933ee02393f099c719e42f9449f893e4ba2583c12b022922a61858f488d3b0104006854119c501e601380788d1b0c2472944a7807a208a121c57f1bad07e68cb85a681bf07e4155407981be1a74386884500f2543403c88a90e1901e6121870d00f2129c2c4885f0d1a2a0e84986c684871c34422824315065432567d30d0cc12a0e38682431153211403c88672126353a433d2311fae2196114924284871c34121828300f203b443284a72126216436344a781da01e4386824305062194253802315f92196184804104024a6c00681c1044205d49f5468d8b12080c8ca81910d1a3fa242fd19b008246d242cc58928691e668c08fe88d9b096c87f469d8d9a090c141828f051634b4011869c8e2b0e3c50646cd81be375a34ecdf30b123d64565437f80821a740b042438956090c08286cd0e061d0411980e50eb1090e07093e681bf090ca708023061e0ff407b807910be1c5406f8ca508c6213400f88a90b0e171c2e995171e99037e1bf830f07fa03dc03c885f10b20dfc18783fd01ee01e442f871515462c14145841f0f32161c12c80de8e2b0dfc18783fd01ee01e442f87150ae6161c433471580f20c3c1fe80f710be0dfc57d88650e2a171c7a68a8307824c6419f849108f22a3e29290ce95072a741459065147b15e457b471588c6097497b8aa5051641947cc90ad0af212943838b030e520f0419f8715070121962988af890bf491c02183c32ae2161c19f849110bd1fce1d3838286ff3af4a63424390ca538206fc5870ae603dc121830b01be1fcc1bf810d08aa21348868b068fe703b451e800c81bf0ff418787df089e52ac3f9870901be08ca3ccc28b2956007c3cc86d30e124db41c594b1080612943a2838125020f044514a3d802a4d72433ca3d10ce2bf251ed499154925262bc936f0d5e4fe2432c079061e0ff407b94f5248e010c1e195710b0e219247fc8b7002a23fa448c043041e0f24a46809482c308048cd93f702c1219e426936d0afa1d9a426c84d25ed219619f846d10bf55541b3485d87ee427241ed29b23364c440d193768acb466c2b2482f8506070203cc02700f103ce20f80f28f6b152c91a407980f21ed442f883d105e219400f846304ba4bdc184885d0516)) (q (ReplayFast.packedGroup 6 0x1d5c80648918b0622427dfc39507220efc8dc931506090dc61b887370d9e3efaaf5d25f05551c3e38787f085d70bac07d55e98a7214fc2fa4377800e14ec209846f082a03f41bb84b32bcf0d4c18255e587d60fe404755e39126008c46655e1876e0e12a1fc54906820cfca1f854920a94b061a092c1067d4d3e28d808b269d213e2a684350b920c9c4278f06abbf15ec9fe43b987960ee2aeec4f30609021e1f78086aacf3f5c1e79566abb713dc22455d992ba575e2bf8918abab14ecae9c193031206444198186a6534c4493082aaa2f345e499455c98d525722ae8c50b09b1573ea8582e7022957361068fe905ca0652ae5c3091d5d57267a482490555223644e888d112a01e444755c7833a098c0c7532780763c4c29e9326a09b00dc8264ec58b9e0c3476255c584ce0bc412a55c380462fe2ae0ca932b7f008c5e755bd80462adaa6ac10d20565352addd3b1202e45e28dfc577237d0dde000832906ee0cfaadcc0032b6f11ccadac417082656ce086928d0a1a13ac92a83048cbb14fc086861d0a320b7c2d0865ca34b0b6c8d24a8d807a2a323f8c2b70fe156c628683e9060956be0e982ab05be0ba40e455278ae2549c2b650558a26415217ec35705f94ade31385470b8a525419d92b6a66b189c2e2954309ea17c22b1c54b0ac61512138c2d90316062413891a48933126499a55ada9ee2f62ad5c5871f5d56a6961902a9f871d0439a8fc2ab4f407c81483570a2655aaad2c57d1f59081628b851b0409568e08f8117057647aaad0c23d03a23eea877c62121dd56660e8933eab1b0f048ff558b876215dc1c7836caaef098c13281dc9cf3005473c55758a8214f40e381c50316479c10d950aaadb0fc41b2556b802e0cac78383e92615558619f834107d24912aafc4fb0195556e25c8657060a0fdc2d255558b0e171c7a65553811a533c04a555180923ae28d5c11723560472989c045038e071414d8295262547c602384d123e1553e1a3834d12951bf629d84cd0dfa105aa50c09f00e14c4e0fa82aaa47310dc86950e3984211cc6034edda1c6032a3ccc2030f32465237ec53b0a7213340238edd08291ad629d9313082d1a16086928d1e3516562658414843b087491c42eb85d65282274c6870b02169a03ec50900fa165435a42b58d0a1bf40f8412789d20ad409355478a5e124c1a083daaa730bc417d821084333c4410c82f104214176153825905b607124eec54d0b9241724e9c2e90d2927464e889d313b94146217953520a214a4290833b2a7241742e6847caa8b0bd434a5539885e4144a9a833b0a5614a429085390a76152420a8007070e11f49e083d523be083c3098fe8aa6b0ca419380030a761052828c40f082214ec828501b87020e0c29c8001065d3a561e0902b085e10ac182846f263109fe2a48e9524da09fc80d901eaa630d94193544fa89e208aa91c4910609547615e82aa9e670ae4155829d03cd1ac62e484390d6119b615a866c8b8308a42b385c096db4f145b644a18a723cca140c28109423b3aa8bc4f307e20c12034c3f500d1544e66f8d2d2a1f07445024f0987d23c22a86c5cd08e2105aa85c2b705b60aaa2d5c5ab032948a600c8191032646ec914883385c220caa84c04527e153ae9fa832ea9b3162c67d915109a20a8487254d7a5a60aac14d91b4a9ab3aac887927ca9a70e5c7d054cf87de48d279fcf3f21593ace254857f051a47dc20287411c9a3afc75981b4a9971274a63c3eb0609530e357936ea97311d4086492f920e24bc11e8980a96b2fcc5e4823d188152c61f883a2a95f248c1a389249acf359c4918925068e24aa6b3cd6706970d2c1a68d60a95b2fdc605834d11a552ae145828d19510ee61dc8304998f08fc6634625970208ec6c5448b8dea1b44081426d891609b42ea8624a94b2d84a1d8b86a887529411d9442a94b2d4c11e8b8ea9332d6c11e8b9aa92f1084595548d93a627f414589dc93a70a4414689d2a8e7276c0e88c5ea8d309e40774831815a005c21b88309f6b1cac37687251c9a07447da545b8a1a0432a2cc10d251a1434182544f80123b129b5c11705760a928d3c5890b0a1a5a484c295234d186e9b580a50c3507560ea81f5038113f627e82c9027922bea2488fb121208fc4575449a89224c412088b2a89308f411d88c2a88f172c2c09446a87f0fa41ae832aa1c3104c8708416a86b172421a8830a85b0be413b8c7aa7fb12a47344c95992a0a3463553f98b0e491a418c831082549ae1f583f724d543fe25c830486730ce42094831906243fa419c8311065037e41880dea0ab20c482a530b90624c2a8e6c83123994c36418930c9dbb20c476e51079062441a8dac8312369443e418910e8fe320c43f8527f906249fa952c8312549158e41885629e9320c47a445279062149a3dac8310f694fc641895449f0320c47c041f7906207da3d3c8310f4d47f641891fca5df20c49774f4b90623d2a9f6c83129854a8e41892a2951b20c45464f4390623d0a75cc8311d710e664188398894f20c425348239062208a21dc8310875488e4189222a55320c4954524b9062492a0eec83103b948964189224a38320c48e04ead90623ab2922c831248947e641891f8a34b20c48d252039062480a900c831240147be41891eea41320c490451b9906246e28ffc83123fd46de41891b69f43) (q (ReplayFast.packedGroup 6 0x2a5485dc02317a1427611d8ed3832a0644448c25b2139042e085831f288e1534a21889129823b4c85d8af69da7511c2a694432cd122469e2889082170c7ca23854d0aa24f140858293112359a46f6410b912208ec18f94470a9a042cb348e34821708eca2381ab063e183c0018623267a1d1c3c0936f1936384c05795a91c4a042c21191f51c712246a23854d11222e3c9ac8b7c912353949f945e1a88e15249e28de729822bb218fd4470a92001c7698891210e208c2f0831ea9e72be40118c348bc353d411d933d29e6306a27fc02318350c7e00388911046511c2a490871da60f945ec823b267a008c98d87668217511c29d85390016000c21190372916178422a84a50cd60d04086865f0cce0c6c1aa831f1e36042c27f489187ca3b4c448967ba78a34b2448c23b112259dc2be9578acef4f146f94891a88e15249e28539112237c43438c0d1fd2083c9f748918476511c2a693c51bde4cf43c085491bce40342118de1015e320c60693591bae22449f74ed3a78a2dbca238549210e15347698a4900462c82769c23d2cee0f947699578acf30ae408c5677800e208c5be56758c2a098c31d50cf8afa15fc6df4a8f867e04342488a8f08f649ac8674e8384763a0ca0e4e439c861c0ab39c02317f959c60118bf6acdf12ac6ce566d926e007c5fb4dcf97fe007c4a04cd599aa153c6e7566ba3be3f5c12d81970dd159a699e936ea23b097488e5033a066522ab33c57f1d1e1abc6465447a88e02645fe5665803e225a567c53b0a722b3ab31c1ff0555598600f893eacbf0074560565d803e2442a23c01f013224fa567d4df0d0e2b3ca234e439c9a390aa34d62f2445501619f8539000e04341c491c107093b1e003810d280a4e822b5c0cf019a02ac76340bf8032154405f9469048a03d478343f38ae20fcc2b5565b81da51928c3c58b0eaa3cac8c38f58a5c74b8c2b5505d85fe0be40f5905d038d59662598304acaf08f416a56238d2e172c34c561985c60542a46c4ed1eca13624e8d48d13a2277c14789eaab9f07ecb17932885ab06640b742b585aa0ad2364c2f52b9d09ae13586c8aaff151cabf504f8ba6413aae2c5852c4556be0579618aa8f1274aa3426f84de5712a57c1d72b5d4c9e0089326a56315ec958434b869652ba9f3c52527cd47362a891cca61b003c98651f78af647daabac0092ae945661859158a4ff154493f565384de0942293c0150a4d3e7e2bd8f9e8a13151cb2942d785ae1422782c2771e0910ce0558432a2f702ac8bd561b87e244da3e7c51b0f9d56e6007961aaa5b1714a9649dd886a277299ac547266916562e78594ab4f1524ad341d580760752784c4ed1e11313e0fa8c4e9fc3004c7f051b38a1a46ca789c0111e2555be2a3956eaa87151caa155b18b9a56e2a8bc4ed2b611bf605786fc8a67125ca8b451d8a3a14ca180c54b0601149e9698526acab189c2e285470bde0b0caa146198c32145430b5653834618cc2b6506783ca0884833565187f232d2b27d36f0d5e409a74fc3071d3d5936001943e961b000c0038095011e1cbc5868fe4ac0f581c887564b8c3a185c9ce96070a2e124c18250d1822249f2397c0072bca43422abc3f51fc90f9600393f0869f001c1078094842f0f942ab82170e5e0d3a1b9c4ed0a1a0dcc26980af2365018e1fa83a3073e018c783564980462fb2b23ca8703a2266ab22d63b1449590e0e88a9cac8349ac23d563f8a2614542d2563d87da16b2284c509028d58ee0e88d4eac7312441fc8304ac6f11b4182504f96a2108c2128d649ebf10848974d7d852635f47af8cc096e70e3c4cd4b31966607444d64b0d87ea0caa120c24116190a4e149823b047a2dca149c29316611d4e7b4904e88cf119c3a9563589920c129c1c51527053c161108f049dfb13b42868efc8f7f039407080dd0f7d58ce28684b9076a0c12261d5f109860c12900d20907220e5490192010ea958c6285847d0a521362219c4b708661042b17c26504c60aaab16c58709960e023b9c5750ee541560019055068158ae0018007070e14e419756298086208ab13c7290e8a42120b2c4ad02ca495a245ce8f0522122ab12c29d0555588e1048041038a01a4048407d8a4a160c03e5621861200ac006561f80d248d41fc832aa6f74dec0c5561d898e49f2b0dc12b0eb55866266804722760e0c29f83bf076a105420b91ab091e13dc182561788062a62b0ac3570a9215acab7862d04fd584e33783a2aad70efc1da8017261655acb08d1b9065d50fe1ab943ea743023c9d08090a86b001c00091ad8a9a50d2173c2e723592fee5fd8b21180210846154bfbac222c642128bfa961b2f1c5dc823f16195846211841f1625408e17182668f9f0c24185808507a91ee600580092045090611d824117e101f61e2920680670b4c03e402d805a00cc3dc402d806200b43e74b57a82635d25a8cb5116ae107c5a5560f8952392ab06c4f90cf1582e24883f108e2395427c8304ac1300643da56078a4a14bc23b56058ca21282b01c39106095806000850d0a220252affc381221e0432afec0af002e1e2a3f9c047097e149429087f2abf710d48c755f9876a40aaafbc6190c2e0b7cac055eb856e1f6c93095eaabeb1524418517b825645eaaf9c0431d71224644883c926a957c620b84152bdf11bcaf6c42f0609421e84390ec8eaf) (ReplayFast.packedGroup 6 0x6742a78f490ff7092c15547e78af228843ded36f0f63074437686af1f6d1ae687683571fa917c60cb929a806307441c780312b31015687790831f5100c637a86ef0d721ca47408055062600c40b640538b8e19c42f84051803a2582027c04f0f6201443f3404f809e014c3de45a19fea0d0408694df0612153c2e28f510ff61684b178615049618a4a65922d0ce611042fb4ea79916306c6c380791c05390e039853b23a138d698f8497060938c629c85a72532146434a4e2f803e21d2640cc81138d379e01389ba8d0b1a1430a4c97803e26da640c027140931fe06780c924aa576a35ac0730d6930ae4e3801f11012c1e11a9146959f117c7be4a83a302482c0864a65ac4e14da35ac4730d69056620f833482af0d2487b410182ae0564080481b9036007ca2e48379f66566240ec38f0afe20747ad81970dea06440f69598903b15fc1c793992539206e4bd854712dd205621084ab1d4d204e09d84f123390b6e16d951c8dc313cc370427784ee542a408c2c72541201601f809490070fe405445db85ea176a400d30f2cad1ffe2a78f308ffb00e4583479f86161e7a3fdd2f903291f760398003000e0e5c7558fe10fba138c92a835307860efc7fc83048fbb01cc954837d29a91f2e03980071d563f84899931f092e1f261e3830488d710b4235840e8f8b17840398003000e0cfca5c91b9060a3bc41c1474f86aa4c82380c31f01dd1be625491550dea1c1caca40738df2511c2a88073003e241237cd4470aa201cc5e146c780462f0a2ebc01d0bad176e11387a480e701cc2ecc92d003e2fb22ebc6f914a917562ea85d71022176c40a45d78bb2175c40945d5900a200c2ea87fe8ceb007c5e64601a24a3f6481b45e186aa4c522d1d191029e146c086455595c6008c6134329a976297a18fc27d244d094e1298aaa828b046c6cb84af1b05046e25584ad1b1d0266a7f8b1080e7511c2a6809900e6519c03994470a9a4f146f78073013202b408d814485470654a0093eb05ea099a0b5d53927d50516a23854d000e389c6a88845299238544118e34823701cca23854d0aca53ca039d4470a924f1408d8de7028a0ca418f82a302d6046ca238549000e208c84380731c6240c438387451c1a118c3ac414586520a8c08d80990156511c2a493c5028a3202194c11b013202aca238549192e0a8c0b5811b047a511c2a493c51a92379c7178845051638341188e430bc10c7e08d874f288d0a8e08d94470a9215941518fb914bd0a8e00f811b288e15244b7416b8236026405994470a92503208dc2a327ae08f404c80ab0166511c2a68551063e0ca49f9948128de29949b9836b02d6327c2bb811b19150ca618f82a327ae0264059832928e2168ca8d43298546026405683291a861594acd4329863e0a8c9eb85a3150602649eb831f0aaa511c2a8854d0546168ca7b93731522046ea23853b0a72000c00395f9280a0efc7df92a3070e0ca41aa833b2c66046ca4a95bb0199168ea6085651a9e424c69c455586d60a8c6a98565106e0dae310846304ba1804818431f85464f5ca23854907ca421c28142a3a7ae08f404c80ad288e152400381ab0546208c8438073028a0a2c11887010f06521c4228c1b108a447470b42a3813202cc11e82a32cd22992151c099015a4f5ca648e251866211470994c10d8d0516a238549210e01cc0a2421da78a30320fec39d065105365d880af185505160038823063e02ac0a28c8b063e02ac05994470a9215fc9f9946f192e52dc64f414581665202039c09901660514a408145013202b400388230156053426d823d288e41e42a485510006322c2aa833f021a4fd418d82a30c2607f410e81930352419c92f807328e61ff43fd836b10011556a2380990156001c4118145191641e4a6f930b00060ea42aa833b1eda0ca22aad4470a9a152429d834106aa0a8c2d18451acea1872151c23d1da505160038823013205347d1823d028a0a2c228414da88e41e4a6f930b000e208c05680ab0a9214ec29c8003159e481415182b705760af406687ab2b763bf48c5833b0651051604c80ab288e152429c95cd029a001c41180ad0166096426d8555290a2a6469b8d47028a12bc14787f48aab3e8c11e85550cea1b960118bd28ceb08f499e8c8c8aab2a5c5528481991a0a3c8b3416b8a72001c3b390f51cfe1bb412d82830326071c0cb816a82174f141364099a78a042c04c8d2d08174f142b2826d9596085e0118c0c8133511c2a69443063e0264a6085650c1e55e204ccc7f288e14e400386e5232657e41df809906820c6c1aa8387060a12cc9f140998132511c2a6909d2bf20efc9518549063e16eca21855104ae4f1429d833b08163efc1cb839523fa483c1829277090211a4aa384950cea02c417387d323d61f243e58119050608c437f8e81283a085c40d881d0fba1f142aa826ca3270c7ca23854d28864cf4acb9193003a53c457b5193a9e225e2372cc7f288e1534a21831f280a1b94428c979216e2572372d4470a921b9400e8aec8dcb0cfc1a2810d280a511c2a682d50dca1bac3768745003e438c428801d15ed438e00e8af890a311549e28851206e53c48718e0298ff2d042b292aa903f0074460440ba88e14e4001800706520cfc1a09255081631fc98f92528fc30bcc0d447c9903e1f8405a87c88b77464c2dd833ea6b3)))) (q (q (ReplayFast.packedGroup 6 0xd9c5d2407d87824c6419f858300fa0e02065c0eb080208941fe93190a16135c27584f1151a127c1e080cb06f5177e5d2802314dd0dee200831b2c520dec2aac5b717f90dee075822507fa142c26b84eb0a56160c1e0939106f61154252849f1e62287c75694eb2302064c0cb84070e7a3a04615929d19a651146288cfd0d662cca065c0d10aaa032a18dc31b0803011c411431b81d658a418d84012a962ed2200c583078208941fe931906360cfc1a284552c520c2c2be863f0802177c20383810e8e142c23d867d242e50aa33ec67d14d21ec44c7467d804626d43d88b9e8c7f0f042c184a50702177e1e0833f071615f488b4367895a18fa18dc225078203ac2c1830f26321154b1483670cfa129425683810716458437885df0782160c11283fd26320cfc252838107e21244185921708f2148418d467d86ce0f040758583044a4c6422a96290c7e19f4378ca6700f22ad233ec225061e0ff407583c10b060c2c3788381067e4c641a283f108020e9c290867d08f51bc611283fd01d61bc426b850b26311bc611283fd01d60f042c1830b0a420cfc98c834508f6100433ed2170bbd0d9e11280eb078258a41b393190b060e0425284550c7e101c3a3867d15fa008c5e587b1139d19f60d584b925cd18fe2be829124ba3b043a0867d1c9a16b4306c1ed1c350d9e11280eb078258a41c5833f26320d141b345a586ee12e6011959086ef2cfc533436788aa0c4c393874324ba30e403c8023156908962d283c1044a0cfc98c84910b060e041f88377061e0d9c1e0822524de0cfc1a2858307020e2c01e875506ee12e4075849f2c521ed43788a8506263ed450d45a586ee0f041128755097258a431f42258e5603ac411804706ee12e498c850b09ae14ac1e0833f009200f424f85830b4a183436282250a964fd4aa292428d8b159c4324225830e476c112460d8e5603ac411804706ee12e498c850b09ae14ac1e0849f0b060c2c36285450c1a1ed490346c5867e124418787688b4b1cac0758823008e0ddc25c93190a16135c29583c1067e1244187858306161694362860d0a8a1da62a583668e5703ac411804706ee12e498c850b09ae13ac2788049007a2a3424f83310e5633cc6a186f114361f9c0e88c911c4e0a4474791230dde2e1c740876901a11cae07583770972208c01e80490e564c641e080470a16135c2958583240e460437887ab943633cc6a181d11f811cae1bb84b92632142c1e0833f0922160c1858f5708f11bc6715857d1a851b1607583c10b0616a42d28f1113a512e625c83c1021a0cfc23487ab0e4512e6b1480eb0b060f0425c875507020e2c19f83450626008c39492e70a6d12e636283c10b061c7c0758a8d093e208c01e8049021a0cfc2378469068a1eac3918305070210548c784fb071614ec5d683130e4a1cac3948e4d0e122fb425c8c39051e08c411a80d10de22f7411f8b0e8de315f47d68e8f198e33e225cc9cf139627444dc95a51cf626da1bbc4b90de20ddc5fe47ab8a4a03ac1e0858307ee16a42d2810d08e6274a391c4bf2cb11bc625c8c268d8b0f042c1833f263211bc2048533070112e625c86c506ef3a5424f83c1067e208c98c837700fa0cba362d6290b6d1a2ea04868b05220a34633468b9dea315a2dbc023157901f679891b90a2a01f22acc1990de112e6b14959a81d703ac18585830b8e151425c83c120922a3a25cc4a7151a0f042ca8fa92c5903ae2c183c1151a129c98c80eb1e623edc2ca833f092241c418d84b9070213e429087ab08f10c6e18283a70a160e02075c3c1067e4c6424885831f7203acafc831b240e0e0434590fe81d70f0419f931909222a3407585590b2a3b44b16455987820cfc7dc85b7263211541a28a8d01d6160c53f8fd90ab20c4c39187271c52409471d45599fb237046e48dc51b961564362472386261c8c7528e271c4615663c187650ab129fe1e0833f263212442c1838b14fe0e027ecd4a51fb237042118dc89fb310849e34a7f898a12e453f83049f730f0419f8583289e3f641c083f11f72481c34591b89fb30f0419f93190922160c262955a998f2cc40e88cc690171f4407c880a99f3074467c4fb9894e0f0419f83f1074e1b6418592d7263212442908478951b001c41140eb878203ac2c1833f070212e4262931909220c14b168a7fa4d611e2075c49f0f3e03aa2aac27925d503ae07583c119f6127c98c8fa92716557c76e413fac8e2644b218a7e81d7127c09f82f901d6033c1e092ea81d70be417d83c119f6160cb14830b08324354546833f263256347db834508aa3ea4b1683812bfe1294275835324d6112477d85d30f46014c0d4819304b63ee40758555124600745534555a8a63a441458c7881d70f0419f83452c520c54393874301d615527dcd6292b820c5439387431f713ea619f83191f5104fe24f813f0782160c19f8fd92bf20c64aff4fd9893e04fc1e090d5151a4c6419f85831f5258b41c095ff098a59027dcd61701d61d2a7d4c33f07e23ea27dbc3c10b063cc483895ff1f5313cc1d3449f8002208a09fc3c119f6160c06780d1093e2a3409f929709f60e027b6c01d15790d6e1ad83049e23160cb1f93188fcf3794616804d2b1e58a43f38e2c844b3c440f382250b513cc61e0902883d70b8416c82f505e207ac0e04efd833606741554ed38336) (ReplayFast.packedGroup 6 0x3421c8c5cf072213cc26587cb000e41c23e5c4cb2bf6472c5cf85158a2a49da393c52f0a5201f43958727203d0dee1cb837b0f951a66007879e898b0efc262875485bf1a6417882df1db51da6833847d1c4d08962ca91cb0b9e132c2c392bd08de1da427a8667044a197a735c4191cd54be6731931ca5e309749ee52eb85f60884973c2a703854b162a49161203e569ca1f902910460004009873d27e24b1492952db84060a8a639d29b0402010463952c5a5363e4c1dd9235259a4662959c27f203e50fc81483ed0002144c9f883d8a5633f1c5da52a988c243e2951d00f16494a5e00f8bac87830f0487f421f8b96087c31385470342014c2ce527988325952903c037240d49b639d910ca4d739a43a2833721f540ee0fd903a8e630eac398833507fe39a292cc197223148c61d895dea2333e0c3ae82831d024462362cfd524621b147eb523da01e51ba894c23b216d408e8078c6c835b15ec0d64a83840244a47c9940120451e663cc8585256a465410183410d8a169e54185a6a253466410093ff25351e662c28798a0c315943f644b5896a41827edc23d11234ad4448919498e7176c9f54ba5974a31ca7d9c3ab1fb52e960138ba49d5315ec1468ea904b608b437f87031d0239340b78fb322513aa62bd8193032a065c0f6816f1d5244a22afc30904064ad42c285a70abe1512919c5c92139489e734843128c1483e96d8bac8e7315ec39c931ca4170c141ac90eca40f003c00652058756577a8fec43b0bdd47463719656a3671bb4a7850518b9a14a429184d908d51f262e6846b0c52581218cd0ff08e617343a78341251a04342288f69063241443e4450f8a1e11428d8c52b09b13c3678684472caa583472a51a1847608ba8c9c00f0d1939ae735832e9e1b111c7865191a562407497f518b88324312883c435109e1374193850b23610f061ab8549086a0f0481491b3064d3e7e1d58f9e936f10d488f95fb136e574282dc7e720b543fe87f9106a123577c1d4909121f545fe8bf8340a3030e3c7ad517f88aa43ea8b9c2830396070a861c38f1cc2430c3c650eda1da0d02627cc4f27d1459eab090dea2c3189c2e28549203e44dc82190a908ea06842ce843b2ca9455618f80f4a26f40a40c8859f24d91676b1782ab26c6065210fc1910b8a4acc3138547213a087c2ce9526a24706440c981ed04b60f747b5871686c7065c0c8819303da096c1b1456b8032111c2b58f8c9e7308ec2108f38a23b0be476a4f638e424682707ccd309ba383ca96850f1ec5445eb2a82512a85441e6698e0f0e9e545c08650ff88e611bc234854d086a26dc3f38304a1db3edc19f50e1a0864b8a86cc65b0c291f0614687c09fb715d41ee8fdb0ecd435627784d8a1571734adb509d8a8e3d32849c19121b24aca843c4b5233941de1c3928725e11b0611d86c0a0e3173c1d383a3086a10ac2c3910724ed419e1f495dc8f4310249cf4127824e1e8433650598a1e1872812c50b2a453fe61d591089fcb220449f838f12b93ee69b5811e9f6f11a49f64fb583a23c52348c5190d213ea636f82d69f4b09442fa4f318a260c1278dc1d113e914ce299833e98d712a42578c6a9e233c4478d957318bd3c6e146828b19413c466858da1052231b277ac0ed00563642776d27911ad3b4644b802311a13b0680f902908aa0ea47ce4eb5857a4b12756c54d086a383c78b83269d2b004c03b4e29851e08c24e9c35d064d1f261f58f1a8ea70edc3e4467da1be3e34b04849706c9057e172923323a903f607e815e8967011c26689d307050e06290852308990d9e259905120350cf621795ef0ea6130c870833c81fb10ac1aa867d01fa0c9a0afc15f2bf20e0439183bf06cd057e19d85390a7e414c215842f06820d4c0af8304863317341f492bd081e01cc18c90549c4f3da49bb4e23844e0fd489b4dc9a2fe19e41618eee96532ddc594828f169932266448d05293e3162644cc8919220a446c04c8998d20a346444cfd8a7e0e2267cc1230915334e21a85c9081d104620b84110b924d4a663c397008e02bcafe95a299230a3c1458d3498a3095c165483999ba583417c82c310712e7e24795ec967f3bb466e433b967e11bc23484a7076a0cecaf787232a692cfe815846f08d2129caf7872320350e06afc872307012cce50d81d119e52a3e2858ead091e443c253835321bd2a361108fa4950b1f7453fc0130f3d29a675a867894cf010c391830507060e648b980af0bbd287e008879e93a70f0cad749d180864e84b1c833e936f15342e48cdd09f213bc4ee40e9983e25840748b8083fb0c1443281fd0a920d924c7c39b21bd07f6009842f03f921962178fee904714ac297844d0fcf0d4c19383e920551da683b938320b11cf623a96368e570d5c2a492e28e4f57e424983050a2611d4814923c8ccb0a0c33240d1a6fe0342378c32f23823c1a33ec00300e63c1a195c4a7085e58b4a63832a87830d5c4274225844a0f0231fc9dd2962213a2efd3a101523f9417a90aa894f0e54b01449f874a58cc96444019ae219fc6b543c188e64e0a1bdc0432bc10d9e828830486b70a44200431ba4b2592a075c56b0315032e946835b068101f603e96292b1a140a03ec4a7044a03ac1e085832c520c6c065926f008e4c6422a807d06f6127c1b385de893f008c56144018afa12b4760437b980a)) (q (ReplayFast.packedGroup 6 0x27442e7902d0c061d3c1dd84b7241d180e30194ee8ccf173c816934b2226483c01f80af2162133c8699063241618d427b84f5023a199c14f85390346549a301c9d10c0650942bc928120ca19463948283205a483c01f80af099e434c08e841909ee43b400f8345062a24fa301cd0b25c2180c2c782250c1d180e12e89d11ce63a2429b82831ce21e1c3948e93061240b43018309205a317c01f80af2162133c8698f53023a11a499b46038ca2317c01f80af2162133c794811d08aa3fdc3014e93a05a483c01f80af099e434c791811d0832030c27b94bb229243b24e8c9d11d264384a648beca9ff152c0cf9526a1c327447498bd893a303dc81683c3248e55c429f846908de27442958a6687831d3c1e086350a920d5c8704cb99aa62cbe12e876721ea1c24a198b2f1ffa32e2a7ac01f124153ae6a0939913d553968078b468bd70e3c2f554d98b1e15dc19d54d59e224192a63c4af1f05530600f8932a97732b459b94b1a01e340a332c01f115d180e12e90ad0cca180a749d4250b1e183ca7b801f1d2624b2a53c01f111d3cfe33f8f3ea94b1b64aa8549f9b9a0f746e5549985e61a5a82bc31f1d9d3d0e73990f51e860a3459d823f1a7919462e787a31d6e39e421c8f5d0ca2415a7a1ce2122ba2e1219dcf432b0e15e470f40fd867603f4a43c341021a0efc8dc51cb8722472aa40d00f162d51f60118c1ca8df008c46a5467a86655e2837c3b520dd45ce6dc87171b7d3de67bc93948dd71bac383816d22e608ca299d1b723fe07b41d483dc89672f4c2bc936f201e1ec458b800f13810dd637e84b3099a56d47a6841508de0dd42995461847638a2a2ec57d1fc5516e2ba87bd1375514e2be8fc6a1af15f486b544f8b9245b2a25c5790f79511e8078a3aa1af07447e0825b1e293d0e2be95868b6b15d41479064844b132c2c385cf07fa0c247a686b500e63d0c2ca86670b6a08923f0d26103261f8486b498f86a6263a8d7c155235e0bc495254459e2600ec039800ca85b15fc68e540d9cc64a62a04c28f095e48ba746ce8d21bb062486e818aa80b15fc2bb857b1ab54ffe2c68544a7eb007c5dc53e38ae6206c2a253dd8aee15ec67f53418af638fa8e4d1c926814f1e00f894482d70bec0b55399871e512a9cac1950322096c0cb8054a72346044dc52fb9786271c3d88bd8978f2f1c5ee87b1139543262bb8af6930700744c14621895e3dfc14787371ce21e5497d43638ec21e14310867f0bfa0d8c22a90c9214d4e2e00f8a56a713007c53053858afe15ec6894bc997922f7ca5a8ea8a707310c3208bca9e530044794537f9c721e647d141b38e0e1bd414681b30462072c9c4510787523dfa816d4f52a3510ae00e8a92844b01f4112432b88560caa7eac69f20592d461878b509017153488346e18242202a0afc51902bd03ae00a80ea8bb70fc4370421b8436176a586c07316191b2617986c8973f09f4a1646359faa18d219ed64d0679170e5cf85c28f9310b43e4456b8ad63ada9b9c0ab2729372627c8dc8998f1334663536dacb62ff2033c4fb00cd4dae285945a9bd712446f547a189d61e821b3c39506cd1ffe18687fe88d7173423547fd81561ff2204c4092c0d4a662bd9528a5270014aba440d80e610328cbc2c5232d09de10d82768f9f0fbc3e744b7815e12da92dc5c9145e56d4905c46924151df6141925b038908262c282088c6f0a3c3be8f7e8b4f09fc395904505fe18da2b3c203256a46542b385a6a33b251c00f8c04a1b7007449050c1804651f248dc01d123541ceb2e8bcea073008c617502b83a230aa485d66514ad130e00f890a896f130c25b95f094a304cc08c48cba94e232c5284fd58c6e41cc86d4edfa0722342517c0af1dbd015e07b830d07fa430411e823b1faa374c02b8719145d3f5611d94989dbf12dc8ce4c778bae225401188ce879f149476f4209861231dc1e78fd50082082494c8091038a0fdc030929287770eec815535388aa1ac2990c01f121d408662e846f27411e3e5bf919314251dfe255828b0efe1e3c810922ea63b01cc0018e6aa63312ac735ce6b1d2d1dae039876aa61f08ec2109384a0030e2c80052ffa12a483a68ccd2900563462827c57712f1365601f8e9e96a32d4482784211b2907a608a81e91e49482e237920aa57b238496b88dca4ef00fc264814b022d418e843906321d9199e32f93830ccd496e0e58e86a4773a1c6f750c38aee37b2846c57721853d06210923a934b171c84e46db88be3d0226fc4ed073d121e5ae8e5f1349109e0078f28824b450c846879080af07441c7936d02e2015c18b831309be08f411c8125090e1b6c213505ba4b6047a3bac3ab0ee93e6e1d88f9a8b7315fc0da433d8b9e405c2a482fd06ae160482d8435085609fc19e85b9208a40a233dc5810d0e58f427444b5894a36721f6c5cf09690f561f683d48cc31984277867aa3e3160480b4b7b88422dea8adc549064d41c611a80d0a0ab0d5c7ef50358842107c5c043918b9e132c2c38007000601cc8c4838907220e542078f171e0d1b6603986d880db37d48f8806d22b53b6e0098f031fc12eee2e59016973f03b45dd481189a20a848a8915b1022536417486628e4f0ffc2c3830b206a1c9a3e5cdf519f60efc8dc83e9098b01cc82a42df85be49da24fc3c92b8a48fa1ffc4c5094e127a068c41907fe) (q (ReplayFast.packedGroup 6 0x40b402b84732b623c8c90790ab015a0c649a594a3251a3d2c12b92711c4e419c06584f71ed2001c0388077010a02740f182b901f622bc00f8241a05a015c239934b29464a347a590ab015a0ff41209470863340b402b847306820d0c93894a30b9a0c64a4a849d08a243fc91643198b9a0c2435a854508e60d0418c922d24aa127486c840e88a31144a4c863a896f4f1c60144b385221ab2244cbf9003e24e2237c905003e2f0a1efc60317950f0647c801f176d0dd6099811c84d307ec10d819080af40b402b826906ea40b402b83c104023e4c19e8ebd28020f7c5f3826710a61f6c376846e87bf211c6d043c1a9de0dd6816805704d2015c1ba83df205a015c1e080410402211c94d8f9308d250040cb825b04ce1f6c92481c103960184791920f0ece39cc376828f02da34021e0d02d00ae09a402b83df205a1d9c1e0825b1f250f0638486ed078240b402b8233050611be0208201253607040cb81cb02da2f0a234c04104023e4ca0081eb04cd0f06816805704d20f02219c0112a5d0f0602b83c107bf40b42b9885e87830974739876700ae1bb4141902d0082080494d81c1032e007c0e5816d120905fe9ee817e86eb40b402b833d84d22a0a137c0ad1d3d09a6020820125363e4ca0082670fb60b8c8ee8f91299e0232112c28d05162ed210acc650d2204320d7c57f0afa363a07ec67f2345015e81681af01fa1d3c1dd822500ae0cf410a42258d8a40b202bc057216606bc87f80fd00ae40b41128bdb187a30c4ac98c3b11ba47447bc8bc5051600647918bae835f40b40d7956700ae30cc112c057298906be81681af00860f0cab88375067e11a481041afa05a219c0d780571b3506be816886700ae06bca8c8c3c835f015c11281af205a219c1848269183a2ffcac9939913923ca438c8bc5201e2c7a134c057044a06bc134825d0c9109a681688670c1e03dc12e8e730ca214da112c0570449097e2bf833a844b40b443381af19360a2c3078fc4835f40b44338d4e80af40b42c7822500ae1d3c1dd81af042b40a41e084c30b4d06be112805701fa53644e8902d07fa43fc0d7821517e62f345f5948917462f9c5f88e5f1e461d849ca89bb003239340f6959917710856a7781af844a015c87f80fd29b240b44e881af042a02bc7d88f2300320a8c0f687670d5e2f648b58c23179656644e7421597562ecc5d08bb517620a347bc41af844a015c87f80fd29b240b40d7803f015e3c8c74f8019197210cca6c825d0cca43d20d7c9d1241d015e11289d10612015c10a825f035e2fcc5e68bf51746130c5f8938122463a040cb819f1772516c89287191621097e9a5902d0786491cab8906f0a7e11bc53341af80ae089410a934b13a240b418494d9241e00fc05784c30c6a097c134854b033e42fc84b8f530ada096c0f6826f0b5e45dc0e581af1e2a31120d7c3df0cfe0a342cb8777035d0f7e621915d164509a6a6c825f04d230845e48c4484d300fca6c936f04d20a34891916b1f06068c0f684a5032a4b641d7c267055b052408f42699796403c3d88b232326273a12fcbdf17c22f743b391230dda065c0cf9309176d085602b8bed00ae274410a83751759085602b822513a2085412f82690b1e21541568f29075e3f1c61143af8b1e21547e39399139d0ab62c78855256109a602b89d1205a483c79184b3042a015c112825f0b1e21549b785370d5e1ca41348fc7270509a681680af007e172451795b51f6e43b42349241068a317415183f12bca0c5418981ed08320e3c8b5933f082a273c0e5810900e9097e2c7885517c63f1c602421597b2015e112902d061212dc01f80af06ea536402b82150986097c1348f53033e42fc84b826f03da3c748bb426980ae367c25b82150986015c816822506ea5364057825f1732448c0cb936f04d2007c47d87b110e909a69b786ed06121c6400f88fb11664494498425fa9b2344c6818d111a0e343c891911b10a6065c0cf86ed1956449459a91932302277a10ac057044a12dc1ba94d9042a3ca41ba94bf282e007c9cc8874842b015ca608057044a12dc1ba94d90cce505c816858f05461f4c0f681fb04161a4c1558269063e2e6433f936f22360f743af86af0e520ea43b7810d067e49042cb845508d20d1462e83df0bfa1c5c18a831304be122427094bf0d420ebc99f85b9055a08547ea82ef02ba1eb2333c0572641130e057925b205910ce7e38363803e262a02bc4b706ea08942c7858d06c648cc9a591130c6a53fc1ba94d90866015c2618e3b047a38fc7548e1680af09749b787610a6e43f435d86ed0e121cd402b8cf10c82388202bc72900ae180e00f890c88670dd4a6c8d53205a09745978e891ce2180c38b8455021a10cc9f646039aba405465e4375815e40b4923853f06e90d8e81684b7007e08942c783090b1a199c7948f530ffe0d8c30193c70d463a4a301c6a304ba346c3018f429a3743f46e9915d16cd0d8e97086a31d121d7c3c387651a3653ac6a483632999346e6928d1b06c63482333c2250cce354c15181ed22d638fa749ce170c073f1c3014667844a0974a7b8649a1fa1922301d399145512de4e88c6d044a274435194d5193d08964e8902d0b9e180c112874f077612dc5d642258c06163c4e88667175a434c20c858f044a163c30785370e5230bc5fe92cb11b512ce2598bbe8c07) (ReplayFast.packedGroup 6 0x2d8c5b38b65147612a4891820124b10ab60558dc71b9637341568abc8bfb162442389a52cbd17e6a1685f8875f00fc1d745f9840e4254907900f061217f438c85f9166d17f63018d1c851308ac1038945051217f44a09509241e154c1848891212a08f42bd93e31286171c4a345fd840e0c242bb86411286151c0738947095215dc29b90952246398c9078197237e011488c8201112d0a261038911108a0a2490742ef895219fc89f8f6b0e710a262bf83090bf213dc38c88768457081c1448f9500ae00ac115833d05de17f496d861f803a43222fec309003a291479a845b8a6e2dcc7ad42ef84560bbc96d904e871b0c2401d8f3527e22302177c20705123e5402b802b04560c2484a920f2a120bbc79a883685df1cfc460428984560cf42aa42858e32483a115c28504560a2440e8c2a85130a1411586670512007454e886725f90a2629b801f27210a16115862b0cce007c5e7422b840e17f433383090f5a211490787190afe14c47ca8fc71f8a14dc3b3875f2af22e441418285051208ac3a293971eb61bb43b28783046a08dc20e841b071a0c445c481991fce156c0e6861f0d3e2e4c20c8b8f1086171caf482ef08b61d423d6c2070bfa3e5402b802b0f5a214c2bb8a9d10ce464c5a14853840e3e541849095241e1c645a045fd840e0c2483988450bfa483a3d6c01d0ccf1eb433395d7106f0da429b8fe51eb5199e488866710ed1eb610383092672483c38c87ad1f2a22c42bf82ea8f5b2444a1b88b48ee325047ca88c08e7f15dc175c2eb0dcf3e5445f42eba01e22d2103c0570e7e081c32e82eb0dce1cae9f8870d800250fa373c2eb0e2e081c80f902906ae197402b86e71f260eec8de872b2c2a461431392c08dcf015c57146a78a920c242c488470fd62694959434389a613c408a42eb868619740d5805700560bac35342078ee2197410395090b0a080c95a919527d6099417d91c5044213a497346bb8b12217a103c70d0cba015c38b86bb040e31ccabe8777003e2c6235dc7170cba1b9c35d865d008a4a6c10093eb0442089c0e09199021e0bac1a146e78e1a19740d580570d4e00ac3734777808a1d2e0558e9e840f0da402b830915c22b942bb86eb23a2290457380170a9a111c073832f0716081c022874b1d3d1dc63bb87708d77015c1848abb15ca00ac2bb86bb27323cd44cc47778cba0cf402b801d0edd1dc602b865d067a3bb239fc903003e2f02349d5530321197602b865d1782015ca4d865d8e1a1a4c32e873f01ee015c3b88fb1166615fc7e8801d170e36545714771803e51923a5d00f003e517a39fc6930afe197402b83091b82207450d87190d691c6e0e88fd08d27015c48b86930e961cfc35c871a8e971a4c02b89170cba015c184900f003a2cf454c80170d7d1a4e02b83311a321a4a32ec65d081f53b490742eb8e2e1d2c02b9509081e2b8c712885f0b120bac88d8e2a8e9f0a540e0474b80ae0c2479a874a855b0804a00929b032e3e4c02285fb2232099c96c84a505591d2e571957d170d1a4e02b86a7068632cc3a58a990d8a1a4a387d48f2152015c2e28c630c4e55fc30b904304a20b04387873d2caa13ac08e469380ae1cfc6a2869329fa2792349c0570e7e0c2438c86928e97015c3a546a78686483c32e86a70e2e1d3a3b7c01f14b91d3e02b8ae3143651ac42f8f93071e103c2c4825b1eb638ac383953e8e2f0074386c05712d11bae8d994e88d4f015c679803b27e20c2479a80570d4e1bac11d957d216e2b92375c057170d1a9e00e86a68d77015c2bb86b5a01e2e1a353c03b27e20c2479a805712d644a445d4693a01e2cf2333c57f09ed169e21185a68ccb3f34ad0465d80ae350a328c24f1d1919260e8964e8c6b02ac06795db1e150c66a1783188c5f12a41c78e5921061dc2315c57f0c0713dc4ff45fd8e3217e62bf85b9a01e2d822d3c23f0ead13de3b390eb0d5e20da270c03f00ae0434047814b08f5130e0b981c282cb10841478164893b0a3c725447380f22f4a228c3b121e1081e3b087351f36081c73042eb80ae0baa218c57b0aee38b2207c5771c490d0e02b8dc0863350cc2fc4301a32a400c95a42fd832e1baa175d5031eb509062bd85771ba1032e24e82ea80af015c239902d2ae2032c116c70d1835032e8168057215602b4239834106861ad4ad892712946173406587ed292a1274116824105d71144353862f29250906816805708e60d04a5192710b9a0d0c35a80cb0fda5254a6583090a8a15cc1d49226845b40b402b90ab24e211cc2e686b501961fb4a518343292a0d0400380ad299608b4353929a845b17343158431081e13bc2fb825125160adc10081c0819740b402b84732ae217341a180cb06121ad49ff40cb80ae11cc8168319215602b41a18301205a015c23995b11e46483c85580ad06324d2ca51928d1e96095c0658e2709ea13dc20c8f690b9a0c2435a854507fa130c116947117da090417e870709c20bac33144e185064c1432e42fd8d863a2c4e3422d89860c640f2902d00ae11ccad88f23215602b49a594a3251a3d2c12b82fd0196389c27a84f70832173418486b50a8a15cc1a08345000e4c4413490a902a20aac05482cb011a0a0c32e81ed04b6138400f85a7045a24b22d3c7070e061ca47268315036a2442270d02d08e642ac056934b29464a347a586648987)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32258c4b119fe15e465e44b18afa15d465b4329835a0a1c2f082070bba199c25886b929be41e41828329241e5424332801f003a2634529871b14650ca6646801d0dda007c19482d5047628ca258c5dd035a0a1c33387510bc21a7c00f83bb29460c1401f84b1163655f45eb8fd10396074431589c4896306b41dd85e129460c1401f82070f5a1d642588b1f1fa2072c0e8862b139112c63758641096217f23d6c3092afa15943f58b1f16461e06a6d876d8e8a42423accb0f0dd62f6a34fc01d0d3d1d4633385dd040e483c422801d003e1a7c6398b0f17b61bac5eb469f803e28cc19486eb14c5199e1438653802e081c18486530bba0a1c1848667241e1ddc38c801f003a263427b8a528ccf17741438207108a007400f875114a519960098039073a54ca315c39d02623a522eec5dd201e22fa2eec2870612005c31586bf0bb918ae97f82068c0742e445145dd850e081c1849095241e1ddc38c88a10046233427b88808a3b182c314922c867b4a6c7c993eb04b60ab6110882f1ce50a1e1438207067a3e541568602867b0a1c156801f201e2c4a156c287040e0c2400f82ad212a14dc9078f5b0e322122156c287040e06b400f83091d1242543a1920f21221c643158c051dbe0ab45e742eb80463b7a143c207050e425490782eb1d121d0c807866685d73a243a183090e32424441b8946850f081c1758207035a425490783090e320a1c41b8877112e13dc48882ad8b120582143c023106e2342142c4a906ae3f0c8bf427fa1020dba0d6c22b035a04941b4827f0afe4d043538d5284ff08ac0d6943f0026569c09282070cca007413f828508d23b045ce8a310e36357a13fc207045604940d6836920aa483c332801d287e004c1ab833f0752407c22a95a70d4e3914252851d04fe0a1c35c911320890a1e4d08b0505122a8a142cec1161106b61568125035a08ac2bf8577050a007457d42858d720cf46ac41ad850a17741428125055a00741158207212a1d9c90786af050e0cf401f874b173a06b45a34287850e2c22142d00f040e08ac09282ad0c82007457d833d212a483c01f874b09622e2a092c22b050a50fc009901f08aa40a4ad3870d2c9a0d5c09282ad040e00743b6823b0f024cf43a384070eb2100c89b84a5241e10640cb915b0dd2568c12d819501161a7a3c0d00f0edb08ac1568125050a569c3b68ec1040d1db600f8b228cd7074483546538d7e4bfa142c125050a17761b48653201d0a160928369050a1774329c57b0aee4dfa2eec125055a08ac1038309212a483c2ee8fc709ee007c59180170e321afc4d145dda12a483c29b8745003e1774587833d212229322eec309002e1d4435f828715490a1600e82ac824b0ab4092823b0456081cabc933d0ae615fc2bb87470f023ebc00e85dd084640dc8068455203e0a122eec5dd1542224457f45dd8d72217c6ab4125855a08ac1b481250d4e569c2ee801d0c824c5c2bf85770d722d0a2eec36904561a9cad3901f20520ea422a8357040e210c8044125855a08ac2ee8125047a19042bf8577003a0a16142833d11222bba142ca9b0d72352a092c5dd17121774156822b024a0a143d68d4c850b081c184857f09ee21141428a22824b08ac1038369061215342e392d1088e3ebc3f393e304f63c6429b9579212a194cb098745046a049490745dd855a081c0cc8847047a1904400933d228e15cc14187470eda1e0412d90a70bba064c0ca9261068a19ac0d48341067e0bcc22a8f8721c9211e156822b09621eb619e85891f5e438a258c4b10f5a210e2b9857f1f5e2d123d6c4b10332081c3ae9095003a007c740816d168229149f98e5f166112c60cc80170f5a15cc2bf85771f5e355c35c84b08f5b081c184875d212a0074740920f02da1c6435f813e8a3b1c34b268309226e41240d181a1053e047408f8ff70a3a198a156c22b055a19942bf857b0aee24844c2872b0f311996156900f040e08ac33285370e8a1d44333d091118d19961038667040e1d8472684f7108a19949074667850e2482332c3090cca06b433342ad84560ab4aeb85731f5e413c7ed897a855b403c1158207055a16243a886411f5e230a3a8c77725fd0ab611582ad2b4e50fc458801309ee21aa156c22b055a013427b83691162190448e854d25a2111c13d83532c263c62156c881040e0c2484a82ad241d1cfe47b866791121c64463466590e622c438c88e68bf328ec38c899288b7264c144c1d10cc908ae11582890bf2199c22d857310be191400e869f86d24c02322c57b12fd116e33382070a623e5402b802b212a14dcabc920f272e08d420c8645003a1a7c234845a8d3f1d9c376869f253608040cb81a30342394c0b681cb03ed1a7e1848719149a292c254913d1465191641b8e890f2a14dc3a283090e320e3446288c7118619fc89184a922fe19142b4949c8ccf081c2988589134a199c00e884715f1199e2c489a512f517e61b485f91f4608ac2fc857f040e0a242988573134a35422fcc5f9051117f67e38b228bf317e41039095241e3e5418485fd0e32180e00f8b1c8bfb1d9c00f92fa8bf3081caeb9095241e575c7ca8309106e0ab638c88be85130a242fc82ad0ae6217c7b642ad8bf20a2411582070c8217f415685852a12159c7ef920e855b08ac14485f9040e19042fe9095201e483c00e8045055a) (ReplayFast.packedGroup 6 0x4b641e882e306850aee10782a283d30aec6f0852d06be0aec9728ebb03d218b459c900f1a0918b6644852d06be3aec7e28b4d1b0231a4256862d1d2e10846b046b5aa1e4d9a1bed59f0d690aee296835f0576567c35a9040857750a41be81e90a5a0d7c82089cd1c7215f47e389af05750df6296835f20820df40f48b0d13b234346ad8b4318c208ec35992f316ce355a4ecc52d06be2c340f4835d20822764296835f165e26be72f89ae965f368c8078b96961b41041be81e9139a1a8c74487431452299c2569257083220dca338d0f29162cd2533d2a318a928a65a4900f1a2527362bc81e9139a27664ec8fc7282527666e69393172527362bc90411cbe50444d7c7611c9a25447478fc71e3525468118b2a9013074467c462d9cbe122ea87848a8ba33f8c4ec437d83d20df497285d11bc214b41af8ebb1be237b464487611c9a320c316825b032a07b40da8f851a6918b65868b2f095a36022e8c37d277e0df40f48e5f2a26122e5b78d2d140a320c6f9812309150df60f4837c880327343d88bde86fb14b41af85d1277a0df435184010c5917462968e5f0ba11ad635a8d908c5b00844be44019d121d0c22f912f080e5044256949718f10d6e6338d7108020d6a2e8c35f06a24ef482085d1193e28a46a98b911c7e048c0e8848b895a122a2e8c35f08be18b42e88c5f1a16210c6aa462d93b627d44218a2a8ba341040e8825903ca3c444048c65101e008433f897e89473aec5e88c0b137e234c23bc19921d50e16607801f12a10df61ae8027187a2ffc7af8b1e86bb56246a74351804e0c9601088dc8647101c22f846114cd07a6296835f167a0d740f48ce11bd235ec6fc8d2f16e20a3411d82310dfe3a04a7489508577364c6d18b551a1a35ac6cc842126f907a68208b3d008638941a89413167a4104712837d1cbe0aec25281e906462d0c5cb90d7135d0c8e11d933d0e8e101ca458461187507a61be9311167a0d7482082bb098e1a5c2528e251cbe010c9d885d103d20be423b825b0c590aee72f93110a5a010c15d814b0d2e17445b9838507120e1c045832506460c740ca84a322212dce2b98b888ba34ec42e285732c96096c8078b4321fa2e5a1becb3d208238940218351167a410472f9413171638da1aecb3d0a5a0d7c6f6852d06be410459e804306ba38941a8d0b51b8e4e8c11d8421201e4cf42b9835086bf010c1e4820f149648fa1aecb730a92397c9888b3d0a5a010c82085d106be14fc1ae875306fa47549ce82bb2a5a1874045825b0322065ca0986e9228e08f45ca4b73967a2dcc5ced3c51bd92e66013958917b52e2e6198d4f1c72289412e963b1e292e26320900f17292dce1e4820f0c0d1e8641b87a12a592d9e20c883696cb06a40c744e3808614b43e982a304160a9408e811f00d6022c2714b3da7aa2cf42374b458af2503a59ec6a328262cc680793a4961b2c346ba900f16d52c367448743165e2c345a64b2fa01e39cc5bb828d16712c369398d60960b008449a45d18ba20e12573c2a30fa6082c04581e88ba315241af85d0870b010c1c283c70ea6129c94f438580864f9c25383848c5b15cc29b8745080e1184a098573201e39cc591828d161d0fce0c893eb044e02421aec53906be010c9f3869707e60e0c25d835c86bf14bc316835f25c50d7684f83052a5a0d74226832687e714e418e83f3094d185e0a4808b0fdd11de29f86970c2e475c30e862908ed184629593c101520242303d0051009128e13186070c22128a55dcbcf180a43f45f14aa3849617da533c02111c1292e0488e2303210aee08f811705761f6c1524535823e14d408b41e9854a07a22abc043012a023c2ab838294634b8c24992c093a30f0c0218a850bbd271eafc831d2a421cf223dc10d27ce11ea4e2c3c3150a2c324c9c52502a1239682089928db31b64af94727abe6161c1bd83908d4f1c9c35347cba9922392173c04719f61f2c2688df5150a521c7df95a305ce0a8a4d1c42327b52686257910d23c23a724ccc2011ca63cb40ea814928020aaa4c9c0571779263692a90669317081c674496b9d7a31cc9628468928f0cfc7a292408b87007c2e149458a9a3fbc72a96550cf11b5ea0d86d6921b143426949059e0201cc78392751fde528caf348fba7ea23ea1a1c343075d240e27884d292033f1c65748f9861a4c1a473c4af1ccd2046100804110224722468c3a91e5521562a6916c8d27080434948119eb20a6c0208201038a0bfc1109219031d1c7e05788108823080463993f710a90f6e2a6944e840b02bc266871f22764a1c1ed8521040a144c6638117074e04ac2084465851e1192460d2c90eaa4a1c90a83da915f080434e883d10a65954b0084eb09a521ce2c5885e90ab3c3488b48538082080441e829523da04721f9c62d07e5178e25485e3203a3a5a424c5290a46134a26bc50d26ea135a423c54d0b8a18a48fe48119cbe11a2036c06d1021210e256828f224d0ede1db914c8ba3405c31885d0906f42a488b446588ca3cfa39cc67f095e1ce23f9c4cd082a105c247847d0a261fca417c28d1e7d1f9e204847d0a2e045a3d6c901003e2efa39cc2910e711d667388e288ea315342e488308c631534297835f0c624b8a38dc0af099a57ea35cc3c72c391a7e31395f68ccf0c2c38c462b8cfe0d6a2fec63b23ae148c9a445dd91fe)) (q (ReplayFast.packedGroup 6 0xcec1288d3b1a7e3e2c6a0425184763fcc0e882511b7e397c50c4251851612b41284125856602641598125050b22c400f8b0e824b0acc05b803f2ad2049498894a30d2e0184237825f050a2df419483430732007c45a83e38a62230a1cccb23163e2fec75942859cbe0d641949161050a2e6c14489b286b322e400f8b1685670acc1ac835b8cea243a1acc2b3016e0184ab4846f1f2a07a468b9405050d0d0e2a3870e83d308ecab481e9280a0ca480f8455068653d4a3190fa86870a145f041e9aad207a2159c0b72ad20184237825f05660d0c4d7832106b2007c9c7892286b34e3c5f143439cbe26bc19082850686007c27b88748687233c4dd847717d50c8649a801f17e90ace05b956900c2097c01f81252622528c34b846f1f2a0acc143823b12722fe46df828d04621c1c37f86c31d02454c16a84231b6a38443878dba856755a412f8e5f05660c747608328863b08ec14682310dfe3a043838745063a0d5c190801f21ae21ea190c8d505aa306218ec34108aa40dc2c693b11c290ace1dd94a30bc20c1472f823b262200fc5388329203e40a481d90a908aa0ea41558e450266129408e828320d607444448127803e273a092c06108de02dc09382b3168e2cec0928b348567049c04c80b72ad2018412f812708de06b45c18b85051a419458b4127816e01842379569024e0acc6838d130f023432159d569035a07a619d900e824f02dc030956904be0acc093831d068a0d0c0f4810d07520c841ac91f7084250621accd8d08c62f9a0f4c34508aa07a21a1d47f1ae10c761a0833f08aa0ea418e83219f3a4d446b1431da6a235c2093c03f016e397c0938e5f007e02dc19f83cd25822b9c294925509a6456c30b95a2856702dcab4806104be403c237412786ae2b9c23d4061816e14b402183c32ae20cfc248812704b23d1415994a326221cf413493a102a22744b0d880322820e0c4a3805f00c243a427790a9106e3144ae742b3816e049c923857308de55a4159831d168e2c945a18b35169219fc256849c863b55c422a831d16aa2d645ad862b164d0c76ab884551726037459542b387860cfc1a2957108aa491c2b9852d2ad2494415994bb06420c747ba901a856755c422a83c3067e0d14928852d05660d0c1ad8d6e86870f0c19f852d1cbe0c8418e901b094a31b46d0880913e90ace22a833f068a494411d82b318f203746e642b388aa0cfc190831d20361294a318406824f02dc1e1833f068a55c422a92470ae6010c296846f0176271c0938b4102c74944a584127824e2d4c0b1957107860cfc021852d138e528c2488455248e15cc146801b1f020e641ac809f2bca0e0c1f98109094a07b403a8407039644843a041639726049eab883c3067e010c29689c729460d1422a812702c607a69288d6882c70f0c19f957109223e5411d828d04621bfc49f801b1d020b547c083591b89049eab8804307860cfc29689c7068a115409392511ae1049e7ca8dcc81bb497497b874104b639343068194817755c41e1833f0922010c29684e1218e11ec3f7847900be020c2638116816f4f1405b8cdb1bca34a45b58d7504760a340b4823103da1bfc8a78190816f4f1486681e9278a058c97285fb1dd202dc90784db18fa096464480bb01ba2ddc5a68841107e14dc43186d11cc61d1408181051efe4a648fa84e70a0e0f84241846700f2038c7da848681bb03744048251056503766c0823b265e3fcc21081d11b62397c50640bb9bba2da41288d72816f07a49e2816325ca3ba407b80b723be096c05d80dd162a007c45b40dd9fae065c8ef825b0b1e17ec03d93b701ba049c7f642b393de397c1594127895208ec146816923423c9c835870308ba073475f82b50c9903763748be4817702ec5b440b7816e2ddc7e38b4c816f02dc0ca819303da065c06e93b7024e0d0c1f18e5f02d20ace9c78d6082d308ec14690690f81049e1599599024e1bd411d874522162f92093c1d102d2566206ecddd13b235ca05bc0f704b602ec9db84a905660d0c1f18e5f016e49cc3a38709234235e205bc4a91ac236ac11d828d23423c9c75987070e06037421186c31d7e02dc093864a87c7007c43c434397ca303c4df8eb31cbe10845fb42b39f6a3e9a05dcddd10c235cc603823b23421c1c37f86c30e521d147408fb51402397c6d284211e7205c418b83150176115c1f182b30a0249ca0b1d3c51bc24f1469693c503d23ba45d581630686483c1078ee91be64f3c606848b08c64ee2245c2911fba4a241d48143012a00dc24543438686058a336d13d2771058e0f493c51dd22ecc0b18b7116ea2d345b4867f051a583a0b1cbb303d24f147748bab02c635cc6bf84a9227a2f92128c07b047614dc359946110321b443a2870324be09441618103020a101c75f88270cda0384326879b0dba0b5a5d9c1e9278a3ba45d58b77201e36025d5cce519ce33647f590f8972f39749a24b959cc61d14a3b8f7e8d37350434d8d5a9717009c5884b8987561ce25bcd00f161d2dce5e686e9161d2d9e0138bd317be2f847cf8bda967b2fa43748b18965f2de43748d828687083ca0091df007e07a41a14b0d804e30fc3988c0493b30a3474149cd9cea009ca404337895252f47938707066e4be24d7d4bf17cd18b60138c04864b504401393c90e9a0eac19243d1804225921a1c60704ce) (q (ReplayFast.packedGroup 6 0x115c3c8800f02560e6222bc58f03464c4401f8fb902961a5c06094d904a200cc233848108ee115c74485c51ce2592c131848a88ef00cc12880c1034600fc9888fb908ce12042c7814b0d2e53647448e710916098cb2585c508ed122e0fd803f2b9e06a409681932a220472240c03f2152573c096811d05060adc15e8ea308ee0df4a898e8688ef536432093a688cf53649fb81950322096c0cb8467004e1d74740802110da4a744664323a78224320d1c1a30182094401f803306461c64007812b064a082c1d7c3990ffa1ee404184d309da01c21ccc2a5056e4472192c19528021fbc96c82e30ff90c8ea6c827509a614a409784eb20ae033411a957884eb14349f34273832a1fbc171828483c30654a0092d9075d068e06082510066068c139814903c21e443e982a484e700fc7dc811f05e60bd416c820b16c9078601982510182068c15181ed04e60c8a0d1c03f03461e4409587db022e1fbc1528083057256e20d1d03b29b200fc3a581e102921fbc0f682752cda0c9422b8477073209740d14477980e234c5e88031137d0c966ed8a0b1a6600c44aa41a38a8e1d843ae8e730f0a395c141811d025a0aac0d185090c6616bc2b88597068a190c18987151bb909d63f781ed04e7163c1928b6683c300fc7dc820b05090306128858f00660c2c38c80c12622078425284c704ea1a5c23b810909023a5cabc8457083208d42e280cd2c9609cc14086148903121c3208e970ece55e49308419046a033401382730502120430a440981aa1024a9644778b1e4c4434b830b04ea1c6414281fb090e3a5c29b957908ae10643a282350b8a101c22a8476890f190474b85370ece55e420c8745046a101c22a846108ee12062e28bc688ef187430a962f050204b406644578c821d9c69887b1141107860609311006600fc185871904a2163c7dc814b0d2e100412d845704c6078475d8467aa2600fc3ae8e731d020a0c0b6811d032e04b4ae7819083c30784061c03f06161c6429686410ece55e4739823505060474097812d0186573c1f98753004e2f1c22ec62919c5115e988803f06161c6481d90a9055604b408e8283056e0af475184572a2648ea22bc1e11ce510060ca964b011633f2191c58f1d76128c74493b908c609743c392b9276907862ba9410818307840a48033007e14b412887ef03f6022c06084a504ea0c2c38c83230732282c69990d71bfd0e6689e876717a21ec44df43239d121d0c19140c186161c642c7874b07120e0c2b985390a7e0e2c82383990186030435282a90bee190471d93a7094637f46988463105d0e662b9874b023a0a0c15282f9057a0e6496c951322d2064a1ccc5730c8255e43b3875d046a395c7398399004e300c8e988e0873314fc29c857304ba44bc20c85f7178d0aa6097812d074e0aac1f881a30add0786019803f06161c64128858f050a082c7dc84a504ea0784154866d09450aa674487670e86101c230845f080109d62c78575168a3aea0f0c03f00660c2c38c828504163ee4296825103c2045415282b7057a0be496c8193032e09d4a898f9684eb12943208e891d2e1d0c20c8407019a118422f82810be631020f0d03b06161c64142820b025a030c06081e10556068c0c9825b04ea0aa491595130baa17cc1becdfd1412435c69842a9894a48ac74490f50be61d0c203846108be52d2142c03f100a0234a67819084a3163c82084b11202339a06ad311207642a4b2a82aa806700cc12880d5050a08048db819504b606440cb846f05522cbc10394f916790aa610091b7241e010413493eb055205144d7835b840206440cb885f0a7e15cc020946b1fbe32342b486d30dda05b40e581c105061f6c08287ef028654ec9fd42a9840246dc907885f0a7e15cc0c8946b2afa0aa47ef81ad0ad2528c98893fb02a254ea154cb5f00f22c5a06ac2a901aa0aa4019835b008208041f98201236e0ea442f8573135e4ff419042a988de0d6c019825110be15cc19482a886b700cc12880411e020bbca518201236e159441e88531ca6134c00d84ed09d64e32154c46f055200cc12880411e020bbc100819504b646dc0c8819710be15cc8a3823d170222bc15693e885df0804a00819508d20ace133829b13310aa6abe8032850b00cc1288e5f12d50946019946b050a09449d18b70850b00cc97280410402094414285751f264a6c12d81970eba3a040b681cb03820a0c7398b8b16990a165bb825f804e2c8a128c46f006655f4a7d41e980820804a35883d2076214c72996010c22134a092cb051b01046e73a8d72816f12bc148867f0e721bdc1d4859303da0cfc41585c1032100ce23780b72ad200cc1be40d5925202d600f8be881332f3c82a8bd680c353d45f0403388de02dc0308125241e136c154803301320a14422835880674c44a5181510e020964907956903d20d6c08d931129461a5c2fd825f135e0c841488c8d10521f343fa86d30d5e03540818e1b006602d48fb41e9a41e55a47ca823b04a207a468b8d25280a1202128cf9504b2483cab4825f108a0942154c12504b2018426d80b7241e11bcab4821505660e6459a8b5516b22d3c5ad82a905dd0e660d68b3b17062dfc5c2828b1f110ace12c920f2ad20acc1cc8d07280a42521ccc11b042a097c84a83439b1236346c7867f052220a2159d569042a09649078f95035a) (ReplayFast.packedGroup 6 0x10a2156c033055a010474f80ba855b0ab4177d40f1a690ab60198061016e0a1415f82ad23be3f5c907825b032e049414582330dfe1c0c7408e4d05de15fc94e8a1885df0a2c7bd8a1928f2283215fc25909b600dc72f800f001a1a2c62987a8855b483c09281a3051614dc73182ad03a24d9a156ca2d14321dd450642858a5a21cc00b828528423452142c0bb0d1615f45d28537095a1b443a2810524ba0384a018bf6816f018401992e523260a1426d8c4d016e25ac83e40b784b20f04ab4920f0552311c05b94a3262205443fa82ad108a23ea156ccc319a22efc06e85e101b2415c3e640b78552085441482ad108a332c05b8cc8855b33bc33f8cec855333344228cf0850b14b475e9571002e115465f8c49195a037466b428198462f8440e89ce84eb567cace80c186be14b205dd4111b61018603080bb040203048db81e99b22081c70140c180c203046c841e58862382c2ba8e048183030405d946b007e00cc19e87191e8e08047c9929b04e6096c0f493eb04420704141953d1ce5030605d8033067a1c642c5881081770184019803f0e9603048c980bb025a07946848d831aca20744f941e5840e34dc70590d7141d04b64c58cc4817700cc01f80c11e0255a48c98061248e0f0cab880bb0a720cfc863846d2b02415c15484bb204a57941fb811319e636440f28d43166638ac14690d7101a201c4078591143903060308b5700c200cc14280c1041e477c7eb940104b6065c13a800f02562c1c76a40c3a7c234a2060c28505020184019803f0e96030438c800f02561024061931108cd0306ace80c1021204b44f28d371a8a3fe4694428580c241fa140c06116ae018483f803306161c6413ac1091a8604b686b93bd140504269dd8de4818341b46d34061806600fc3a580c12326018442f8ebd0ae604246b48d87064218bc4fa4109818200cc01f80611e020bbc100885f253604249f5822103820a0c3668f92824f3b3c140849527f50426a51803f232608041428ebd10a620f4a4784d30226042482b84eb03820afc0664061806600fc3a580c12ad2464c15681a300c2506406381271a0e18bc4ef412791f60944a5f881d1c5d031e6668d1313fa20746c74061818255a415681a3006600fc780919301ee02cc13a94a3025a0c942988061024e0ebc4f189e9018e0ca21d7c1a30c5e34e2093c0332326435c61540c781aa031c22284d2818f42a406a80c7080101860308309075e049c39f43af903a29c2192d193025a55a40d183df06471eb43178c9710e104b6ab481a3007e1d2c6e7907d233a41cc988803f0e960a3424483291d6640eca4790a90832415c155812d019a08d433589bc84eb0ab4019803f0e9603048c980b308f609cc1d483cd03da082c0458fb9094a134c13a812f20310ab6019803f01823c04ab49193248e0f0cab880bb0ae614e419f845508da415c7ba82a9807e431c3a583830bb63bcc5259237207642a415480cd2a16047213ad56904ea08ac15683231f061e3c86b8d3a8647285c86b8d3e855b068c6a08a190f7a387a13ac275055a1d3465b877319750ab6676877319dd09d665e8eb119e106be9c281ae84a32fd44dd8be704a209d4254926c84eb2f343d889ba835f06bc6834251979a15f45fa40c38e320c2c2048323075d0306a7d803f0182080419e8f47018605849fb85730b163e4c94d81e904b60ab40d440c3818200cc19e871908d10306060803301860c9498882510e32003c095830b08cd0946019827504a2083c8ef8fd7050a096c0cb8109077a08d411786ff1d020fcc0b78bbc87e7451c82043bd841e500476a835f09a614a4275837da0ae0332128c2512082009c4e48bdb21ae30fa192c0c300660df438c830b075e0c8c1078324875f1c64185812b001e00fc86383af0c0d0df6060833b06fa34bc6708df9140e37dc7da825d181d0df606083510677083c13940c3818200cc01f840906764c447dc814b01862ef41c2820f23be3f5ca00825b032e451c11a823d06fa10049f583f305f60ef4152811d025e0c1421f845c88034c4401f903b1d460aac15e82c90239030e061803f00661d2c204833b018241042008457041e477c7eb83f30752009c0cb825b15763e8c23b89b922122f4a23bd0eb21fa273a22bc1a3004e1d9c4e487b117b5100601f93110e96102481d90a9055604b408e8283056e0af4751840123be3f5c12d8197228e08f49d344019b9e068c739825b032a07b40138c1d11ba27240188bda818700fc019840906764c447dc814b01824aec34b840104b6030c6978ce11bf23ed450340c384c6096c95d84092082115c5cc80c288af4aec820825b007e40ecb17812d023a1fc415e8ea308ae59147dd4457804224ba204c00f02561e443ed839886770304139820f173909466978ce11bf2435c50341a3a80a0cea060c03f0b1e0304100833d1e8e09440d181610b1607a419183f2867b150442f42518182080401f81a302c2214c2b9833c834700cc060869d001e080413940c183464c4406082510066115c2048719001e04ac233c3990f72134c29484eb20ae4dca204c58f0646129498894d9007e09d426986970a5204bc2759057019a08d492f840907e607ec0d4819304b6121ca898fba8813163c98882750d2e00fc3a584a529b240ec2048487267a0df4b3687471d41115e0d193110066)))) (q (q (ReplayFast.packedGroup 6 0x89204cd2e5006602ac04c808105de03dc0a3803301522ce475d900e815302a41ae900f2aad02a62ba802716f1026e9ef8d60813359dc9728c810206009c86b8bec8103083c8ef92bb0792160c8a0811123525862019c081013200cc0f440619a12081c69b4033813200cc8c9808100c2491c2968ebd00860f0cab88573002e0cfc4a38f45207602a493292cd0f550266040806100660264907809b28d6010419e8f351f26079474f825b0d26050c06180b71aea50246ea40b78ec21cd479d80b6818707946f28e2d1c1628847fc8dc28137020404c8061241e026c019827509b6096406180fd240e031c071810081fb3f5c0cb91df04b6083c2c7807b01fa04246848d291a6e0a3ca0484af0466205c38182d3004e3afc0f9864d1f521bea084c4b3143503f66a38a212af6365a061c25904ea136c0619207018e03f4080cd091a6e0a3c25787a881fb136c071c2910f523f1c0a240c79a8e4d6c6cb40c38212030c6848d291a8a34dc14783ab095e0dc45ea40c39bc239bc5078b97143902de6c993451b05026e040907e81330204030803320fe21cc296835f0616481c13a81090132030c14880b71bc6026c50140b79fc6270a04cc5d118b5020604080e300c2026405b8033232603f490795690346031c84a810108e6341a080c101297e0942080c07921ae2702063d20f018e01e414040e380c20264019919301c603f60208f9302024a6a071c0610102026401991932ad202dc907817f06460aa465e40b7813200cc8c98081061e018402183c32ae20cfc4a38f45207602a4932809104164a5204cc061016e136c0408033016602642c7820f28d6477c12c920f04b64b940908ee918fa32243d48817240e038c07e8d271a0a2784119877b221903f607e812913dd048604092e5016e018404c920f23be096ca358259041e163c26d80330166048425681cf240e1ea41479412839f12b40138251051e205c11981290e0e2e545e94121810202dc0308099241e51ac0908d8f00f2308a090c02728f62f8204cc061006602641008041067a3cd40ca8191020307ac070c04104021e94a67923513263caa04cc061016e136c040803304b202640708c7d241e32243d480e3240e040469385eb13c1040607e89ef2992281a07ed0d71cca35ca071cd8100f23052070c081013202dc0d1806104b2136c01980e3241e038407e81011a1a0ac469d4101804e48145e940fd895a0a443d4920701fa0404a3c8a1282030ebc86b8d8881fb48147e3945d13e1038656780e11a7e1cc46ac40e1895a0a443d49207159e03f4a3c8e1d01c2285a071c081016e068c030920f0d36038c398935b1b1d038ea3c8e1e8133018404c40b78a5a0d7c019800f010201844398099016e038c2be85751a9d038e296800f10e6038c08081211a0a01e45e8412190e650a2080c0e30522040408186b513dd040e86b8fa6820351747e38de681c7317ca2e89da816f14b41af80b705de50446c08c890d6903860e88948816f3aec5a280211309026ea618f7a813341046608c4b19c25324657408180c200cc05b80e12326038c26d920f039e02044b58d691f26096c94d84ad051e4bdc917845502860434a6791988103483cab4919304b2068c0408099212a341a04cc0992b4e358c4f681d12ccd0266148909513e2249c6c281d10ab1020690780810136345c4888329003e154c04c409bab4e0ca469c4081908a122406e85370e8a495c241828f095a1b4408184e502420414282810108aa0434ab4807b002e3a7cad380d12506022404085bb27d608d475f87b7104a084c335864707ce026a0e7c06101c200cc05b956901c6483c8c981cf10be25ac2b98dbf18a607c66b8835b0651073e90781a3039e42546c741cf8346073c69286531a81073e42294c91c3d038e8c9852d1d7a010c1e19571002e0cfc4a384550d163d1481d80a924ca050c6e6928918ce275486b8c5681c301840198285055a0384a358041067a3a7c79a8c53241e038c6b58d63240a3582071cf9304b60a3c020922f02861a4a070c2ad00c200cc05b828509b601ec12c82bf01c6163c10791df241e096c0e780e1028f505468240e1895a0a3c97b922f102e141416981f30df61b7c0708146839f0a1490784ad1fae065c8ef825b041e163c12c80b30afa0a4440b81290236073c35689ee839f15f41924129852215f4256807b0a6e48bc38e8fb50da21d1416981cf039a040c92b81f109ca04a2071c03300c202dc14282bf055a068c071920f077a343468292051a0d0ef614784ad03460ef41e082b117a2213488282d1a9b634ba158c5fb051e12b403d8b95004e1c1c3cb823104661934325823705a2098438987110dbe1e7416b82b11df10f06a2a8d26877b0a3c25681a3077a0f046978d330f662f421e0c3c11a3e3e7c69143c1851e2e543838231046a005c1e086db1ab10f0614784ad07564d1472291f70e6e1b3c06843bd9a4e34ec4218d3e81c7483c071811b1af20c961d78de681fb0a442568325077a35fc6bd89ef01fa44547bd43bd875e27dc7cf89fa875f0a447bd8b950de90c966b98d8d224e3622071c291095a02cc29b86d11cc61d1408281030202497492b84e501c651e47bf929907c20c9450240e3895a0a4408283af08c2038c7da8a00875f27045fc866b002e41c2192c4830a0a3ed438280e31096) (ReplayFast.packedGroup 6 0x3e0405c80b71ad102e60b18b36816f435c4ff40a9800e57941f881110705019e01980ed010a0264055846f07860cfcab8849108aa001c86392470a7e15cc03987ef09c211e404183f90a42131c9cf838300ce046415282b705f20af413385f70326065c2dc8b4b0c0235b204cc0850066001cb26809904024a6c63993eb044e08848cc810f038102660548033010a0264ab481a32c9a11bc05b84a906524b7c85940b788de02a40198085013255a40d1964d00e60eec00180b7294617841829057017202c4985832f09f6033411a8e0d12ba1b8c16a40b9815603dc04c81a3017652fc04c81a30172403c59d40b981320d6414685e10776528c1828003000e08ec18e8231120a0e7438386ff083211043618e8125ba03a405c40bb97ce403ca3a40b78346593410a80b709b6483c12c84ad01760a3c0718f992a99038e60e84ad051e20a433f8c2081770d0c68340b7854607b405b94bf2a920a3476b801f04ba258a05bc0ab29022f9a054c033010a0264ab481a32c9a11bc0548329064102a60d18d411b1e387ca64900f191d02661dd83c32ae2271419f87c5211d021601980ed016e026c05b80a928d6021401980ed013202ec6678da5048212a4abe8b5d0156483c5fb913d1b5e058429f8f9304b64bdca0484550286234431040bba8d600cc07680bb0482038c9548bfe81c74104076807b004e038c9a281030e6e08dc3ac40e3a41e02acabe8b12817751ac820803301da36e42ba957d0a6e2d7c5fc8745015611846298406813302dc04c8032816f02a4a358085006601cc00180b7017635cc6c08ba70bc502ee05b80a928d60e149728033015202dc9db80bb095203f42bd828f01c608f407b94310202007c7cc810918e63c344a9410980e6000c6fd844720020cba080c28f0af601cc0018c11088e0cbc1c592990e6e1e54365870b0b8a304a07ed57d24cd02ee05492e5016e4edca3581ab010a00cc6ec85752afa2da460380ab18fa44f41bf8dda816f02a4a358085006602dc05d81451cea2e9c98e40bb816e00cc05d84ad020203f2081c57b051e12b47cf93450e6e1b3c7388795020a08cc32682cf05ae1f8c13040fd816e02ec97280a9010a009c14780f728d600cc60e8575108639fc6108c1f0822111c05840bb810a02dc05483d1004e12aca358e67187d02de97280a928d6021401980b7160a39d45d392a9017502de05b80c701f904062bd931c818f15ec06340fda41e02ac061c0272afa2c8a05bc0272afa51d2054c0850066030c07e80a901da59b2054c03301da508401980ed015231d407690cf0a6e51e43a2840708c22fe2054c03301da02a48ef8fd7241e065c05593df04b602dc19b862c816f36fc4ec8b5e815300cc07693df006603b48678101161a0a3405b80a92751040607690cf191602ac4e640fd818600cc0769041199d030e042803325ca030c8ef8fd704b6065c07e8ee90202349c6828d350952040c64894090466050c383834f1cc63dba081c6e9251d040604280fd1dd2030c972803300e6000c0818e411cd604046ee410380e6000c90780ab1bae040c2f18d8082073f5c0cb91df04b601cc00185e30dd22dda07ec0c325ca021401980fd020604240d78145263a341a084c0330206477c12d80730006503c25692f7051e118411987071cc61d142028419065e0e2c94c8bd28207483c01380ab1fae065c8ef825b16e503f606192e5010a00cc07e8103035e051498e8e748207477c12d858f00f60a2c11987031c9a3afc081857d095a4bdc7478e1b0c9a117c22c81cd0569040e8ef825b004e001c3bf8c2281fb483c05580fd035e2c140638e7481fb3f5c0cb91df04b603f419b80272cd651d207ec6e904bd030e9728085006601cc00181a32cee030c07e8d271a0a12a4081828f01c608ec11e8b391a62111c19782d107165032081cd05201e4a3a07ec0c32cee02140d1803301fa040603980031dee14dc20c8e63065e0e2c94c93ce81fb030cb3b808503464b940198073000602dc07e85e31ae503f60d1828d1bae12a46068f9901c608ec6be8c870b1a4ec2071c073000608c474c87070832398c13f40c3818659dc042803328aa068c063c0730006178a061d677010a068c7e38e7525522fb205dd20517dd02de055920e815312a411d823124d61c1a04cc0ed01750216439803301da02a40428d1501da5082042c0a901324b94019807306f63aac042857308320bbc05b94d118b102de2b980b729a2315205bc573004e3a5c80784ad290502a601980ed015202dca298d68816f02a404c8033016e02140398eab083215f4a688c6c810b01cc7f08eab092e0e5c001800701561ae406191cf089a01dc038852b0976088c7c081e3010a59e205bc03300e60264755841901524b9477b80b719060a340398fe11d56125c1cb8003000e02ac0618d7d239e08c403b8def24ce1bfc0e58f1e81871ae40398fe11d56125c003844108761d4c86895e4816f01cc75584191dee02dc146857d1cfe009c0398fe11d56125c20c8c9d27e6110411d87531d32129493e40b7815615f459840a9824a37cc019808125ca02a4ac4802726b62ed2054d5890156009c8078b22813356b4a7d803301520264972808121ae02dc50389d72a1e252205bc57d004e4d6c4da40a981324b9401980811b42562451581d11f82096c38e8c89004e)) (q (ReplayFast.packedGroup 6 0x1c0e7858904021df4a9541cf8c1e39fc1458d388133026c0b68d87039e3f5c0cb91df04b6026c9ae817f0066073c04d91df04b651ac0b68cb101324d6c739920f0506133c05c8f24839f00cc04d816d00ae068c6c381cf0ece15cc3078f59040201043be41cf8e12385c8188c1a82ff026c0b6817f28d6477c12d8d871f4644ac67890fd196105fe04d816d0066015c0d18d872a7a1d9c38486ed047a05fc70c8d39051a39ea0bfc5f102dd05b62e9803300ae010c04081cf006606bc019887300ae4b9411e808102fe55e204dc09b02d9073e2e78587099646241c49287078e1da429482de82db00cc02b93a71bdd026e0198057013605b46eb809b02da4f2a0d1d04119b105b636c80328137026c0408d8701360204a358fa302d9030602b8ee303f9020604080c08153518414790ad2909026e054809b150654f46c3816d9a723f1c70c409b815211bc04d803310e605b40d7817f07fa068c0e7416d806617240b681ae82ff1a8c1ae416d80660c3c439816d02fe015c0e880211a590746439891882ff56240bf416d8066015c26684e30fe502a623780330b920c342a385450152163410080411f264a6c0cb87ef05b207040e5816d1d0215cc3ae41cd861a0104006820128023e4c1598272815300cc43980a90399073e05694e5015e02b402b83fd14ce403c5149485167211945a141cd80ae59ea054c03310e611bc05481af80ae53ea0bfc30d02fd02a618685c90a8e15142b983fd0152068e9ad923c81530c342e485470a8a15cc054817f8ece4d6c3d88951240e276a054c0430b92015c26681e1231e105c105842d1f72052c23e409b88de026c0548db700661724186854d0a8a2a0c2c640a988de026c01985c9061a151c2a2858d1f26096c0bf8d631b7a45cc9a980a882ff4a6c1008033061a17242a38545086a1c7c40584690fde15a400982f10942583482f409b8066026c0bf81ce8137026c0198873280e348c0d194ba813700cc04d81cf1b9621cc1868d69039a02b490381af0a59073e2e4830d086a15342a281cf0006417c1bc883919a5073e2a684350b9257ec88f837919ba0c9c33b82c309220be431c95e8813700cc0bf8dcb006605fc04d80ad039a35a204dc03302fe21cc02b830d0a5a06bc903809b039b56242dc41af8036068e7ae84a5099a1a2c6e68f831b8d05fe18685c90a8e151402184350c623aac1b3875302fe0e0c2ab8cd30a2e129a0bfc37913a61c8a02acd371c0a38247038e010af201520b1c5790c81037639091e48067037401993d727f207a2088cdb3040e359206ec11101ba049e0768bfd01c703b4b3040dd88de049c01993d727f255a435d860f02fe03746858d39065214c40b180e31aa103760bf93d700664fe4093846f2ad21aec307822d103a03748c989f5065214c40718a2681bb17649eb803327f255a435d860f024e11bc088817f045a0ca442285311f2a483c06e8b8e82ff04440814163824e11bc9eb811100664fe4ab486bb0c1e0ca47ca8319161e03740a3c079241d04a64a1801f1801049e033811127ae11bc093822b025203b46b44129a7ae0444093803327f255a435d860f0252354c68e8bd90a6e56148c08b412326279a094d3d708de0444093822b2ad235a46cd881d250227d48c994a916a5049e237811100664f5c9fc95690d76183c69c8e131b6e4dbc07685370f6228448c994a916f904460888066824302749cd411180664f5c35d846f022259349fc95690c1e048419485d882434f5c01993f9135e00cc9eb86bb27f234e401993d70d7611bc08893f92ad2183c70994c9241e403c9d641118bb200cc9eb86bb08de4fe4ab4860f02420ca40884121a7ae0eec01986bb08de0484a5185e1060a4c449fc95690c1e40ec38690a90556049490790550459049625e829f06e904869eb81ad022300cc9eb93f92ad21aec30783090222005c35f920f26b634e2088d00f16f9043e8618dd68213413c4ae4103acc22ff2080d00f16dd03f61d48ecb0a6903a63208d3081bb4c4401f903b2152189c2a380d501c60aac14f80530ce20b0406e811d0cb61e82071d311207642a431385470556093402940dd883240ec8548ea3053e08d4852933d094a4f6205dc0212bad02e61079004816f4d6c90740998afe33aa035c4d11bea01ac08e40858b0e13446fa9287074e14a498f812f06f900ce0198067aa0a309a019c08500ce3e4c12d885f0a7e15cc100940125363af404c9569006603b40018007016e483c62980b901760374a5193110162049c134815101c20aac79581db026a070403b82b7131a033206ed29b032e217c2b982012ad203b400380dd1ad644646b740dd9d7a55a4076822b051e36e46de87b317f102ee75e885f0ae607c46df40b999a232fc66b855d191902de0338099006603b4a0c80ab01da11bcabe941e815355f45af4067813202140198067015203b4839920f2832211424440a98066019c042957108aa491c2b9809901da02a405c80b71efa315a05ccf7d18cd02de06e8c78815303b46e640678132021401980ed00ce11bca0c80ed015655a40d180a9233a41cc076828d0df22d7c5fc8939047608c438386ff0d863a048a982d50832108c6da88371b7502a6076941904561222033c0330156026404280ed248e0f0cab88573067e115424883451b9a11bc03394a30152) (q (ReplayFast.packedGroup 6 0x17c05b86a71f5e03ec0d1810f147d068e35381a2821f2b6c569889b15aa4f4c52d40fb81f6043c00e88b881f71a9c07d410f847616247d7801d12c222440848640816f017c13680570b12043c05b8a3b148228fc2988a49134a068a05bc589047602dc4d2817f040e3e549958ac114ae1b0c2119153112d05fe02b8adb157214c456940b780ae05fc10381ad06523e5405b8577157d05fe0bf889a834706b419480b7219105fe55c8ad3261e2b52087c26d0b12017c0bf810f134a0074a24410f8476043a0bfc589034626940bf8589134a00740b482071f2a3b420b4c05702d224e20d1c1a3021f007408788b88347007402b81a3040e25620d1cf9511224cf449c94f1128105fe00e817180ae22d41f188ba82d325642988960821f06b419480b70211040600f89be80bf017c28140fd8236245202fc10f00be005c183858904da569c7d78f350eee22a4080825b01f603f450a410f821e140a08dd5d70651043e026805f002e162413695a71f5e1ddc45480fb0202096ca8a80fdab4e08f407e9147003a066456a4101832649845cf81a881fb08f4448885081f706b419480b70c3e0422074c20701762b4a04cc24d22f901b600e8ac480bf140c02f80992a3616dc548806d0046030e00f888c817700744ac40b9803a234a04cc26d013216dc0d680b70b96162401190c9040e14c4194909d26d1026676f81ad016e02645318577050d02de2e5868704064ad42af8c4e8133081c2988589035a172caac8577003a0ca484e88de811f08d499e405f80be015c9ac80572aa22b140118c0680bf017c02683ed0b9e015c04780992472005c21b8ec308263b74260924f08f9026602f808f00ae02dc1b487ed0176026410180570fde3b8405c93548177015c606408f80ae023c05bca9500ae42ea047c08f06d2015c3f680b70d0e080c8e184e90173390c1ea40b78b9e015c04c8a59181e2fdcac5838f0e66395c18b8419096a105204cc5cf00ae56f4011908d1599023e02683690b9e0c3491c80171d8657d4252808f10b2012c006408f80ae2b2c6ce8dec80bf017c02b8bd100ae0c3479a89be80bf015c02f80231329017e1868f3500ae541a018c03300ae4f146bc80330132017c01880731d8a4f14056803300ae430c080846e80bf00c402f90610065017e019805700be35e4a09805f811e00cc02b8d2d013200c402f840e81370a2c815871c811f00cc018808f1d8a3f5c0cb91df04b6160410780990136483c05b91470dd208f405c93eb045216a41d480bb26b639a401084a5123a3d7445840b98aa6206a05bc0b70afe50f205bd35b2879026e02f8030811f0d4404c803100be483c010857726b6246202fc03300ae42c48698f23091e00fc23e87e70a2e144c047805f27cd00c6018809b006602a602b8d788137504c018c09906d200cc04d80af241e02b40188041040251ac08d8057032a1fbc12d82f105b20b8cb2981c11e5646641d483ef232e0f4c28680fb047618dc0618b768137026c018820128d6046c04c83690066015c186819508d24a6c12d81cd1e6a043c0cb86e9165239ca04dc033061a00c4100811b0132065412d81cd241e11a479a80c3051e08cca0487070286398c8838f2a8063046c04c83690066015c1fe8031015a02bc907809b01523ba46998b3925e22f42054c0a9041e477c7eb87ef04b6065c171834f075218dc3748b488153503c05b8707015251845a340b79cc6068a04dc099006600c4057920f023615fc056800700ae14dc731809b041e477c3f782e3069e0ea47bf9676813715fc29b8e630da20a2c02b809b070a4edc2578f7f020a0ea40a1809503da1bdc0b48b748137009c010941111ba2e244704031816e00cc02b8d2d00620aec05b803123be096c04c83691f46026c9078f3b281d026e018811b23be096c05b809906d23e8c019830d0676026c903943321e902de01882bb013215fc05b8031041e477c81d80990afe500401f80b901fa0252018c0990066015c018920f01d205c46998d351a5e3224a63417181d200cc04c811b039e00c490781d102fe0c3490394050a6e398c1b489b7034605c20e8c099023603a4018920f280a28a44738d4e839f02641b480330062483c2c6811b00ae05b40748d2d02ff50143b0873502fe068e9a28d4e82ff19046ae416d861a17247aa40e9813200c4907940526b500c60198057006234b4a14803180660264a02811b00ae00c40748df31d120a34738926316dd00c604c8033280a046c01880e98ece1abc186920704e607b47e381a2806300c404c940502363a2473880e9051a498c9d240e9972638e471986eb12fd00c60198099280a046c02b809b006203a401f9405061a1d843c2816d240e09bc13981ed02e2353c6a983ab1ee105c6a028d5b13d63fe4692416da80a403c514943316863ecc5a34031813600cc01f8099280a046c02b830d02da0404903826f2a1e09cc0f6933f0dde3a040b8823d1b5a254c0188a0882db026404d803302360c340bf81cf240e05b20e7c099280a046c0e7900f1721073ea21900f1f662e320bfd405061a05fc903827303da39240d1d599145505fe8078b9282db3dcc139411b91ca00ca04dc09906d200cc18685c90a8e15142c6820f2096477c791827301724b6479640998066015c04d816d02fe02640d1811b006601cc76280af241e) (ReplayFast.packedGroup 6 0x23c403c88dc81f700744c2405f80fa017a026c2eb01f6015c01584b90a66013409c81250d32007444341398b163e5400e830902e23d5c462404d8a6647fc1df91b703ea07fc02b802b115201242c5853120de013400e801b024a261c09c801d0a6623d403c88e08273167c284956f26260aac18281b7058a04b625d811c824b47fc1df91b703ea07fc024858b20de523c8549057060a5574155407fa1820184014807e81e715d429b87612af24e5c3c282370472107420d85990b361a84434407f8e2e007403f409b8976026a03fc07d0c0601fc2c58309127a25dc0798533103625cc7a8897480ff47fc1d491b703da049429b87612af21af43c28237047216642cd86a10b6616c44bf86810d063b449cb841d0836558c8af815d00fd04962ba80e38046238a04dc12f2355018602b80290136038c80f902908aa0ea409280610dca3e7486d41258e5603f48b081ad09fd038e04d802901c6007408dc915124204462bd832881c700a400e80e281d315dc19440e3816e25740d683290ae615ec9d889851fb6262205bc0b70652257205bc5750aee259204dc029003a01f448c89790b1646dc8ff81ed075225fc1ee857512fa19049d8897a805300a45579649005300a45658029042d02161c78da8807b450c24d917a805300a401e80e326be06ac042809b00ae00ac00180b70ed6463456b8329287e2af204dc057013502de0428073061206ac09c964d016e4b5c0d68add15b6226c56a836b2676474205bc085027259340d5918d016e0ca408d40e3805200f404280570056038c09680e919a223f442285c281c70214092805700560444ae1884501c64db2092c0852c9a00740b1411b84b64d6c87a920f047a02ac312408580ae00ac039830900fa028caaa808515022afc560857926b608f48078a6f0d5617e2042c057014600acb39405f803a250201ec057005206ac01e805f010a026e32e8ad2810b4d7c02b8309010a04e408d809b2092151c56b81ad108a42a4313948f241e087c82180390e32424c9a3883703420494225411b83564c6c09f8ad7035a0ca408d8fca82732be42988abc810b021404d9161035a2b5a04dc1ab26360ca456b4085810a004c7d8943f241e2114145889b15b6200456a4085810a026c0d683290b9647c407e409b95b60a244cb408583564c6a02fc03d00ae2b8c01e8a87007a00a402f807d0136215c51e80850f3e003ca238f95148902160d5807d016e096c09f8fbb046a021457b94c914e902163c58047010a006a04dc07d013615e409c879f001e2accabc41398af204e42bc85310f7a267a09cc45b1581043e44b85311149026e55f853115fd017e03e81ab150a043cad5805f016e096c04d8579027e3ef438e828b14f1026e57f95a1133900f602b8029035603a401e809b0cba02ea04dc6c7005203a401e809b003a0c2409c920f0e321b9c49f4139908a257204dc01d0135046e8548235043d026e49f8881103a257201ec717007a11ba035c58709a237d40238fc9023900f600e807d01361e7c00787710af200f442b81711f2a19044a1403d80fa026c3cf800f0ee206ac05b825b007a15e40f78ed705060a2c03588ee813701f404d8857023614c44a088770af20a2208dc9812896221204dc07d0b0e06ac05b825b0272046c2e3809b02de13446fa804720ee3bcc32f924d068105be0d588f128e6593a04dc09b02d715e44bc41398a62568443b411b9302192444240e9805203a409c86c7003a16040d5946f035a2eec08d41398d8e007409c816322c206b44ae41638356046c4ae4139835603f408d895f02c6258207ec0572b4e152480f902910464262074c05f035601f408780b704b656ac54280e9003a1f2c48340e9803a03a44c095a1110503a62bc81ef1dae0a2c479828910dd02de3f08194805300a463b405f821e011c3a582e6805311bc014805f016e4d62073c073000e44cc1cb8edb070d02de001800700ae588405b8a93000e015c00196212b7d02de039800b2c9a028c07e801d152e06b419485731dd5028e0398003000e161cafc92ef077e131471a961080bf00a4136800700be015c00196210aa9017e02b805f01d2002c03987eb035a5934073805f01462b7456a8adb06d6296a051c05f00e6593400580e70fd606b400e896312c2256c1b588d480bf57e48ff83ff06aa1312014c8cb016e017c014935900ae018409c816b1f2a10ac0514139827205ae0b78a368273015c18481390a92407c814851302d62a5c0d6916125ae208c1ec416b8272407c22a823b00ae018499e801d0e8e24542019037035a106441b891c827303f400e8a9726360ca2014c0b700be34b402b80291682430454c8f951525028e02b89111f2a245a014c07d00ae161c7d78a852bf2095ca1980a3021e05ac1738139218229ac54c8a3713222a844498a9b0246108c0cc87af00521b020b7c01d1161043eafc807d00ae161c80b854906ae407c2e58a3081f70074af140b780be16241368057016e46dc07d86a71f5e2a141ff83550bc20d0422a87d3254244e414181cd15662b8c99e82310e8e1bfc57684031d0205bc16a810f0846222a0e6d51f04764cf411887470dfe3a04a0e8717206e043c0d1c01d12e5043e0cc897a81f709b402f80fb148a015c5718f95157903ee136805f2a3e1c5c0118f9517f902de13680570b12))))) (q (q (q (ReplayFast.packedGroup 6 0x68e0d18af0827f12fc09f431d8866478c97643198a7e14ec3d342fd82fe1a32177c53d00e64222176caaf004a35e2175c28d04eb15fc13a42e7804236a2126c011049902960528a7685bf1a248eb42dd895a322a16bc14901190b567778a8d23750b4e00c855121ba0b0416142d19de2134a167c3811eca0cba161d1e923d60cba140c2812a19048601b801103ba048415542bf96121d5c57a41b38afa06ca15ec2b106c903a62e7839101d2165215dc4a929150ad61e181ad0a590ace2e38435235a417c78383911eca0fc494283a32c26334c29485ef08fa189c1b242b18a46124426c8cd2855f00648d642ad8002000c75c42a9a08a411c1d242a3808a5492150c21f093e4ecc6f9429d92fe15d44bc4291851623da144c89500422aa2143c5bd07ae0fea0fec1fd1139037e02280df03e109b61368c7a850b00541228b9f0311047e176811f022a1a3c48142818a46142c28741f1839207c40e2427f893218d213ace890ece39c43578faa84e704ac01c82dd0f2109be00a824903be062a136c2af1da909a66b9802515550986155829f04bf05243fe42579ac601f46b54251871e30aa126c1dd030d01ae150806a8487172c2c4829d0d1219843344241802e10f493a4239a65a44048a54237848634b2116c58729a508ae00b80ab025649dc11480bfa61602fa114c037073652820b8c4e90cf650e205fc171017e450a10fc21f1bad089e2f094df20f20c1210fc57b1be5085ea5185e107760c1210acae3042700946f042078a2e04320fec021158d07d673187451dfe44048fa41f3a42218ea0f8c1d305360aaa0f7c5512115030600980c083d7004c48241e98b9a21520f2c0571045078e02b92c083c3153c55141d18a5619920e7c523108d07360089444835b57e43e241ab80ae58820d4c02727dd068601f90c68333093c2b5417f80ae3bd20b8c00f26e500c6018802882df10bc1b3402b80ae00aa0b4c167005100ce019802882c716140a3415da0ce01d20adc521079d051e18685c91e9d04fe1e28754827310d44a2412d80ae2b2a092c525074d046e00e898082231dbc44e410f8a22055207ecf0f24d103ce1d4833881e3432456b40e9885e132c8e585150655026651e8a9c80530264998802881cf0c1c38c40e38c4e17242f796550ced034618585830a8902de29c853f106102965728aff28ae2afa04dc021111502660128028809b00ec9f8402988de00a40268aca80bf017c49b408f9f3637e203fc54d086a3aaa030c0e714fd017e4a589530ea222da026c029042d00d60e5964e805300d40148aae806b5924014c03528a601340148376809b00d40149453097100d602b8029009a00d4047805f00c201fc0158f950a620ddc04d8a9f152e4c0c51b8aa1207a06b431786270b8a523c854899120ae02642ce409b811e3e5402b802b0612026c0d6857b0c5e02942a38ec9148e3cd44ce409b811e3e5402b802b15b228fca84919527e204b4448920f04b600043689397046a0a3c06892f680ff017c047807f01362a4c7608a96813702dc04d872b1215026e0d6808f157e458404d40b795721cac56c407f95862a943958b0280c300d4047807f00c2044454b8ad92a12483c03c8a5a80ff01840888a9715722b643cc858511224ec411e8ada80c32b7c980832880bf023c184805f00c23e541bb857500fe2a5c51b862f1322294c38c814680ff15d42c7808f014a151c03f90a90b8a189c63192b720861cf419f9093266a0d140cb81a1046a394493c859c80ff023c2ba81ad15ba1d7c3c1807f14b502962988f9500ae00ac187830902fe29243178f35133d018602f8061011f015c1038ad280c3163c03085750136151c05291610c4e318c55c904308aa1cf487d9335011e1d1a052c1ad1572569c8078a3e813703f49c5810e80c32b0c56f80fd22c206b202fc0e915ad00d603e8035114601f485e403580be00d454e830f00ae0c242c5806115d622742998ae9291e04947ab8a5d1482539c559844f0fbe03c2030c58b06123e542988afd0a662bec0928f57149100d654e805715c647fc1df83b5075246dc05281ed0092015c015853106ee14cc03080e3016e00d45788a5f0dae01e4182809b14e500d62ba80f3069a066429b815d02b61adc01a40e39f2a290c41a80f2816f20b4079889e80c32bcc41d80f280bf017c03e8af680bf015c57188a1157a01f402b95f900be1524ad38357203e4b8c22a8493258245843058605032645b40cb8a370c022a8202fca852646017c54d813f22c9017eafc8a850b1601248db91ff03fe07d41df8afd0a662bec2f093b11f7e415c18292c9263e12ec278905d055606a49b88193019a096c559914703322bb2026c02900c2013402f80b702360074071412d8b0a080c8ca92b504b60bf2071c0570056038c09682070af63e5431780232bc60e34436412d80ae0c240b4891512be25642a395090b0a4654764920f0ace096c1a0845525ed046e014804d00be02dc00e858f01c651bc10381ad076214c47ce802308aa318c46f40b780c20baa03fc4632921017e026802900be007408d897f0222257ca84858504064ad49f582f525d5017e00e80b6809b1c5c03f807d00c200a4026805f123600748ff83bf236e07d40ff80490a62015c015906f00fa260409c85bf0a1255bc155830502660a54096413980fa) (ReplayFast.packedGroup 6 0x29e0ad8407084e02ac8a2822303be09cc053852b0a4a1a64269415b81ce04ac01c800f0156056c13e85290a5e45c48d584d1073d09f60ad80e7084e04ac01c800f015645bc8d584eb0892093c73c917b04fa3b520adc0e7025600e400780ab0992045c28d8cfb02b502fe0078039025602fc1cd807107f2437a1b5c36b0461102629484f322dd101e213812b0072003c05580330d3a4b4c0ec8ffa8803450c948917a844704ac01c800f00e2088c8a243fb80720fec13943ff88aa0e021fdc2f905e2003c13781dd049201cc9bd43f79de258d21f9c38f054d0fbe0178ece80f301e42d342bf80f20afa1f6c0791341037603c80dc87cf01e498c423980f208e20f7c07903dd0f8e03c936087c301e49ad43df80f2396a1eec0791f890f6603c939887ab01e49c943d180f2440a1e7c07921350f2603c9032878f01e487743c580f2393a1e0c0791f590ef603c86ca866b01e419a43bb80f2188a1dbc07921290ed603c8ecc875f01e480343ab80f245721d3c079296d0e5e03c90e6871b01e48b1438980f21e321c3c07921e90e1603c8e96870701e4734438180f2402a1bfc0790e390df603c8e8886f701e43b0437780f239da1b6c07906d90dbe03c836e836301e40d8437580f239ca0dac07903690dc603c947e86d701e473e436780f21d9a1afc0791ec5056603c815886bb0054328435b843e40da087c11d021e0452170c00905c20b8c0464359833e06ec84b415fa49a0434946851902be0f62088c31f20ae03d498a40c386b60444014854f15f24bd43848337008a030c53043378052153c57c855100e614f429c800d02f6060419b81932a22071a126c0290a9e2be45718359049a0d6e014855115790d6603c80290a9e2be42a585510a6e1ca40fc93e5156d07e620f90f7268607e204dd2a70135078e916901103c50d5e8c18efb06810d460d3866286874d9492083d90a463cc4916433ba8b2443c378433980f2391a19bc07900ae2ab45328aa685f7476c23f82aa854f01e479742a180f21d7a14ec079225d0a5e03c875c84f3108413bd39704590936b13822c846f1d143949422845b01e429b421f80f21d8a104c7f1030907e603c8899156e4e1c564412da66204b20fac19d04ed05ae01c87788133015c8b3803280db0084036402f84f209f40c4402d805a00bc3fc4079813201e4078c01d271102662b98099021205ac078832905e601242b282011e26454417d416b8ae603c404c816b03ab04fc0ea829682d701e4010816b003a4c920b5c09901e215cc92382a0827f01241018e3d01fa44d490982a6813301e4010813f01e201e42b9816b01323cf20b5c0f100fa02040b58aca827f03c403c8573027e07d49d78099a48e007404c41f581e204fc03c807d0102007454a40f180f203c4307816b26361b1401082368393083484b95cc82c300442a78fff1da60932078c16103ea072403c857310be007407841c98ae64fc410192d3243e5004ae6823d0556075c0e1416b803a01e20b0c0792a7a3e8c09f821f04120074980413f804201e603c816081fb04248f982030392486c0fc4079827e05ac02480790ae600cc969822d23e6080c14b91350a4a0f1490d80fc827f15cc0b58079045a04fc14bc04903d647cc101913524360a5c90994af2b8e1a52116c0790539058603c864512b901e60b5857300f204260b0802880f305ac08494a5045a01e44b4422d82d60424024822d264e24fa17dd187076e1e9203cc16b02120bec49f80ed00d624b4477807911b50ca6969823d23690bee96991ef05f63ccc8da42fb8616012400c800d0aa21faca52819d0d52575461480b0852f01240fcc1f90b59038e32c86570c9e038a149c01b08dd086e11e92248213086c0b593f1021109de92f8184843705ac10d8277033a4ad4084427782d6086c90f857325a608f413b81c303ae0424ae682aa84ef05ac1018108847b0a5cb12421b82d607d6014857302c3058401841eba8d600a20b5d5d903d605ac03e894f004a22820f5d5d9010205ae0b5891883b7009444f41138aa2044a0eac3c5008e131c93741b381a6455c13b8eee834f3f4c83a8eee82bb06cc25481f482274b1c7774107804a2b82071d1350eaa161c331921321c902de0098057006e3c0410b81eb088602c200dc167066e00cc9e280571af205a494d81971f26096c0b0858b02ce00cc2b287ed00ae4c4410093c5003602dc08380e1015e044ca0080330b9a015c21a80e3223e4fac30582fb1f49006e0b493c5020e059c01980572536065c7c9825b02c215943f6931104020384791801b02ba451c11e90a082bb00cc21c86b11eba035430593eb09420bec915410782ce4f14019805702d24a6c0cb8f9304b623e408381138526451a083c033040223e4a0085650fda3e4c02081072c5e4fac0ed911703823ad40d38ea2820f4a6c02085cd0402027410d822103aa466404880af0226052c083841508d60572071c4350a9a038c0018328866f059c018415793f227cc0ab8874865726c44d442dd89520b72194c54d086a417c7838f2307e241441b2960b1c1d0c9602b868d012a0524058417d82fa4b1a191c2e126c5069e2e287f10d3d030670784710181069600881a70a9e0774126818b034a1fea15ed1ad20be10d443280af07360af4783432188763fc2047c08f15a10c7601d80110639)) (q (ReplayFast.packedGroup 6 0x15442b280f3004a2af2079c5650a96041c09080f3004a2bb2090c107294a153c02b856500e6059c6418acb00ae51b402b8049061600744a98957051e0ddc2ee41078aca152c090810715c200744b34107820e048402485650a9e152c2c581a3289a1c240948337159104a6090854b0a9e159408381a3083e007413b894c820f15942a78129024205642b2854b020d04862b2854f02420cc4095802503f904ae0ac8129804a2be2090c5650a9e53cc024854f0aa201cc0908de112d2572c1a68fd907a10486024858b046e08b2079c0730a760d1c11683970e5a44c41c5841901e60e9208bc4ab0719041625583de82034ef407fc159274d03e66bb89ef1ac235cc1a583f281d3015c23d40e792c20f6444240e586f607b472681b081ab096c1c340c1927612dc0948079074e2c4a05fc0bf003e252c4a9894d074e255205fd4ad137e0fcc5fb409d802a1ed203fc5cb04ca0b7a034c389054e4eacaa78dde80bf00744b0892712b2235403488c50846017a034c3a708c609747e788bc80c70bc417192a480c300fc10582d680bf0eac0728380807b14ac29783e907d6437c2254039a526061a009c0130e4e0ab42c3806101d100be90e856c802706bc03f802f086a015c009832d092201a2009c07f00e200f431e854d086a015c01c801307360af47838ee30182018a01cc03d00721d442e98057061e4f14866828d177a015c1fe809d00be21e411d8e84813b4f4411d8e85020101fe038802f007200f4a1a85c90a9a10d43a8805713ba3e3419384a50a164f14018802900fe03545178deb2c7202440f6820f08de3e9c04e8b391a56349c48986eb1a5d027614681b5077a1bca03fc02f086a1534193849113ba142c038803d0c7a136404e84ef1ca901c601794350a9a10d40b7871b00e227747c683271d5a142c2379639274205a2038c147005e015c1bc884f0922129c238806380d200c2017c5c90a9a10d46699053005e00f488f80af086a15342e4905300c6334c31e84ed09b2144426e82b106e6015c034834f0051018e01e863d0a9a172401c830727fd00e601e863d0b92153421a816307b6018c26e911f19a6414c057801b08de372401c948d0bde15a48964063817e058c038803d0c7a17242a6843500fe018c29085250a16213c00d846f1b920e8c59f912c80ff00f431e849100fe202a031c07100c502fe03884351f1a00c201cc07f00e200f431e85c90a9a015c8b689b7000602fc01c8cd2817f00f431e880b00e226dc001905f07e2015c248836480ff01c42e4854d086a015c0578a2f0e3646b4afd84130a1611f429784910da901c62a68071015e0c1c76482af052501c601e863d03d210d482880711c1e3954238813900fd01c601e863d03d24144405805700e211c4ab6809d807a18f42a6843500ae27748d8953080ff00f431e880b00fe43544ee407fa38213e431f4071807a18f40f4854d00ae447c669800300730af401c406380ae11f201ec063278a00f2034c3f12c120d92031c063025a01a402b8071004a4f3a038c09d071601c40cb8063025a153402b802900fe00648ab82b30396076401292af1a59027603184351f1a00a2038c06300e201fe0968057207e00946f6407180c604b4034843521a650d42e4854d0ea2015c2c783d700e201fc64580292c1200647c6832d04f60acc7ff83f109fa058495f836505ea17d429184911ff6053c9bb81730caa375c1d987d50fd203e43fb407f80e2015c031812d086a434ca1a854d0ea20c1c7cd873b0d5e00a4b048019065a09ec15984fd004a05840e682f51ff6072c8138d2c80e3018c2a6843500ae0c1c0148eeb2c123e3419687c92ad901a621a859500fe0e42031c72700c6004c82f838b086a15347838069060e0734038903f0f6a015c3a885c921a60fc404e836509224ddc25294350416148c1e9809502864f1421a90d300ae320c02b80a9279e0dbc39b86cf0f260412053c6e10fa21f5c07f87d8813b15340098f07034a0d9413d92110ce217d4123812080e34c440b04069886a153403180131e0e417c1f88057060e00c477580d50f920d92031c43521a650d42e4854d00ae0acc00195fb0826421c26080631e2e58e49d040638a9a015c15980032bf61304393843521a6421ca1a832700c63c249d0403d80ae37ca01cc0af291a1032017c379028d003e2138033025600e400780ab014e00f408b814900d20774122917b05de00ba034c03d0f22003c055812b014e00e408b8149080e0e6414c822b084e45148268eb708120aac1228400807b199c053840701ce00f429084c90a2214343fe8071228a3b9c137806880e300f428887fd0a1a1324053840703be01a60d082a4807b02ac095800f007a14a4275916e807b01a48a280a700e202740738667084e134c182803d048a0a7c12f81dc80d3029c038809d01ce199c213800f09da3b9c03484d304de479c130407181ce199c0958039001e01c427680bf073d039e05580a7084e04ac01c800f0a5614bc114809f00e20fa48b780e7089245ec76c8e7881cf04ac007875b014e00e4055824503ba05243648092814f101c213812b0072003c055815b014e1d6c03881df04e6039c27685250726134a073c00f007204ac0538071080e02ac0ad875b03be09cc27680e70d320e7a053c667014e056c055840707f613b41fa80e7073d) (q (ReplayFast.packedGroup 6 0x28c06585cb035e16740a781a3117e006c1fe8129026600cc05181a30196172c05780a902be25ea065c1a300362574063897e814704a400d83fd0066028c06541438172068c4b7412982fe53840094123a9ae0a548da40b980360ff400187b5006502a6a7780128037050c009801b004e02a2057c0730006574a056c235070d02a6054805719be02b40948198815b015c00980ad046a428c05780570026001c9f8846f0366048c6f88df3190616d46f640ad815a11bc0d9805700260e1c12e93b8815b015c85180128037050c02b93c5003634b40a180ad278a015c5b780b9028602bc1dd920e8037001c9f8801a839b0f8c00941b380061ed4039800b000e4fc496987eb028e061c0c591e700620bc412582b70382071c0c6853f23ae17f430c91a6819701f406541af8e7a1a120a7c443049203aa099c0332452066c0ce809906a6052400187b50016485c09f8f0f016204cc0a781af0b1a089ca6f86c50b42074492291af05a616ac0d98118835f01cc8ac80ca835b01cc12780cd0bea17cc16485c70cf106ae07a84950681050e0d18968826748a40ce8143026506a611a80d4834b05cc0c988330321068e00f8012833302bc02b8c82817302e4054817f804e004a0b7c95d12322114477416992c623d44998845123d059610882190336455a0b1c01d11d9056e96985890435048e2c480730006001c0c581890442067410d40e991d20f9c49440b7875e00ca015ca9307c229ba009d3cd181a004c5f6802b17f900c696994688027048c613801318362fb40ad80b70062000c5ec8c3700661ed40f78c2f175a4fcc03c8c351ffe4f34606922911b6066c14f878901320d4c1aa806102c206841e6832127d9018604c8353029248a405582d3246a03a408c8061269e1fba05bc0b702b700c4009815b02c62f9c5e68be917ea233c3b6928117de1b1400e8a5482c7058c6138033006205a20adcbed02b600c40098bd328a6308a0adc03317da00c40ad816482d32f640ae8c3882cb30245e8815d1829056e019803100e6000c0ad8bd505d630b20adc07300064644a0840b797da172c10e800b00e64b5c01992290336067404c8031029e4ba400187b500fe309c1a9815b032a538c30c8211248a02dc0558b1d186a057e0b2837c816f001c05b85de82b7172c914819b033a0264018814f25d2167400187b500fe0d4c0a4800b00e64b5c003818d02b602c4ae48249246a0b548e687a502be198a0adc25b0062053c0558b1d075630d20a7d2290336067404c83530292002c03992d7027e056c0a780b1053e05a4b1786090ce2198a0b4c5cb032a084417486630c3a19bc39e41659ce21d0c7fe825b206e1154a7141638026306a0add2290b964c4410b8efd0cde11040f0414f8b9616741258052827f06648aa92d080634f34606803100061ed40098073000e015c04c922906aa0fbc099874b0a4e07fc3ed952b03823c140758419184e0e1416e8c23076e2ed2075c073000603ac1974133a452015c05881330fb60a5477e4133a452015c058813f029206741f280730006053c29081d124a604348d7811902660b0a0a7c1492452067404c835306aa01cc0018305029a04640a781d703b20b0a0a7c0730006001c0c581c110423d9c0ff8160829b146c103414981320d4c1aa807300063bc419d413f833a4b4c0398003000e08040388efd03ee01840ec961e80e3075c3a7403187ca0a4a009c031027e004c1fe807118722fb4a329471029e30d2009c21d0066000c3da8c2f002630dc01895f901321f749149235068a0d5446d819720ae0f1c00e8c3514c206641e184e10161050e8f781d729ad04fe01880a30439004e09f814300ae00c423780af00e201cc00983fd000605240ad8225075e51441bb814c82b7504c5f24149827e050c237815b027e00c423780af00e201cc00983fd02922f845ee94851742053e1478376828701cc0059537006600c40a1814e82b700c40a48bcc829f2f640a4d2d323de051e0eb94688287050c5f640cb80e6000c00395f901320ad40d68f032ad63efc92283bf2c563e8421d853f01964fea0a1d453187104fe05c812380ae087205cc167006500c65fe965b278a00c403d8003000e007476880ed027206ac05c4031a78a03dc001803114ae2fdc1e18057021a0cfc0198ec709221ed462e4031a78a03dc0398003000e03b409c81ab1812296424680ad0102303c09f8c1300621ed41d78bd10b161e9c8c394a5288226fc3488c1502460d84a56867f0fc904fe0768007000604e40d58c0f181201cc2e6916d29922f4209ccbe900ae2f92094c07300060eba05ed013017904960e580e50329041e00f8c2481a7041ca5280f306521aa417c82f30616162c77587a70092049409480b91e9a01f497791b7077e55540fa962301a6078c294920d094a007401188d717f60e12083c10700ae02e2083c0490b1604fc07987a7024a59cc03d810702fe572c095c07b003a008c63b830311c621b4464816511ad041e024858b020d04a696980f30092162c0cf812b027e0aa409490bf041244e2095c58b0ac6067c96980490652038c90e80fd055215b2094c19f0ada486c90e9224824b48249009487017301ec01281a9017104860129670820f230426b83a5233613b409240f3820e03cc2b2855102422adc02b824c824303cc2a89672820f) (ReplayFast.packedGroup 6 0x2962094c169002a14fc29d95d502520bdc2939223026607fc16c84c282d71544418412d804604b20b4c1eb052500be2a5802f243a21748cf416586ce1c24118826882bf4b4c2b2820100e207d40fb414f924e358c1af8b4e82930c1c00c800c80d70a3c1f6401b80d6006a001c0031e41051e001816a8287000c1ae4141800631fa087c003021d047e001811e8267000c13641318006416a094c0030509049e00182808247000c8b7411d8006204a08ac0032a1904460018edc8213000cae540fd800631ea07bc0031da903d6001927a81e7000c3c540ed80064222075c0030d19038e001852c81bf000c75740d980063d1a06bc0031e49033e00180ce81a7000c20940d180061052064c003082d02ce00181148153000c064400d8006003203dc0030239012600185c9085a17d42498412803702cc024801b00c202a407180d08037035c2c580d90036217c999401b8b16042403d801b01a503662c580d710be085206bc0b30b16042402b924701b2034c57140b38006162c084804901e6048c37e82f9033a02cc97791b72b96064c50f934f20b6096c14183751b2102ce2c5810901e61bf410980b2819b05d40eb92d5055500be0ce802e80d721cc085800307fa00cc024858b248e572c454801900d603dc0698abd045a52a4522406b80060ff401988a90032287c06680df00d6035c06c40df800622a400c858b248e034c53740d98006287c02495cb236e162c977812305f207d49a781b720b5035e00188a9003246dc0f680490b164bbc1d495cb27e2059c1b480f302f6048c0c9825b04c6527c66a825707562d8a066c00307fa00cc02495cb236e162c977934f143e0d9c13b870908420334091890920b6067492f9223050606dc0c2825b0a9e08cc5a840cd80060124ae5858b248e034c51a40cb883e0f42063c0030f3d03061c787291cc647ec199836c8173000c50f40b38aca07f2058c07103e1006e02b801a815f06ac76740ab83a6051a03fc2f300fd02a62c181d48147161406f408d85e2090a039d225021101c6022807080c70bcc03140618b0a03f202ac52f039d00ae02b80548037011c10240138006397a005c0031e01001e001803f1e01000e039801b07fa00cc0018129015e028c03087ef05e2001c8db802b0fba42bc06b818a800f004c015801b07fa00cc005813f0156050c054808d074e001c0588c8b07c234f2058c00b011a02c4003c01b0026118c01583fd006604a4057819d013203d405180610fde065416c80070382069406680ea8163050c054801b00260e9c01583fd006604a4005813f015602c44228c9c8163050c054801b00260e9c01583fd006604a409f80b3076e52ca046c01b0252002c05580a3011a02c40d181688163006c1fe8033015602bc0ce800702b600ac05181290036031c1db8ca8811b028c70b400b8026008c06080a300263294015801b07fa00cc0098129014601843f782f100e6000c0ca82d905c6052405881190586030409880af033a02e41ab81430152002c23183a701962be411a808d019b10641c040c1805604a405180610fde0bc40398003032a0b64171814900360ff40588119058604c4019800724960c92015c0a90172006c051812900c2065412d800b07fa00cc057819d06ae1fbc17881e30a52495401580ad011b57a42f987a30cf100ae09480a300c21fbc0ca801b07fa00cc03980b903c614bc05782e3000e00ac0469235033a06ac92a80030222062c03280cd0181035e0ca825b024d00ae030819504b602a4056812900c201cc00d83fd0066028c05c81e30a5e035c1a180af033a495429487ef05e20d5c01585f32aaa19e2015c01b07fa04a40308013014602e40f1852f01ae0d0c8db80ed0152030405580230055035e094801b07fa00cc057819d014602e40f181ab24aa01843f7819b00fa0f9406c813324863b8406b80ab0183028c00d83fd028602a407680c08267006c1fe80330252028c03087ef032a0b94057819d01720d5caf48fe881b30f94094807d00360ff401980a30172078c29780af196a49041d4819d0356495429480610fde065416c82e304b60d5c05480ed000608d40d2822f01b21c1c7318133035a1dac0588849023205043a4838b259e1222099c01b07fa00cc09483e500fa02bc0ce80a30172078c0d580610fde0bc40ca82e504aa02ac06b85811fd1049e11a8387015101860308111802608d405483e30146509400940cb839a02a2030c01b07fa00cc0578061031a488c03980030316072c0f680cb0672036600d80ed1a39032e039800300360ff4019818b025202bc0c68061244606748d292a50292004c77e82e9215e032c05881191ec20cbc20c809901ea087c3df8402819704a400d83fd0066263c3ee814900e604fc98680cb0a420d42030c01b07fa00cc09480af033a01cc001818b234a0bc40eb81df058a036404c835301ea018405880cd08324c2c0a6811102520f3439741118252006c1fe803302ca0ffca6e406182520524051801b07fa00cc0308119029a055206cc07300360ff4019800303160b141638129015e067405c80a306ae050c05480ed03c649540d585f3019a0302051c01b0146049a06bc1290152006c07683fd0026136c629868b04b2168c3e687f501ae036474840a380360ff40198129022202bc0cd819d013204cc2f0835325d2)))) (q (q (ReplayFast.packedGroup 6 0x26e56e8ad5155628fc03c8ad2811f2b8c57c808f146a29ec539807914d9023e1be874307ce3f648a5408d8f6a017c00e89692cde23ba042c08d28fa02340428a890136023c5b883b71659023e08d808f1305026e1f38c6e811f01e44b8408d95f22b945808ab115de01e4523408586fa1d0c4bc801d014901b60368071805e01340b4800902b6067492f818880db01343f580490082229c198837d004a1d0c57c809b03f901ae017804d02d24b4c2c28203232a01ac0c587f1038501ae101940102d24b4c0eb8126809300bc18680d9011900be017805700924a6c085404980da05a400c8049033e01c4000802f00ae0044020801b03820a0c0ca825b045a0dd407c934d0042053c49180c110e90126038806b009101c6042816925a60332035c08502d24b4c0bc824b2cc50126047802f0b9205a40428011009a0d640c2806b01ea00c4178804900e20384046404982d200bc2e48085011e0d6403580f500620134024818500ae00049f8801900220104969801b040206fc0c680df01460c145178673023a0b2a051c11508e24162035c08502d200bc000808f0b92056c02b95e91e6e3ad403581c0811f00bc2e48169000202140ad8005009a4b4c0b680731ea203d40be81c505b6542c79b408d80ae042a042d40100db00bc02b806b8402042a017c06b005e05a400c801f17f901ae0178169003224fa034c95d045a1ca4034887d12ce47ec1ec954e80d310847f28388805f01a401781690022006c035896907aa253a035c95d07b22202034c00102d200440788201032206540ba815f03820b64070402f80024fc40b480190022013402092d300d2067c84b802f25364b548fc815b055601cc0dd82c1021e01ac181812b003e28ca035c8b5003a28ea034c1690032010400d8b7d00d201ac9d48b5c80d7010400d816900222df4034816716da08b44d6872901820e3c8f288fe80d305a400c804116c205a4008804107b226b2017c02f03e9013e01088bc809b013c2b28169009a102c2a893f10a96006c030c3430a5e015c0f1404f8aca05a429e804d001a102c2a8801b00da14e40c081c7002201040188295011a13fa026c04d009e1594999801b0aca021401d81690aa2080c0de8045024209440b4854b0aa20184252836f0e66395c1898023004a52b2030c25102d2154402085650a96153c29d806101464e74068841909ea0c5c95687250e6a0f3c7cd808f1af63214503806b16e10186128853b019201a4010806080d3094403440a38a76115422980d1004a37849d58ea4809f05a402681b903fe06f41018045007615942a8804125a6006c027806d011b0234b3940a1833a497c0c1408d80ae0944011801d0606235c40a88c880db015c2b280c2809f322c2a8854f00ae113c1d0854b01424d941a1813b0a4a054c26a80a700da21ec45c896112721094027406d80ae0074126404d8082011429c816925a650040c881770386013402b823d0aca093401d8551003a04ac49f404d8a7205a49699401032a06440bb81c3047a0a0c12d803b0aa20104022854b0a9e1594026806d05ce0944046870704660074144408d8e5200748f28aec80db01b445a89230756250a036c25100c223ac43c895707da22da030c39703b5013600d895d00361594036404182d200540308041033a060c02681b9280101360b48015009901060b4801500820136084812d021501060b48015009a006c09680410119025e02b8140811b021402b84ff049901360228061009a05a400a80d4810b01b44ae4061803605a40208015049204b411a922304b60e1c129404d808205a400a92d3003600ec0ec8109025a3fec09a8061046a091415581ff03820a0c0b2404182d20054969801b008200ec02681d90632003c084812d1ff604d40308235048a03140ad82ab03fe07040948283010a0344b1880d2810b0dac0a2406182d2076421981830a7245d477e404182d200540968169002a03f402280410a9e3ffc0308526808305a407e80450082149c354806183fe02c42a08f528083025c02080fd011a05a40228109002a158429c824d0266075c04282030146018487982f30d2a38c42929438810b05a42a892d30142006c1eb80bf004a021205fc3ad017e4882046c169011a1544067408d82d2011408492d300360bdc29386a92c5e07fc14d808d0162047c29f831a819f05a402281090ac2005496985390a7604cc0eb962f22f209fc067413382d2060c0ce931281fb05a4020801502660be418f80fc826705a40208097002a04cc0eb8eb71dde042c057814081ab0bdc099404182d20054096804101a904b619e80d881ab05a404b824502b64b4c12482ab03fe04b4084801b01aa0514151817325a903560b492d3048a092415581ff046a05fc0e0817301aa063a020c169049201040bd417f85060daa0a2d221070631ac0a28c7082f705a411a922302d7096c1c38c76825b05a496982450492049e09382aa825300c40b4409782d2005418680d92816025a093c1690b0a072206fc3a101420d841434097861a05a406f8045002a1ed409480970b0a080c8ca8fe903921ffc1808859024e184c8e3409782d2005418680d901be0114094812c810b0e84502894f010a025c3dd412d80ae05ac0968a05010a0db4aa08dec825b015c0968a0707622652096c05702d604b40428c0f08a2) (ReplayFast.packedGroup 6 0x83c0b893d502ea134c00684eb0a86012201ec02f001e00fc00d82b9058a02cc0a582c7009a022c0c8817501c6002c00683d327aa150c01e8048809b00bc007803f00360b1c008804d03da06440488175246a002c006852b0a5e4f542a1844b00930784052404181aa00bc0d886f51fb244c201bc1ed0081006e00480111f1e079a008c02f002a003c00880b901da00dc07582ef0f6a15042a193d50036062c7a481df0416018c0e49311014e025404f93c107a6148c31c844b0bea029200dc01101d64f5407685410f6a0bbc01b80b9002a003c0d281870036017c12d818d00ca3bf405380630392027c04a93c100924d5a032c23500220b0403b838b00420e5c1c3892a80bf004407593d5032a082c0b080a480370694008801b006e57ac0ca803b058201bc04180b280370bbc00881a5030e3e3c01b80b9031a006c02f8e6d0342027c77e82c100ee137c03d405f85de004407681a5030e00dc02f82c100de1f3c059405f81da150400880eb01723bf405380630392027c02f80d6802b067400a801105de574a02cc1cb01aa039484b4015833a41ec00a404d8396010619c80d4805700bc195804d06290056004802f05fe0be40f3819d1fae0bcc00780150322064c04b925f03ea07b400091770a7214ec2a781e3248e14bc920808b00c200bc06a83c5050601042ff813101f1005600482ff05f2079c0fa93d50a9e0292007c01500fe003c2a78eb7049e3ffc0b0826f01ee01ac0328109014e042a007c0d500fe003c0158059002a0a5c1be8e570e86026c17e83e1210a50aa04dc02b01fe4f5203fc02b00b2027400a809b045a01fc9ea80a1004e05644e580c1183d02869ea82971cae038c01281f915f101fe06a822d013600541f0806101e6589c64e4061845a589c073801f13960f6460f405980c200ac04e807f01362fb401393d5045a0164b138d8a8137002400a854f049e3ffc038407f802a31dc17e94fa80c300540718c7680b30a5c72b805907b227d202cc02f27aa359c8fd8156808300bc6c8402b801200bc00a80a927aa018404b8109013a02bc02c8141008208d412480e30d8a00ec7c78191032a0aac0cb825b04ca00ac1ec838713e501662a78058808300bc05493d5002a018404b80af013a050411a8249008205ac930404181aa00bc04b80af028208d415580412c5e01fc0ca81ed078a31dc1468a8b15d50106050820d0081025e17f809a80c302a49ea8109013a005417e806b00c2497c18f809680c300bc06a80ab001e005406380fb03c601842978ff518ee3c3c15583dd07c23b8464a40fb805e02bc00a810900d6050411a800f015603ec77e816b032503ee01780d504ca01fc0ca81ed078a31dc07cc3e1192901ae00a8eb7049e3ffc03540a9805e4ef202cc009002a3adc12780a900b201c207ac3e101a903c67ff87fa81c3056406940d987aa036206fc34927a9036613c93d481ab0024ad640d384ee4f52068c42106e209dc1a393d4819f02641a992450c360652066d229033a066c00c87db003657ac93f40c9829a018c0aa40c381320d4c1aa956b297201b2021c37d0e86010c1e1851f068a0a9c1c58e9b2ae102fe9e18924817700bc019801901c502c618587c28157005417c8249026a03da053c02f006603b401d82e10329029601781008053083401440a3a0d206d2050c02f006600543da81e300c214a492a80f30221026e017800900660be40f380a0811f00bc01985251eca19f2046c5510012111c0a14085805e02641a980330aa209040394017805e02641a980330aa2090491480172622528c10b8efd261604dc0914073802e0c14985812f024501c686e80f680db4c2c2538f8c80b7004c91480992ca2154412081090d52005c03681a500b6048c772807480b7031402d8f8c80db005c777806b80b203da014d1df00523bf49bc82aa80bf14341e94057803e04e2028c1cb036101361a4834710fd012609e82c523b101162a88019075d00ee0fd820b055500e65b0838f135900c6437801f136900be9e2805727a9006e3f88270801305a401c801b001201c4a13401b807200bc0268169006202ac7bb400982d200bc01c8fff25a601240eb82ab00120034022803b0f6a01ac00d810b00ae0d5c03081a514d217cc20c8051184e236c1be8743080a0b7442d405180be087c028405f80ae566a028c405218a0b741b1404982d200bc01c8fff00760134969818b046a092c15581ff008305ac0ca4039807200ee017812c8073012400d806d010a00ec01c8a8b02c602ec024806b095e0e0c1d88a88807300ec042806d00d6006c01c958301f60074b3788f6807300ec042801b0072014400d803b05ba00e4042806b1b3a046a004c54100121f6c039403b805e01140068309021500e60428049005e05a43da804d0082006c16e8039031602ac02f838d011d00e6042808d005e00e4006803b046a006c16e806b011e0f241d88c9b19ea289201cc02f009a05a40d28038811f01040359231103d023600d82dd00820e345be408580da05a401787b500920134020801b15f2021401880ab23b6062c18e9293046a00340228ae315ae023453e8117149902362548a45133633d453a408595f2026c571837d0e86291421182bb057e08fc55a406d809201ac01781690f6a0134020801b00e200343f5804500da02140468af9011e)) (q (ReplayFast.packedGroup 6 0x22b464583ab254e268c81b8275059a12141354007805e00ccb048007207200bc003802527aa003c03e858f00660074011802f01aa15441838c7711be235c45588d500f2057495e88e2801f00bc00480d5006600140038193033a065400e80232a72095446e80351ddd001e450802f01aa00240198149000a007c0ca81ed000e011c3e383c4800f0024017802127aa026401980190aa2001c1aa81e5019a0b4c0a4804b059e0c14778800e800f00bc00480d5000a00cc18380130172051c0088af9002e008400f93d5032a001c0f68c770f8e08fc0514017805e035400c889d1136223c0f78894802300bc06a803300321544011801d18ee232446b80bd0781001601780310056006c019801100320c1c001825b0aa200dc00f802727aa005c01780d500660ebc00283ab11e500de0178031002200cc2a883070032000c06a83af175900c6017803300320c1c008802b0036000c05d941327aa005c4d794ef005b00bc5f88b111746045c5f4402b801200bc008801b262200cc2a8830701da00647c782fb031a11fc00180bb011a17140788eef239a587c02a85f70882085c0478151060a4b0c0494015802a035200dc5d9001200bc019801100320c1c076847f2196096c0164015851a0a42008c02f0066042c12d855118ee004400a802b003609940568f48805700bc06a810b18ee004400a802b00665824914819b2486016c1838147031a067404c965106aa096c2d583b91fe20e748e78075039655dc0ee8ee106fe0a2c1468c95044a52ac65383a7193100ae01780332c1248a40cd9243031a02641a9835504b60584132801b0b560f2c19083b8803700bc0198307028e006400580d5005e00642a8838706f60df41d782351c9a1d0c77781cb00ba409c7c68ca3175e462c6494015805e002463b8033245206340cd825b005600bc0048033021648a40ce9609002a07cc0648c77033602641a983550032002c2a880cd2c5e006c06d85cb009606bc1fb8a5080370354a2985a4802b00bc004810b006648a40c680c918ee066c00c800b04b604fc16980150036012c018802d04ca171430580f1022500b60178009006648a40cd802a802300bc63b8033060e00440a3802f01aa00cc00c8551075e529c5274011801200bc0858033002204fc064801900160b4c00a801b009600b4018c02f01320d4c0199487021a3e341df843a805b00bc00880332452063463b8019033a066c12d802d04ca171430580f1239a3cda016c02f001200cc015c7ef05e2079c0568eee803700bc019801900161544066804702324dac1684015805e002404c835306aa00cc00c800b0aa20334aaa804b07ee0462008c02f001200cc0858c77245206742a8825b00322be41d58387046a001c03892aa800f00bc0199609060e051c02d8006801f032408c400d925624c41e38932800f28e407a8a34800340b42378103000e003c000800d069a0054008804307b20dc45be4011802a0004006834d0022003c02180dd06e200e44d34015801a0004007802f170e007c024400d805e25a4008800f04ee010c21088b907b221aa000c02f000242fc0068967001e09e445e400d800242fc008800f002a006c00090bf002a003c1ec804316f6003200dc279135500560178001217e041a003c00701524f52003c10308de003c00090bf000e4f5400a834706e24e9200ad3d5002a1084027401587a20a741a48974800f00040c98197002a4ca49ea90bf014a153c12585c500420a843b2896f068e156cab283d08003096c0008235000e4f540108387017d001e01780150002006c125803b046a096c008800f02f2038c003802b070e001443a8929124e3d04474402b866200ac018802d070e0edc02b402d803e2702015c02f07b23a9a00dc02f001e00ac5a8801b005e2d44017800d016900ae0d48000803724c40708928800300040cf805922ed00361e8827701bd001606a88b307c222b2000c02f00560044171800d005a06140c6818b000200dc0028efd04b6005400782670036010401e803f184a036458d403f805e035429f800f069a01245888b1928a6032c5918b21053200fa024c02f01a2309a01ec00f11b200f44554041805e003c00f804112ce22f4210802701a5010601780d50a7e0044007803d116622ec0139453045a0dd49ea88c72c4e0a0c021803f01cd00f601e802f002201a201fc02f00a619c431481e1182e0b2a01ec0db125a0354017945301a225b200dc01504ce096c90b800f003500de0a887a50a4a48d2015c00d002200ac016c5390a9e003c12d801b802200bc00d80a527aa0f64923806116fa381c1d58d828037006c116402b830a062c0c680012aa5006e0178729005600f49ea962714350036006801b058e0bc400a803727aa00b413385c50a3a3cda016c02f001e005407781cb002200b40ba80e31856019ca1d803f003e2eb40828c1a807f50ec477895d1fca0ed2016c03f01aa00bc0c881ed03621bd4394844f00820d1428f833f0752021c016831117f640bca80403f805e03540c881ed089e06c437a872900820d1428f833f0752021c0168311205e40d2016c317005a3f9201ec02f065622149658a22806f072c01b801b058e0bc400a819102ee029413385c50bee106419a80a8801b00bc00d82b9058e0b141788015007e02cc0a5807b04ce00f404088671fae) (q (ReplayFast.packedGroup 5 0xbc183803301320d4c2a880cd0032002c0018fff000a003c777824b254a065401d80090bda004c0038f8d0746051c006802f01aa0c1c019809906a6154406680190016000c7ff8005001e3bbc12592a5032a00ec00485ed0026001c7c683a3028e07b411a801b01460a2c94b4009805e002400380030066003c777824b00323ffc00281950052455c77e82e901320d4c2a880cd002211042f28f4d0b1a198c90195b2800f00bc06a803300060014007801900163bbc1258fff032a00ec0f682350162001a008c02f01aa00cc002800f217e00640018fff0022154400580991dde092c0ca803b03da4a9406682351f1a09ec0098017000f011c63b80a3000e005200bc02f000600cc002800f1dde092c00c8fff032a00ec04c8353060e0e8c0a3801d11b6008c00b401d805e03540198005001e06540f68eef046a006c00380a2803700bc0018033001e3bbc12580191ffe00140ca803b0bad0036004800d02de24b2009c0091f1a00642a88ef11fde0e5427d8119009500460178009000600cc0078eef049600647ff8005032a42fc01491571dfa0ba404c83530aa2033418385c5242e187419184750e7a17a42f38ef11f1a198c8dc858c801f03540028124801b00bc033400781aa007c1124003805e035400380330aa2000c3548005032a07b401d836704923bbc3578050800f003400382ec801b00bc00380330aa2000c354960903e600140c98099001e065c1a285d70019001e01780d5001200cc0a496090aa2000c3548005000e4f540c98195013203341aa835300b607b48b580f506ce1abc0d881cb1dde092477e803b05d20044025956b00da043429081a7151e198c65040118006001c9ea809906a60d5403980d5005e00cc00c80f3000615443549609000e4f54002819503da0d9c35781b103963bbc12492a50132016c1aa80cd0a42004ca2c8010802703540178033003203cc00185510d52582400393d5000a06540f683670d5e06c40e58eef04924a9402d80cd0a16004608c80c51eca3e32007c02f001200ccb04805b0aa2052400280c3019e012ca5c8084800f009c0178003006603d400c830719ee1afca054003805e0014003803300320c1c00180bb0292003c010801f27aa0654044810d08aa0044009802d17cd004e01780d5008a00ca008c02f16162ea41ad8bb0801f00bc0028007006600641838003017605242a8800f032a022408684550022004c47988ed06b622b2009c02f016e0352008c02f003215440748926801f00bc0198019060e001c00180bb0aa24f54013822d1cc61d140078927125208e4474400f805e03549ea822d0e8a1b0c1d788f311da) (ReplayFast.packedGroup 1 0x1005e00ca000c167000200bc0198003001e3bbc125800500323ffc00480070215002601d8194800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34114 : (runProg 6 (evenMask 217) (s34114,get4 s34114 0) p34114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h75 h83 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s34114 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5438,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 Z1186 83),Z7001,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7359 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7797,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z330,(R (R (R Z6726 u54 54) u68 68) u118 118),Z330,Z330⟩,⟨(R u96 Z1458 96),Z7085,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,Z7455,Z2242,Z2242⟩,Z3225⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6798 u68 68),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),Z7168,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z7566,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3555⟩,⟨⟨Z928,(R Z6878 u68 68),Z928,Z928⟩,⟨Z1918,Z7269,Z1918,Z1918⟩,⟨(R u113 Z2718 113),(R Z7704 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5636,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1238 96),Z7021,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2145,(R Z7375 u75 75),Z2145,Z2145⟩,⟨Z3054,Z7816,Z3054,Z3054⟩⟩,⟨⟨(R Z400 u68 68),(R (R (R Z6743 u54 54) u68 68) u118 118),(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1512,Z7115,Z1512,Z1512⟩,⟨(R u112 Z2287 112),(R (R Z7482 u54 54) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z671,(R Z6828 u68 68),Z671,Z671⟩,⟨Z1753,(R Z7185 u75 75),Z1753,Z1753⟩,⟨(R u112 Z2472 112),Z7649,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3632⟩,⟨⟨(R u83 Z1022 83),Z6899,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R Z1973 u118 118),(R Z7295 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2827,(R (R (R Z7726 u54 54) u89 89) u118 118),Z2827,Z2827⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6199,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z7046,Z1327,Z1327⟩,⟨Z2179,(R Z7395 u75 75),Z2179,Z2179⟩,⟨Z3115,Z7851,Z3115,Z3115⟩⟩,⟨⟨Z502,(R Z6760 u68 68),Z502,Z502⟩,⟨(R u96 Z1557 96),Z7134,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R Z7513 u89 89),Z2333,Z2333⟩,Z3417⟩,⟨⟨Z723,(R Z6844 u68 68),Z723,Z723⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7233 u54 54) u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2516 113),Z7666,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3701⟩,⟨⟨(R Z1089 u81 81),(R Z6924 u75 75),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2015,(R Z7313 u75 75),Z2015,Z2015⟩,⟨Z2891,(R (R Z7749 u54 54) u118 118),Z2891,Z2891⟩,Z4926⟩⟩,⟨⟨⟨Z285,Z6571,Z285,Z285⟩,⟨(R Z1385 u19 19),(R (R (R Z7063 u54 54) u75 75) u118 118),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2204,Z7430,Z2204,Z2204⟩,Z3153⟩,⟨⟨(R u3 Z530 3),(R (R Z6777 u68 68) u75 75),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1603 96),Z7152,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z7535,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6860 u68 68),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1867 u68 68),(R (R Z7252 u54 54) u118 118),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2668,(R Z7688 u89 89),Z2668,Z2668⟩,Z3769⟩,⟨⟨Z1142,Z6973,Z1142,Z1142⟩,⟨(R u48 Z2032 48),(R Z7342 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7777 u54 54) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z5123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5458,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,Z7006,Z1190,Z1190⟩,⟨Z2110,(R Z7363 u75 75),Z2110,Z2110⟩,⟨Z3032,Z7801,Z3032,Z3032⟩⟩,⟨⟨Z342,(R Z6730 u68 68),Z342,Z342⟩,⟨Z1477,Z7091,Z1477,Z1477⟩,⟨(R u48 Z2254 48),Z7460,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3250⟩,⟨⟨Z648,(R Z6803 u68 68),Z648,Z648⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7172,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2411 48),(R Z7636 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3561⟩,⟨⟨(R Z933 u81 81),(R Z6882 u68 68),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1923,(R (R Z7278 u54 54) u118 118),Z1923,Z1923⟩,⟨(R u113 Z2725 113),(R Z7708 u89 89),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5746,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1245 96),(R (R Z7029 u54 54) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2162,(R Z7379 u75 75),Z2162,Z2162⟩,⟨Z3081,(R (R Z7825 u54 54) u118 118),Z3081,Z3081⟩⟩,⟨⟨(R Z405 u68 68),(R Z6747 u68 68),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R Z1517 u89 89),(R Z7119 u89 89),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2312,Z7488,Z2312,Z2312⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z697,(R (R Z6832 u68 68) u89 89),Z697,Z697⟩,⟨Z1760,Z7193,Z1760,Z1760⟩,⟨(R u112 Z2477 112),Z7653,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3639⟩,⟨⟨(R Z1041 u68 68),Z6910,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1977,(R Z7300 u75 75),Z1977,Z1977⟩,⟨(R Z2836 u115 115),(R (R Z7736 u54 54) u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6247 u75 75),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,Z7050,Z1350,Z1350⟩,⟨Z2183,Z7401,Z2183,Z2183⟩,(R Z3128 u57 57)⟩,⟨⟨Z506,(R (R Z6764 u68 68) u75 75),Z506,Z506⟩,⟨(R u96 Z1561 96),Z7139,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2337,(R Z7518 u89 89),Z2337,Z2337⟩,Z3432⟩,⟨⟨Z764,(R Z6848 u68 68),Z764,Z764⟩,⟨Z1822,Z7237,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R (R Z7673 u54 54) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3708⟩,⟨⟨(R Z1094 u81 81),(R Z6928 u75 75),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2019,(R Z7318 u75 75),Z2019,Z2019⟩,⟨(R u113 Z2927 113),(R (R Z7760 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4987⟩⟩,⟨⟨⟨Z289,(R (R Z6674 u54 54) u118 118),Z289,Z289⟩,⟨Z1413,Z7068,Z1413,Z1413⟩,⟨Z2217,(R Z7435 u89 89),Z2217,Z2217⟩,Z3157⟩,⟨⟨Z567,(R (R Z6782 u68 68) u89 89),Z567,Z567⟩,⟨(R u96 Z1607 96),Z7156,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),Z7539,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3493⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R (R Z6864 u54 54) u68 68) u118 118),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1871,Z7257,Z1871,Z1871⟩,⟨Z2674,(R (R (R Z7692 u54 54) u89 89) u118 118),Z2674,Z2674⟩,Z3794⟩,⟨⟨(R Z1146 u118 118),Z6979,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u112 Z2058 112),(R (R Z7346 u75 75) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,Z7783,Z2988,Z2988⟩,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1198,(R (R Z7011 u54 54) u118 118),Z1198,Z1198⟩,⟨Z2131,(R Z7367 u75 75),Z2131,Z2131⟩,⟨Z3041,Z7805,Z3041,Z3041⟩⟩,⟨⟨(R Z349 u67 67),(R Z6734 u68 68),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1486,(R Z7107 u89 89),Z1486,Z1486⟩,⟨(R u112 Z2273 112),(R (R Z7469 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3258⟩,⟨⟨Z657,(R Z6819 u68 68),Z657,Z657⟩,⟨Z1723,(R (R Z7177 u75 75) u89 89),Z1723,Z1723⟩,⟨(R u112 Z2431 112),(R Z7641 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3574⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z6889,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1951,(R (R Z7285 u54 54) u118 118),Z1951,Z1951⟩,⟨Z2795,(R (R (R Z7713 u54 54) u89 89) u118 118),Z2795,Z2795⟩,Z3868⟩⟩,⟨⟨⟨Z160,(R (R (R Z6010 u54 54) u68 68) u118 118),Z160,Z160⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7036,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2168,(R Z7384 u75 75),Z2168,Z2168⟩,⟨Z3092,(R (R Z7835 u54 54) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R Z6752 u68 68),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1532 32),(R Z7124 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,Z7504,Z2319,Z2319⟩,Z3335⟩,⟨⟨Z706,(R (R Z6836 u68 68) u89 89),Z706,Z706⟩,⟨Z1765,Z7206,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z7657,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3656⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6914,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1993,(R Z7304 u75 75),Z1993,Z1993⟩,⟨Z2846,Z7740,Z2846,Z2846⟩,Z4761⟩⟩,⟨⟨⟨Z263,(R (R (R Z6276 u54 54) u75 75) u118 118),Z263,Z263⟩,⟨(R Z1354 u89 89),(R Z7054 u75 75),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2187,(R (R Z7406 u54 54) u118 118),Z2187,Z2187⟩,Z3139⟩,⟨⟨Z510,(R (R Z6769 u68 68) u75 75),Z510,Z510⟩,⟨(R u32 Z1579 32),Z7144,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,Z7523,Z2341,Z2341⟩,Z3447⟩,⟨⟨(R Z773 u75 75),(R Z6852 u68 68),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1843,(R Z7241 u89 89),Z1843,Z1843⟩,⟨(R u113 Z2558 113),(R (R Z7679 u54 54) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩,⟨⟨Z1101,Z6934,Z1101,Z1101⟩,⟨Z2023,(R Z7334 u75 75),Z2023,Z2023⟩,⟨(R Z2942 u89 89),Z7765,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z5058⟩⟩,⟨⟨⟨Z295,(R Z6717 u68 68),Z295,Z295⟩,⟨(R u96 Z1444 96),Z7075,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R Z7443 u89 89),Z2227,Z2227⟩,Z3191⟩,⟨⟨(R (R Z613 u68 68) u75 75),(R Z6789 u68 68),(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u96 Z1643 96),Z7160,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z7545,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3521⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6870 u68 68),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7261,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2678 u115 115),(R Z7696 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3821⟩,⟨⟨(R Z1173 u19 19),(R Z6984 u89 89),(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u112 Z2067 112),(R (R Z7350 u75 75) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2994,(R (R Z7789 u54 54) u118 118),Z2994,Z2994⟩,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5603,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1229 96),Z7015,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R Z7371 u75 75),Z2136,Z2136⟩,⟨(R Z3049 u115 115),(R (R Z7811 u54 54) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z365,(R Z6739 u68 68),Z365,Z365⟩,⟨Z1502,Z7111,Z1502,Z1502⟩,⟨(R u112 Z2280 112),Z7478,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3262⟩,⟨⟨Z667,(R (R (R Z6824 u54 54) u68 68) u118 118),Z667,Z667⟩,⟨Z1749,(R Z7181 u75 75),Z1749,Z1749⟩,⟨(R u112 Z2435 112),Z7645,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3613⟩,⟨⟨Z1005,Z6894,Z1005,Z1005⟩,⟨Z1959,Z7290,Z1959,Z1959⟩,⟨(R Z2810 u51 51),(R Z7719 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3872⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6150 u54 54) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1312,(R Z7042 u89 89),Z1312,Z1312⟩,⟨Z2172,(R (R (R Z7391 u54 54) u75 75) u118 118),Z2172,Z2172⟩,⟨Z3103,(R (R Z7845 u54 54) u118 118),Z3103,Z3103⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6756 u68 68),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),Z7129,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2329,Z7509,Z2329,Z2329⟩,Z3378⟩,⟨⟨Z718,(R Z6840 u68 68),Z718,Z718⟩,⟨(R (R Z1786 u33 33) u51 51),Z7229,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2507 113),(R (R Z7662 u54 54) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3668⟩,⟨⟨Z1071,(R Z6920 u75 75),Z1071,Z1071⟩,⟨Z2009,(R (R Z7309 u75 75) u89 89),Z2009,Z2009⟩,⟨Z2885,Z7744,Z2885,Z2885⟩,Z4861⟩⟩,⟨⟨⟨Z281,Z6386,Z281,Z281⟩,⟨(R Z1358 u89 89),(R Z7059 u75 75),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2200,Z7425,Z2200,Z2200⟩,Z3144⟩,⟨⟨Z519,(R (R Z6773 u68 68) u75 75),Z519,Z519⟩,⟨(R u96 Z1599 96),Z7148,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z7531,Z2345,Z2345⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6856 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1850,(R Z7246 u89 89),Z1850,Z1850⟩,⟨(R (R Z2649 u50 50) u51 51),Z7683,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3763⟩,⟨⟨Z1127,Z6939,Z1127,Z1127⟩,⟨Z2027,(R (R (R Z7338 u54 54) u75 75) u118 118),Z2027,Z2027⟩,⟨Z2962,Z7772,Z2962,Z2962⟩,Z5097⟩⟩,⟨⟨⟨Z299,(R Z6722 u68 68),Z299,Z299⟩,⟨(R u96 Z1451 96),Z7079,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2238 u75 75),(R (R Z7448 u54 54) u118 118),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3208 u118 118)⟩,⟨⟨Z621,(R Z6794 u68 68),Z621,Z621⟩,⟨(R u96 Z1648 96),(R (R Z7164 u54 54) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R (R Z7558 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3540⟩,⟨⟨Z923,(R (R (R Z6874 u54 54) u68 68) u118 118),Z923,Z923⟩,⟨Z1905,Z7265,Z1905,Z1905⟩,⟨(R u49 Z2694 49),(R (R (R Z7700 u54 54) u89 89) u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3828⟩,⟨⟨Z1178,(R Z6989 u89 89),Z1178,Z1178⟩,⟨(R u112 Z2074 112),(R Z7354 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2998,Z7793,Z2998,Z2998⟩,Z5375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5440,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 Z1187 83),Z7002,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7360 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7798 u54 54) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z334,(R Z6727 u68 68),Z334,Z334⟩,⟨Z1466,Z7086,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R (R Z7456 u54 54) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3226⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6799 u68 68),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1655 96),Z7169,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),(R Z7633 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3557⟩,⟨⟨(R Z930 u81 81),(R Z6879 u68 68),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1919,Z7270,Z1919,Z1919⟩,⟨(R u113 Z2719 113),(R Z7705 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5637,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1241 96),Z7024,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2146,(R Z7376 u75 75),Z2146,Z2146⟩,⟨Z3061,(R (R Z7818 u54 54) u118 118),Z3061,Z3061⟩⟩,⟨⟨(R Z401 u68 68),(R Z6744 u68 68),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R Z1513 u89 89),Z7116,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2292,Z7484,Z2292,Z2292⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z676,(R (R Z6829 u68 68) u89 89),Z676,Z676⟩,⟨Z1756,(R Z7187 u75 75),Z1756,Z1756⟩,⟨(R u112 Z2473 112),Z7650,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3633⟩,⟨⟨(R u83 Z1024 83),Z6900,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R Z1974 u118 118),(R (R Z7296 u75 75) u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2833,(R Z7729 u89 89),Z2833,Z2833⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6213 u54 54) u118 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,Z7047,Z1333,Z1333⟩,⟨Z2180,(R Z7396 u75 75),Z2180,Z2180⟩,Z3121⟩,⟨⟨Z503,(R Z6761 u68 68),Z503,Z503⟩,⟨(R u96 Z1558 96),Z7136,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2334,(R Z7514 u89 89),Z2334,Z2334⟩,Z3418⟩,⟨⟨Z724,(R Z6845 u68 68),Z724,Z724⟩,⟨(R (R Z1817 u67 67) u115 115),Z7234,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2518 113),(R (R Z7668 u54 54) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3703⟩,⟨⟨(R Z1090 u81 81),(R Z6925 u75 75),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2016,(R (R (R Z7315 u54 54) u75 75) u118 118),Z2016,Z2016⟩,⟨(R Z2892 u118 118),Z7753,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4945⟩⟩,⟨⟨⟨Z286,Z6597,Z286,Z286⟩,⟨(R u83 Z1395 83),(R Z7064 u75 75),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2205,Z7431,Z2205,Z2205⟩,Z3154⟩,⟨⟨Z531,(R (R Z6778 u68 68) u75 75),Z531,Z531⟩,⟨(R u96 Z1604 96),(R (R Z7153 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),Z7536,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6861 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1868 u68 68),Z7253,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2669,(R Z7689 u89 89),Z2669,Z2669⟩,Z3771⟩,⟨⟨(R Z1143 u118 118),Z6974,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u48 Z2041 48),(R (R Z7343 u75 75) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,Z7778,Z2978,Z2978⟩,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5459,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1191 83),Z7007,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2113,(R Z7364 u75 75),Z2113,Z2113⟩,⟨Z3035,Z7802,Z3035,Z3035⟩⟩,⟨⟨Z346,(R Z6731 u68 68),Z346,Z346⟩,⟨Z1483,Z7092,Z1483,Z1483⟩,⟨(R u48 Z2255 48),(R (R Z7463 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3251⟩,⟨⟨Z650,(R Z6804 u68 68),Z650,Z650⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7173 u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2428 112),(R (R (R Z7638 u54 54) u89 89) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3563⟩,⟨⟨(R Z934 u81 81),(R Z6883 u68 68),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1924,Z7281,Z1924,Z1924⟩,⟨(R u113 Z2726 113),(R Z7709 u89 89),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5865,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1255,(R (R Z7030 u54 54) u118 118),Z1255,Z1255⟩,⟨Z2164,(R Z7380 u75 75),Z2164,Z2164⟩,⟨Z3082,(R (R Z7826 u54 54) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z6748 u68 68) u75 75),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1518 u89 89),(R Z7120 u89 89),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2313,(R Z7501 u89 89),Z2313,Z2313⟩,Z3318⟩,⟨⟨Z702,(R (R Z6833 u68 68) u89 89),Z702,Z702⟩,⟨Z1761,(R (R Z7197 u54 54) u118 118),Z1761,Z1761⟩,⟨(R u112 Z2478 112),Z7654,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3641⟩,⟨⟨Z1042,Z6911,Z1042,Z1042⟩,⟨Z1989,(R Z7301 u75 75),Z1989,Z1989⟩,⟨(R Z2838 u115 115),Z7737,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4744⟩⟩,⟨⟨⟨Z244,(R Z6259 u75 75),Z244,Z244⟩,⟨Z1351,Z7051,Z1351,Z1351⟩,⟨Z2184,Z7402,Z2184,Z2184⟩,(R Z3130 u57 57)⟩,⟨⟨Z507,(R (R Z6765 u68 68) u75 75),Z507,Z507⟩,⟨Z1570,(R (R Z7140 u54 54) u118 118),Z1570,Z1570⟩,⟨Z2338,(R Z7520 u89 89),Z2338,Z2338⟩,Z3437⟩,⟨⟨Z765,(R Z6849 u68 68),Z765,Z765⟩,⟨Z1828,(R Z7238 u89 89),Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z7674,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3715⟩,⟨⟨Z1095,(R Z6929 u75 75),Z1095,Z1095⟩,⟨Z2020,(R Z7319 u75 75),Z2020,Z2020⟩,⟨(R u113 Z2930 113),(R (R Z7761 u54 54) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4989⟩⟩,⟨⟨⟨Z291,(R Z6714 u68 68),Z291,Z291⟩,⟨(R u32 Z1419 32),Z7070,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,(R Z7437 u89 89),Z2218,Z2218⟩,Z3158⟩,⟨⟨Z590,(R Z6784 u68 68),Z590,Z590⟩,⟨(R u96 Z1608 96),Z7157,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),(R (R Z7541 u54 54) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3495⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6865 u68 68),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1873,Z7258,Z1873,Z1873⟩,⟨(R Z2675 u115 115),(R Z7693 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3799⟩,⟨⟨(R Z1147 u118 118),Z6981,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2061 112),(R (R Z7347 u75 75) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2989,Z7784,Z2989,Z2989⟩,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5492,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,Z7012,Z1201,Z1201⟩,⟨Z2133,(R Z7368 u75 75),Z2133,Z2133⟩,⟨Z3044,(R (R Z7808 u54 54) u118 118),Z3044,Z3044⟩⟩,⟨⟨(R Z351 u67 67),(R Z6736 u68 68),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1490,Z7108,Z1490,Z1490⟩,⟨(R u112 Z2274 112),Z7470,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3259⟩,⟨⟨Z660,(R Z6820 u68 68),Z660,Z660⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7178 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z7642 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3578⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z6891,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1954,(R (R Z7286 u54 54) u118 118),Z1954,Z1954⟩,⟨Z2797,(R Z7714 u89 89),Z2797,Z2797⟩,Z3869⟩⟩,⟨⟨⟨Z161,(R (R (R Z6012 u54 54) u68 68) u118 118),Z161,Z161⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7037 u75 75),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2169,(R (R (R Z7388 u54 54) u75 75) u118 118),Z2169,Z2169⟩,⟨Z3093,(R (R Z7836 u54 54) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z459,(R (R Z6753 u68 68) u89 89),Z459,Z459⟩,⟨(R u32 Z1533 32),(R Z7125 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z7505,Z2326,Z2326⟩,Z3337⟩,⟨⟨Z707,(R (R Z6837 u68 68) u89 89),Z707,Z707⟩,⟨(R u3 Z1772 3),(R (R Z7210 u54 54) u118 118),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2485 112),Z7658,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3661⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6916,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1996,(R Z7305 u75 75),Z1996,Z1996⟩,⟨Z2847,Z7741,Z2847,Z2847⟩,Z4792⟩⟩,⟨⟨⟨Z267,(R Z6278 u75 75),Z267,Z267⟩,⟨(R Z1355 u89 89),(R Z7056 u75 75),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2188,Z7410,Z2188,Z2188⟩,Z3140⟩,⟨⟨Z511,(R (R Z6770 u68 68) u75 75),Z511,Z511⟩,⟨(R u32 Z1580 32),Z7145,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,(R (R Z7526 u54 54) u118 118),Z2342,Z2342⟩,Z3449⟩,⟨⟨Z774,(R Z6853 u68 68),Z774,Z774⟩,⟨Z1845,(R (R (R Z7243 u54 54) u89 89) u118 118),Z1845,Z1845⟩,⟨Z2628,(R (R Z7680 u54 54) u118 118),Z2628,Z2628⟩,Z3758⟩,⟨⟨Z1122,(R Z6935 u89 89),Z1122,Z1122⟩,⟨Z2024,(R Z7335 u75 75),Z2024,Z2024⟩,⟨Z2946,Z7767,Z2946,Z2946⟩,Z5060⟩⟩,⟨⟨⟨Z296,(R Z6719 u68 68),Z296,Z296⟩,⟨(R u96 Z1445 96),Z7076,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z7444,Z2229,Z2229⟩,Z3203⟩,⟨⟨(R Z614 u75 75),(R Z6790 u68 68),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1644 96),Z7161,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R (R Z7547 u54 54) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3522⟩,⟨⟨Z920,(R Z6871 u68 68),Z920,Z920⟩,⟨Z1899,Z7262,Z1899,Z1899⟩,⟨Z2681,(R Z7697 u89 89),Z2681,Z2681⟩,Z3822⟩,⟨⟨(R Z1174 u19 19),(R Z6985 u89 89),(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨(R u112 Z2070 112),(R (R Z7351 u75 75) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2995,(R (R Z7790 u54 54) u118 118),Z2995,Z2995⟩,Z5261⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z5610,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u96 Z1232 96),(R (R Z7017 u54 54) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2138,(R (R (R Z7372 u54 54) u75 75) u118 118),Z2138,Z2138⟩,⟨(R Z3050 u115 115),Z7812,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z377,(R Z6740 u68 68),Z377,Z377⟩,⟨Z1506,Z7112,Z1506,Z1506⟩,⟨(R u112 Z2281 112),(R (R Z7479 u54 54) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z668,(R Z6825 u68 68),Z668,Z668⟩,⟨Z1750,(R Z7182 u75 75),Z1750,Z1750⟩,⟨(R u112 Z2436 112),Z7646,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3614⟩,⟨⟨(R u83 Z1016 83),(R (R Z6896 u54 54) u118 118),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1963,Z7291,Z1963,Z1963⟩,⟨(R Z2813 u51 51),(R (R (R Z7723 u54 54) u89 89) u118 118),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6161,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,Z7043,Z1315,Z1315⟩,⟨Z2176,(R Z7392 u75 75),Z2176,Z2176⟩,⟨Z3104,(R (R Z7846 u54 54) u118 118),Z3104,Z3104⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6757 u68 68),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),Z7130,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2330,Z7510,Z2330,Z2330⟩,Z3380⟩,⟨⟨Z719,(R Z6841 u68 68),Z719,Z719⟩,⟨Z1796,Z7230,Z1796,Z1796⟩,⟨(R u113 Z2508 113),Z7663,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3670⟩,⟨⟨Z1072,(R (R Z6921 u75 75) u89 89),Z1072,Z1072⟩,⟨Z2010,(R Z7310 u75 75),Z2010,Z2010⟩,⟨(R Z2887 u118 118),Z7745,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z4868⟩⟩,⟨⟨⟨Z282,Z6478,Z282,Z282⟩,⟨Z1360,(R Z7060 u75 75),Z1360,Z1360⟩,⟨Z2201,Z7427,Z2201,Z2201⟩,Z3145⟩,⟨⟨(R u3 Z520 3),(R (R (R (R Z6774 u54 54) u68 68) u75 75) u118 118),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1600 96),Z7149,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2346,Z7532,Z2346,Z2346⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6857 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1852,(R Z7247 u89 89),Z1852,Z1852⟩,⟨(R (R Z2652 u50 50) u51 51),Z7684,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3764⟩,⟨⟨Z1129,(R (R Z6941 u54 54) u118 118),Z1129,Z1129⟩,⟨Z2028,(R Z7339 u75 75),Z2028,Z2028⟩,⟨Z2965,Z7774,Z2965,Z2965⟩,Z5116⟩⟩,⟨⟨⟨Z300,(R Z6723 u68 68),Z300,Z300⟩,⟨(R u96 Z1452 96),Z7080,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2239 u75 75),Z7452,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R Z3210 u118 118)⟩,⟨⟨Z622,(R (R Z6795 u68 68) u89 89),Z622,Z622⟩,⟨(R u96 Z1649 96),(R (R Z7165 u54 54) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R (R Z7559 u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3542⟩,⟨⟨Z925,(R (R (R Z6875 u54 54) u68 68) u118 118),Z925,Z925⟩,⟨Z1906,Z7266,Z1906,Z1906⟩,⟨(R u49 Z2698 49),(R Z7701 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3830⟩,⟨⟨(R u83 Z1180 83),(R Z6990 u89 89),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2079,(R Z7355 u75 75),Z2079,Z2079⟩,⟨Z2999,Z7794,Z2999,Z2999⟩,Z5434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5441,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1188,(R (R Z7004 u54 54) u118 118),Z1188,Z1188⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7361 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3028,Z7799,Z3028,Z3028⟩⟩,⟨⟨Z335,(R Z6728 u68 68),Z335,Z335⟩,⟨Z1471,Z7088,Z1471,Z1471⟩,⟨(R u48 Z2249 48),Z7457,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3236⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z6801 u54 54) u68 68) u118 118),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1658 96),Z7170,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R Z7634 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3559⟩,⟨⟨(R Z931 u81 81),(R Z6880 u68 68),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1920,Z7271,Z1920,Z1920⟩,⟨(R u113 Z2720 113),(R Z7706 u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5743,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1242 96),(R (R Z7027 u54 54) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2156,(R Z7377 u75 75),Z2156,Z2156⟩,⟨Z3078,(R (R Z7823 u54 54) u118 118),Z3078,Z3078⟩⟩,⟨⟨Z403,(R Z6745 u68 68),Z403,Z403⟩,⟨(R Z1514 u89 89),Z7117,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2295,Z7486,Z2295,Z2295⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z694,(R (R Z6830 u68 68) u89 89),Z694,Z694⟩,⟨Z1757,Z7190,Z1757,Z1757⟩,⟨(R u112 Z2474 112),Z7651,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3635⟩,⟨⟨Z1028,Z6908,Z1028,Z1028⟩,⟨(R Z1975 u118 118),(R Z7297 u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2834 u115 115),Z7733,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6222,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1347,(R (R Z7048 u54 54) u118 118),Z1347,Z1347⟩,⟨Z2181,(R Z7397 u75 75),Z2181,Z2181⟩,(R Z3126 u57 57)⟩,⟨⟨Z504,(R Z6762 u68 68),Z504,Z504⟩,⟨(R u96 Z1559 96),Z7137,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,(R Z7515 u89 89),Z2335,Z2335⟩,Z3420⟩,⟨⟨Z735,(R Z6846 u68 68),Z735,Z735⟩,⟨Z1818,Z7235,Z1818,Z1818⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7669,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3704⟩,⟨⟨(R Z1091 u81 81),(R Z6926 u75 75),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2017,(R Z7316 u75 75),Z2017,Z2017⟩,⟨(R u113 Z2921 113),(R (R Z7754 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4981⟩⟩,⟨⟨⟨Z287,Z6599,Z287,Z287⟩,⟨(R u83 Z1404 83),(R Z7065 u75 75),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2209,Z7433,Z2209,Z2209⟩,Z3155⟩,⟨⟨(R u3 Z532 3),(R Z6779 u68 68),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1605 96),Z7154,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),Z7537,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6862 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1869 u68 68),Z7255,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2670,(R Z7690 u89 89),Z2670,Z2670⟩,Z3773⟩,⟨⟨(R Z1144 u118 118),Z6975,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u48 Z2047 48),(R (R Z7344 u75 75) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2982,Z7781,Z2982,Z2982⟩,Z5156⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5460,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u83 Z1192 83),Z7008,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2116,(R (R (R Z7365 u54 54) u75 75) u118 118),Z2116,Z2116⟩,⟨Z3037,(R (R Z7803 u54 54) u118 118),Z3037,Z3037⟩⟩,⟨⟨(R Z347 u67 67),(R (R Z6732 u68 68) u75 75),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1484,Z7093,Z1484,Z1484⟩,⟨(R u48 Z2261 48),Z7466,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3252⟩,⟨⟨Z652,(R Z6805 u68 68),Z652,Z652⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7174 u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2429 112),(R Z7639 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3569⟩,⟨⟨(R u83 Z967 83),(R Z6885 u75 75),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1925,(R (R Z7283 u54 54) u118 118),Z1925,Z1925⟩,⟨(R Z2731 u118 118),(R Z7710 u89 89),(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3861⟩⟩,⟨⟨⟨Z158,(R Z5957 u68 68),Z158,Z158⟩,⟨(R (R Z1275 u9 9) u17 17),Z7033,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2165,(R Z7382 u75 75),Z2165,Z2165⟩,⟨Z3086,Z7829,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),(R Z6749 u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1521 32),(R Z7121 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z7502,Z2314,Z2314⟩,Z3322⟩,⟨⟨Z703,(R (R (R (R Z6834 u54 54) u68 68) u89 89) u118 118),Z703,Z703⟩,⟨Z1762,Z7198,Z1762,Z1762⟩,⟨(R u112 Z2480 112),(R (R Z7655 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3649⟩,⟨⟨Z1044,(R (R Z6912 u54 54) u118 118),Z1044,Z1044⟩,⟨Z1990,(R (R (R Z7302 u54 54) u75 75) u118 118),Z1990,Z1990⟩,⟨(R Z2839 u115 115),Z7738,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4750⟩⟩,⟨⟨⟨Z247,(R Z6262 u75 75),Z247,Z247⟩,⟨Z1352,Z7052,Z1352,Z1352⟩,⟨Z2185,Z7403,Z2185,Z2185⟩,(R Z3131 u57 57)⟩,⟨⟨Z508,(R (R Z6767 u68 68) u75 75),Z508,Z508⟩,⟨(R u32 Z1573 32),Z7141,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,(R Z7521 u89 89),Z2339,Z2339⟩,Z3445⟩,⟨⟨(R Z771 u75 75),(R Z6850 u68 68),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1834,(R Z7239 u89 89),Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z7675,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩,⟨⟨Z1096,(R Z6930 u75 75),Z1096,Z1096⟩,⟨Z2021,(R (R Z7332 u75 75) u89 89),Z2021,Z2021⟩,⟨(R u113 Z2933 113),(R (R Z7762 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5007⟩⟩,⟨⟨⟨Z293,(R (R Z6715 u68 68) u75 75),Z293,Z293⟩,⟨(R u32 Z1432 32),(R Z7071 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,(R (R (R Z7439 u54 54) u89 89) u118 118),Z2223,Z2223⟩,(R Z3184 u54 54)⟩,⟨⟨Z591,(R Z6786 u68 68),Z591,Z591⟩,⟨Z1624,(R (R Z7158 u54 54) u118 118),Z1624,Z1624⟩,⟨(R u112 Z2376 112),Z7542,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3496⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6868 u68 68),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7259,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2676 u115 115),(R Z7694 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3800⟩,⟨⟨Z1148,(R Z6982 u89 89),Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R (R (R (R Z7348 u54 54) u75 75) u89 89) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R (R Z7787 u54 54) u118 118),Z2991,Z2991⟩,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 Z1216 32),Z7013,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2134,(R Z7369 u75 75),Z2134,Z2134⟩,⟨(R Z3046 u115 115),(R (R Z7809 u54 54) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),(R (R Z6737 u68 68) u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1500,Z7109,Z1500,Z1500⟩,⟨(R u112 Z2275 112),Z7473,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3260⟩,⟨⟨Z665,(R Z6821 u68 68),Z665,Z665⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7179 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z7643,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3589⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6892,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1955,Z7287,Z1955,Z1955⟩,⟨Z2807,(R Z7715 u89 89),Z2807,Z2807⟩,Z3870⟩⟩,⟨⟨⟨(R Z167 u2 2),Z6101,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨Z1307,Z7038,Z1307,Z1307⟩,⟨Z2170,(R (R (R Z7389 u54 54) u75 75) u118 118),Z2170,Z2170⟩,⟨Z3099,(R (R Z7843 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨Z472,(R Z6754 u68 68),Z472,Z472⟩,⟨(R u32 Z1535 32),(R Z7127 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R (R Z7507 u54 54) u118 118),Z2327,Z2327⟩,Z3339⟩,⟨⟨Z714,(R (R Z6838 u68 68) u89 89),Z714,Z714⟩,⟨(R u3 Z1774 3),(R Z7227 u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2487 112),Z7659,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3665⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6917 u75 75),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2004,(R Z7306 u75 75),Z2004,Z2004⟩,⟨(R Z2866 u54 54),Z7742,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4831⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6290 u75 75),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1356 u89 89),(R (R Z7057 u75 75) u89 89),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2189,(R Z7423 u89 89),Z2189,Z2189⟩,Z3141⟩,⟨⟨(R u3 Z517 3),(R (R Z6771 u68 68) u75 75),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1581 32),Z7146,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,Z7527,Z2343,Z2343⟩,Z3452⟩,⟨⟨(R Z775 u75 75),(R Z6854 u68 68),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1846,(R Z7244 u89 89),Z1846,Z1846⟩,⟨Z2646,(R (R Z7681 u54 54) u118 118),Z2646,Z2646⟩,Z3759⟩,⟨⟨Z1124,Z6936,Z1124,Z1124⟩,⟨Z2025,(R Z7336 u75 75),Z2025,Z2025⟩,⟨Z2958,Z7769,Z2958,Z2958⟩,Z5080⟩⟩,⟨⟨⟨Z297,(R (R Z6720 u68 68) u89 89),Z297,Z297⟩,⟨(R u96 Z1446 96),(R (R Z7077 u54 54) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,Z7445,Z2232,Z2232⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R Z6791 u68 68),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1645 96),Z7162,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z7551,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3524⟩,⟨⟨Z921,(R Z6872 u68 68),Z921,Z921⟩,⟨Z1900,Z7263,Z1900,Z1900⟩,⟨(R u49 Z2692 49),(R Z7698 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3823⟩,⟨⟨(R u83 Z1175 83),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u112 Z2071 112),(R (R Z7352 u75 75) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2996,Z7791,Z2996,Z2996⟩,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5614,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1235 96),Z7018,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2141,(R Z7373 u75 75),Z2141,Z2141⟩,⟨(R Z3051 u115 115),Z7813,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z382,(R Z6741 u68 68),Z382,Z382⟩,⟨Z1507,(R (R Z7113 u54 54) u118 118),Z1507,Z1507⟩,⟨(R u112 Z2285 112),(R (R Z7480 u54 54) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z669,(R Z6826 u68 68),Z669,Z669⟩,⟨Z1751,(R (R (R Z7183 u54 54) u75 75) u118 118),Z1751,Z1751⟩,⟨(R u112 Z2437 112),(R (R Z7647 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3619⟩,⟨⟨(R u83 Z1017 83),Z6897,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1968,Z7292,Z1968,Z1968⟩,⟨Z2817,(R (R (R Z7724 u54 54) u89 89) u118 118),Z2817,Z2817⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6166,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,Z7044,Z1316,Z1316⟩,⟨Z2177,(R Z7393 u75 75),Z2177,Z2177⟩,⟨Z3105,(R (R Z7847 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z491,(R Z6758 u68 68),Z491,Z491⟩,⟨(R u96 Z1549 96),(R (R Z7132 u54 54) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2331,Z7511,Z2331,Z2331⟩,Z3388⟩,⟨⟨Z720,(R Z6842 u68 68),Z720,Z720⟩,⟨(R Z1812 u115 115),Z7231,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2509 113),Z7664,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3697⟩,⟨⟨Z1082,(R Z6922 u75 75),Z1082,Z1082⟩,⟨Z2013,(R Z7311 u75 75),Z2013,Z2013⟩,⟨(R Z2888 u118 118),Z7746,(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z4869⟩⟩,⟨⟨⟨Z283,(R (R (R Z6514 u54 54) u89 89) u118 118),Z283,Z283⟩,⟨Z1376,(R Z7061 u75 75),Z1376,Z1376⟩,⟨Z2202,Z7428,Z2202,Z2202⟩,Z3146⟩,⟨⟨(R u3 Z521 3),(R (R Z6775 u68 68) u75 75),(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u96 Z1601 96),Z7150,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2347,Z7533,Z2347,Z2347⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6858 u54 54) u68 68) u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1856,Z7248,Z1856,Z1856⟩,⟨Z2666,Z7686,Z2666,Z2666⟩,Z3765⟩,⟨⟨Z1133,Z6945,Z1133,Z1133⟩,⟨Z2029,(R Z7340 u75 75),Z2029,Z2029⟩,⟨(R (R Z2968 u50 50) u57 57),Z7775,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z5117⟩⟩,⟨⟨⟨Z320,(R Z6724 u68 68),Z320,Z320⟩,⟨(R u96 Z1456 96),Z7081,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u75 75),Z7453,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3211⟩,⟨⟨Z628,(R Z6796 u68 68),Z628,Z628⟩,⟨(R u96 Z1650 96),(R (R Z7166 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R (R Z7560 u54 54) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3543⟩,⟨⟨Z926,(R (R (R Z6876 u54 54) u68 68) u118 118),Z926,Z926⟩,⟨Z1911,(R (R Z7267 u54 54) u118 118),Z1911,Z1911⟩,⟨(R u49 Z2699 49),(R Z7702 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3842⟩,⟨⟨(R u83 Z1181 83),(R Z6991 u89 89),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2083,(R (R (R Z7357 u54 54) u75 75) u118 118),Z2083,Z2083⟩,⟨(R (R Z3020 u51 51) u57 57),Z7795,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5456,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1189,Z7005,Z1189,Z1189⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7362 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3029,Z7800,Z3029,Z3029⟩⟩,⟨⟨Z336,(R Z6729 u68 68),Z336,Z336⟩,⟨Z1472,(R (R Z7090 u54 54) u118 118),Z1472,Z1472⟩,⟨(R u48 Z2253 48),Z7459,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3248⟩,⟨⟨Z647,(R Z6802 u68 68),Z647,Z647⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7171,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2410 48),(R Z7635 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3560⟩,⟨⟨(R Z932 u81 81),(R Z6881 u68 68),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1922,(R (R Z7273 u54 54) u118 118),Z1922,Z1922⟩,⟨(R u113 Z2724 113),(R (R (R Z7707 u54 54) u89 89) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5745,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1244 96),(R (R Z7028 u54 54) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,(R (R (R Z7378 u54 54) u75 75) u118 118),Z2159,Z2159⟩,⟨Z3080,(R (R Z7824 u54 54) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R Z404 u68 68),(R Z6746 u68 68),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R Z1515 u89 89),(R Z7118 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2302,Z7487,Z2302,Z2302⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z695,(R (R Z6831 u68 68) u89 89),Z695,Z695⟩,⟨Z1759,(R Z7191 u89 89),Z1759,Z1759⟩,⟨(R u112 Z2476 112),Z7652,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3637⟩,⟨⟨Z1030,Z6909,Z1030,Z1030⟩,⟨(R Z1976 u118 118),(R Z7299 u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2835 u115 115),Z7734,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6230,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1348,Z7049,Z1348,Z1348⟩,⟨Z2182,(R Z7400 u89 89),Z2182,Z2182⟩,(R Z3127 u57 57)⟩,⟨⟨Z505,(R Z6763 u68 68),Z505,Z505⟩,⟨(R u96 Z1560 96),Z7138,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2336,(R (R (R Z7517 u54 54) u89 89) u118 118),Z2336,Z2336⟩,Z3428⟩,⟨⟨Z749,(R Z6847 u68 68),Z749,Z749⟩,⟨Z1821,Z7236,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z7672,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3706⟩,⟨⟨(R Z1093 u81 81),(R (R (R Z6927 u54 54) u75 75) u118 118),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2018,(R Z7317 u75 75),Z2018,Z2018⟩,⟨(R u113 Z2924 113),(R (R Z7759 u54 54) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4984⟩⟩,⟨⟨⟨Z288,Z6626,Z288,Z288⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z7067 u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2214,(R Z7434 u89 89),Z2214,Z2214⟩,Z3156⟩,⟨⟨(R Z535 u9 9),(R Z6781 u68 68),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1606 96),Z7155,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),Z7538,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3491⟩,⟨⟨Z883,(R Z6863 u68 68),Z883,Z883⟩,⟨(R Z1870 u68 68),Z7256,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2673,(R Z7691 u89 89),Z2673,Z2673⟩,Z3774⟩,⟨⟨(R Z1145 u118 118),(R (R Z6977 u54 54) u118 118),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u48 Z2050 48),(R (R Z7345 u75 75) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R (R Z7782 u54 54) u118 118),Z2985,Z2985⟩,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u83 Z1193 83),Z7009,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2130,(R Z7366 u75 75),Z2130,Z2130⟩,⟨Z3038,Z7804,Z3038,Z3038⟩⟩,⟨⟨(R Z348 u67 67),(R Z6733 u68 68),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1485,Z7094,Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z7467,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3256⟩,⟨⟨Z656,(R (R Z6818 u68 68) u89 89),Z656,Z656⟩,⟨Z1712,(R Z7176 u75 75),Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R Z7640 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3572⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z6886,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1931,(R (R Z7284 u54 54) u118 118),Z1931,Z1931⟩,⟨Z2787,(R Z7711 u89 89),Z2787,Z2787⟩,Z3866⟩⟩,⟨⟨⟨Z159,(R Z5982 u68 68),Z159,Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7035,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2167,(R (R (R Z7383 u54 54) u75 75) u118 118),Z2167,Z2167⟩,⟨Z3087,(R (R Z7833 u54 54) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z450 65),(R Z6750 u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1523 32),(R (R (R Z7123 u54 54) u89 89) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,Z7503,Z2315,Z2315⟩,Z3328⟩,⟨⟨Z704,(R (R Z6835 u68 68) u89 89),Z704,Z704⟩,⟨Z1763,Z7203,Z1763,Z1763⟩,⟨(R u112 Z2481 112),Z7656,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3654⟩,⟨⟨(R Z1064 u17 17),Z6913,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1991,(R Z7303 u75 75),Z1991,Z1991⟩,⟨Z2840,Z7739,Z2840,Z2840⟩,Z4755⟩⟩,⟨⟨⟨Z261,(R (R (R Z6274 u54 54) u75 75) u118 118),Z261,Z261⟩,⟨Z1353,(R Z7053 u75 75),Z1353,Z1353⟩,⟨Z2186,Z7404,Z2186,Z2186⟩,Z3132⟩,⟨⟨Z509,(R (R (R Z6768 u68 68) u75 75) u89 89),Z509,Z509⟩,⟨(R u32 Z1578 32),Z7142,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,Z7522,Z2340,Z2340⟩,Z3446⟩,⟨⟨(R Z772 u75 75),(R (R (R Z6851 u54 54) u68 68) u118 118),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1839,(R Z7240 u89 89),Z1839,Z1839⟩,⟨(R u113 Z2557 113),(R (R Z7678 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩,⟨⟨Z1100,(R Z6931 u75 75),Z1100,Z1100⟩,⟨Z2022,(R Z7333 u75 75),Z2022,Z2022⟩,⟨(R u113 Z2936 113),Z7763,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5014⟩⟩,⟨⟨⟨Z294,(R Z6716 u68 68),Z294,Z294⟩,⟨(R u96 Z1440 96),Z7072,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R Z7440 u89 89),Z2226,Z2226⟩,Z3190⟩,⟨⟨(R (R Z612 u68 68) u75 75),(R (R (R Z6788 u54 54) u68 68) u118 118),(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u32 Z1642 32),Z7159,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z7544,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3517⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z6869 u54 54) u68 68) u118 118),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7260 u54 54) u118 118),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2677 u115 115),(R Z7695 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3820⟩,⟨⟨Z1164,(R Z6983 u89 89),Z1164,Z1164⟩,⟨(R u112 Z2065 112),(R (R Z7349 u75 75) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2993,(R (R Z7788 u54 54) u118 118),Z2993,Z2993⟩,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5537,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1219 32),Z7014,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2135,(R Z7370 u75 75),Z2135,Z2135⟩,⟨(R Z3047 u115 115),(R (R Z7810 u54 54) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z354,(R Z6738 u68 68),Z354,Z354⟩,⟨Z1501,Z7110,Z1501,Z1501⟩,⟨(R u112 Z2279 112),(R (R Z7474 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3261⟩,⟨⟨Z666,(R Z6822 u68 68),Z666,Z666⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7180 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z7644,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3595⟩,⟨⟨Z989,Z6893,Z989,Z989⟩,⟨Z1957,Z7289,Z1957,Z1957⟩,⟨(R Z2809 u51 51),(R Z7717 u89 89),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3871⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6102,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,Z7041,Z1309,Z1309⟩,⟨Z2171,(R (R (R Z7390 u54 54) u75 75) u118 118),Z2171,Z2171⟩,⟨Z3101,(R (R Z7844 u54 54) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6755 u68 68),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),Z7128,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,Z7508,Z2328,Z2328⟩,Z3357⟩,⟨⟨Z716,(R Z6839 u68 68),Z716,Z716⟩,⟨(R u3 Z1783 3),Z7228,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7660,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3666⟩,⟨⟨Z1070,(R Z6918 u75 75),Z1070,Z1070⟩,⟨Z2007,(R Z7308 u75 75),Z2007,Z2007⟩,⟨Z2876,(R (R Z7743 u54 54) u118 118),Z2876,Z2876⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6366,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1357 u89 89),(R Z7058 u75 75),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2193,Z7424,Z2193,Z2193⟩,Z3143⟩,⟨⟨Z518,(R (R Z6772 u68 68) u75 75),Z518,Z518⟩,⟨(R u32 Z1582 32),(R (R Z7147 u54 54) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,Z7530,Z2344,Z2344⟩,Z3455⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6855 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1847,(R Z7245 u89 89),Z1847,Z1847⟩,⟨Z2647,Z7682,Z2647,Z2647⟩,Z3761⟩,⟨⟨Z1126,Z6937,Z1126,Z1126⟩,⟨Z2026,(R Z7337 u75 75),Z2026,Z2026⟩,⟨Z2959,(R (R Z7771 u54 54) u118 118),Z2959,Z2959⟩,Z5091⟩⟩,⟨⟨⟨Z298,(R Z6721 u68 68),Z298,Z298⟩,⟨(R u96 Z1450 96),Z7078,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2237 u75 75),Z7446,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3206 u118 118)⟩,⟨⟨Z618,(R Z6792 u68 68),Z618,Z618⟩,⟨(R u96 Z1646 96),(R (R Z7163 u54 54) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),(R (R Z7557 u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3525⟩,⟨⟨Z922,(R Z6873 u68 68),Z922,Z922⟩,⟨Z1901,Z7264,Z1901,Z1901⟩,⟨(R u49 Z2693 49),(R Z7699 u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3825⟩,⟨⟨Z1177,(R Z6988 u89 89),Z1177,Z1177⟩,⟨(R u112 Z2073 112),(R Z7353 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2997,Z7792,Z2997,Z2997⟩,Z5365⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5634,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1236 96),Z7019,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,(R Z7374 u75 75),Z2144,Z2144⟩,⟨Z3052,Z7814,Z3052,Z3052⟩⟩,⟨⟨Z383,(R Z6742 u68 68),Z383,Z383⟩,⟨Z1508,Z7114,Z1508,Z1508⟩,⟨(R u112 Z2286 112),(R (R Z7481 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z670,(R Z6827 u68 68),Z670,Z670⟩,⟨Z1752,(R Z7184 u75 75),Z1752,Z1752⟩,⟨(R u48 Z2471 48),Z7648,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3620⟩,⟨⟨(R u83 Z1019 83),Z6898,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R Z1971 u118 118),(R Z7293 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2823,(R (R (R Z7725 u54 54) u89 89) u118 118),Z2823,Z2823⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6197,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1317,Z7045,Z1317,Z1317⟩,⟨Z2178,(R Z7394 u75 75),Z2178,Z2178⟩,⟨Z3109,(R (R Z7848 u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z501,(R (R (R Z6759 u54 54) u68 68) u118 118),Z501,Z501⟩,⟨(R u96 Z1556 96),Z7133,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R Z7512 u89 89),Z2332,Z2332⟩,Z3395⟩,⟨⟨Z721,(R (R (R Z6843 u54 54) u68 68) u118 118),Z721,Z721⟩,⟨(R (R Z1814 u67 67) u115 115),Z7232,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2515 113),Z7665,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3699⟩,⟨⟨Z1083,(R Z6923 u75 75),Z1083,Z1083⟩,⟨Z2014,(R Z7312 u75 75),Z2014,Z2014⟩,⟨(R Z2890 u118 118),Z7747,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4925⟩⟩,⟨⟨⟨Z284,Z6570,Z284,Z284⟩,⟨Z1379,(R Z7062 u75 75),Z1379,Z1379⟩,⟨Z2203,(R (R Z7429 u54 54) u118 118),Z2203,Z2203⟩,Z3152⟩,⟨⟨(R u3 Z529 3),(R (R Z6776 u68 68) u75 75),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1602 96),Z7151,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R (R Z7534 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6859 u68 68),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1858,Z7249,Z1858,Z1858⟩,⟨Z2667,Z7687,Z2667,Z2667⟩,Z3767⟩,⟨⟨Z1138,(R Z6971 u89 89),Z1138,Z1138⟩,⟨Z2030,(R Z7341 u75 75),Z2030,Z2030⟩,⟨(R (R Z2970 u50 50) u57 57),Z7776,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z5122⟩⟩,⟨⟨⟨(R Z324 u5 5),(R Z6725 u68 68),(R Z324 u5 5),(R Z324 u5 5)⟩,⟨(R u96 Z1457 96),Z7083,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u75 75),Z7454,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3222⟩,⟨⟨Z634,(R Z6797 u68 68),Z634,Z634⟩,⟨(R u96 Z1652 96),Z7167,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2399,Z7563,Z2399,Z2399⟩,Z3553⟩,⟨⟨Z927,(R (R (R Z6877 u54 54) u68 68) u118 118),Z927,Z927⟩,⟨Z1913,Z7268,Z1913,Z1913⟩,⟨(R u49 Z2700 49),(R Z7703 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3848⟩,⟨⟨(R u83 Z1185 83),(R (R Z6996 u54 54) u118 118),(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z2084,(R Z7358 u75 75),Z2084,Z2084⟩,⟨(R (R Z3021 u51 51) u57 57),Z7796,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z5436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34114 ok34114)
