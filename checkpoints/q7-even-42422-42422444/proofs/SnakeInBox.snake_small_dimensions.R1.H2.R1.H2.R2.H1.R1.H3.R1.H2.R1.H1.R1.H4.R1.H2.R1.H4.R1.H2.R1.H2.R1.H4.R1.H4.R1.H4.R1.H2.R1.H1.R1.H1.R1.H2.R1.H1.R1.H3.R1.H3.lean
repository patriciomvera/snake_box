import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963883575726948419) (lf 90117) (lf 90117)) (node (lf 93694038668630720082395158) (lf 7305793441184017317910) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 134704738771141) (lf 69827377979451)) (node (node (lf 1237015) (lf 135249460641806) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9076599815166644076580) (lf 1564735) (lf 1564735)) (lf 138003542139083) (lf 3391773)) (node (node (lf 319523) (lf 129756465823826) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 129755928952906) (lf 128106595147973) (lf 128106595147973)) (lf 194620672196642) (lf 3457359)) (node (node (lf 11142328850567662002190) (lf 9224110705267177717774) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 44535523106831) (lf 9076707920249398837318) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510795824) (lf 963849490866397200))) (node (node (node (lf 1006739467) (lf 1135039055815114819) (lf 1006739467) (lf 1006739467)) (node (lf 3825639465) (lf 8707908120375079010326) (lf 3825639465) (lf 3825639465)) (lf 65426780905495) (lf 1139548161054703804)) (node (node (lf 1261056277933662230) (lf 1343524) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 12819226783) (lf 130853024677926) (lf 12819226783) (lf 12819226783)) (lf 9224371956382669815962) (lf 3506473)) (node (node (lf 1324087980348203042) (lf 82472767504396) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829174300683) (lf 130857722298476) (lf 58829174300683) (lf 58829174300683)) (lf 136355079848104) (lf 3440993)) (node (node (lf 7583703057) (lf 7453286324582622838798) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 9003074085033454960744) (lf 122609439694991) (lf 122609439694991)) (lf 2056439) (lf 1134993975838007326))) (node (node (node (lf 112160656195725) (lf 7379535394676855488558) (lf 112160656195725) (lf 112160656195725)) (node (lf 1531963) (lf 130852219371546) (lf 1531963) (lf 1531963)) (lf 9076798002144061571222) (lf 1148555359906676926)) (node (node (lf 102815008792731) (lf 1654858) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 8707809049979369701414) (lf 1613893) (lf 1613893)) (lf 14832738461) (lf 3359035)) (node (node (lf 128104447402149) (lf 135249326424076) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458688581) (lf 8560181060790966075442) (lf 51132458688581) (lf 51132458688581)) (lf 68726792233005) (lf 3211631)) (node (node (lf 102266796671155) (lf 8781596013080202592270) (lf 102266796671155) (lf 102266796671155)) (lf 16174948559) (lf 16712114357) (lf 918829986596020270))) (node (node (node (lf 1225023082331250700) (lf 115458116829196) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 1126004372998078618) (lf 7305658340891777351716) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 14564368537) (lf 3244301)) (node (node (lf 1302559) (lf 108864805060676) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195970) (lf 127556503011396) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 17114587351) (lf 3211591)) (node (node (lf 97318390243469) (lf 9002920912068589207564) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 7748524331441874059332) (lf 121509793849485) (lf 121509793849485)) (lf 69826438324303) (lf 3424633)) (node (node (lf 12416622757) (lf 97866601611286) (lf 12416622757) (lf 12416622757)) (lf 14698602707) (lf 16712130743) (lf 1135007169977540662)))) (node (node (node (node (lf 548875) (lf 1144027563506122819) (lf 548875) (lf 548875)) (node (lf 100617327796375) (lf 7453376400973216923670) (lf 100617327796375) (lf 100617327796375)) (lf 16443482325) (lf 69827243499579)) (node (node (lf 1252030385236410391) (lf 1228822) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341883) (lf 8781596025174830497828) (lf 8523341883) (lf 8523341883)) (lf 138003676356811) (lf 3227941)) (node (node (lf 10773132750418941878306) (lf 130857453863016) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 972891882211819716) (lf 137452510462026) (lf 972891882211819716) (lf 972891882211819716)) (lf 62129453998121) (lf 3227987)) (node (node (lf 131404458745999) (lf 107761669537806) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556239) (lf 9076861042636729712710) (lf 61028197556239) (lf 61028197556239)) (lf 132507192107185) (lf 1143997876692082712))) (node (node (node (lf 5033287691) (lf 1144050653250650147) (lf 5033287691) (lf 5033287691)) (node (lf 8120639529) (lf 9224443976037650251798) (lf 8120639529) (lf 8120639529)) (lf 119311441748167) (lf 2089087)) (node (node (lf 14564139161) (lf 1359910) (lf 14564139161) (lf 14564139161)) (node (lf 1441185969646010416) (lf 8707664934791293583398) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 6241820749) (lf 3522861)) (node (node (lf 100067236446375) (lf 91268860657676) (lf 100067236446375) (lf 100067236446375)) (node (lf 99740291179273090748661770) (lf 134156391448686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315742795) (lf 3162467)) (node (node (lf 11879686313) (lf 9076599803072016171022) (lf 11879686313) (lf 11879686313)) (lf 8191291231262545068174) (lf 2056371) (lf 1080956277062393896))) (node (node (node (lf 25840603766799) (lf 7379535399074901999670) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638576115739) (lf 7231925402294775332890) (lf 34638576115739) (lf 34638576115739)) (lf 5973401685) (lf 3219847)) (node (node (lf 119857371906203) (lf 1949806) (lf 119857371906203) (lf 119857371906203)) (node (lf 11953832472922519257092) (lf 107764085456946) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 6376087631) (lf 3350935)) (node (node (lf 828759099802173604) (lf 8560090967907697573900) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 59928551710733) (lf 9224263847445717893170) (lf 59928551710733) (lf 59928551710733)) (lf 13429788191944845393964) (lf 3441009)) (node (node (lf 33538661834789) (lf 9224416950041839468558) (lf 33538661834789) (lf 33538661834789)) (lf 14027432081) (lf 1135043461982617780) (lf 1116988373153112110))) (node (node (node (lf 114358941237388) (lf 135249326424076) (lf 114358941237388) (lf 114358941237388)) (node (lf 4094074909) (lf 107763145932836) (lf 4094074909) (lf 4094074909)) (lf 1794139) (lf 3211543)) (node (node (lf 105014032031895) (lf 135253084520516) (lf 105014032031895) (lf 105014032031895)) (node (lf 14430052551) (lf 135253084520516) (lf 14430052551) (lf 14430052551)) (lf 17114587295) (lf 3342663)) (node (node (lf 130304812884133) (lf 9076897039547911536652) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 9002902928456405270596) (lf 130306155323533) (lf 130306155323533)) (lf 13503584177088541573198) (lf 3219847)) (node (node (lf 16443154597) (lf 115458787917846) (lf 16443154597) (lf 16443154597)) (lf 64327403610195) (lf 2039929) (lf 963872580610506787)))) (node (node (node (node (lf 4630814725) (lf 1135024762163740707) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925142) (lf 8707773012386257649686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 48934106587159) (lf 13946297033705294348346)) (node (node (lf 10671562903) (lf 115458787917846) (lf 10671562903) (lf 10671562903)) (node (lf 8523341871) (lf 9224480012531250675748) (lf 8523341871) (lf 8523341871)) (lf 120410684874907) (lf 3211559)) (node (node (lf 99517413531813) (lf 135255768875116) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874766045380) (lf 134154512400466) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1621357445551554600) (lf 3391829)) (node (node (lf 1071961176664227982) (lf 127552879132686) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858300615) (lf 9224416983027188301898) (lf 114912858300615) (lf 114912858300615)) (lf 1085498367919587504) (lf 783713201077731358))) (node (node (node (lf 24740152582149) (lf 7379535378184181071888) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416639129) (lf 90170288537626) (lf 12416639129) (lf 12416639129)) (lf 122609976631495) (lf 14093884494345342271550)) (node (node (lf 32437673615371) (lf 127554489745446) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548473) (lf 8707745999584586399782) (lf 1548473) (lf 1548473)) (lf 14832853205) (lf 3227955)) (node (node (lf 57727112241189) (lf 107761535320076) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593524939) (lf 137455329034356) (lf 119860593524939) (lf 119860593524939)) (lf 1941613) (lf 3309923)) (node (node (lf 16174686377) (lf 8781532962685419290638) (lf 16174686377) (lf 16174686377)) (lf 5436465169) (lf 68727597867093) (lf 837764093187670060))) (node (node (node (lf 43433863667727) (lf 9372081014206750490710) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916399648923) (lf 7748515301152875118618) (lf 103916399648923) (lf 103916399648923)) (lf 5973286937) (lf 3293443)) (node (node (lf 1279072875734867980) (lf 107764085456946) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 116561924391109) (lf 129754318340146) (lf 116561924391109) (lf 116561924391109)) (lf 8523604055) (lf 3473729)) (node (node (lf 1417261) (lf 8560172032700990390284) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 9224281861844227407922) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 138554573168844) (lf 3228021)) (node (node (lf 64325524299813) (lf 84672461881366) (lf 64325524299813) (lf 64325524299813)) (lf 1728595) (lf 66528440148023) (lf 1116991671687872547))) (node (node (node (lf 12147990681) (lf 91268994875406) (lf 12147990681) (lf 12147990681)) (node (lf 12685107373) (lf 129753378816036) (lf 12685107373) (lf 12685107373)) (lf 67626072694859) (lf 3375385)) (node (node (lf 122608365592727) (lf 137452242026566) (lf 122608365592727) (lf 122608365592727)) (node (lf 48933166964805) (lf 127556637229126) (lf 48933166964805) (lf 48933166964805)) (lf 1827033) (lf 3162443)) (node (node (lf 1062952877965025444) (lf 8559964868217642598414) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306960629901) (lf 9076743947946906239044) (lf 130306960629901) (lf 130306960629901)) (lf 139654084813006) (lf 3359103)) (node (node (lf 31339772796951) (lf 134150485868566) (lf 31339772796951) (lf 31339772796951)) (lf 12544308438262711230532) (lf 136905775456473) (lf 1135009369000796218)))) (node (node (node (node (lf 1368215) (lf 1117012562409111587) (lf 1368215) (lf 1368215)) (node (lf 3825655861) (lf 9224281846451064619030) (lf 3825655861) (lf 3825655861)) (lf 65426781003847) (lf 1144052860663316666)) (node (node (lf 14429708439) (lf 90170288537626) (lf 14429708439) (lf 14429708439)) (node (lf 17114325179) (lf 111061815083046) (lf 17114325179) (lf 17114325179)) (lf 8191345281055680184474) (lf 3326247)) (node (node (lf 12081004709) (lf 78074720927756) (lf 12081004709) (lf 12081004709)) (node (lf 50032947060747) (lf 130857453863016) (lf 50032947060747) (lf 50032947060747)) (lf 136904835670185) (lf 3490139)) (node (node (lf 3288719377) (lf 135249460641806) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 9224435001823744327762) (lf 122609439695047) (lf 122609439695047)) (lf 2023669) (lf 954849988058832926))) (node (node (node (lf 112710479126669) (lf 7379535385880762466334) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622837) (lf 108861986488346) (lf 16711622837) (lf 16711622837)) (lf 118211661586583) (lf 140204310257855)) (node (node (lf 10404368998033204142090) (lf 137450094542886) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 565315) (lf 8781541983078813581350) (lf 565315) (lf 565315)) (lf 14832804045) (lf 3375413)) (node (node (lf 10920940896786848227366) (lf 127552744914956) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14631420107) (lf 8707746006181656166450) (lf 14631420107) (lf 14631420107)) (lf 59930564993069) (lf 3309929)) (node (node (lf 1378131176279400482) (lf 7748542316153569624078) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 7583965257) (lf 1675407239156768852) (lf 1144008871808360492))) (node (node (node (lf 11745239183) (lf 90169349013516) (lf 11745239183) (lf 11745239183)) (node (lf 138001260109979) (lf 9002920919765170602010) (lf 138001260109979) (lf 138001260109979)) (lf 16711885015) (lf 3449251)) (node (node (lf 121506572230797) (lf 127555295051826) (lf 121506572230797) (lf 121506572230797)) (node (lf 14228750533) (lf 137450899849266) (lf 14228750533) (lf 14228750533)) (lf 14967070927) (lf 3260741)) (node (node (lf 59926403915789) (lf 9002902897670079692812) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 9224434984231558283314) (lf 121509793849541) (lf 121509793849541)) (lf 1957999) (lf 3252619)) (node (node (lf 12416622771) (lf 7305649325995941199894) (lf 12416622771) (lf 12416622771)) (lf 1522266157712302146) (lf 1684412239320891446) (lf 954863182198366262))) (node (node (node (lf 12080873624) (lf 115458251046926) (lf 12080873624) (lf 12080873624)) (node (lf 16980091061) (lf 7231925407792333471780) (lf 16980091061) (lf 16980091061)) (lf 104576584825608357357961290) (lf 3522841)) (node (node (lf 999903581552459926) (lf 130855440597066) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99135754527527676485877828) (lf 135253218738246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1777873) (lf 3293515)) (node (node (lf 1433647) (lf 84671925010446) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8560199086184591867974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139654017433774) (lf 711647910458277904)) (node (node (lf 30239992635415) (lf 7305712376390724501526) (lf 30239992635415) (lf 30239992635415)) (lf 14832804051) (lf 1121531562716496056) (lf 1080976068271767619))))) (node (node (node (node (node (lf 286725) (lf 1080977167783411779) (lf 286725) (lf 286725)) (node (lf 135802102669479) (lf 7748515298953851863062) (lf 135802102669479) (lf 135802102669479)) (lf 14564368581) (lf 68727732002875)) (node (node (lf 47830836387863) (lf 137448483930126) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 9224173767756588924964) (lf 4228341815) (lf 4228341815)) (lf 121510733373595) (lf 3490079)) (node (node (lf 417827) (lf 130855977467986) (lf 417827) (lf 417827)) (node (lf 128107668906183) (lf 130855440597066) (lf 128107668906183) (lf 128107668906183)) (lf 1908841) (lf 3490127)) (node (node (lf 131403519221927) (lf 91268994875406) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556295) (lf 9224281872839343685702) (lf 61028197556295) (lf 61028197556295)) (lf 13577312604388730732592) (lf 1080943082922860560))) (node (node (node (lf 1812045835) (lf 1144046255204073539) (lf 1812045835) (lf 1812045835)) (node (lf 3825639449) (lf 9224416954439885979670) (lf 3825639449) (lf 3825639449)) (lf 103366625961301253300994070) (lf 1139548161054572732)) (node (node (lf 153937533927449) (lf 97867541135396) (lf 153937533927449) (lf 153937533927449)) (node (lf 17114325167) (lf 134151559610406) (lf 17114325167) (lf 17114325167)) (lf 6241869909) (lf 3391789)) (node (node (lf 100617059377319) (lf 7453160222693544607756) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979607051) (lf 134156257230956) (lf 58829979607051) (lf 58829979607051)) (lf 1117024664621220008) (lf 3473761)) (node (node (lf 11879702701) (lf 8560090969007209201678) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 9224471042715391262824) (lf 131405532717199) (lf 131405532717199)) (lf 2023635) (lf 1144001175226966046))) (node (node (node (lf 112161729937549) (lf 7527172397661583638574) (lf 112161729937549) (lf 112161729937549)) (node (lf 33539064487963) (lf 134150754304026) (lf 33539064487963) (lf 33539064487963)) (lf 9076770979996205891734) (lf 3162371)) (node (node (lf 120407194837147) (lf 1720402) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 9002956955159259398182) (lf 46734412161093) (lf 46734412161093)) (lf 16980353181) (lf 3440955)) (node (node (lf 128104984289447) (lf 137448349712396) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710789) (lf 8707755013380910923826) (lf 59928551710789) (lf 59928551710789)) (lf 13429788193594314408012) (lf 3244399)) (node (node (lf 1482805) (lf 9002956941965119864846) (lf 1482805) (lf 1482805)) (lf 14027448465) (lf 16443416757) (lf 927837185984978990))) (node (node (node (lf 97316511015053) (lf 127552744914956) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094124085) (lf 7748380198661611896868) (lf 4094124085) (lf 4094124085)) (lf 16711885001) (lf 3244303)) (node (node (lf 17044242358287) (lf 115461874925636) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757849154) (lf 129755526299716) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 14967038111) (lf 3227975)) (node (node (lf 130304007577765) (lf 9076707888363561631756) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 8560181070686570725444) (lf 130305886871693) (lf 130305886871693)) (lf 69826438324271) (lf 3449251)) (node (node (lf 134702591025317) (lf 107762206408726) (lf 134702591025317) (lf 134702591025317)) (lf 119861130461395) (lf 17114783927) (lf 1144014369366392867)))) (node (node (node (node (lf 1161964990027087876) (lf 1144030862041055299) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 135802505322663) (lf 8707754997987748134934) (lf 135802505322663) (lf 135802505322663)) (lf 16443416773) (lf 67627146502203)) (node (node (lf 1252047977422454807) (lf 97866601611286) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309039) (lf 9224416962136467374116) (lf 4228309039) (lf 4228309039)) (lf 122610245001371) (lf 3260709)) (node (node (lf 10773096719422698307588) (lf 134155988795496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044949476249747652) (lf 127557442535506) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 66527500509225) (lf 3277139)) (node (node (lf 855780697969049742) (lf 108861181181966) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197523471) (lf 9076743951245441122378) (lf 61028197523471) (lf 61028197523471)) (lf 132507192074449) (lf 837755297094647836))) (node (node (node (lf 5033385995) (lf 1144050653250650179) (lf 5033385995) (lf 5033385995)) (node (lf 8120639513) (lf 9076897045045469675542) (lf 8120639513) (lf 8120639513)) (lf 135804250415315) (lf 69827243729007)) (node (node (lf 118759605084310) (lf 97867675353126) (lf 118759605084310) (lf 118759605084310)) (node (lf 1564861) (lf 9224173768856100552742) (lf 1564861) (lf 1564861)) (lf 8389369941) (lf 3359023)) (node (node (lf 1384489) (lf 7305658327697637818380) (lf 1384489) (lf 1384489)) (node (lf 99740291233316286277107722) (lf 135255903092846) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8255299691) (lf 3195235)) (node (node (lf 11879686289) (lf 9224173755661961019406) (lf 11879686289) (lf 11879686289)) (lf 8781650092566125265038) (lf 1728691) (lf 1116985074618007587))) (node (node (node (lf 43432789811215) (lf 7896107285733515526202) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624193450035) (lf 7305712378589747757082) (lf 67624193450035) (lf 67624193450035)) (lf 5973401673) (lf 3227907)) (node (node (lf 119859250954395) (lf 1998964) (lf 119859250954395) (lf 119859250954395)) (node (lf 11953868501719538221060) (lf 108863597101106) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8523604059) (lf 3375425)) (node (node (lf 1044931881915957412) (lf 8707664920497642422284) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 51132458639373) (lf 8560199075189475590194) (lf 51132458639373) (lf 51132458639373)) (lf 139104396091597) (lf 3457393)) (node (node (lf 64325524299827) (lf 9224443971639603740686) (lf 64325524299827) (lf 64325524299827)) (lf 16174948553) (lf 2023543) (lf 1135002771931029550))) (node (node (node (lf 936845489248256140) (lf 137448349712396) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8389107765) (lf 108862657576996) (lf 8389107765) (lf 8389107765)) (lf 51133398278171) (lf 3277079)) (node (node (lf 122606218076311) (lf 137452107808836) (lf 122606218076311) (lf 122606218076311)) (node (lf 14430101703) (lf 137452107808836) (lf 14430101703) (lf 14430101703)) (lf 9371950412022486253726) (lf 3424585)) (node (node (lf 130303739076749) (lf 6051207674188580175886) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 9076689904751377694788) (lf 130306960629957) (lf 130306960629957)) (lf 13503521126143666798638) (lf 3244411)) (node (node (lf 9002857885867424759972) (lf 127553416003606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 51132995625029) (lf 66528440393833) (lf 963872580610580538)))) (node (node (node (node (lf 1237135) (lf 1135024762163740739) (lf 1237135) (lf 1237135)) (node (lf 9076626847213796245654) (lf 8781559988681230073878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 65426915254343) (lf 13946306040904549089338)) (node (node (lf 118208171548823) (lf 127553416003606) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 97867675353126) (lf 12819325111) (lf 12819325111)) (lf 138003407855771) (lf 3227943)) (node (node (lf 98967590600869) (lf 137454792163436) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663051) (lf 135254024044626) (lf 1663051) (lf 1663051)) (lf 1621361843598065704) (lf 3359063)) (node (node (lf 1450033) (lf 129751902421006) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 9224471026222716846154) (lf 131405666967755) (lf 131405666967755)) (lf 1085498367919390896) (lf 810734798842003486))) (node (node (node (lf 42334217707533) (lf 9298275985030361579536) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 91269800181786) (lf 16711622839) (lf 16711622839)) (lf 135804653068499) (lf 140204578889967)) (node (node (lf 50029859659787) (lf 130853024677926) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548465) (lf 9224254833649393369126) (lf 1548465) (lf 1548465)) (lf 14832853197) (lf 3277107)) (node (node (lf 57727649128487) (lf 108861046964236) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860593524939) (lf 137455463252086) (lf 119860593524939) (lf 119860593524939)) (lf 68727060930667) (lf 3342691)) (node (node (lf 16174686353) (lf 9002893891570336563214) (lf 16174686353) (lf 16174686353)) (lf 5436448841) (lf 68727597867061) (lf 918828887084392492))) (node (node (node (lf 9961593097067841052682) (lf 78074720927756) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 138001394393243) (lf 8781532969282489057306) (lf 138001394393243) (lf 138001394393243)) (lf 8120901657) (lf 3318163)) (node (node (lf 10537361549) (lf 108863597101106) (lf 10537361549) (lf 10537361549)) (node (lf 116561924391109) (lf 130853829984306) (lf 116561924391109) (lf 116561924391109)) (lf 6376054815) (lf 3522881)) (node (node (lf 26941055082509) (lf 9002893890470824935436) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 8707908135768241799218) (lf 114912724082885) (lf 114912724082885)) (lf 138554573168812) (lf 3277173)) (node (node (lf 11363464596172608782372) (lf 7748326147769501958166) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 50033618231379) (lf 69826975031351) (lf 1144013269854871604))) (node (node (node (lf 14295474329) (lf 1163278) (lf 14295474329) (lf 14295474329)) (node (lf 12685107357) (lf 130852890460196) (lf 12685107357) (lf 12685107357)) (lf 50033349713947) (lf 3408153)) (node (node (lf 122608365592719) (lf 115462277578826) (lf 122608365592719) (lf 122608365592719)) (node (lf 57729259987013) (lf 129755660517446) (lf 57729259987013) (lf 57729259987013)) (lf 1827025) (lf 3195211)) (node (node (lf 1062946280693858444) (lf 9002686725987477143566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 9003083072441500418116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139654084812974) (lf 3383707)) (node (node (lf 31339772698647) (lf 135249997512726) (lf 31339772698647) (lf 31339772698647)) (lf 119311307530437) (lf 136905641238745) (lf 1144016568389754938)))) (node (node (node (node (lf 1630359) (lf 1117012562409111619) (lf 1630359) (lf 1630359)) (node (lf 3825655849) (lf 8781596017478249103382) (lf 3825655849) (lf 3825655849)) (lf 47834326425623) (lf 68727732084845)) (node (node (lf 963870386419859607) (lf 91269800181786) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292335) (lf 115459861659686) (lf 12819292335) (lf 12819292335)) (lf 9224371956933029675162) (lf 3408169)) (node (node (lf 1368103) (lf 7453124193896525578252) (lf 1368103) (lf 1368103)) (node (lf 58829040082955) (lf 134155988795496) (lf 58829040082955) (lf 58829040082955)) (lf 136355549880520) (lf 3318163)) (node (node (lf 3288703017) (lf 137448483930126) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717255) (lf 9076870056433054236754) (lf 131405532717255) (lf 131405532717255)) (lf 2056437) (lf 963857187447791646))) (node (node (node (lf 112711552868493) (lf 9297996769550045495326) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416524441) (lf 111061009776666) (lf 12416524441) (lf 12416524441)) (lf 135804653068487) (lf 140203773386943)) (node (node (lf 10404369013426501156891) (lf 1458226) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 581699) (lf 9002902911963730853926) (lf 581699) (lf 581699)) (lf 16980353237) (lf 3391797)) (node (node (lf 10920940896786848227364) (lf 129751768203276) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1679437) (lf 9002893911361545863218) (lf 1679437) (lf 1679437)) (lf 68727060930637) (lf 3342697)) (node (node (lf 1378133375302656034) (lf 8560199055398266290190) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 7583965201) (lf 1675407239156768820) (lf 819750794189783086))) (node (node (node (lf 13892722831) (lf 1146892) (lf 13892722831) (lf 13892722831)) (node (lf 1126004373065261234) (lf 8781596019677272358938) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 14564384921) (lf 3482023)) (node (node (lf 12684861581) (lf 130853829984306) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 108864805060676) (lf 1630279) (lf 1630279)) (lf 17114587355) (lf 3293509)) (node (node (lf 59927477723149) (lf 9076689873965052117004) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886871749) (lf 9224443991430813040690) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574827) (lf 3277175)) (node (node (lf 12685058227) (lf 9076536757075279380502) (lf 12685058227) (lf 12685058227)) (lf 1522266157846519874) (lf 1684415537855774774) (lf 963870381587218467))) (node (node (node (lf 14228357272) (lf 127552879132686) (lf 14228357272) (lf 14228357272)) (node (lf 12684992669) (lf 7305712384087305895972) (lf 12684992669) (lf 12684992669)) (lf 104576584825608357357895706) (lf 3244315)) (node (node (lf 999903581552459918) (lf 134153975529546) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12101532535098593321030) (lf 137452242026566) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 122060556402896) (lf 3342667)) (node (node (lf 26941189316623) (lf 90169483231246) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 8707773038774536716358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974385) (lf 783705504496336912)) (node (node (lf 65424633258023) (lf 7748434234160559046678) (lf 65424633258023) (lf 65424633258023)) (lf 134704470319301) (lf 1121530463204868280) (lf 1135019264605519907))))) (node (node (node (node (node (lf 548869) (lf 1117005965339246659) (lf 548869) (lf 548869)) (node (lf 105015642841255) (lf 9002893895968383074326) (lf 105015642841255) (lf 105015642841255)) (lf 16443449557) (lf 68727731871803)) (node (node (lf 47832447000599) (lf 90170020102166) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 7305793448880598712356) (lf 4228341807) (lf 4228341807)) (lf 122610245066955) (lf 3178789)) (node (node (lf 1351717) (lf 134154512400466) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 134153975529546) (lf 128107132035269) (lf 128107132035269)) (lf 66528037642313) (lf 3162451)) (node (node (lf 131403519221903) (lf 7453232281387094294542) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 9224317901636362715206) (lf 43435743043599) (lf 43435743043599)) (lf 132507192107241) (lf 1143993478645571600))) (node (node (node (lf 5033271307) (lf 1135043453861691427) (lf 5033271307) (lf 5033271307)) (node (lf 8120639541) (lf 9224434968838395494422) (lf 8120639541) (lf 8120639541)) (lf 103367511432038939215151126) (lf 1139548160517701820)) (node (node (lf 12416393367) (lf 107763145932836) (lf 12416393367) (lf 12416393367)) (node (lf 17114325151) (lf 135251071254566) (lf 17114325151) (lf 17114325151)) (lf 6241869901) (lf 3457325)) (node (node (lf 11745435815) (lf 84671790792716) (lf 11745435815) (lf 11745435815)) (node (lf 99740291233317385855918146) (lf 135255768875116) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 7449976939) (lf 3514795)) (node (node (lf 11879702697) (lf 8707664921597154050062) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 9224471046013926146158) (lf 131406606491847) (lf 131406606491847)) (lf 2023603) (lf 783718698635870248))) (node (node (node (lf 112161730035853) (lf 8855337970971087274030) (lf 112161730035853) (lf 112161730035853)) (node (lf 67624059232307) (lf 135250265948186) (lf 67624059232307) (lf 67624059232307)) (lf 9076798002144061472918) (lf 3187075)) (node (node (lf 120409073885339) (lf 1900648) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734143692805) (lf 9076743931454231822374) (lf 46734143692805) (lf 46734143692805)) (lf 1826911) (lf 3473723)) (node (node (lf 128104984289445) (lf 7305712370893166362636) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 9002902918560800620594) (lf 42336231399437) (lf 42336231399437)) (lf 13429788193594314407980) (lf 3285391)) (node (node (lf 31339638579237) (lf 9076743918260092289038) (lf 31339638579237) (lf 31339638579237)) (lf 14027432137) (lf 136905641074869) (lf 963865983540813870))) (node (node (node (lf 114908697059469) (lf 129751768203276) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094124077) (lf 9002758795676143108132) (lf 4094124077) (lf 4094124077)) (lf 14564270233) (lf 3293455)) (node (node (lf 10551960982613777399822) (lf 127556503011396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 118211393167559) (lf 130855037943876) (lf 118211393167559) (lf 118211393167559)) (lf 17114587343) (lf 3260743)) (node (node (lf 130304007577741) (lf 8707908114877520871436) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 8707755023276515573828) (lf 130306155323589) (lf 130306155323589)) (lf 61030076637231) (lf 3506553)) (node (node (lf 16443187381) (lf 108861718052886) (lf 16443187381) (lf 16443187381)) (lf 1744981) (lf 140204310192311) (lf 1144014369366499382)))) (node (node (node (node (lf 2483134469) (lf 1117010363385823267) (lf 2483134469) (lf 2483134469)) (node (lf 7010591510958326464662) (lf 7748542320551616135190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9003002018649834406084) (lf 13946306041455445885018)) (node (node (lf 1252047979033067543) (lf 107762206408726) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 9224443983734231646244) (lf 8523341879) (lf 8523341879)) (lf 138003676356763) (lf 3309861)) (node (node (lf 10773132748219717271556) (lf 135255500439656) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1044953874296258756) (lf 129756465823826) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1621361844068098120) (lf 3293523)) (node (node (lf 1071961176731410598) (lf 111060204470286) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100949364644900102929465414) (lf 8707908148962381332554) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192074417) (lf 1116978477548199964))) (node (node (node (lf 1155085) (lf 1144052852273938499) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 9224470997635414523926) (lf 12416639157) (lf 12416639157)) (lf 119311441748119) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 107763280150566) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 7305793449980110340134) (lf 1564857) (lf 1564857)) (lf 8389369933) (lf 3162419)) (node (node (lf 26940786663461) (lf 9002758782482003574796) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 137454926381166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449960523) (lf 3228003)) (node (node (lf 16174686381) (lf 7305793436785970806798) (lf 16174686381) (lf 16174686381)) (lf 5436465225) (lf 1126035163149123762) (lf 1116985074618228776))) (node (node (node (lf 43433863553039) (lf 9150666042126304673878) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924949019) (lf 8781451904489196240922) (lf 67623924949019) (lf 67623924949019)) (lf 5973401625) (lf 3252619)) (node (node (lf 119859250970779) (lf 2015350) (lf 119859250970779) (lf 119859250970779)) (node (lf 11953868503918561476612) (lf 111062620389426) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 6376087583) (lf 3408193)) (node (node (lf 1044936279962468516) (lf 9002812825677532119052) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 8707773027779420438578) (lf 59928551661581) (lf 59928551661581)) (lf 132507057627309) (lf 3482023)) (node (node (lf 64324987412517) (lf 9224470993237368012814) (lf 64324987412517) (lf 64324987412517)) (lf 14027399313) (lf 69827109511255) (lf 1144009971319988270))) (node (node (node (lf 114361021636750) (lf 82472901722126) (lf 114361021636750) (lf 114361021636750)) (node (lf 8389107757) (lf 111061680865316) (lf 8389107757) (lf 8389107757)) (lf 52232909905995) (lf 3293463)) (node (node (lf 105014032031887) (lf 111063962566726) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661570236615) (lf 111063962566726) (lf 117661570236615) (lf 117661570236615)) (lf 1585318752055656528) (lf 3457353)) (node (node (lf 130304812884109) (lf 82472901722126) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793800333) (lf 9224263857341322543172) (lf 121509793800333) (lf 121509793800333)) (lf 13503584176538449985582) (lf 3277179)) (node (node (lf 1499191) (lf 129752439291926) (lf 1499191) (lf 1499191)) (lf 64327672045651) (lf 13872496543863466033208) (lf 981886979388497978)))) (node (node (node (node (lf 1368207) (lf 1144031961552699427) (lf 1368207) (lf 1368207)) (node (lf 9076653869361651826838) (lf 9002920917566147346454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 65427317907539) (lf 139105067032763)) (node (node (lf 12282175639) (lf 135249997512726) (lf 12282175639) (lf 12282175639)) (node (lf 12819325103) (lf 107763280150566) (lf 12819325103) (lf 12819325103)) (lf 138003407790235) (lf 3260711)) (node (node (lf 11544101029) (lf 137455329034356) (lf 11544101029) (lf 11544101029)) (node (lf 58829174317131) (lf 137453047332946) (lf 58829174317131) (lf 58829174317131)) (lf 136905372803273) (lf 3490135)) (node (node (lf 3288719405) (lf 130851414065166) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 9076843034835289964626) (lf 114912858300559) (lf 114912858300559)) (lf 1085498367650955440) (lf 837756396606275614))) (node (node (node (lf 81000834017453136196747268) (lf 8855220868584682405918) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622761) (lf 97866870046746) (lf 12416622761) (lf 12416622761)) (lf 122609976631447) (lf 140204578824415)) (node (node (lf 50031738740763) (lf 134151559610406) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 7453376409769309945894) (lf 1515697) (lf 1515697)) (lf 16980353243) (lf 3309875)) (node (node (lf 57728185999399) (lf 111060070252556) (lf 57728185999399) (lf 57728185999399)) (node (lf 13826097355) (lf 7305793456577180106802) (lf 13826097355) (lf 13826097355)) (lf 68726792478797) (lf 3178857)) (node (node (lf 1466419) (lf 9002902898769591320590) (lf 1466419) (lf 1466419)) (lf 7583965261) (lf 66528305913909) (lf 1080958476085649452))) (node (node (node (lf 9961593105864873598986) (lf 82472767504396) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 105015911276699) (lf 9002893898167406329882) (lf 105015911276699) (lf 105015911276699)) (lf 14564384981) (lf 3326211)) (node (node (lf 12684861595) (lf 111062620389426) (lf 12684861595) (lf 12684861595)) (node (lf 13691846853) (lf 134152364916786) (lf 13691846853) (lf 13691846853)) (lf 8523604047) (lf 3547567)) (node (node (lf 59926672416781) (lf 7453376395475658784780) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323595) (lf 9003056040948131495986) (lf 130306155323595) (lf 130306155323595)) (lf 131957301805228) (lf 3309941)) (node (node (lf 11363716799950966136868) (lf 90170020102166) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 12470404365078758056002) (lf 1684415537923154006) (lf 837769590745808950))) (node (node (node (lf 14295670937) (lf 97866064740366) (lf 14295670937) (lf 14295670937)) (node (lf 12685058221) (lf 135250937036836) (lf 12685058221) (lf 12685058221)) (lf 67626072694811) (lf 3424537)) (node (node (lf 855771350710796430) (lf 127556905664586) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729796874311) (lf 130855172161606) (lf 57729796874311) (lf 57729796874311)) (lf 1810649) (lf 3244363)) (node (node (lf 1062952877965025420) (lf 9076473702282449567758) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707800064226900869260) (lf 9224471022924181962820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131957436039342) (lf 3506559)) (node (node (lf 34638307680295) (lf 137449020801046) (lf 34638307680295) (lf 34638307680295)) (lf 14564368595) (lf 1121531563521933528) (lf 1080973869248479299)))) (node (node (node (node (lf 1630375) (lf 1144034160575987779) (lf 1630375) (lf 1630375)) (node (lf 3825655833) (lf 9002956946363166375958) (lf 3825655833) (lf 3825655833)) (lf 65426781003799) (lf 139105067245805)) (node (node (lf 1253401) (lf 1261594) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 127554489745446) (lf 12819292319) (lf 12819292319)) (lf 9224371956933029609626) (lf 3424553)) (node (node (lf 1324083581899038754) (lf 8559928838321111941132) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829979639883) (lf 135255500439656) (lf 58829979639883) (lf 58829979639883)) (lf 136355549880488) (lf 3375457)) (node (node (lf 7583703085) (lf 7231925395697705566222) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 9076897078030818508882) (lf 113813078204559) (lf 113813078204559)) (lf 2007251) (lf 1080950779504255006))) (node (node (node (lf 112711552966797) (lf 9297942731852075089960) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622825) (lf 115459056353306) (lf 16711622825) (lf 16711622825)) (lf 122609976533143) (lf 1148555360443678942)) (node (node (lf 10404369013426366930954) (lf 1605700) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 614467) (lf 8781559997477323096102) (lf 614467) (lf 614467)) (lf 14832803997) (lf 3473717)) (node (node (lf 97318121824421) (lf 130851279847436) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 9224254840246463135794) (lf 44535388921925) (lf 44535388921925)) (lf 68727060930605) (lf 3178861)) (node (node (lf 1378133375436873762) (lf 9224281842053018107918) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 14027448525) (lf 1675407238955171892) (lf 837765192699297838))) (node (node (node (lf 13892837519) (lf 97865930522636) (lf 13892837519) (lf 13892837519)) (node (lf 1126004373065261210) (lf 9076743924857162055706) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14564368585) (lf 3547567)) (node (node (lf 14832345229) (lf 135251876560946) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 111063828348996) (lf 47834058006599) (lf 47834058006599)) (lf 14967070879) (lf 3342661)) (node (node (lf 11068532865974057410572) (lf 7748542315054057996300) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 112713566560397) (lf 9224480020227832070194) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574799) (lf 3309943)) (node (node (lf 12148170917) (lf 9224110709665224228886) (lf 12148170917) (lf 12148170917)) (lf 120410953392339) (lf 17114800375) (lf 1116992771199516707))) (node (node (node (lf 14228553880) (lf 129751902421006) (lf 14228553880) (lf 14228553880)) (node (lf 16980091053) (lf 7748434241857140441124) (lf 16980091053) (lf 16980091053)) (lf 121510733439179) (lf 3277083)) (node (node (lf 999903581552427150) (lf 135253487173706) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 114912455614661) (lf 115462277578826) (lf 114912455614661) (lf 114912455614661)) (lf 876611) (lf 3490125)) (node (node (lf 34637770711055) (lf 6567779558648170446862) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 8781560015069509140550) (lf 1695823) (lf 1695823)) (lf 62129856946281) (lf 837748700024881168)) (node (node (lf 65424633258007) (lf 9076599807470062682134) (lf 65424633258007) (lf 65424633258007)) (lf 14295916741) (lf 2056315) (lf 1135019264605519939))))) (node (node (node (node (node (lf 286731) (lf 1135020364117164099) (lf 286731) (lf 286731)) (node (lf 105015642841239) (lf 9076680872263355498518) (lf 105015642841239) (lf 105015642841239)) (lf 14832804037) (lf 69827243630683)) (node (node (lf 47832447049751) (lf 91269531746326) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341791) (lf 7453376408669798318116) (lf 4228341791) (lf 4228341791)) (lf 122610245066907) (lf 3195173)) (node (node (lf 29139809902597) (lf 135254024044626) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906181) (lf 135253487173706) (lf 128107668906181) (lf 128107668906181)) (lf 66528037642281) (lf 3195219)) (node (node (lf 131404458746023) (lf 97866064740366) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534031) (lf 9003074066341757288518) (lf 52232104534031) (lf 52232104534031)) (lf 132507192107217) (lf 783709902542848024))) (node (node (node (lf 1812062219) (lf 1135043453861691459) (lf 1812062219) (lf 1812062219)) (node (lf 3825541145) (lf 9076870023447705403414) (lf 3825541145) (lf 3825541145)) (lf 103367511432038939215052822) (lf 1139544861982818492)) (node (node (lf 14563877015) (lf 115459727441956) (lf 14563877015) (lf 14563877015)) (node (lf 9371806279240076607646) (lf 137450094542886) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8389369947) (lf 3506477)) (node (node (lf 12282306727) (lf 90169349013516) (lf 12282306727) (lf 12282306727)) (node (lf 99739700883462732043010058) (lf 137454792163436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8255283307) (lf 3539297)) (node (node (lf 16174686383) (lf 8781451897892126474254) (lf 16174686383) (lf 16174686383)) (lf 131406606491791) (lf 2056403) (lf 900812289283219496))) (node (node (node (lf 1171471) (lf 9298059828740921819182) (lf 1171471) (lf 1171471)) (node (lf 67624059232283) (lf 137449289236506) (lf 67624059232283) (lf 67624059232283)) (lf 9076798001593970114710) (lf 3195139)) (node (node (lf 102265185861787) (lf 1933420) (lf 102265185861787) (lf 102265185861787)) (node (lf 46734412128261) (lf 9003074048749571244070) (lf 46734412128261) (lf 46734412128261)) (lf 6376087639) (lf 3506491)) (node (node (lf 128105521160357) (lf 7453286323483111211020) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625469003) (lf 9076689894855773044786) (lf 59929625469003) (lf 59929625469003)) (lf 13429734148749316948012) (lf 3309935)) (node (node (lf 64325255864371) (lf 9224317870850037137422) (lf 64325255864371) (lf 64325255864371)) (lf 16174948557) (lf 139104664330421) (lf 1080959575597277230))) (node (node (node (lf 96766755192972) (lf 134149814779916) (lf 96766755192972) (lf 96766755192972)) (node (lf 4094074925) (lf 97867541135396) (lf 4094074925) (lf 4094074925)) (lf 16711884953) (lf 3440913)) (node (node (lf 87421577519247) (lf 134153572876356) (lf 87421577519247) (lf 87421577519247)) (node (lf 13893181639) (lf 134153572876356) (lf 13893181639) (lf 13893181639)) (lf 14966972575) (lf 3293511)) (node (node (lf 103915460010125) (lf 9003074034455920082956) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 8781541999571487998020) (lf 114912724033677) (lf 114912724033677)) (lf 69826438094895) (lf 3187075)) (node (node (lf 12685058213) (lf 111060741341206) (lf 12685058213) (lf 12685058213)) (lf 48933972369477) (lf 1144050661371592886) (lf 927843783054745658)))) (node (node (node (node (lf 4630618117) (lf 1117010363385823299) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925158) (lf 8560199059796312801302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1761367) (lf 13946306041455445884986)) (node (node (lf 1252047979033116695) (lf 108861718052886) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228243487) (lf 9224471005331995918372) (lf 4228243487) (lf 4228243487)) (lf 138003407855819) (lf 3326245)) (node (node (lf 10773132750418740527108) (lf 137454523727976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1044953874766045382) (lf 130855977467986) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1621361844068098088) (lf 3342675)) (node (node (lf 1071953480082833550) (lf 115458251046926) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644899552838074382) (lf 9003056054142271029322) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1085498367919587536) (lf 1144000075715338268))) (node (node (node (lf 42334217674763) (lf 9297843639466133225488) (lf 42334217674763) (lf 42334217674763)) (node (lf 12416639145) (lf 9224480004834669281302) (lf 12416639145) (lf 12416639145)) (lf 135804250415303) (lf 14093884496544365527102)) (node (node (lf 50029859676187) (lf 115459861659686) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564849) (lf 7748515307749944885286) (lf 1564849) (lf 1564849)) (lf 8389369885) (lf 3195187)) (node (node (lf 31338833174565) (lf 97865930522636) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416455883) (lf 135256305746036) (lf 120410416455883) (lf 120410416455883)) (lf 8255266891) (lf 3260771)) (node (node (lf 11879653521) (lf 7748515294555805351950) (lf 11879653521) (lf 11879653521)) (lf 7583965263) (lf 2007157) (lf 783720897659125804))) (node (node (node (lf 25840603750411) (lf 9298276023513268551766) (lf 25840603750411) (lf 25840603750411)) (node (lf 11585104751533025091610) (lf 7305793443383040573466) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 5973385241) (lf 3260675)) (node (node (lf 1286173) (lf 2048122) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 115460666966066) (lf 117111747322053) (lf 117111747322053)) (lf 6376054863) (lf 3440961)) (node (node (lf 1044936280432255142) (lf 9076599801972504543244) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 100344827939109294114947084) (lf 9002920932959310135346) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127393965) (lf 3178869)) (node (node (lf 64325255864357) (lf 9224480000436622770190) (lf 64325255864357) (lf 64325255864357)) (lf 16174948497) (lf 69827109511223) (lf 819754091852234787))) (node (node (node (lf 114361021636748) (lf 90169483231246) (lf 114361021636748) (lf 114361021636748)) (node (lf 12685107381) (lf 115459727441956) (lf 12685107381) (lf 12685107381)) (lf 52232909905947) (lf 3326231)) (node (node (lf 122606218076303) (lf 129755660517446) (lf 122606218076303) (lf 122606218076303)) (node (lf 1646665) (lf 115462009143366) (lf 1646665) (lf 1646665)) (lf 1827037) (lf 3539273)) (node (node (lf 846773498580074636) (lf 6567716508253387145230) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886822541) (lf 9002956971651933814852) (lf 130305886822541) (lf 130305886822541)) (lf 140203907735759) (lf 3416479)) (node (node (lf 31339772796967) (lf 130851950936086) (lf 31339772796967) (lf 31339772796967)) (lf 64327135158341) (lf 13872496543862660726840) (lf 1116994970222878778)))) (node (node (node (node (lf 1630351) (lf 1144031961552699459) (lf 1630351) (lf 1630351)) (node (lf 9076653868811560468630) (lf 9076707893861119770646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 52232641470487) (lf 17114816731)) (node (node (lf 14429659287) (lf 137449020801046) (lf 14429659287) (lf 14429659287)) (node (lf 12819325087) (lf 108862791794726) (lf 12819325087) (lf 12819325087)) (lf 9224371956933029675210) (lf 3309863)) (node (node (lf 12080971941) (lf 137455463252086) (lf 12080971941) (lf 12080971941)) (node (lf 58829979623499) (lf 129757942218856) (lf 58829979623499) (lf 58829979623499)) (lf 132506789159081) (lf 3539287)) (node (node (lf 3288719401) (lf 134149948997646) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967751) (lf 9076861049233799479378) (lf 131405666967751) (lf 131405666967751)) (lf 1085497268139327664) (lf 927828389891956766))) (node (node (node (lf 95118293082253) (lf 6863008537417445982238) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622745) (lf 107762474844186) (lf 12416622745) (lf 12416622745)) (lf 135804116164807) (lf 140204310388959)) (node (node (lf 50031738707979) (lf 135251071254566) (lf 50031738707979) (lf 50031738707979)) (node (lf 104466222612656) (lf 8707755006783841157158) (lf 104466222612656) (lf 104466222612656)) (lf 14832853149) (lf 3326259)) (node (node (lf 10920724719606218145828) (lf 115458116829196) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14631403723) (lf 7453367409167124955186) (lf 14631403723) (lf 14631403723)) (lf 68726792478765) (lf 3211625)) (node (node (lf 32439284441139) (lf 9224263827654508593166) (lf 32439284441139) (lf 32439284441139)) (lf 5436448785) (lf 68727329169461) (lf 1135001672419401772))) (node (node (node (lf 10671497359) (lf 84671790792716) (lf 10671497359) (lf 10671497359)) (node (lf 138001528610971) (lf 8560199061995336056858) (lf 138001528610971) (lf 138001528610971)) (lf 14564384969) (lf 3350935)) (node (node (lf 14832345243) (lf 115460666966066) (lf 14832345243) (lf 14832345243)) (node (lf 14228717765) (lf 135251876560946) (lf 14228717765) (lf 14228717765)) (lf 14967070935) (lf 3178821)) (node (node (lf 33538124849165) (lf 8707754992490189996044) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 9224416969833048768562) (lf 114912724082829) (lf 114912724082829)) (lf 138554371571884) (lf 3211639)) (node (node (lf 101716973740197) (lf 6567779563046216957974) (lf 101716973740197) (lf 101716973740197)) (lf 1522263958689046594) (lf 1684415537923153974) (lf 927841584031490102))) (node (node (node (lf 14295670941) (lf 107761669537806) (lf 14295670941) (lf 14295670941)) (node (lf 12685058205) (lf 137449960325156) (lf 12685058205) (lf 12685058205)) (lf 67626072629275) (lf 3490073)) (node (node (lf 999886538786652302) (lf 129755928952906) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874309) (lf 134153707094086) (lf 57729796874309) (lf 57729796874309)) (lf 1810641) (lf 3260747)) (node (node (lf 1062952877763625100) (lf 9224047654872394416142) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 7748542346939895201862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144046262788145326) (lf 3539327)) (node (node (lf 34638307680279) (lf 7231925400095752077334) (lf 34638307680279) (lf 34638307680279)) (lf 121510330785989) (lf 1121531563521802424) (lf 1117002666804314179)))) (node (node (node (node (lf 108862792450190) (lf 1117024657037197379) (lf 108862792450190) (lf 108862792450190)) (node (lf 8120639543) (lf 9224317875248083648534) (lf 8120639543) (lf 8120639543)) (lf 65427317907479) (lf 1139548161054703836)) (node (node (lf 1261056277933662230) (lf 91270471270436) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 17114325175) (lf 129753513033766) (lf 17114325175) (lf 17114325175)) (lf 9224362949183415074970) (lf 3457321)) (node (node (lf 1324087979945549858) (lf 9002650696090946486284) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 50033081278475) (lf 137454523727976) (lf 50033081278475) (lf 50033081278475)) (lf 131957033337000) (lf 3408225)) (node (node (lf 7583703081) (lf 7305712371992677990414) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 9224480037820018114642) (lf 131406606491851) (lf 131406606491851)) (lf 2007219) (lf 1116979577060089886))) (node (node (node (lf 94568470151309) (lf 8043618178033072422952) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622809) (lf 129752707727386) (lf 16711622809) (lf 16711622809)) (lf 9076798002144061571270) (lf 1148555360443547838)) (node (node (lf 10404369013426501148682) (lf 1622086) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 680003) (lf 9002920926362240368678) (lf 680003) (lf 680003)) (lf 16980353229) (lf 3359031)) (node (node (lf 101716168335525) (lf 134149814779916) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162635) (lf 7453376416366379712562) (lf 59928820162635) (lf 59928820162635)) (lf 62129722466349) (lf 3244397)) (node (node (lf 12550840499) (lf 8707809036785230168078) (lf 12550840499) (lf 12550840499)) (lf 14027448521) (lf 16980582645) (lf 900815587818102830))) (node (node (node (lf 927837191354318991) (lf 111060070252556) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1126003273486450842) (lf 91270471270436) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16711885013) (lf 3178765)) (node (node (lf 990895282651873420) (lf 137450899849266) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468216364308684866) (lf 115461874925636) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 14967038159) (lf 3162439)) (node (node (lf 90673421238059478307602444) (lf 8560199054298754662412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629963) (lf 7453376426261984362564) (lf 130306960629963) (lf 130306960629963)) (lf 62129856700463) (lf 3342711)) (node (node (lf 16443154611) (lf 91269531746326) (lf 16443154611) (lf 16443154611)) (lf 14698586323) (lf 16712130775) (lf 1116992771199623222))) (node (node (node (lf 14228553884) (lf 134149948997646) (lf 14228553884) (lf 14228553884)) (node (lf 16980091037) (lf 8781451909986754379812) (lf 16980091037) (lf 16980091037)) (lf 121510733439131) (lf 3293467)) (node (node (lf 303139) (lf 127557442535506) (lf 303139) (lf 303139)) (node (lf 119310502125765) (lf 127556905664586) (lf 119310502125765) (lf 119310502125765)) (lf 876579) (lf 3539277)) (node (node (lf 61026049777679) (lf 7305649321597894688782) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 9002920943954426413126) (lf 44535523139655) (lf 44535523139655)) (lf 62129856913457) (lf 954842291477438480)) (node (node (lf 65424633159703) (lf 9224173760060007530518) (lf 65424633159703) (lf 65424633159703)) (lf 16443416787) (lf 69827377979483) (lf 954876376337989699))))))
set_option maxRecDepth 524288 in
private def p24413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5611d80aa859b0ae416642cb85720b2a164c2b90591042e07f810a85c30aec170410f81fe043a086c0ff0219042607f810886530af4194432b857a0caa193c2bd064d0c9615e8324865b0af419646a98daa1aa238ac7250e311c0e39287148d931c9438146838e4a1a0a005c6c900151ade36486b68cdf1b24337467f8e3619fa336c71b0cd91c063a687008d4b1d3435247278e8a1d4a33ec7450cf91c8e3ac873e8cc31d6433047218ed21cda38ec7670e9d19563b387348a031cc428044ed8e4e13b2323c72309d917fe39084ec89971c74276400b8caa002a253c647001511e626585ff094e11e21ebc2bf07ad0f6e15f83da9797040c5e541bb820606ea08fc101023d0476080811c85c70aec17147638a562fda0cfc3b9033d1bf62718c66875313641d446cf846a310234ec235185112b613d84ac827304e4154c2a90d9e1d8c34e46d3855213b437e86d2991b034c06546cb8d960aa2645c2a90daa1b4a644c57b0ae52f6e0808bda990f14bc2938b0097ef14945934191857610645fb418f831e0abc0c84c85805631de1a18bc697e300a45f84773857631da355c7730d5531de0808bfe97c3040c5f04bf788e22fda34ccc770d31320e5d886ae8ccb1c6c3324c8188420b8a63fc5eb0bb131f6248833898f70aec1718c4b8bb21b943adc7450eb52fb607f8bec8edb1d143b641bd820606f2370c7690dc20b7e15d82de8d0b043c2808c4b0d0931e62928bd098031d0c371447988f218b438c87250ee91dae15d8c0117511d0e3ac87428c9b19343b54bc582062f1263bc6c90a4a1cb2622c2bb02023112090c1210ca3002c3288696975b040c5d64c758a5618ac3ac87430ad931ce280800b0ca21cc2638c24d17ad184e3098c0d07b531be15d82e3180b002c37087690c8d2ede5f2811e8e831bcc2b687338ed21d02396c7330a011bbe3968bb68cf30404602458381460bec3778678833f067c284858298db06ac03547478a5a15ac19486f90e8d0c361e781b300d90c2e18584f9061931ae13f862487530ef41d44c69878a12cc27d4c67812603f22e3c5c718cb12ec3114c6389de13cc1bb4c6188ae137c62fc3bf09f531762a782d8813f1134041809e97ff2ffc08f4c5b8602146a114c229027531661ae80408ddf1b54377469f8e9a1a7a050c2a901421b3c33ac7630ce9315e36782a88d031a0415446bf8ee61afa3b2c22b0bda028c3b286778e4a19da62ac5db17671abc3abc7690ead2eb61268bc48c9f193c00541b9820206e23a5c40b05b11d265d985008e5301dc02246ed8e521402375c501175a0ca232dc65b0e95199e3a686ec8cb31bac3b1874880c3018433386590cea028a629c019015531465dc86de989f1a3436dc71b0db5197632e8678989b004c05546d78a021b5c625c7670e51312615e80290651311e1ed870b80161c2c3a2864e988b2f940904bff8d322ffc1704c4389ca13ea620c1a902220522340c6a70d9d034634080d0987f13b431887710e39212e205807c90932124043884a89331dbc24c4c3d834605d238fc3bf09b230dc38f84fb065e30ee22e82d898730f2c2cb4c37896212cc16c43a9865e0ea2366c6cd055130d62be856a8e3f0efc38f84fa8edf0f8c2d3849c8ec330d4154471f85fe0ea2388c20d0b4a085237ec65d0e4d1a9e32c87608d0313b4340876f0e3d1a8e3b786a2895b130401e80de84db1dbc388415f84da057a1a8c4f10751057e256854102be0d4435387250df930d636587718ee61dc2334c7690cd11aee3b786ba986702fc384867b8eb219ea618c24d159130be28c85fa985b06a413a811102dd30ae1b7817098530444613c27503d5309622e83c5059e0c42611c1e1184304fc08b4c1d80f2307403f4bf397e619a260fc23b183b11840554c1b88ca02aa60cc29701e91a465f98690982f1bd43844c158cc61b8a609c0550d26198e3ac8662982313443184c0f87fa2bba360c7730d811b46154874b0e9a1b42606c70918171d643b54c0986020bb2389c7730e251cf63b3873c980f07a408c4c0597ca0472395c72b0a01300e34a866b8e8a19aa373c71b0dcd192e325800a8ca7002c328c6530ca1195e32b869898031a641718bff8cae1ba2324c64905761b841714bfd857e2fda5f8c2bb070a2fc25ebc10117ae04825fdc6e70e361a5a5fcc2bf08322fde17183db17eb1b845f9c7690e0d2fc62948bc08deb1d6437a4bef859a191636b86450c87190c0054bed8022043a5e9c10117a51a3e32b868e97d70d7416c43d9857e0f625f4cbb90e092ed60058bb5021d2f760808bdc8e1b1c6c386472f8a020f643978be78e8a1c2a5f2c5010d221da43954be386b615425f0c2bf07b606f45efc70d0e361ad25eec17f02412f6e098811e97b304040fd8bc58a022f140de4bd78d22192435781bc97ab2eac35741b983721abc3248691023d2f4e0fd81bc97a31cbc28046ad8d5a2f3e3b38684979b2f2c5e28500979707340dd465f8ece197a5e4c3fd00fd2f1e15e852917792eb65d686f4978b1cbc359c7450d652f0e195800b0dea1d643254bc197760cb237cc71b0df12efe15e834306552ef61958bbb8c9a1bd25dcc7670dad2ede15e8500976b1a143b3864297671cac5d8c7690dc119363268baf8e5a14025d6c7590e592eae3b48690975304040904ba7820606e21eac2bf07a9) (q (ReplayFast.packedGroup 6 0x10b41f14c0d87b230343084d8b8572362a70acda709b20cda709c4bf0c3d38465d7872f8e8630d2341c2bf0e5d0396143824f0d060392707c3010a3d192632487069c1b05643b44d75883a35d22a3c5250a8d382e20e8be09aeb14ac6ba4e098002379a3aac61b0ea92eee177812b0a4100260e18078800f001c004852f1775337e30d8cde99d733ac0de4d5b9ab61b7a703c16b023138160ee811682ef11d41ed417382e60acc0bb4d1b870a31ba223c52d1a35110e22384f10885380e22b843e9c030ae415e8b5e9bff11d41ec416382d2058c15b4dfd82c2059c15b4be987ae2fa416545c784f2171a6fdc39d0669317662e85c89bf30e8c19a4df788b217d26fac41b07ad019e033813d035604526f9c3c309b20eaa6f8c103117537be06980c69bdb0f042c7404386c605ac02140fb854a13a407d421f8432087c3e84deb828208e408b4de985e60b226f3c3ef1b713796231845f05ad378e14f863e834f15c42bc81a70b2d378626b84fb1bbf115c22a82d69bbb318426f82d708aa13ea6edc2d9066e0b5422e84d90962317a6e6c4d71b9933362388ccc9bb311c41ec4dd7823208d408a4dd5879616526e9c1e701b5374608a837984ea045a1bac37909ee0dd2414c7dd101a174c4144dc988e237226e7c2f30595373622b8c689b970e241964dc9865a305c1ed4dc786b20bfc27d4dc5845e370e0d48271056d37060a085209b7f050408a4db99b720b326decc07081936ee38783d69b732fa41ec4db788362ff25ffc2bb17fd36d613c854b0b8e0b626d9c5530aaa09e46d8c4bf0c4536be179851105be1b9c39c4dad89c603da6d5c4df09f52f0615e8bc09a7304040fc8d389b5311541ee8440985f08f461745e589c20a7c2f2863e9b4f0d6c19a454f84fa153c3124da5836601ba06dc0db00f1123e24783369b470dbc16a4da18b0a367c15185709b3f16142ba4d9d808a01040d5806c81bb13d406e8d9b87f2366603f807b046e02aa130c5850aa9097e12f82ab04c1365e3598bca9b2b0cec6c9c37d0669364601086528eab16f41ec870d0ea9313e00882cb189e04326c7c12b022d362e6c582cc8ee31dc43174493892603226c6c12b0a25362e07f86d6976f04045db4bff820210840ff8bfe9b1307e45d34d8788e60f626c2c02b06592eee5dd83249b0700441644d8187de0b2a6bfcbd11afb1acc5d34d7b979e043a6bcc57d0f6935de0808be517b935d631586129ae72f3c5f64d7189220cda6b7c37b01a603226b6c35d066935ae29486ee8dc30e143708c489ad3102c16b476783fa1d9a66fccdf0a91359e0fd876a9acb00441664d63826204726b0cbe907ad34fe69f81ba9abf107463f4bbd857a2ef26aec12b19f5356e5dc82ca9ab30cec1644d57993e0b8a6aacc4f021d354e37382de9aa305fc08e4d4f804e194a6a6c3ef07a9352e36b82ca9a9311c41ed4d47865e125a6a2c52b1a8707e45e24d418022042a2adc55b0a0134fe5ef83d89a7b1a1c5d5811e9a771c842894d398ca2047a69bc3290dc31b843794d3586c60cd2699c00f1a630bcc1648c5198a20b7a697c2330bf134b606f827700f934ae258849c9a5309ec0ba4d27803a063a692c45d08aa0bb22a3c57d19be151a691c5eb0a1d3486177851e9a3f17a42ec4d1d89e6110268dc3830651346620c82e29907320c5d34d1789e20c3a68ac41d07ad344e0fd811e8e2b07fc08f46c78e2a1b1a688c06d0085343e0fe81bc9a1b09d40d182b69a1717ac2894d0987de16f2683c1fb174d34162f585ba9a070454680c12b023933fe1e3859699fb06b42c94cfb8386045a67cc1fb19af047c0958cd699ef1d6c34a4cd799ae045a67ac75b0bb533ce2bd8510998310746604cf188320b823b0c7610c5d30e661c81b1035a0452677c3e508d20f62676c3c918d933ae359864e8e8b09e43134217870a1d12109c217055a084a3a2c74505bd33a620782e087f70fec16b4ce786020b52672c3fd05ad338e11e85f699c30b5c22b844497b707fc5ed4cdf8e7a1bb266ec063007d2fde0698c8d00f601fc129825717ed191632282c899b70e1466cc6e705c5335e0e18ba68ddf0ca437a86ee99ab0f1c2c94cd384b23232668c3c10b25333e17782d0999b0cb4665cc1707b1050e15782b50306050c108812899931b9c1704cc78192036427d4cc58bee1472661c1fd195933060ff808e997f0e0c1714cbd80ae024407e4cbb83fe2ea265cc669011d1d1e3a3875c8d071a0c36347018e02191a3a4c74905c132de19d8cb587ca0b62375c2bd06861baa659c2d705aa115425c84fa996311a41ed4caf802222b2656c1cd174d32ae1778ca987ca0b5a653c5d90a16047a652c7470a01328e16a82d905de0f94650c2e1193f2fd41eb4c9d8ca6326635a8ba69843094c64c41e383c6308264dc3c900d9326612b82b6992f119c03e4c9583ce0462649c36d05b132460e181ba93b3106420e89d8991f06c42cb4c8988d23232633c6291911310613e862698530f5c5ef8ba697ef08dc15b4769801a042a3b3c72b0eb31d5c2ec475384e205d23a7c3ef07ad1d3606980448e8f1c341eb474586521cfe177833b05a91cde1eb873597d20b32398c6b70df5175631485d48e4b11cc1ed471b870a0b8a32dc0d300fd160e2c0865b0c8d114622885828d0b03fc3424613857e184a38cc2bd0e8d) (ReplayFast.packedGroup 6 0x3cce15c8e60993b07e464e472f8e0205fc292872f0d2533ae0fc8cea9e47149461a437180223c8a1b4c36906e13cc60158acc9b070cec6c14f2f892a3922779cef303790c6600086db0e1a0c641664f2d855e05c2791c0ff1e453cae24a8336956f07e455b491b8046246a794c697023d3c9e15c834d00422fba792c3ef15a91c661c487189e470ae46394f219d6612242408eb89e3f0ae45f74c8588e6321278ec0bf010e06f278dc67d017d1d1e20e81fd0e8e31fa78cc70d0eb93ace19c8eb3066d3c5e14d818a9e2b038c619cc3307b13c4e78982cc9acb3594789ce6707b11c060fc8bdc871b1c041c64f11849a2bea787c0b307b53c360fe8e4a977f00ac2398529177d3a7e0158e9e863f106c15d8c730a021b9c3868ec9063e0f6a785c31d07b53c2627880fc9e0f32e40de4f05810e0152781c08f016a06f2780c2f31d7d301615d8c051d7d3bfe1f78d868daf0aec36b4c4b989619ca77ec3ef1be93bee011800a8e17040c15d870a97eb3afc5fa8df49df3249c0078a68993f106c1f78c9f1d7d395e0d78e568c9b040c23a824d0a4e193473f46ad8d5a06ea6e7c3ef1b9d3bde01186529deb14e45eacbd51dc53bce05f867f0d693bc62f5842103fa31ea777c14f0225022604e80889bd3125419c46d78dae37a2776cd3d02193bae0138c729dd3291c2938a3e9b270cec6c982de9ca70bcc37486dd05be36547294bad8a4e2eb2029c0271d92038c0294d4f8576353a76dcedb15c53b8e0988ee2997332e43574c0398063302716c24d1c593b9e15d8e389ab30cdc1798d58982b186c6844053982a014a745c37d1d160cda772c12b1a253b8e0fc811e9ac335846b2421d8116023c10e80a29dc31ba43878e889dbf07ec3b94ed788363b5c75f4edd85e6231229bc3ef039a14da76dc52515c92f863838be10cd23b66058808e9daf2fd41ed4ed5849a149c5e64ed387de3986239802b1cc131461798c511ca53b462928b0c9d9f04c44574ecd88ea14ac3414ecb8a4a2bd2764c41b05c53a2e20d8e8a8c93106c3248df49d8f0ce419a8469067636e2762c41b1d8735b41ae837d1d160cda385c70b1be93b061798bcf177219546a08e530a7e144275fc41b05c10dc61b884fa9d7b00ac4bc487b826221ea75dc0d300f53ae673b84fb07220cd275bc4f70972367275ac339066a135c259849a9d670e6473b4c9b807e326c0224eb184ea05c213bc1eb04ee01ea755c23708b602aa740ce81131902f606780bc9d0b09dc13a8eab056609dc13a806d007d1d5623887549cff186c3084689821e152439186888a6b004429a453780223a1473f853697bf2f7c1eb4d559aaa3592757c6e905c13ab61b98d9c9d5701141e4803e9d530a4c15b4e7786ae39da3b3c5eb0ecd36ae19c8e2b1b5535f626e80f68d1704346be868a9d4f162c1e285229d4b12d430f4ea382da059415b4ea1803225b274fc47306553a764ca852b13353a6e20c8ca49d3312c425c8336864b0d0c1924e9782623a560ff811f19ee31fa749c1cd1a0d3a4604e807c9d1f0e4c1ab83349d1b34d4724837d1d1711a45fe4e8985c63a1e1be8cb199620ce273ecc510595396e1798e5a9b1319a40464bc388e600ac5e1431986320f6229cc1cd1b1114d674285350a6f0b3436e86d90d1e1c9c29b810e8a6b14e429a810f1cfa16f2742c01101fe0ae45e8872d1b161c9c34785bd0a82043a741ce150e593a06297899a862f0c5c18d8e609cff004429c8535021e342473ec7270d15352e1798d4a934326841a189a49cf711c42978682989f04c41798c4e9cf3093423a8be09cef0d8427d4e75839a39ce12684751a7d39c64cd8527132539be692840c9cdb02ac60d8e6b88b60bb2734c70f1bfd399e2348e6586760cda731c3ef07ae1c1c3828bb117720b346ca82e29cc31c2c1ec42178052085a6bfc1031afd38462928e108ecf040c3b34ca5857e3292322c2b90c8909b6227826c988f040c6234d1b8052346a5e6c0ff17991bae29486ea89db0eb42764e35820638e26c5c0111b15371e17e8dc69bb7376c19a4e15857638d2640c35b1c29053615d8c808297053415a814a9cbf0c1c70c4da989ae36a22e2c45f0b89380615d8e00985f118c6174da5879e36922a7c4bf0a9d31ae2618c6a9cbb0cec19a4e5b87de39666788419193d395e1e1806a9cab161428e4e5385e6360a250c38b02fe1daa24fc4a109de127a339c42105c1114e25a86228347068c0c543f182d60452136c0a307e209b4339418d8b3217e2050c45304560282091c123031939465ea811e9c9f1c742de4e4d8b0a15ca2c1c3a3067106860d083bb0b05392e31585da9c930d8c19b4007800e2ef2723c62b0c3620b266fc52719bd359e20c8d669c8b0e6c19c4e439c6a1ba416f4e41857e38fe15c88e28e930aec17987488187030c25bc4b701bd13b622584cf09d9171611c85c50bf538f60d5806e9c7711842064e39804e002a71bc35b066d38d6080800a8a6f14dc2de4e3381c60222718c27d1c5f068c0b74e2d82ee11d46194e2b866e0ef419c4e2989660dda713c7210d0d38961e085949c4705ac703836f1b6b15546da85569c430ff416c46b18d621c240dd83d90386387e1f2807e9bc312cc16b83c51bc138761978dda9b8b0a4c08c8dc5022d386e17f82d6862b0b2418a82de9c330fcc16b4e1787ea))) (q (q (ReplayFast.packedGroup 6 0x29b47b08a98858f0fbc08182b9058e10740fe8f4307ae1cdc7a48707067619a46fd8087130524ae0818faa858f2a941f781030572005c4cc80271c6a129c3878bab0cfe1c0459540bb87de24aa058c8cb07de000c058801115f23e9c54b40b191960fbc00182b915f210747a183d70e0e2a5c3348087998202c47b640038b422a1c00e80bb141630cc0018599010d000e05d8c3314163bfc383870f17561adc00188b903f206f45d382490486071c281811f1752065c05fc2a90275021e598800f08e600ac126852f010e0b1c74f86f70cfa1acc5f380bf1f1a06f2043c52f010e39cc6658e7903860d0c0fc892c98673d642cc8c329417282c2cc80111867245401582b9049a33ac45a4a8781762a1c478800388e614bc0014a879eb2105a530c1031939282e0088f588177168405d49858e1e1b74789497f8e1e1b746b2492b8a721ad436d870d1ac902ee05d88ce8cff0e6c1ec8469067102ee05d867f0b3224ac4bf898501a226d600a898c92ff25fc4c2c3ef11f525fe1268dff01a21c3c35b81bd03f2005c4c2492b849a2dfc54383ef1bfe39cc38781c30d6e06f408b81f902822ad233fc5991256007400b897f07de19fc0fc8aa28cff0e6c12684751cf206f420786b505da19fc36d82ef066a0cec1648001017e038c43f497f849a37fc068870f0d6e06f40fc8982925724ac4bf81411f5233ea4bfcfa901a200544bf8a29136924ae126847514c224ac5058c3295770ae4007802319d5282e04087090e1e302c35b81bd03f2282c55b8aba92573ea412681031bfe39cc38781c30d6e381c0de81f91cfe24aa530c24d14c207e40de86b50e1a30ce7d48dfe950f2a1c5148b7e94c329845148aba817702ec59680bb1866007457a4c3398660fbc2cc8b28986709346ff870f0d6e06f40fc8aa081a3093423a80271e2902ee06883ef0176166459840bb81a202ec00e83ef082f166457b40bb857209342958d430b320fbc45a4087882e10440818475049a37fc7398c0d0e121c14387826b0cf62ee435b81bd010e39fc05d40d181a2233a257cd39004e005c4cd40d182063b3205dcc330176000425782cd05960ecc0684cfb99f639ca7b4cf6917d1364e2c2851a986b1b9c6c94c01986a300416f4fab9cc22c1a650c3ef05e632826c4c2f319e2348637286e90d6633e632b8cf8958f10645634be997622eac16f8d210239185e19c86170ae10c860088be88147028c6c4431d88360c7419083231b6d0c760818c6f063a311a18cc2b90a020c6463940038006000434182c71779356e1798f011dae1b7c2348bb91ab10b1620d82b903fa32e41628f931dae3afc35a86e51a1e02d633580b5011d32e620d81fd1eda2f8405b80b31972343a5f0c41b17c20f6a317c2f31ab63c02115c6491bea1c1c3ab866908363d0c0fe82490bb61764046856109aa08ac3174bb3976617627d4c3ef15ed3e9e7b08a6a9f4b04c45354bdf8b422be2563cac707ae1c1c3878bab0d6e2f7c6834fa38d82093a7d0c4690b053e7e17981310ee53e7615c85010dce106417082c519493e6e0fc8cd69e7716fc2a94bdf838606dc79d4ac788322f7c5e94a65822e046409f8dfc925b24b45328e07158d3e661e385929e9b19bc32b8f4c98ab14842c9c1b10b25181e20e83db0c16181c62a81bc9f2f10641eb4f958746367a4e5c4691c9126f64e5852d13793e4e373870d1d7e0b146fa4f8988360ae42808ca50dce3e227c8c2c305ba0c9a7c7c02b08e6311a77dca75164a381c4a04e7f8572003c77d4ab78a4e39fa505cab714153e3604381769c1707f47054f8b8a4e2bca7c4c2c51d7d3e1e57d852f15d93e1657d852b15e906461c181909f0710747a34f81883a3a52787cf0f0ca52e962978ba496b714b42978b5a9eff05ac6034d8588e636127bec3c31ef706bc0364f7989c218f25f9cbf307ad3dde08089de9eeb14bc4fa4f738b0a147a690c12b1a413bde15c8ef69ee3381c1f881b9838604ac0dc4f0f883a19b43868f0e9edf10741f78bdf19853db620e81fd0206193c623866b0d66023c05a8d0e9ed707f420e8c289a3f1d5c68f4f478a563d1a7b4c57b0ad50bde08182b91a7233ac5f78645188e04cc09a824904860bdc7a5c4171e9519463288bdc9ecf266c7b2c59b132d19760fd8bdc845708ac32e4f63801e216a7b0c41d07ae3d3e0fc8f4e9ebf1c346a44f5d8a56233a4dcc02b004e26e27adcafd0a5e2c5225ac4b50aa13d661f78f3382063cca7aacf5516613d5e584852b16053d562978b049e3b321c5934ccb88e6332c74f4ceb820633aa75ec24d164d39d633d86b31e3934260148ebc884f1c4c2134a2987de39d2302c6051a1128661f7868294272864297852b1425286650c852d145134f669e810a9ea71a042f64f0f9e1e33027a4c02701c63d243274f51965a166c59446c78b362c1223dc47b0d8e093a78dc475049a009c0718f1b0c9d1dde0d88cd08cbb028c32e87769e9f1c1c3878bab0d6e047c6ae8d069def003c77b4f4d998232ec027800a9e970fac1f386d29e9319ac0474f4797a21d6c725474787de1d1a7a2c4f709e60f1424d83329e8710745ef8d0e9e8300a44c140d981b2367279fc47706553cf673b84fb09060cca79dcd8f023d3ce60818be597ca07e46bf8d5d023d3bae0808eea9e6f093453b4f35879a0102090c1f90241) (ReplayFast.packedGroup 6 0x5c0fc818107de02fc1138bdd0d2e1b6c3868f12844f0fbc0048f6100120ae408089990b42266c2958be4817f06041f782b90202265405f841d1e9a36ea05fc0091632015452082b9165602fc49e802114510606004810503f2015415c8101062606041138bdd02fe1a5c34a8bab17ae0484336870d0d661cac0108ba70a5614940e18263009e10741478efa809f013c1f583d6851f16642d08b30844f265c2cc8f671f0626620c0c1f902022654594859916563d447a6870f0c0e1cb205fc017016e034c27c842f060617c46ce82ed0a3614841b18776810f0084493404f811e0f6c14384cd08f5002608d8009017e106c15c80870ab23b840fc81010cde195c35b800b011a023c5d4811f174e089c147804f032e07240c086ab0d9502fe20d81f91dc219bc32b86b7011a023c5d4811f174e06f4113828f032e098c05f47658cae2f52043c41b02023b844648747010e0f946524747883607e432b808717520f942b286488c9b0afc3264737877e3d12371c2bb0ca519ee15f8c468cc70aec72145ff9bc20b62228cd25077601ea20bc72d079714942958a711e5e29da05bc0b709163aca05dc0bb07b50eee2328e6a8177103c17782ec801322a44508003117e00241cd8339066a11a419d813b081e0bb444e88c509160662004c0bb001210741c0c8cb064316644664009817607e408182b900120f9446488cb0b36021c7ae872c858b105c57c4199860631a209dc3db0e6e1c3c1f28086817308dc0f540b79d66120c75c408783f219bc35b8061811a30cc5d3405381a601e2004c97f0642358433786b7076602345d3822308a1000e081800308360154004874705e63c045fa8c9f1dae1b7c37186e50dd20fac1f382c508de11cc32a86630cd61acc73f80611e0600040f880531369018620d8ed717ea0f940818c05016602dc64e40558006106c08180090e8e0bcc7808bf5193e3b5c36f86e30dca1ba41f583e7058a11a42378bb90caa198c33586b31cfe3564781800103e2005443980538836038c029821d070219d42ff40098006106c00482f31e023b5c372866b0d663c0c0fc88a880a7106c071805300aa022c0cc876500c20eec28640098276000e45f801d1152000c33d83cb045602e44604003917e021c1e5867b002e1d1c11581f9000602b404082b910e6231c0718bad119e3c8427c84f101ee20d41cd859b0672232c2348008906b231c439818f1192163c0bf857d10691d1e00188c48cf73d8c04343cb810e0b1e00888a08173040c64288c680130fbc071800107b21c1c384870f0cd219ec35b8e3301722e9c04e80cf001106e608c81b9022902c60078932810f0f2c058801d05721d1c015892b1a7a1d1c49582b91972093404382c7125924ae15c8cb9049a24ac2d08aa692570ae465c824d0056000c08184a7175624ac77185a1157524ae2d08b1e8e8f0ae43a38a99010e2c1a3a3c2b90e8e24ac2d08b088e8f005c4c640b180060ae40588d45197209345788af915f61d1c17bc59b15ed02c615c8a8701620bda6a2c3cb15d90bde1e5800302060ae4576802b08e632e41248243152e2bc45308d3905ee39847c7822102660cf47a541218206048265cc4730056040c7c7864b1cea193a1e5c3cb003a32e267dc2ef1b0532e667d82b91972009c7b68af8997332e44c54cfb8796007467d4be1838606dc5f04cfb857232e44c58a8792562a1a65cc01507970f2c65c8cfb002e12bc15c8d3d9eda2a9267dca9719730f2c15c808711992f86044807c8d4304c469e43cb87961a8415c85a1002e260c4958aa697ab25ec3808a728797168415c83cb0d422aec0138bd507360ce419a801708d20cec7048599132d2f5615c8017133626541268d44957733ac5308d391aba3cda350ca97079629ac3508a878b422bea514ca611aba34e2350c1f9057209345d68abb15e608ac49946778a4a264a1e5c5a1079512be01389828797000c15c83cb095e2a9c15c8003095e24ac00b8982895f19dc58f8131095d19de0fc824d125606f4357801717563b8c4c843cb80062bec1268a9703f206f45ea8af0845707e47b840a3879633f2001c6a10146004400086770006106c00a88a10282045c43980e303d238b408188cd11960b147ce822b05e2327a350c677002a168405180010006106c43980e31c5a233a051c0a30572000c65c88cc814719dc05181410b421a842cc88ca8d430fbc67d88ce8d3700544cb40a38006140c2d085991142232c51480a308360fbc77e870b0e1e29dc0e68a868cef000c281813b9152028e15c80b50022106c0fc8f930d2e1ad45d4811f037a2e9c0cb8243044204ec350869b0cee1aec0ea8efd193e1c1c17880a2950f19bc34786b7021a043c54381bb033607c40fb8243027102d620d81f9016a2f8405b80b31e0d02d60fc841b0206193c62380b519d532760dd808b1867070c7484a879db206f2001c0031417007445f492d82060ae45978ed3160d24ae0818f1a816300544c54003800602c4466859b03fa107473c88ce810f10740818f0f1eda1ad46878087016e19a438383da858f166c59942a9802e2662114c59b15f502c6001850311960fbc0588011119a10740fe8f4307ae092412187070e1e19a45d587570d6e02345d382231152176465d811f032e0aa411440b18162232c1f7800305723ccc163892b1ede)) (q (ReplayFast.packedGroup 6 0x45a07fcdf101fe040435e81dd0cfe040c2fa85f7028e045a081c45f192d04062d28df081ff37c408181370b4a04046f880ff14be077433f8aa30d5213fc55285eb153a045c08c8145028e080454a83ef033a16a40e08aa70482370c14c825503a628cc20784750c2630342e785b30f9d067635481011be203fc52f81dd0cfe2a8c54a83ef154a0f440f6819d040e0a4c14f8f77183a16a420e85fb154e18041eb87070cd2023404e807d097a1154206419d82022a546f880ff14be077433f8aa30d520f4410a82b71bfa058c0ce85a904fa24a454f807900fe2a9c1a6861b014e103425c87fa8403040407f8a5f1be2077433f8aa3154a17ac54e8117028e05141008205042a067404a8078840b040407f8a5f1be2077408b8147028a0464552867f0d520f441038293053e3ddc60e85a9083a17ec553860108860c0416a851b007a15346944201820203fc52f86a91be213fc2d481c1154e090434f829904aa074c519840f08ea05dc30987090b9e302c3e785b30c2104de35e8df10b4a23346f881dd0b4a308c35483d1022e046409b81c11b860a6400e80190886074e35286fe826f04f46f881dd184608241028c1c8207040c3e88df103ba03fc080826b14bd040e0e181370f1a09a41da807f00f2040c04a81ed07ca3ddc08086a91be21694552841d07ae3c642ec4103820203fc52f81c30d5237c408185a903821f742d28aa7043e045c08c8aa503a608ec6e186b905020a6412a86bf040220a451980811b5211d440c43b5826e070c1358c2300fe01e42308c5284d737c42d2826a826f37c43a385a5026e09ae07f8a750d520f4400c801d0886276440641379be2070c3a385a50cfe17ec412826b184604dc3b288cc826f03fc0818101032604f43d5822103a60ed409b47658d520f446f88205038209cc15b8299003a20a400c8442840b37c4102819c8e8f0404454469f8d3e045a354c6a911851bfe40687db0b9e205236fc38b0ad918862ce86208d7b03fc45046a98b5637c234fcdc3023119fe2cf8df08bf7130c13f85a90c4517e60d7806e8a2b0ab428a85f90b3217ea17dc2dd05f5198e13d816e895300dc6364039807219fa0cec19d056d0ed634f86bc869f3644794431b835234a20cec27b023100be15d813101fe00441798c511b5e1d1c16f8e7d0dbe2ec42548bcf021a099c331802f033a0c6c395419d876a06741a786ff0d5205723a3cc510a7e36ba39dc22d1d511c1615f86528d8b1d5c5d58bb1083207ec6538cf08d8701e403e84bd01bd1aee20c8ede8d5712c426d84fa88a33a6422846a7893a387469582d8893b12cc197849c8d4b20a42e685d10fc51a862a68cfc8c03204440a86010fd11a66559861b1561194613186508cff130406f465184421b2a303cba70d5e2ec433945f18282045a2f6c4630be90f0e02083c300b636722bfc01101fe0ae46a544d38b0a13362aa855108f709f4632445188aa36aa20bc4b108aa0f2e26b84fa858b00941a2832a851f11c4297860c83ab096c14b80c8838b37341ac8c61067102de1ae82d4810f2b940bf8a9480ab040401086508013002402a80810236040404381c5016e0754115801f074622fc44e88c71f1237a4143c527119d0a1634b86b51f3502de0e280550736075405b889c83ab3d8c00441c5820200240078087038a232445f841b1dc21d1c7c441c583f2005c42d822b057204044648873118e1a645ee40878012004400781f900aa021c20d8ee10cde1adc0468ba7013a070c49380531461021e0048011001e01540438a6b0736216444c80b781a6114405b40878012004453580550012003c00882b9002e04044938a3114e61d9420b40098012356c043413587de2612043c2b9010e28a40274087809e04d445f81f907360ce419a84690676021c34b86b519ad04d602788bf03f2005c0e28657130a0fbc09a41c5975221cc0bf88c8826b005c15c81f900aa0404072822b026a21cc5ee86951756195c359872b130a2e9c29283e50386196c51f413580aa290459480b701a607a4202807e81cb21cc05fc02110b502ee0f48116809f0ae40048101009e29840058ceb1a7204841318131026604d414286cd130a1aec1f781d4809f013c45f800907360ce419a84690676021c34b8ee31141021e36d870d01760b22027c009009e3bd41f78ec7130a1d941ce8a6a809f0ae40048101009e29ac57b8ee317561cac2cd8f84809f0ae40048055020202fc00b828f0e5a013c518897b0796021a027c2b90202002439685250a561cec38781f900aa0c4c0988ee30d4225fc34586970d2a099c1f283e7038a19b435981bd17c2013c2698287083a039412780210d861b1435386a50bda05742bf850e851f195c7718764817f00240fc805514e629040988ee30d16195c0e1897f07ca196c49e8021002e2652004c009017e089e20d8ee10cae1adc7cd413b80ba033205fc0bf0276089c1f78ec707460a3a113c0bf02760024040811b058a10747a783db1f42007a09dc39b044e00241cd813b083a3d3c658413b8736015409d428f810208a608d801e844f0fbc33f870517723974166413b844e0ce419a846909160cec09d840f05da066458e85991635089e5228599148506060698c9a817f002405f8af503020fbc7b082b917be3e1479c418183f20ae408082c515ee10747a38228817f) (ReplayFast.packedGroup 6 0x3b5e00e88a89da70ab415881d904b51c26007870899b32f0c1c58cd89d9b11a433f4ebf803622fa6fac3e507c532a675f82ef195237d2764c35303a531462978c50872f0e941cb4bf3883a2fcc6604eb98a5e0e146284eaf828202ea754c12b1dd9320e1f7874898f7106463d82e31aae16d46414e9f9a52307274dc1dd1c0d3a46337875e9a7b230468fc529118d33a634e812898973a140f5411382260b1a332cc230cc928a667483e29077038c41d46e185260a7406342a19a7a0a84063466594ca181e0f382b6840707f43034113801e044c42d41e38a521b82089ca0b0226232c0f481e30b3e22ec00c8889183a034c44e80030b3a230a089c1130406231417980191112327c46186650b5622ea332c1130406231417980191112327c46185f10bd610840fe8c4a8be3168c46642038be236fc3f481c303ba00640f682031176222446684210c0e2e9c17786af1a3e3702089c005000205e4089816b118e007400c8015024a22fc44488731c0a22ec08b8c23038634340c388c90a4a0e2c5e18d7f0dce199478282e2822736fc4628179003a005409288bf10e60fc408982f3118e07847428a291192060c0c382b694530e2c5144e8385e633c273fcd3506c605ac02183a3061a155273dc14502291d0629687411b9539d61c28029190e0b621a8c4f906a139ce37386f9042d372e014852d1b951cee137873a9cd713641de84fa9cc318f426d84e107c5397623185f69c870afc2534cb389be32ca030c66b0d660182408c81107ad38f615582b3031538e629385010eda2ada0e2c3fd066e071416b4e3389ce31f20e2c2cf038a0f8a718c1a502920ab40c54d3b8bd634ec1da420b8a5e11dc32142038406082c6fe4e2d8476053a70ec2d505ae0ef40e94e1b80fa08b413b4535839a14d2708c12b124d09de13b807c9ab303246ac80ca9c13034c64680171ab203226fdc575054615c26f8c2b3056a07aa6f0c52906861b5a370c3430dc1375609889269b2b1b9c36d82df1b2a0b226e4c3f509f5370e03280408c970e143254d2d9a5a01ea6ddc45b00f536be06983c29b230d7419b42a587520b6207cc2a501f118b6268862c8c6718cc2b94ccf879a01b2172c45705ca333a6c1c23b029108fe009823e85470a8c31f4d7b87ee0b626bbc5511c621552371c00f004a1b8a6b5c1b10a2e37526b2c30705ad35860148652847f08fc23380aa9ab30a5c07e40f989d203e26a7c4b9078a13ea5f7c3c917dd0de60d6854d02ea0de40b94d4b88ce08fc2fb462d8ba618b2617ca6b15e60564499418d8a3206346174d4595a2167c5914d3d84de0a5415b461188e2190a2dbc6b317ce1db40dd83d90b6e1842695c5850ae1346e6d38e370e3e209266fc3f309f5335e1738ccf877e0c3a65cc3350e3e0cda658c35d1bb5329e15d892919e132961f9846505ad317e2318c5e945722ac45a81cd113d27f64fe89db039a28aa64ec8d105e6234a64cc24d119d325e46888d305e62362643c33b0c2532165f486f2872f0e5c27d4c79857a1a9263bc481066d31ce56881cd1645304e65d80e3182509ce064827304b531be2958d7698db0ef4629c30505a91b0e15882350d8510fe22a843e98a311c43294c49990e3c742948b08988f01e403d81c307ca30a25fdcbfb05c530ce606833506720b3c20b82ec980b30346028c08981b0d4c19a4c05882e0ce2600c35b1b4e0b9c16a4bf186b60b625f7c03b1c792f9608a82d50a9a147a5f0c2b9059a2f7e5dc84fe97ab0aec5ea4bd7870a31225eac00b1dc12f464948ec8978f108474a4bc38a4a11d25e0c52708e92ef620d829e976b0cac37d800f0572002a5d7c41b11312aee20e88988de335ec3784a9d81c618ac3d14a878a5e372253ac3d905be0f946674a71801a1bba514c525180128660e6868a93b32eac1da478d857e1e324dac0270e0925fe1c4852d1b0924b65d584a691330afc44c492b97ce1402494cbb10769249e008810c913320441ed483587ba026a406c2bb101920a61a68c98904b0d6c16a434f869e043240cc52d070634da40ac30105ad2046005870e901b002c75747fb869209a23f4c14102511f8e16f800b0dd11f761c282de869f0d3434640ff81fe0d3a3edc0ff1b211c1607f87048fa303fc63b47cf81fe3a6a18cc0ff06311eae07f8f4c8f1b03fc787477781fe3bda3b2c0ff1d051d2607f8e7a8e8f03fc642472d81fe2862395c0ff1e911c2607f8f26863f03fc18f46ff81fe38e236bc0ff0dad1bbe07f8bb48ddb03fc6a746eb81fe3b9a371c0ff17dd1b6607f86e28d7f03fc5e146bd81fe398235cc0ff0e911aa607f8cde862f03fc18b46a581fe31ca341c0ff1a3519fe07f86828cd303fc708465381fe2f02327c0ff18f1192e07f8d6a8c8b03fc652464381fe2ef22a3c0ff0a8d156e07f855a8c2703fc377460381fe1baa253c0ff094d180607f86428bf703fc32545cf81fe193a2d9c0ff0e59140607f8bd089ff03fc37644bd81fe2eba23ac0ff0a010ed607f872a869b03fc329400b81fe002a14fc0ff18dd09ae07f8bf084d303fc5e3421f87160b8a10ac0ff0c89082607f8f1e840b029c202807a8403074c64981d79c3613ea0e9c403080e13ea003c0ff0a5e001a0cec0ff0dba1b6436d86b70e4e14040dd86030b7902a6054807c826f06a40a741038e1a37d2080c13f03ae)))) (q (q (ReplayFast.packedGroup 6 0xaec15c8a4f057e2d842168a0108562dac22c84f9135a0eac07b80e31e2a1e7c5b185eb0b3a2da2442c2b9057e10a456f4737971610c45c046178c8a32ac65345e38a5231e2240cbc30716354a072c01b01c90e6e008888481cb0e6c072833908d2007469a831106aa120446788891152231c004852711761cb41ddc59f119503961888f6307760d541cd833908d20bbc176840f1132005c07243bb802e03941cd833506760854188c35507a212041cd83bb117a35b47228eb506210eee1cd83390916120c19a83bb11790c461cd83111f7e369c19a8cf706b20eea217c5e31bc50eee1cd8c0d1f7e371c27d82ed085e0d6c1dd449b80fe39b403d437b87ca0182188c35507a212041cd82ed0e6e0ce419a84b309360dec30b83109d33056449b4dfb962a186c5884d4f961a34962938b1499ef136c78c43bb89020e6c1dd83c7034d0d561aa88c2862313c426b831105d931a65378ecf16150eee240839b0aea15c47e182a286ab12041cd8c7d19ee3914242847d066a31a427c83bb06aa168c18181a71a6a34b2634c39b0672121419a8481186631a41e38f491bf533de1cd8d25067212141ee8d4e986712147b8435587360bb4214833907960cd20ccc19906aa3f141ad8ade86bf0d7c619435599ee0e6c63e8d3506720cd4242847d06aa13ec1dd8d2c99ef0e6c6928339066a3a642428c3386aa13ea0cccc3307360cd4240839b1f960bb41e28339090a06642d181a799ee069a7e5c481073610dc218842906720f2c6a6c3c71bf530c65758c31146d30ce1cd83391f8a12041cd84b31866122c56f8c0d1f7e371c27d81a705da10bc67bc2a30c7e15d41578cfe98673f1425984810936136c78c8fbf15bd2f7e0ff8cbb19ee176a44dc2b917be0b2225bc4fb06f6135c198448187360cd4240839b1bd2006c00e835d117a169c2d484b68e6b0fbc39a8d4c895f226c01384af130e263c004896c913728d44e88a3d001228ca25bc8bb096e222400488c2896f221c4578003113512061cd84b7003639b46f48c33067212046964e6d846e39b27e4c9191eb225ea25bc39b096e0ac4619807d07763f1e00d80aa9f8b0e6c19a4c33873630ca25bc39b096e30ce69285a718663a642cd840c896f0e6c6f4807d00fe0eec79080df096e130419846178736367c69585851f863f1430b82a29f8b0e6c6958fc306720cd40cc85dd1b253f0e1cd84db06713efe1808fbf05ad3f0661e8175035a15d27dfc39b180904f609e813f056d3ef61a185488e37106438d4fbb8a5e16ca7dccfb50d2d3ede1f7841d05f13ed615e802906993ece01483850fc53ec629789349f5f10647704fad87fa39d27d5c0e30836023a7d4ce3d18791ab63568bec9f4f0f241e54ced807633b27d1c3c900d13e861c5814c9f3b38ac19b835f09f52fce0718bf287430e8427d4f9986ba37e27c9c39f09f5330e006885c976717ac20e81fd1766330a7c1c0231f053e3e15f8aee9ca307ec7284f8d8a523612728ce5119593e2615e85290b653e0e0ac8a70925711c44954d2980ea078460d82d6806f06ac01b8d289eef14847cc851a98ab315428d4087810e26227b8c47d09f51c66014817f0e313dbe2c6851c9edb11743554f6781a6382406484f309ce3674612c2ed18123092150c2af05411f8e15d87e29a9f0e6c6a74929857624a266cc2bb19b1304e0138c12841700ac105464b8052192a3a0c3890e8118462978610816b0aec05a4ccd8a5e33326dacdb502313cfe0158f3e864b14a41924bc385762f0a054c1e101511a9e26c86a68a2b118c28a4d479a8e39aa0e2c491038918b6146862c85970044165449d89b21272735c4b31cd535560088d54862f0af418b476585761d9235fc2bd0d7d1af615e86bc9cf7368c1b7816b07e235ac2aa43cd879a3dea408c2b71bfa39ea32cc41b0d710be615f8810833f0ee4284819f0cb20be27b0cd090c853d7626f84e10af124ae49583da9eb305644c94f5189be13842b84dbb88aa36ea368c42f09f51606368858086eb0f146b483748997133c2654f4f9be2307217dc44b05f51b2e7d186ca9e9b00a45664d0d86fa194a265c44b05ba0eb4213c427099522b614a8d0c8b2b06b42ca44ed991613b21e5c4b30795229645288e5026222b27a5c4d909020e4427d4929871614ac49482e29e9310dc1764cc999923c0a7a3c48709f511fe23f83f907c5035606a8251018d304e0bf8c1298770d6c61d88249e8b0d6c6d38c8118691a861e386a0986b0b6416a83bf03a51b5e15c82f30dae30d423a4f4383d201fa79bcd531e053cce22f8d649e3313cc78c4f29868a184a793cbef0bf206961e682d48247069414d81229e3f034c01f4f1d8602146c22f88149e370e641c881d31c3a371c16c4e1f88e209aa30ec61d0aa51c4e15d86a48cbf197c5dc8035059a033c70f46718e2619c23b8c5d30ee101ae1b1806a9a8f13c427a8d46987f134461f4f19873e069a608c6730dce3c0a484c131118922ce459813112111dc61468c1085130a243b886509e2b115c22c8d929e2700943214f0f86d60d9427d4e1986a613ea2f6c5ed1c3217d20a4c52103620522783c2bf09fd19a60bf866897a30afc5e84f0587fa0f8a781c2bb08e930361c88c0c9def3d744644eed85e62032773c4311dbf0fdc27d483b8c3620ea76cc33b1b39353e1768d4f0669) (q (ReplayFast.packedGroup 6 0x4ac2fe82bf09be01245628ac31c8e2b0226fc2bf138626fc72389c480930afc27e817f1aa21a4c3a1856d1e46012222ccf330f2511061cc84411b8e116416b44bb89ae0afc0a584bb1201135e15f890289770afc453857d1d9e1ea222cc44107323b2222ac82b101e174c3ef444387e60f8a220c2b91c82169c575443381c61e821e5c44110410efe15c83bf011a2b8c15f82b9079606641df8509011a2bac5728adf086e3de4574862b0b3a2b9c30d8e1310590f2e22883bf800a023415d835d06a60b941748301077e054408a8c2e877f0d4c1728dcd08ae105c27183bf038a16ac17483010a12097c15d8a3915963c443d887ed0f2a12b4057878a877f0d4c17282e90602152a1aacf1114710ba61728457061e0ba4172c2d708aa12e427d82e506aa0d741df8ee70bb10efe15e82bf05762ddc1fd843309750d5616b83fd0a960b5c25c808d06ee0b94368808d057e0d542c784551dce0afc0028b0b0a0a35a46fb42e585ae115465982e51dce30142ec42e585ae027615f82bb181d001617280050796137c04e835918c2387204ec00508560f2c26f809d08860efc6bd8c608887115476f43bf85a6001204ec3cb000a0efc1de82d305ca027421543cb85ca00141e584550bfe0ce2220c82d0aba201a1e5c2e5000a11041a983cb0671110619a82e487c315741f044398a761ed2198cc0d18660cc2175c2eb1ad910ae15f88c2836306a43a94049972e18ac5cc400585720afc56f800508a210e415c89e2800b114415f82b90fb20ae4574850905722bac04082e5009210ac002844509de135a002c081009210ac22181b10a12023415c82bb09ea13e422b84590b2e11042ce85ab16d22cd40fe80048883020415c82bb155a07fc15d82b916ca16742d5861f16d2084c30d87e0885706c41728509011a0ae415f83551ef2164c6688cd509e613e41e7801d0882005c0c78d710f4d01260248e4087c3157c3e640498bf2114421884290a123de404082e5002e16c41c884fb18663acc72b83e11a4e01221f0c7971ae101262ce85091ef2020404682b91b5a10ac31583e10f461e143e68ae1010e01240a08fc902e61ee2215c0811b5a0ae452989b101c610aa2d8c2e5002e10a40408c7d1b5a349c2d883391f4e0cd22d8c79f0b6218ac411855f101116c615c8a530b6226c23cfc2b90f3d1e9e6d680870f3f1f0c3bd87cd0f2218ac02589b08f2f13046ac45f985ca126e072845085cb0b942f2438d857a0aec1c642e58bb20ff42ec85f9086210e421482d706020b9417e84fb05b2130424d477997222e3430d8b8e8bf30af439b450b86ce0b521fbc3f709f512ee15d82bd16f22e040468b7b05722d7c2848b831bee12ec5bf43f787ee324a25dc61b0bd6209c30f84bb097e0b4a284c2bf057a10f42d38afc8a0b141440f87f70a121eb2282c50b0f4e14143d4450b8a16141c3fa45b181c61e5c3bc804d0f2112de17e82d6887b169c2fc881b096e005c21e8c0d0da2023415f83550b3616c43c982bf09c2241c2f5890489c30afc47f443d8bf2206c25b85b1011a0afc1aa8c0d0f26163c40f88f309f6137c27084e3087a37a4402882b0f3e15744e08a1b01c6296a479cddf096d1b4621d86d0910b2e5c5cd857d17291e4e1808c548b63303422c84fb09af135c6d544b7857e0ae425b85a116e112de2fc80170b62172c15f82b9110a37a4528881b0bf202344d78793140636b4071879f08b23c8468e84b68f27006c2fc45b1857e0ae44428de914a2166c5b7881b0bf2005c73789af0b62006c50145b1811a02040718dad0f3216d42d887930e8a1e82442c2eb0bf1206e15f82b90b4e2b7c1ac8c76817b02f403f473785762bb22fcc2bf0576169c57745f59c82105e1ac8e1887c30ae431585f50e6e2812046c3e1011a17e420b843106be3e7440d8334882f0afc20b8e3e90370e4461947d9886e2b7a39bc2b914aa2dcc5ba8a9d136517d628185eb0bea20aa336c2bd15b917e620b85e480df01bc2fc8da5056a33122f2c2bd05722b7220bc08d07c2105c2f2836b06ca13ec21885d88bcb0b6404683e105aa0bf4773808d082e176615e82bf11e5105e5f88c0d082e38da046c08d0a970aec7c7442b857216ac2d3825f18621e52046c08d0856114615d82b915b510b66bd84fa88570d6c16c809d87ba1142046c2bd05720aec5af808d06ca0b6415d82bd05720ff45af408d885a027415c82bb057a2d7c1f0840f07fa16ac2d382d90b460b5c59f859d17060dac5c08c6116fe13ec2708435141207f4046842b0cda17ac3ae8b791e1a34ac5be442d85720aec15e8b5f07c210b41fe8f0f05b110b615c82bb057a2d7c15f840f0866137c2708737086a28241fe82bb057a16ac59f81fd05760af42d58b3f0b4e16745c1807d16fe070c5d386af0eae392c63f8b7d1a562de2215c08d1d2217621f0c45708aa0b5c44282b9057e0aec7008b6108560f8419c442b89e238045e182b905760afc5b0842b16d610b45008e0108aa116422b840f0b4e35c42488b6d0b56167459a8b6903fa152c10985e5000a2d8c2f58c7f1056206c3af86090d6e343a002c2b9057600142908dc102562864542454b85720aec3ef87d90bd616c45b187e10a96146a5e1c2b905760afc5b085ab17860e8c15d82b916ce0afc5b0842b16d6169c5b68f791862097c31587f29787) (ReplayFast.packedGroup 6 0xafc15c819900960074041818f0f4a048c0248c0d057e0ae40cc804d1802339c2c78173071d048e15f8355009a0bac6048c6880d301241aa8c0d07320b9c1724033803a0afc15c8199031e01a402580330f4a020c1aa82bf009a01246738c6881070d5415f82b903320134025804905b20454606811719ce063c2ca85c50f4a1f1c3e4850711fd00ce1aa8083057e0ae40cc804b0092048c11787c10ef60edc673814f0296064c0d4810505b204643d785c70066057c3e5406986aa012403483cd05a901a61aa82bf057206640c7819f181a01a20cfc35505d60c340248ce7057e0ae40cc804d00961e943e3819f0f860ccc5f582ed08ba0bf466786ab03560f8408a88b31511067e186804b0f8e0d5417587c51802020c02482b905760e4417383c30f7e12a4635844b04fa067a1c7c115071d020e02483350106012415f82b9009a0b9c1698ade871f05cc15f8b0f161a29bc5858e991af10d5615f82b9009a2b7a041c2bf0572066400e818f00920cdc19a8f4b08c2012c3c3843d0f8a0e641c88f2b009a0ae415f801b01ee1e4404181d31405013602483551ae2123c02682b90b5630c4024848f057e0ae41aa81991ae2005c2d5804b04be349c3de438d87263e4a1aac2b9057603d456d43318782369a13ec04904fa0cc429e85410ff10cc602487fd0a7e2082148c24d037502765f18e37013a1552025c29100950ba61ca83a084fb01243db84390f65012e025854a813b09f4229404b80920274710801d00960afc00b81d685cb074c169406b931a05fc54c404d80d60132148c0f501390a067128da70b21075e54d817f131d02762f2829103ae1142025c2bd0572012c04e8adc83af126c15c801d010d0276025849b05722b92025c0490096027416c40f9866a0cdc1c98c328097012c07ac3fd00920b62035c3f305fe0b4a026cc0d06620e64216404b8bb20afc15c8199161d012603580f50092012c02683c506020ba402883c5059e0bfc7a383e2811b01441f18487096e075a026cce501e9012602482bb009a0af4476404d81ea03e402683c506020ba2026c04d009203d400d80f91b5a10dc0028509011a0af417284f7078e383c1fd8df70c3e14144dd8a57141e1de421940f9809203d407c80fb9e0a0ff425984d9093103e617680f51812007400d82cf0b4e16ac07a8049057a167402883e30ede168c26d82130bda03e42bc817911fa012415e845501f617ac47a40fb857a2d3c50a8b93157e29640fe8c7081f3012415e80f908aa23e426f8b930bd62e4207cc049057a23f207ac2b9009219b2057c3bd0972372204fc4b919bd01ae02485d880a312cc200404d802e012e15e8737009301242d5809e809302bc024809f0b4e31f402582b906aa0134618825f05720afc15d87950f7a1f9c02889ad003a1162026c355015e012404f85a718fa012c15c804d04be30c407d82b905761fcc3de87e70ace006c2bc8b66809b0d541df8049013e31f407d80af0b4e012c15e82b9057e35f407b80f5183203e427784f305020aac157829d18621f543f987ed0f7a1f9c3f585d308f201343f8877d00d618921aac04b05230ae415d8233802e238207cc2bd05720aec07c825f18621ef43f987e70fd60a442b384cf071e1b243ba86310ee2172c2e687d50fde0a741198210815f012c2288017003a0afc15c8199031d027e720804b80920efc0578c25015e01241df8355009612141f1404b877e01241ae80af06aa005c60482bf0572066400e835306b6027c262858f057e2c2c034818f09ae0ec402584dd09d20e321d8c2bf131d012e15f804b0afa2c32025c8030f3a012c3c1438d903a202c40b880910461e14251844907620f841c6409f877e01240578355013e137419c409f815e005c1df8049015e0d5431484eb091213c41a9835b057e0ae40cc8c090b1e00741ac835d161601a425d8423013e0f2c13cc54f0c4a09e408c44238c520afc2cc8b0d1d4a37ec1e5409f857e027c22043cb857e0f2c481409f889a108c3ff809f0efd108e22684ab0892108a04fc04b0f321e742558449013d11363c0880100961e6a211c44d0846200a226c44d013e1e0a226c04b08461e72220c9c1138e18ac4e24423857e221404f88010ba617343eb8d2f1009027e1d7809e86ab371c176432f86aa2b2a111c27502e902be1df80490a9631f41ac835306ba3c141fe8c33194a34b204fc4d50aba0e32024c049077e0cbc04f8f050a95027e22084e709ca0e7c2628049065e0efc15c82bb16ce0ae415d82bf16c2168c5b5809f0b4e18ac5b6409f85720aec15f8b6107c6207440b87a3013e1e3c06480af149d027e15f82bb00ee01cc3e987890446020c226809f0ce2108a220c049065e0efc15c82bf057611045b0845f09c20d7a22fc0490572110415d8b65057e2d8419783bd077e169c2d183e316da2dac2ce84b916d2187c27d861b08be204c41385d10b9a1f84217882c88870c1c70e444180920afc15d83bf065e105c2218aee809301241cc832f077a0efc220832f00920efc270c3f507c5137e3158455102e17443f244598332021a220c4fb080312e41f14049803a0e642fa8e4109ea11042fe839d07320afc15c8199077a0df41ad8dc708b237b416b8de50802187c26b8049003616942708879057e240445788910e5e235a024c4d70bfa0afc31e88ff0a0a))) (q (q (ReplayFast.packedGroup 6 0x191a3c6c03515de11cc57647878056009c48d454183f215022b2c00f1dd91586007848e816715842b28bde806b1c84450803501663cac1ae8f2f117a16a445d88c70a6e1dc2330cedb0b8d0e760048888853f292c0728a4c827717a42f34035806a2282067c355020e0e3a01ac035016637a41be80cf027622ec2cd8785119609660fd8c7a819f00d406780b2827712546f482590275033e6f4839d117d02ce059889c809f15541778cf2806b00d402780cf1bd20df42d4892f0b4225040fd8c7b0f01033e0598925009f00d4188804f1bd20df406780210b4226640fd8c7b1ec9033e6f4800d06fa0a7c20c8784809f00d40598979004200340058ee108321e1a01ac0b3009e0c443c6876710b63cac1ad833b1bd2125445f83990036356406788730042135c330803502b2231a3c6c78d001a215a188c5a91175013e75f878f009e2b6c18886ef13c62b944c4893103f20152027c78f1d7e0044027896d0f2224823c7c78f0b5224bc4c387918022008400581350ee11e364bc8a39124a157c0728697148219743c3c5a114891226010800a85ff3c0c05ac70d0dce106474440b39142169c46182ff016612240098889016a07e420d8ee10cae1adc08f8107174d12263c382ff09120d746b6833706fa11a43bdcbf90f09122624482fe817b0f941e980bc89131e5424488bd10e6233437585990ef512263c88fae81671e1c17f84891d8a0bfc24488bd0022106c05988cd0b32398c46540b388363ebc0ff878d08ea19bc32b8e15011e2ea43ae80b302f2176c5fc86290ac60df42bc88c8891312243cbc013111112263c3879706ba35b419b848918691e5e17f87950f223ebc2d48ac915ae04d42cc8ad48f2b004445e47918dd621ca3c7c5a915911e2e1ad8e371b4e11a41be8a748f0f216c3c387208f1307ec2b7478785fe00340118e151f5e1e162d088cc8f07004c49047818b3624fa3bfc5a115d1174e1c585d287630ec47cb477d919a3a4c46547738b4e2b7a257cacf16263a4c588445f8e0a1ad44cc89871d26265a17fc8bf0ee63c84257801105fd0b4e169846908bd0bfe45e835d05fe100c16944af917e005c3b9871f117a1c8445f80170036166c1e8811b015a1df42d484ae8efb002c3bdc13511951de640a8f1b18091dce3b388bf002e1d6407287210e0a1a5c2d485a110e62324466865d11751dc62cd88ca8ecf003442d47598046009c48c471f86ba35b419b871f05a91d4e00689328e6f0bbc685472f80262792395c017131d1c862d388c28dff35cc25d45cf839a173a377c011001a24c22fcc52d0bf119a62968668894310642504669883219a2371c02512491b560fe83548883106c22046c9881635a416c82ef067634da355c41911311aa666d8f028d4b10746a4469383fa1a160e683548cf307341a7467197ce12f2336c34d0d6919a63008cbe8c9f00a4247463d86fa0bbc15e46318eb20ed2315c00d0abd189639083b48c2f0dbc16c460197620ed22fdc1ed071d0cb619686f509ad17e61c18bd08beb14bc24745ed80523ae22f2c819000234c22ecc00b0db917560ac8566800b00147dd434f800a0d3a2e9c0050cd1173e0028f828b8f00144ec45c5800a1d9a2d9c0051da916c60028e388b27001469d4591800a1b8a2c7c00518dd15be00288288adb00145e04567800a29c20cec005033903fe00280fe8abf00143ed4121800a048218ec005063915760028a608ab700146a14055800a01522a7c0050f55152e0028cea8a8f001479c4541800a1caa29fc0051dd514f600286fe8a1300145d64507800a1bba282c0051c69140600286a889ff001469c44fd800a193a275c0050a8d1386002855a894f001425344df800a180226bc0050bf5135600285ce898b00142d944bd800a140225dc00509fd12de00284bc88eb001423a43b5800a0ed21a6c0050699002e002800a8957001434244a9800a2f1224dc00517b1123e00286a488f31ccc7b4445f87ca19fa22cc2410381115616b8d931ee6100c67144519c1e316c78e8ce2889b1064220cf5f1e0510f6002852f083224aa21cc1511ee633ec130442d82f210b221bc005179910ce0bc812b085b393472a86290bd2175a191cc750d250c6618c831704120c8c6dc442b83fe0e3a211c131071d10060fd81cd02621a2a1fdc1631b6604621f0c1e9180e102c62e43cd8832185a1e5c3ef0f9d0f0e00286a90c360cec65a85bc878318dc72643bf883607e43b943b79a422b1c1d8ccab19e10e8600281fb10520d340e186971dca045a172c5e905c90e561588c1c871f00145db4355800a35fa175cd0b1c4e249a172cbb117560b845dd811e857f00144968bdc857b364c69585e90ba90aee0028f0b08e90ae60fd81f9142d09f629784711e2509ce7c58afa833f09cc0664199855e0acc12d419384de096a0b9c0050cf1057e0308694829f15bc31e412391a607e444740f5839a07247a9408597f6047a041c24d12f101a61f286bc809b2b4475e8a3e809311c418082d5102a0cec1f2832b182e3762002c2bd057200140248adc809705ac130404981ea10aa019c1510229001602682bb057e2bbc00b803300920d5460682bf057206640258069010600740c787bb05aa0b6417f804b057e0ae40cc8d6b0f8e00143e287c3009a012400d86d506661e1c7b6808507c2286a041c06906aa) (ReplayFast.packedGroup 6 0xb962d38069006a10e41888017002622fc46188c11112106c651831d001a216c1b78d1f0b420b94466431d863a0c7a21cc795006a10e22c8cadb0b220c7c2b54591863a15ae00989e2887322f446088c308720c62276c017117d138624680ef019112be00b8aca88db008c49a40bd80161b7428380bd069d0f5600b8068876300ac70a86dd0df61ba423987651f220c5218bc4190836281a16ec01300d10b2e6dc8e15062e0cb438786dd07aa0b7416542f788361a0a034c06910e50a2609881f9071d093e0bc817280d31c842fe831100d200d4460824f0f0901a618880690512233445f801b0b320b0a144c9091ca21dc2127c38508321c6c5fc86e50dd211b4359875b0cae0a22034c4af062201a427084ed0e421e1417b83b10dce093a29fc00d126913b625784ed00221dca276c069113a12bc00884e106221dfc0068011036a0bdc20c8f9707b60f94234893117ee196c2cd8df089c31c8427084af001a01a444e84ed117e339c40a801b0972216c1b388cd0da2074c2468f6689db0c44257800d00d2227417b88bf102a006c1f283d707b2345420784691ece2152270c795095d0b9620c81fb076a0b9431844af895e21ca127c1fb0bfa1a5c35a8d131752341c1278bd2895f0aec188802900d23ed434b86b50f0a17f40fd87891a262f4c5d4824f839204b40be824f0d82194223cc65b07ca0c62237c65b19de323222fc01b124110e61f78770882b196c029836f1c750f9e38e84ba875b180438d434998061c521a0c4211d2d0cf643f8e51110101a62d3806910e50c9e348871480d3230c03482bb08e60e143bd42fb801a218c42a8ef510cd0bde38786b70e0e2eac68981071a0d01a62d48069117e166c176c01b11760b0e46288cb1dea2222034c2bb058601a445f859b0f2a339c40a85a106760f942288ccb0b0a347a168c01115910b0e15d88c908e625fc0bf83890a5a1bcc37c87410e6613842b540698b4201a20e8ce7308e901a62d4803500d226e40e840bd825610e2034c069017a00d42d0898d005611cc3558998823b14b43b240bd806a01a401386eb0df61ba405e85a90bfa2b3408e86ed0eba1ad434b802708321aac2378288825f0e2c0bf8478817b0e1438d8fb308e63614177832706760c5c1f282c305a21dfa034c721006a01a44c685a90b3616840568d0908bd01a603480bd004e00d409785a90bc6009c58b8131069e166c639412f804e2bfc09885a9069e04bc56641cf8036279a05ec0bd039e13b4013800b0df60bb45df88bc85db009c26a8be715c63bfc2cd8b22839f00d4176801b102a0f940e742ed806a2b742cd8b0507de006c0e7c9e717e604762d08b06817b009c38282fa80d3047401a806906de0b641f286bd0b42009c38286b50b52166c1a44069806a047403482ed0b52009c23984d517ce19f438286970b36073c17b867b026202f435e42f795c23bfc58d42ed804e1c1434685a915fe2b3456e8dd5025f07343634069804e1c1435a80690b520d042d0859b0b52009c26a8be70e0a1ad4097877d039f2b5477f8ac8825f009c38286b5069101a6097836f15da01a416c412f804e13545f38aed15b63bfc17b411d9186073c08e80351232264c176898c823b073c08e80350f0e1c1434b833d07ce16a425783ad0b3610544b2894b025e259a1d6c95f128e3b8c1d644af8e0a1ad434b868d095e0bb42cd853f026231cc1a7453f96a62e8429c801b144112be2cd84af02b238342838131171e07345a544af969a2e3400d8ee314210f9e38286b50b520d062cd84ed07cd0cf60e780350f0e1c1435a85a90b360cf41a08957082b14a429f434185da16845a18b891d262e1a19ec95516f62cfc2e78b7e839f073c2d485a1006a1e1c0e8c59b069a1ad425741cf823a00d43c381cf0e0a1ad419e85a1082a13b42d4859b09aa2f9c38287390d6a1af439283e503a20d047498868868325244a7813106810746382869703a2253220ac5a10e0a1ad44b185a9128e3a4c2cd8960867b16844ad859b12b23a4c2d48944839f047401a8787039e0cf42d0898d08e616a42cd84ed10fe21ec4408e5115760ee600d896e867b262c0e7c11d006a1e1c2af86970d6a0cf42d0841508e616a4276859b039e19ec35e81d11d2607341a781311219074626a867d121604c405ec11f069e070c0db80bc839f13b400586fb12fe157c39c86970a622b5435e88d90262358c1a7817d02f6073c0e885b50a26143c1dc858089db1af41f28814882b157c35a85a90b360f9e2d0834991aa23ec74988fc86831cdc16b433d8abe0bee35a85a10b52166c5658af71d262be2176c34905d9047608e88bc825f04c433c411d823a0bec09742ed8a521afa097c937006a0f9c3c382ed067a0d0409786bd07de166c48f412f88e63ed42cd84d50d2e1ad45f38eff0b5216844a689690cf61af46898d0717a6112420a812f025a072412486d287cf25742d4894700060eb600d892285f7047415d88c3068a0bb601a878708e61354005821517ce1bec17783db064e103c1be82ec851307ec32e8d1317a6341c2ed812d05110aee01a88c0823b00d43c68aef0f0e13545f3811d12aa3bfc2cd8958823b1e1c26a800b0df62f9c1a686970d1a2bb41a28591042a0c9c1f383eb05760bec1a78d41023a099c0a9811f0516086427642fb899e0eb409882fb0cce)) (q (ReplayFast.packedGroup 6 0x6c03081ff01ca26540ff898703fe02bc1cc896d0b4e266c0418982873307fc08d83f283ff07fc00d888883ff168c04080af03fe29142d3801d03fe2b5c0718081042602bc12f88b703f20e620ffc06101ca169c00e8081015e10a45198a4703fe2902214c0e30b4e007445d8081042602bc12f81fd0733018464c883701ee35f41cc8338815f01842488d71085231f41f18399015d10a60308d71092210a42188d59098236aa229c5550aa205a42294687804224922fac24d0be919b60f082b68ccf003c42f46538ebe31fa2fac66d17a5018603088c08baf05fc29581728b8f006c4f740838a56020c2ad458f8d6612f22aec01b111914e672e851c83ff07fc2c7450b83f2163a27fc02713190bf617e850a886706bc64d40618b56018218ec31d11a10cf62948ae280c3169c03042c792a617144a840618b460182105c1fb017b0e3c6ae835480c3006c030408d995e227a030c06112da023403080bd00c20fca05ec875058e220a046c061017a107c1f9843307fa38840468815067622742ce820b10f60cf443a420b84162602219c86f002221da20fc86f001a214a1f9c01d10e101860308888864707ec0dc406180c222ea18ec00f10b901864678ed7058e0182168c8e9001e21a2163c52f0a8d088642d800f1179027e7bd83f080c302f4030888b013e27547ba8895019f07ec067409f803a221a030c0bd013e0b1c030822114fe2a0c540838902fe0c8c65d422180c20b440308cc315ae236c1c4808d18262272030c3d5063a08840308a8d0b8e1c02030c00103f20fcc0308a30811b0ff4710865b1d763aac046406187fa3884046840f00c212f218ec2bf06390f564508011083d0b1e05e82c7013e0c0c0008b5b11b60e246438e2086070b4453342c7919e233429781fd003a16745158354813f02f416383d50866228c2ce809f11ba237c18188d8886722842ce809f0866243c77a8914886707e429780ce87ab0f5400e88aa87ab0f5400e8a5e87ab233c2ce83d5085b007445b43d5803a14bc1ea42c7817a0b1c20fc79514d10b1e16380bc87e7038c12684771de502f605e8872826f045c09b8118817b169c2d580bd07e510062c2845087e7193c297865e8637045c18d8118817b168c05e86528773078408b40bd9dae00a405e83b90bea2cca1dcc0290aba070c7da86971b1e1c5205ec0bd1dae01a445043158a5e2baa181c1ff0a5e108a15fc52d0a5e2cb2131c52f166502f62d5859d01790886296852f151902f62d180bc82fb059466741218a72224a05ec0bd1dae048400d817d16b6131432b864f1352268c4be8bdb12dd05f60be82bf0626284c3274121817a3b5c09082211352268c4d5897d0262001432b87150771088605e81211dae006c01482210bea2a0a110c2210262193c29789ff16ba3ee438a4221805217d45ab4121817a006c09041978a5e29da090ced7024205f618a86670a5e27244e68ef51301048601485590242123c2978a2f13ba288c2008a2c824300a40fc855d0a963ed413186970eba123c27f81210a5e08840cb817d06062a2c5488a8f0bd631fc2eb841f0ec10c0e77181cd174502f62d1801b062602f41818a130c9e21b2181c0bd06062d6c3278874860702f476b8313057e0c0c29789bc8607199c76b42bf83f200a415f855d14e607345d2848e817b0c0c4f083031dae02f418ac97512e625ac4bb81fb039a14bc1aa40bd87e60c0c76b8029017a07ec7ba84c5076a0e3c32b8757025610b45d440bd8b0a0c544ed89fd017a281a181c3f31dae0c0c34389a9135614bc00283b50cae1d5c219468787e60c0c76b8029091e14bc5ae8fb50d2e1d74219c1ff197610cc38a43039dae0fcc18983031d02199e0fc866686073b5c0148fb50d2e07e427f8ba9025605e47b98e551c9a367c18185f7074a0ab431f43f387e6006c4b6864f0a5214bc51243f38b463b5c34381f903fe2b5a04fc451102a027c2c583f28d0f0c4c624864f0cce261a04fc4510b16027a33ec61b1f7919ee1a185008cf3009401489188c0f181c08c466786aa265c0e6897a8cbf006c4fa465d8a5e2c7a329c64f0ba314bc56c43e78ba20f9c2dd46238b0a09842a881690c4519460a2818081af13d406b44559ad21152323c35b099902761ad809c85430ab4150460184761b0a2f1c6ef1df10fce1f98ee684f312fc13c459180561b8a2abc35b0aad053e272814e88f30d646bd44398a5e3cfa034c10500d108f6007865e831b08f40c643d58d262a8a18ac5a30b3a114204fcc0919ce0e9404f881481af035c6cd42e588ee194a16ec4f31d590b2e0348a6e8587079460d40698b4e01a215dc025091d01a603488c282bf19fc65b864280d30aec18882e500d20b2c300801311120b0c0fc841b1dc6102c0af42cb89da01a215dc79505760b74188806907aa164215dc60102620b7415d843905960bcc18c889d07ca0fbc3c0865b0386249c343868d179e2ec436d8315097510e6300813105ba0aec188843903f2000c77a868b113a070c23c878085bb0c441728069006a0b7457f8ee30d2e2b7400b86e71e022bb215dc31105ca0aec2f180251c862eac771855d039a166c58d460185ca23122fec01313c1178e3cb80688763004c4f542cb802211cc01582cb0762226216ec03505ba279a2e7caf1003627aa21cc069002e1cba18ec1f9019d) (ReplayFast.packedGroup 6 0x74456644738cee26521f3c75912f10cb65838599160900b67688b0e800721cc0168011117a000c196802d0e4a1d9a196c32d0f2a00b2196c32d005a000c1f38766865b0cb40168a0b08e6000c00c80d305861eba239c385001a00043c788650a520eb443485a118a221aa1f3c019072b0dbc6d1878d01a61ea46678040865b2304016800d00061b8c42d428386de134c16c427f9e4a2b3a132c41b17a90986373875b049507c656c852715a1055e2c282610aa636cc6d8827f0729054e20d8a86805b22ec439802d0b3a282c016815306263ed42cd81f10052129c5d8871b091e14bc2cc8b3282a7054c0ab88c08497106468c863d19e1086e010893482af00b40018a0b02ae230c17f832083370064444415782ae00840cd8d4f0baa24da0cdc021033506be59985271649066e467832110b6149c20c8e8d118d05764a1852b1279055e461800b1f5e0c820a9c59b005904e60c080ad835e3c7a016c873005a000c05688c100523ed435a88cb039a193c5e58cad0a0e0d3c29782830336099410d86ca817f00a41c284710a5e0cb2016c003141602fc01688730922232c0e688bd027239242d388cf118e186c2938c7d0b460df44668f0306aa1b9c1f382e28273169c0e6811b119e216c0108567069e15bc36c800b02a6055c10d86b51796394c1258138805b21cc4658473017e14dc01685d911860fbc4678135039a1a3c35b8bed021a2f2c656819b04ca092c10d86cd0d4614d40ae45d9817e22f22eac3631b5e34d2239c0bf0006232c23985371e5e231a29bc8bd1186216c244813488e722f429b88c2817f000c0e280be889f264c30d899a817f282c0018873089e230c3718473017e123a239c8cf0a4e11cc00580211a362192239c6e90e1e1e2c463444f892a3cac71b835d119621cc463885b039a00842ea426d86b63882121cb510ada2d32001c003117508762ec8d808007227443980031416087400680110002230445e885b04861e3420582d9118e0cec325424391820e14465824307fa185c68f85a7193210da121c8cb1182230c2398bf9119a090c46386170b420f9466688ce84873e342d086f71932365a10ec00d002222f442d821d0ce2232a10ecd1b118e07dc2d988ce83ef0d742d38d6d066e230c1be8469003236dc4444003800621ca0f8cf5b1e05022e35a8291119d000e44e8a0b00061bb435a859d11962f2c2d38c988007227404588c30032222400188bc8117227400c8a0b0582009c26a866b0dda1ad444488c301c61c2c20d8fab03ee07c4045826d089e07345e5821d0a0e0d3c12186750f6509b601384d50cd6038c5d7826d0e1511ae0e688ca84db106c235826d01150a5e14b877c81733aec05c865a8f6b15b45a142c3881635a432d82c31d751ece0cd8c568e4b034c2ce87248f6305c40c047af8f521eb60c087ab82e23ac41ca47a9856a3d3a3d3c465061d1e9601083708f4716cc51e47a18cb61184029479f892a37a406484e71ab11e7603088be8f3700644f2479980c229aa3c4c78915a51e5e599852b16551d8e598852b16510fde72f83f68a7b1d8c29e47918022238a3c7c00d10c118c62ed8757076918be1f7862e85f3106417c8cab1019165620c87cf06aa16d431845578aae16545f14525918e1494464478d86de1d2a236c02b08d917462e88acc8f1314ac56c42bf857e3d5a3c3c0ef092d1df612d826f07291dee1be833b1a6506464f389f313ea06444f7453d8a7a2c8229cc5390a3d14f62938b2c85cf14f473442d385ce0b4a392c3fd0e4a2f221d5c49118fa35c471583ab09de38cc0e28d6e816b02d42b6477387ca3332165c2cb14c5001e2388007196e19fa3b8cccd07ca39d23b0c4f509e2125a09dc13b0b751d0624880d31c2e03247198e771ae110b60a8842c8e6f3c7c02b8dee8e6700ac44e47259d7608dc6254701871600845de45f38be6315237dcce51cbe0c1423c84fb186610d478246f383f61422377c1db18391b8e1ae8daf1ad91b0e1778ca68d7f29dc2958a728ce3102c5f54247848e1b4a26bc4750e1a106c7438bd0885b0cec280441d87fa2faa174c2e906be0cd21b6cda71876335c41240d986da0362154c6711bb10a2615482890602107403481b500c21aaa144c41d051214bc03488ce869300347da4289883a0d2400d890d051222521a4c41d00d21a4c0fd84d7002e006c067842310f627244b8802b004a11c41a48e0b113a247407082411bdd107621682a90d26007400b801b10e2221c01486bf1162107445c852f02bf11c40af46bf836a0c0440a8d6907ca28ac7b5441d9766166c45a42a98d7e005c00d86c305521a4c008831907ca07ec034841d0a5e126c0678355049a00a401281c3113a196c429441d912e107444146c38d7e2ba400b86c28553004403489170a5e11d47da82a88d8f14bc46746c380d223ac29784d710ed1b06238802915751076014841c8d7f00740468693002e006c7a08aa5083a277a2b0c0250ac11af6012885a8d5735a42d6469380c2230a20ec1fd083a13541bd82f88d23151c4f444d78052033e067848e858b135c37a82c48d1b07ec345c0ff1aba15ba32ec6b719f1155606785f480c3005c0304431960e10a6012894087e7009449843999f62250a151cd9f054634aa0ffc65d15fd065e0cb8a6c815f35dc6d88552810700944a140618b56))))) (q (q (q (ReplayFast.packedGroup 6 0x151c4fa425d803614c400b82f90b4a097440a83e5002e1d244c6425d8a6231244d5854712ed073e009898e81432f9c5d88ca8806322841348031014205d445d88bf035323341db88c282eb14c40adc11b008d028608d8531114209a402380a10a7a00c40aa84c51176233c32e8b2f09fa2caa050c53101ca312405088c082ab301c05d83b9035238b2050c029119e057c461404783ba046408b8137035208bc11d82ad056205d40e0805304b900c613488a1039e233c2cc8031008e02842e988c881432bdc27e8af4808f2c6c27e8b18806316642d288cf0a4e14c423a83c3008e230433a8cb11176151c465888910b6186c2af80bd03ea376c19d82791f46105c2808de5014e056c0aa8031105e028441943c3878614a401481d102be2bba1e1c5290e1d073e45083c30b32233c46585a509fa142c2938547039e03942e3450b959a039456943c38a5222842d283c30e362b3c00d8690878714a456c85470cbd09a645082690a62011c17c83c30a3210b42a18b150a162c422a1c5310a320f0c17c842d028e150c5978af7076e2b540ee8e051962046418d81b1183a01e404a81c08a8714c428c804705f20f0c21688cf0a1716b4281c1dd02320544280833b19720b52216c53118922c1c5848aed15fa2c1420c83b719922b3417781dd05aa10b408c42f98a32051c40a8ce705f2100c1a980e50bee1e4a1e1c53106260be429483c303a22bba1e1c53106260be438d83c288b30e3c2d881ed08b10f0e2948b33162a0eb457d42f98a32051c40a8ce70036114420383c706ee1aac0ee8119007a3072134c8a10a62146446782690a16150c2e588c305f2232c27e88c885f3232c2938503008e14c408d861b1e0e12dc05e873d0e3a302c4608cb10bde05447d483c30a8a06dc17c45ef817a07d40f784c50d6e3c1c38e8119022a070c09585bd0b7606ec0b983e90bde09140bd868089fb13f42eb87270256045c08a81c302a20f0a2a1c5270b4a2b545678acb159a186c78383b50e7a04bc5698ddb0676183c2a18637073e15ec2b8450b84d2233c2d28647159a051c40a8403003602ac20383e50c8e339c2988afd13ce07e42858b03072e302420786d11852311c1b381c3063509a646785a50a4e09a40e8871e8c9700a4325471f95de1c6e014852702bd09a60148527003609a4024869084d3339c19d8029159e11c4134470f83a22bea28cc40b1ad202ec3a581e90a3209e42e44647902a101c6068f1b0c8d194632881148d570c04355467d804a1fea2f9c4f90be517d6293867c804f009c2fa40fb81f63882152c061054913fe66188a287cf13fc1f340d989ee03621cdc39b11191c2e0018e308d3f051c34f406780ce000a343cf990e3d0a26082828889ff009c343402b805613fa1dcc1e91095051e0a383b8844b005400140f5844a03d20c6c46303191bbe6cf8da11c7a068c05742dd89de0b7236cc4971c111aa600d82c282fb368c1b780d3008205f43a646a3902a101c67383010b421154228858b06ed0e5606987a9072a1eb2341c6f50d61191e3688c0886d70dac20382d8809314bc024428181ca2fc41ad864719ce0a042ab82b318c90b4e1ae8d6d05a60cda33bcf3b1ca9040e08186968ceb18dc78c44b58db21a5c25a837d1a56367c2ee81791a02395225ac4a70b0a1f8c1778be91b2605e42ee8e4c86bf0e7c2c28e551ee6118c62f835f096a3e7231ec4db1a55183e1a98359083f074c6b284fa813b161404e4055801e015217ccc670c1d0bde29784408007000c45040b58d1e0012001c0030b5602d2132c06115d902d64618873016a004417c826505ee066a17cc41f0006169417c441f816a004420f84190d06099613288c08bb311c4686441f816a099433b841f0102172c008801d0ce9099646180b5000618f41328ea108360044731859f132d09960cd863d016a004420d8e630c7a19dc05a801100061a8c132802700421aa42ec81b50b3e35142ea893e8d53167c52146a38b3e2cc231ec63d01ca22fa31ec8730cee282c05a801111920064444841b0e020e2c66c892917fa2c9c4e58942883f00743cd42f9803a2be205ac0b5117907de572852b15d502d650582f91186000c05a81f70b52198c1e685a5110107de20f835d003221b47458d6c816b000c2d2800d0002000c05a85a90cc607dc1e688fd122e21a431e861683ef000c2d481f711fa245c70f891083ef198c35440b5801a07dc68d88cd119e02d446346699192233433488c083ef07dc42d42f991861a8c43982f91415092e374875f0495098623a826109790be617c86ef0d522332377c0030d9b16a433146c19eea279a131c263160d0be617c86a38b4a000a17cc2f910e5135e7388999132e266c4c984190a021cfc66442f98d821c7c26b82f905fe1a8a17cc2f9003227ca360c0030b521b0468d80190d9727d429389ec8d83106c13280211a363b0c29b46a988321aa446046a38042250233bc5a90005198e36388c081fb137407e416f8cc605bc15886ee8ceb2bec57c8aed0d8227922c9cf8715f62be45768af115ee00a4308873f0b2519c601089328aaf2f8c19885568c9f39f41be8ec68c970e143b8463d870a1dca0a9c38502a5176629384d68007000c450456f883605da2b3cae30a4e2baa29bc93b0a4e250a29acf011dfa2d52283c02714690cf619e8adc89a7) (q (ReplayFast.packedGroup 6 0x228448486930236052c25d84c5179e195c0b4874b0d520cec24f825f02ee0004086801b023e05ec0fc81b713ce27d4238883e82f73cc444e4177919e05d630888c082d3005c0b488cf1176232c2d9889c82d3006c1ca4149818222840a48c4909762f3c46389091c1a216a0a4c8c3118e03046248017114224242cf83b5097612f41c78bab179e1db40f6801b0292000408681c30b4a07040ab80d1048200a42388ab7132d052600b88731142167c484817300360e3c14584bd0eda2f9c0bd81691142242400d8149113905a646788c11112232c238861118a205dc0f98ab7067e0d1c1c38411048d052600b83b51756034c06c85a501a21b640ab861109e63b62068c9f50e2a2cca060c77919ce0cec40a83e5060235a400d8017023631240608149072a22743498ccb159a263458480d113cd052640a8407060235a46738c6306ee38741e38c0918b6177c22840c1902a101c20183011ad2339c00b80c1055a0ad42d2818b08a20f1c66a841f072e3d7460440c18b4a0c0422885f7029100de0b4826902ea16940ee811702560e9401b89e916162c445e38b12806f05d413481690b4a077408b812b074a00dc7aa81ff0d82098c20d8e94806f05d413481690b4a077408b812b074a388c08d817302f2077408b81190b4a00dc09b8f27045e08ec0e0807900fa03041f28403003e017c1be82f70c9206421d2c9e515ee2bc45778f8115f10bde66b83a71c3905a61b58201083e3204461866304d222fc0b480a113cd05a60ba8269117e0dac100841f028e05a41d283b705ee22221dbc9f50bf22cb21d2ce230b0a188c2d683fb00920cec1e08da1043605e41be8c85065105a61b581471c4607747028119183a04ac0b4816301be09541e1437f8e7e0b7a198c01304350c1e0af8ad885fb07444cd42f9963e192c4c8428f95f624cc5778aed051b00940af4281904a0b642668331061d09a67a28663117e3d1400988c3119e2304325887284030d94629418d828e077427e81190382081c0b141759ad202ec0c683e080ef183c16a82d9060a074a038c0c7019a01dc03885ff013501260c4863b0ae5011e024804706b61d2c14040478236012402380e50a7a006c4f6854715a1011e2cf81750502011a024c0491c46233c00b820084bb11b42c88a3a8403198c461821b02dd055e4f3842b160d0126024801b0236011c6248201002e055c580802913250806512854716b1012600d811b002e233c1008e231186012410dc67904362632024c049118108060ba8815080e339c355820106ee31b41e38c090bbe316a100c147102a100c0558407002e0bf41008dd30da220446048639074a13642738793031e3d9c12f85e1054d073e2008585072e18dc2b84175860235a467385a503ba0be4228854d023105be0af88c082af2c340af8b0082770dac6cf8e4d074e31b42218c4280630dac14185a508aa0c14183815702de13ec0c283a71b3d001e01888a1000e21cc08d8531008e004c00b88cf0276149c0aac547111104ee29382790a4e27840508aca806f05d408b4007823614c40aa8007027600dc6928531028e004c0e78278806f14c408d8155119e232c2938531028e004c0e7856d097612f4373870d0e3a1acc3b6825d195217f41db80bd079a27cc371803708d209a406680c90482324418d426981de0174307833284bb149c29881470026073c00b84af0a8e27920e7c1dd183a32c418d413b931e14c408d8155000e073c12e8997003e046c2988155000e073c4cd8e71098a261c32680bd0cba09a44bc85311ce212f435984bb0e3a12dc605861b023605543718999006e11a409d81bb0386046408b831b0362032a09dc469048204ec06584c30c3d09a608d853102aa12ec38e84b71816001c2d6803708d2376c19c839f0c1d097632386aa839f14c4738811b02aa001c2d282f90772140c4cb41558a3205520bac601026d056e0128048827711a41208609036e03342de809901d603a41e9864110a100de0f6856d0e1a186c29385b107b618340db840f0c5204ea003c5311892001c01b815b039e09e201bc1cf04ba14c46248037111205d4050c3b5014212f20bac547159500de0ba80078a62312412e81cf000e09e40a38531189216940ee8e0502323074095831b007a034c16a82ef006e2bbc1348a0d17fe2e2a134c28d17fe2e741348a5c851b28744e9826988ee116201bcb85143e2ffc5cf4007839e097401b82690a623124003828d051e0dfc1e689f108822bda1e6c5470c9a27421bfc9e108822b2a146c28d051f279c2a38acc851b11c4146828f0cfa151c490428f8cfa24ba146c14701a630740e181e71a52204475d80ed07ca37bc12085b11a7e2b52134c25d039e00dc2988268806f051c298811b03ba381408c8c1d025600dc18d803d1bfa0b5416c82ef060a0f9400f81d301e60a340ee85a50a623124216847108b227c45fa8af6851b14c462483b502e62ec40bc805f06fa0b7c57d41cf839e09741e684d70026001e2988c49096e12f42628c0b17ce26344cb89871316113c238865d000e0e0c147867f07b602f41bf828d07da0fa461f44d784ba004c0ee811902a2169429884d7131513f60ee82550d3d0f36009899a878717ec0e043b9936e0f344e742798d222b3a12ec72b003614c4624811b04ba011c00b89870a8e25b2134cc4915b2) (ReplayFast.packedGroup 6 0xcec672830500a23c1420f8469090e22740158642808f228400283fd0b3a168c08d811d0df6011c0068ce505de01841da8bb102b203041708725081e2274027802b16121554583411d80c2007a006c00519ca0c1472f83fd0a7a31240f88e710d0e1bec0e28c330a6e1b2c77483e3001a103c2a040ff8b3a0ff413b8ca5015503461fe806105b20b5c1e2830f09ea13c470b80a708ae0ddc75d8498816f3394182836b083e0ff416c80610b0a3d4478283a90c79013e1fe82d90676339418280511e0a107c23484870e66190a023c06111ee011c43e8e7511dd011e2978912806f0bec27f40319216048446c40079b3e13947264005800e3d140038005006214c40238269006e3d6c13c4037800e00140188531008e09a47118663006e151c4f38921051a27d201bc5d1027500c600280070a62011c7a28036800b001c7a2804f000a228400380310f1a02dc7ad8148816f16643a5833b1ad20bbc3c680b701a207fc1cc8263026200340fd86bb01fe3e1c00b8e8081a31e343a5833b0b3202dc2d780d10e960cec05b8d6905de11d426281910dce195c771811d0026279467889f2823b086c0a5898b12660d2457640d180360a24484832d0856279a05bcacd15b209f44974031809e00144508007118602dc15f84bd097613145f38bcf0cae00c448488c510b6233c006810d11763b8c0e68889160a0cc40af40319b46185c1b7803107ca100c0b4811d113902de0278005114202dc06881571eaa07fc2e88399039a04c477a800d069e0cc4360415791420a3c050815b02971d94006893502be250a09dcacd125e009418340d1809e001417688a0816f001c027800506d6046c6d1861706de034420184cd0b0e074c05b830e818305ec56540b78b120e5c2d686370876052a027c0071e8a001445080070236013c20585990f1a205405b80c1057e2c3c57e893715de0e0c01286c88183198c334893315da1d4c15d40b788161e34100836b083e161405b813b00920e9c0c28d2b09d2136c0cf8d2d1b0608fc72a404f800a2284003811b02ae0afc060804f029324dc3498afd001a00943b28aee809f001c45080050236055c15f80c102920b6c02780a102de056e42d8331004a279a0abc20106d6107c05b85ad074e18dc695414b8af23c5c0c585150bcd04760698f35010503466d1861706de1e3420184cd0b0e020a05bc20106d6107c2c280b70f1a03442728e4d1c7a1c2c72a85bf1c5e154a068c5851b42367c0d1870b0ced02de2c282830b5a0f04057ce3d1c5e02ba002c0071e8a0012027cb0912862cb457d800d004a0472018c61702fa0f940b4889c800b198c2d280311142013c58a8b0b15fa2c4c09880050cae1c544f4801b0026052a027c0070b4a00c42cf88a1016e056c0ba8131097613145e786550cae005c06881b70ed20544027833b04fa004c0ab41b7927e250449983410f05034600980d082eb2c7c49c828d15fd056e00388a10b3e00c42d280b70436056c09884bb097a2f3c32a8be7036e073c3b48151009e0cec0ba404f809e0b520e7c935128224641d686a508be164a0dbc4c50cae04c4584899b01a20bf400d859282b72c7c49c8aff163a26440068005075a153c2e740b79b46185c1b782ef07ca13342bd80b70262189428840b7963e0aa457f4083802e0c3a018c0071e8a198c003859f018202dc018808315fa2c3c49b8383004a0ed43098bb106fd020e00388a1016e00c42cf80c1010624d400684750142279c19887048107056c1c183b5096e2ec437a82df05de0b5c16a83e506761d24041844682b724f400681d1063e265400989ee80630b6c2cf85a50062052c439826103a22c1a05bc59f016e230c0a4c0c1114205240ad8aed126a005c006821b091d056e25b86f5018213b410d88cf08e218446e5833b19ce262a0a4cb0315ea24f40ad8b2c816f001c2cf80c104020dac20f84f10236073c0188afb15de2bb405b821b0bb103060038da30c2e0a0c177830107ca03040a48afd161e0e0c79b41498c2e0f946d182ef05062fd40a48bf5076a2ec416f83830716279c009898c82932c0c4f7801303a22652060cafb15de0aa457640b78b0a1bba018c0130061001e05b8105000e231a05bc8c7036e22840a480c1016e230c0eb8d690b320bbc1438ca71199075e143815989762f3c42d800d02b2043c23588ba816f1a1c1ae86e317d602dc29e874b07ca0bbc1da8bb105be0df419984690cfe2c5456787a3162106de45081490182230c0db859f119e149c42d8159119614042d2833b119a1b0c16a41b78d0e2fac29e83e51d9a3642060c0c1117d06465788aff05f202841d8417b89a6261a0b4cd871bfe2c220a4cc490182052400988c3117e02844444149989203040a4414b95de2bf40e8898e8293230423a86f9076a2ec445f821710e5030645080c10292052c072853d002e05a4262865700360b4c4f48b0b1dc62b3a0a5c14901ca005c06088a1029605a6484853d097605cc5e781691c1a1da47ac8b270bae2c820b4c93d02fe24620a5c149018222842cf811b002e03940c7853d181a0d746ce814b121231ac1698b0d1bf62c3c0eb883c829303044508c49029205a40bbc909097623145e7865502ee102c6b4874b06ea0bbc1bb8513097e17a42e481c30ece04320bbc85b001a3834639810c82d305240608c49118e))) (q (q (ReplayFast.packedGroup 6 0x1ce039802c812b001400983171dc2195c35b865d1f36281a039c0050b4201cc5878b1303f6004c4f48547084202cc0a6876b0dca158c67a4073812e02540398009016f004c4f980b58cba3eba039c0310a5a01ca04bcadf15d22b9457381fb0cba31ec1c18faf15b901ce26285470cba004c4f9407184420d3202ac5470ad500b600285a1005a01c44c58af515b62be40fd81b902d6015449940718b4200140388997131e2624015899880e3001403980711186024e1f78ac7119901c65978b11165207ec250402d805a2bcc7658070805b00b4239820b133100b60028073005a024c04acb2900562caa016cb13005a082a049c17f0716359c466407395ca0e2c08d8adf15d2021c6b34031960e2c1457e8add00570fbc563400d828e37f43284005800a169c0028069114200142d488bb0056005c0028031001a166c03988cd118a230c0fd865d0ebe232c6af888880e7006c015403180560034002859b00621de403940318602051c40a84030bee006c0558ce708a20f1c0e984070062374c7bb862710220e5c31a8c090af236a414a861880e700ac002859b001a11442bd8ce70d461a841918ce70676006c0dc81f9057225d438c8a26805700ac45f4031806239ea038c20b15f101be29685470e5d01ae30b836f02d61ca470340518026034c270804f03a600e2027c3671b85012e0b08dfd184201260748dee806f01cc04d403186de012a015c02b06220012015c00500d222842d081a8801b1684002c00507fa0034018802b002600dc01ccebb1a52196a01bc031000a00ac1fe8c931c420d7416b83c5006e020c22b8038806f00340028e2107fa00c40158013008e34a403d84ad022a04ac0f381e10b56097c2d1811b04260d747118c4905ae0f141fb88110a2e03cc0248e61049e0a9a015c005001a3884018835d1c460ff416b83c5067616ac2d1806100d600ac0238051009e070c01b402b87fa00ac75d404f800a00342d18e2100620d747118c4907fa0b5c177833b0b560144684804e80d7001400683fd05ae38841e2803107ee046c711811d086a3c14243846906ba312419d85ab0b463d84028ca3b159a2c2458386f31601011e7108119095a2f22018c00507fa0b5c1778e21078a0cec2d585a300c2011c0188051061e00ac22b807d1e0a070c00984690f3a230403583b50c863c4c5d884290ce62482035c5d104c6080c7ba405180a2001471083fd05ae168c2d583c5008e397c2ce806f00e2052c03084c100fe070c018836b0676099401bca39006e2bea028c005001a38841fe82d70b460f140238e5f0b3a01bc038814b00a201842778445098201ec049807f03ce00c41b58c49081e0974177833b00d60b8469b86e906fa195c02f8179187a340a038c3fd05ae38841e285ab0026035c20f80ef090e067c06683e3052a377402f406b800a0ff416b8e21078a00c402382ef0b5628ec0a5805106d61304207807f05c2070c37286e70d66090c1488b08809f0ed43218bb108d228a2023c00d000a0ff403082d71c420f14023830f0152046c2d585a3005601f422b8f0509ea34b403d80c503ce030c00f8071041e00c4278842f06a20a6c2bc82bf03da11a419d80c1057e046c1da8bab175201ac5814047801a00141fe8e2105ae0f14018811b008e0ddc26080b5023a025c03d4047828e0ff416b8e21078a16ac2d1859d00c20dac05b841f1cc2063c023804f090e0f8c21a801e809f097c6968c1b012a03c4153404787f6058c6b58114806f10e401b86f90f6900de21c8731052100c61fe8479038a34b4023802b0df6306a006c0050b5600142ce83fd00c2003406f8031002603fc06e82b1017200dc01c8e2106ce0b5c22b830e80730ff40308ce51c421dbc1b38d16806f001400680df07fa1674018801301fe0ac405c85a30c2e312406e82d91cbe366401c8ce5060a397c27d82ef00c200dc2078c6109c6017c0bc83b517622eac1708123175100de06f8f0501f6137402f8179076a013c5d5813b11a900c6002800d01be0ff40308031032e00dc1b58e2106ca0b5c19d8121061e115c782846901a104860ab841e806f001400680df029200da068c8591e2629b201bc5a301a202d41fe80611c42318c6704031800a003406f859d07fa01840ac81211c420d9416b87a700fa070c00980370cc612ec25e8bcf0d66043409880308243001400680df02b2048205acce51c420f1405a4159800a00346728e5f060a05241b584fb02af052c07784870026067c15680fe82970ff469680470026306a0a4c00519ca0c14177800d01be018462480b5081e0ed45d882e1117d04ee15c8ba881bf0ff423c8013038a03fc20e8047856234b406f823700fd0036002859d07fa01840068e210c2e0d9416b8047027600ac18782771c3601ec70b84570562030c04d413b800a0ff400686171c420d6c1b58365083e228402384351e0a121c12e80b7057e013c29f848e808f00140308228801b011c002800d0236034408e4121989205da060c6790c8502d67108e291e09011e002800d008e0d4c7104047838a11e42ce83fd005609dc03e8d2d056a3ac41ae8d10805701843d38ce4801b228400283fd00c2046c67282d9060a047437d804715da003421a83f7083e1d4c61788f1098201fc0e180b5021d003600280611142046c08e86fb07fa011c576800d05b2) (ReplayFast.packedGroup 6 0x1bc36e89390912264203cc0790059024e6e788c4809300b401480050092024c06181f701ca2b6c2d680b30442037a059c0b31f29037e06884b48187001411080c313c607e406f8017044e2b6a06fc93101a21a2c4c440c38442004c06889890186129c06f801b15b5037e09784b515c9024e01488cf005a012403c8009028e00a4002852b0442040c06f81c30232058c07889ef01ca36844f283a3012503c61f7800500f214ac11080290026024c0918209067603c2091c01b0ce2262a049c3ef0125040e29580090442037c1f7819d059a0cec44480f18026024c00d833715ea16142294093958e216c4668ef7012621ca06fc763127e27c4072801315ee16b44cb8093804212d203cc005001211d436d80df07de1cb423482211cca0b32024c02d0052012400480790386024c07880ff8a4e231a078c009097a11d435987270376037c302872c81bf24fc4f8800f0abe004c4cb4093966227d41f78013012501e60028147005a045c08c831b028a06c4081822100f201fc00980a707ca103425880df0016261206fc0cb07cd024e4a1899b0e122c9a024c0050052159c2a389e30026034406f402d8092167c45d8049180e00b40b58599012500b6014802d1eb623040248c0702a207a4002893701e22b7a02ac34504f900b64608049005a1af400280d70442216c2978471058900b6603815103d200a40028aeb005a250a024c0ff00aa04e40ee85a5022e0464703812b02a204ec0248afd162219ec586404980aa0774703802918920124238872d165e04cc21e89f100362bda024c00500aa0774703802918922c145838b0107de10ac30d8f0708ea279c38e870d0b7237fc2f58a3b15fe13f40918049001904e6461813b01fe0154460815708e214bc09c872d15a904e670381c307e205ac238852f04561cb44f884c50d6e0a4452180130271055e238852f02ae09fc33f41578a5e11d438684b70dea3c1c5dc84c508e219fc2a3872d1a920fac59183430fa20c9400082c90cba132a0a6c0d303aa32320a5c1e702ce046207fc0ff000a2b7c0148aeb08e22b9c18a8055097a052c2d885b715c63a6c564414b800a2b7c0148aeb08e20c54120814b03ba169408b811903822ba4095816102ce08bc09982b7040e278a0a5c241000a2b7c0148ac91862151c33f80d31bde278c1f2809100f5048e32d805301a6051c6fe80ed183a029c20684b101910156091805481e30d1401280f082932cc44fa8fb7166504ee01488ce82670c9c352405580aa1694014800515ba2b7c575847102662b6c1108add07e616945748adf15761572099c00515d22b7c0148aeb062a113202ac055024700a4099802902463d6c49b856115f904ce7aa8b3116222c1449f8345004a11c45da41238052048c4a18c831269048e1f7800f06322302090c3851e51015602a8121000a08ca090c21b0052001456e831501bd01560028ac90052001456e8adf15d60c542f680551311047617985e4820730b474f4031806234d402d804281ff001456e40fb87fe3d0a079c16b064500a62d3802881e308f425d40298b5200a206ec9eb00de27c2062c2b7184202f60768dee80e33dcc72e8e54805300a445d402b87e234d40218145072201b2014c8c3005601c406b80bd0b42031400b80290b42347c46388cd09361d1c3e8824119122272014c02910e502f601580170b4200ac03880d7000a088418980dd06320fbc2cd8781165e02f44cb40d7800a22f2061c0b7126101c646080c3073a230401580c300e2005c002811b01ca035a038c8c10056001407280170b4201c206fc221091d037600b821a81af021c4f181f9045619845d4407180e203464988021131101c608d808715d207ec5d480710d2d030e00d802a818337f408a40b784422ba43468988805b0d14012802c812f07e4081811e805b003c11e84de805722fc04b802d0b4200aa037c3ef05e6193a018ce7f016d00ae461859b000a030406182f30062070c037802b0406327c597402b93e600ac4f8406f80de03160b581b903f62332037c00501820314009887300de233205ec1fb017903164a0802b127d00c61798531020a045c703812b077e1aec4f98b2f1df60fbc00783191b9e39f401886dd06fa004c70a8de907cd030e58d802b163903065748ae115ce07ec20c865d0ca502de69a80431be6392204bc59b117e00b42d08097118623346c488c4812f02dc2d0802d000a0cf45748adf15ce2b8404b81fb083209643578707174e06f463f83d707b60df40e381cb0eba1d7c25183e9099237a43738657146e33c4689824905ea04cc36940b7805a168405b88c3076a2ec446681fb1d06165458d40b7800a0ed404bcae915be1b14570409595de2b6c00489e4805b166c0164093919a197469e84c480df07ec01080bc805b22fc016806f1186024c04a80090b4202da04ac095160a168459781fb083219743af8f890bb62c8c31480b31c99024e04b85a1012602d459740bd801e1a2a04bc095160a265c1c280290c062c8c2d08b2f0cba092a04ac3ef158e1e12037c00515be2b9c03780bd012e0cf42d08094817b00142c280b31b3e18cc1be825915d102ce0a38189030a058c3034097817a07ec3bf406f800a01bc2d08073816a2ba2037c00513122b9c56e838504b21dfa016c073005a00145778af515b601bc57680090e5d)) (q (ReplayFast.packedGroup 6 0x3cc45d801500ce03942ac85310442216c45e88730042002c46581030616231476e821d1186168c08088cd04be22742f58c990dda1f8c406821510621ce4267841306960684286410381ca05047b98e551bd6118c72e83090bba0e4c695400b81f222a407f8015006221cc42d80210b3a166446188cd0832002c2b2824b1189040663e877b1ae103ce45480f90b4203fc079859b01ca169c09040ff9152005407c8ef7006204042d388a9003a0064464822101fd04067a280f880e316a477b81030b5203e445485a50202167c07280710b560484015c0e50055040e2d480f9115200c40a085ab0205048646688c5117e232c4618e5b1179040e07c8ef701ca22a400c836d0442231445f88891186356c45e40ff90b622fc44488c30e0221ca07cc8a911821b3407c40f38b4203ca07ccd3d0a5a198c46488bb044a168446680f30b36232c07c8a0a81f704f40b18c9481f3231400a8873070a3bc40cd40f38282166c72a8deb00e103c631a8f1880ef32c40a08dbf01be37447e0839f00ed037e0a0811717ca39546f585c11cb9037603480b2819b09140e481ba818731043a28118816f363408b408987de022205ac36709f502ce00488a08163015c0328f470191027620c8f971cb2355c38382ef06fa1d5c15e40979346269c27589a4810b04ac042408b828a3dbc2c68e5d0a3d010e701843f05ad00c6018804307e234d400b8f7c81132f84733867e80ff0d6c2ab82d908f636d203dc711038101e661b849680932c145848b01007b186c2938e4f097500b61f98adc80570d6c61d809d05010036006833880530e8c151400d89160a8a004c0090b560032013c0611595008e6f7805301c20222006c8bb004e00a4002803d005a003418a8adc801b0014014802b03ee003400483a318fa30c4011403d8012009c015859d001a0184014804903f208ac0dc853d18920e8c6fc85831d1e168c01e848518660fd4054807b00fe08fc60d869d0a42069a024c6cb1eea00c44f3402d804e00ac00680290cc600b4004888903f206e403c83a31bf231f42a6804902c606242ba407980523bda016c009005214f462486cb0a6e0e8c142877718fa3ba2011c931044228dc01189e28057004c0064027801a004c0aa400d800a22f445d800900c222fc014802b10e61b1c004800d004e00ac44e802d0b4601e2016c029023600140248221026e1bb40e1808a805700340164027801a00ac00480610052009c0588097117d02c61898009005214bc62485a301e62cca04bcd0910e60e1444e82e5119d00ae0068027001200a401685a3005601e6460800900c200a401881af03f6233c28488c680573ba40158a3a805b0024014889d1932126c2f84027801a002401485a3004e25e448c899b13321ddc12686b517a5009e00485a3000a0884014889d119e009c466400d801a00b40048029023601e40a68491118211a40308663012e22fa006c00900c200a408d859d005a1944006814b029a05440b584690922007c0748def048200a4624800900c202c404b84b715f62bdc57987230be902c60148b05161216c4580409790e600de1c28d60805b0024014811b006e086c00480610052025c7c3800900c200b204bc0970052198c10d88730242216a04bc0290cc6086c3338764812707a418d80fa806f0184248801f1c2e00dc7ce8093067203e41c6847f098202640644037892210d471983e3033e03340648293006d024e03083aa8047008c2a54073801e0d32024c1e10c02045a016c0b1091d002606b88c30012167c0ee802d0052001403982db01ca005c0498e9d0a7a381c2d2801b0ec605741108021029214ac0248fb71655024e0048093077611d438683ef111234542d288cc8127006c039c009005a01cc45f80130b3e07740148105000a02d42d283bb1dee37e42c1833b08d202cc04985310062025c11084190e6902ce00981470232307413d8df9074602cc01e8fc0816b0eec23a870d1dfa2222039c00900e600b204bcefb163a27cc007862e81271b2c0498c9f05e62c5c2938b1e80e7046c00f88bf00e600a477b88cf0b4a167c4658873012e233420c8ca11189025e2938005012e231c018818d04960884375889c812f0fbc29385a503ba00a408281af1df6063400782e7113901ce45f85a50b3e232c1e588cc80130024461404981862792004c00500122b240148049017604ac0f4807313c607e408f86970d2a1c3435981bd048230c423780b5002e2b6c20d837b012d01ce016800500362b6c2cc8072816b24c40688599016d002602480dd117600b4004888903d200a4009887301be381c00d8599035e02d413940df800a088400980bb0256037c09183a1069a1a5c6a885991656039457c40dd8092037445d40df81be0e8419040df804202d42cc894081bb131432e8320805700ac01840499176012406b407985660ac40f381671ddd0126024802d001200a403c80dd13ea1b2c2958e7f13dd03760168029003600c404ac0ff119d024e5988527164501e60a58029097a2f9c46583ef0e5a11a40a688cf1bfe2272024c0d7009201e40168009000a00a4110809313ea03742958095018703944f74093800a088400480290026024c09184d509be1acc5f38bb901860fbc3a78d81059a0f641d9844b098e12942138bd30c16233a061c76301ca2bda049c8cb0126) (ReplayFast.packedGroup 6 0x2a5a022c25b018d00f62d5803d0baa073c02d81d7153100f60e7803d008a0aac15881db01aa094406d809100f500f60ea859f007a196c029814908c213bc27b83611b5e3cf201ec1d9038616a404180cb114202346f785a51196038407e866f0d1e054c5718aeb15be2ba401e8cc107ca278c0b9c0911d75054e5f681510e9a077419d8ebb07ca05ba046c1db03b216a40a9824104aa0adc0d5833b119605cc0df808d0b622baa0dfc5b1162905ce5718b0d011b00446f34083811a37bc04180d30192120c2d481bf1bde095406980c901aa076415b81ab19ba018c6a388ad00bd052632d8e3b00a50236069808d0cb6014c230859f01e6103402b8361008102362d481cf0196070c0ef8aa302923aec1f2808d0e9a0cec45080e50e3a05bc34c85bc811b052475d83e5039e077c55181db038616a4065815102e206ac19d808d02e622820a4c1cf019607640e181dd02a202340a488a083bb02440698f1f00ae326c05582af1e11054e0698469191a0324128804502a63c7c0ee8057010507b61f28aa7007a2a7a0eec1531e3e1d341e48469191a094402280d306e613d425c8ebb03ba36620a9c469191a094402281d508d2323412880cb02e206ac022836102a606fe32d805308c2167c206415388d232341288045019605c40d5833b02a2334c0e181df114203c45f68ae715c61404575413d95462a6c5538a9f027a2a52041c59f037e03ca022c05b039e032c069800515320d74022405b8196034c18985a902a616ac0ea81d104a207fc02d84690192015c0be87b080b7034c0658153062616ac0ea81f70b52074412881ff00a6095415b823b014a09042cf85a51a96196c0f681cf010605c43a68181059e016402d852119fe15d4100408383ee014c18985ab0b520744128815304aa0adc11d80a50482073c0f6859f0b4a352c0ea865b08c2020c72a820195362a9c5528aa11aea277a0ffc03f185601020a9c5ab056a07dc0698153002630720a9c31303ee16a432d81d5039e07b402982af01a6260c02181ff08d2032404886fd1ece054a0ffc1ab0676056a0a9ca9b154e2a5c0a989de82b315dc091815883ef16ac0fb41739aaa2ac4559861b02e507de18985a9037e07420f9c3730355011602281ab02e107c654d8a9f0eaa2a9a0f6c313000a16ac0ea41dd81a6024406441ab81a606aa0ebc00503a906ae02081ab0e99075606985a90b3e07440df82550cb6014c230840d09de13dc25884b9198e32f402041d181a632346f784dd092e13d42588ebb012236620e7c0cb0449073632d8ebb046e167405c8c27039709bc39b413d982a186c3a887230279020e069817d06de0b5402780828393034c370820d046208b4029408980c22a5a017c02f0155001e0038088806f001c01b41c7800e1b7a0e0c00705fd06f600381d08373001c36a41b7800e18c20d8c007182106be00384228353001c16341a1800e2f5a0cec0071f59065e00385c48323001c32c418f800e3c0a0c6c0070b6d06260038be0830b001c2bf417b800e156a0bbc0070ec905d6003831e82e7001c344416f800e362a0b4c00706a9058e003843682bf001c33f415d800e19120adc0070c850566003861282af001c25e4155800e12da0a4c0070955051e0038328828b001c195413d800e152209dc0070ad104e600384a8826f001c24d4135800e1e9205bc3e505ae0bbc0e185b5016d028600380a08267001c342412f800e163a07ec0070989032e06981dd022e014c08c823b1bfa095437081c0818f032c07e80c68247048c55a83891571048e1c583851579033e00380ce8243001c664411f800e0e3a08dc00702e5040e0038c448203001c1b840ff89f217dc6e040679846058c03340fb800e226a07cc007076903ce069865b00a6118420684ef09ee120c66380911ab103c65e780e5800e12ea061c00708e902be00386d6813b001c37f4095800e1c4a042c14b029901de00386b880df001c247406781f60452021cf41153100d64ce87dd166d00be11b823b022d00a60828224801b00644f6400b801200d2003c00b01ba198c77b802f012a002c08d8009001a167400385a3054616ac01488a10022233445d88cb03f60734754835e805f00342d1800d00c200a40058009005e1afc7c280670f2e0bcc098859d0ec60bac0e685ab0f1100be04a8559001a0184014800b001214c445088bf118a0bcc09880111ca6365434786570e7237546a08d63023e144410c802f04ce065414583af0b010036461800b0012228433180290016010c77b88cf119601bc0728527117e231c2cc88cd03f610647cf8e79118a2274006837d010a0d7a037c8cb0b3e22ea021c6630086073445d88cf0a4e231c77b80e5117e00a41f7801100de23142d2809d1199010e4678527118e3bdc07288bf001600a41f78011189e231409a8ec70d1e38441af402981ae002a003c0290b0a12140038e49015d00a62d18583090a00a2005c04300160252021c721001603e407980e5117e22a403880030b360f4407f85a100ee03c402188cb118e233446284190bd6328c1a98359082e074c0618de505ae213c61c8533109903fe07c80f301ca22fc454859b117a232c08980191cc6106c44440f380161492038c0151151002e454800b0449019e58c852b163d002e07c8f4501f203fc07288bf00e222a407c803101fe)))) (q (q (ReplayFast.packedGroup 6 0x5440698039007e366427d83e5009e0194020833b114201a46aa8a94807f00e4024801f044a00f401886cf04ea070c06984f9007e3a8c2cd823901720f94201845d0096014602b80408097012400b81510006007c112803d06761534291804b08d232341208051018603f4373870d0d6e06ec53e8a7914f614d44eb405180d235546578a9913be2ab40ba8aae8097016c022c22502be0b2a01fc01f007a034c06d8eb1058607ca01cc0ef0006007c112803d006209d40e1815101a6053424b805700ba31640208d351cee036c758840503ca06b475d8c1b08ce146c07e868f01962282018c01f007a034c32d87a1006210240098c1d056a0ac40b8859b04b637bc06780ef05d100c6009801f000600f406980db02da00c405884148063196c01e80d30082019401881d300ae138412d8dee8063034c020865b00061e8420684b100ae032200fc03d01a6007c0188c8d019203b4073877d007205846fe8bf703c2014c60f8116807300c464680d3003e0324076803d01ce1df4129805100061d3466e8c0701620adc0f08148806300c400f80090006034c01c84f1091a00fc3a68c070232070c00a801315322a8c6cc80f107ca01ac0f8403f807213746f7848d09e200c400f8009000600f4069816b02ce096c156801500262a646cc8c1d07ca070c0f481f1154500e600f80d3007213d425880131b3100e601f874d003e00e403180450062000c24b84fb0f42078461080bd1bf900fe00f803900c600c400184b317de125c0a58dd7018900e6022803101a600fc020816b096600e41b94045803e000c06984f709f2013c032804100260ef46cc8045081a014c60f80ba8063007c069804b091600c41ab8dc2806300c4025c01f007a034c0648085009301746f44031803e005401e80310012034c2348495090613ec3d081c303d22a8c02580490081012e00f801500121e840f48aa3092a00f400181c308d200c46a380450093015c6f7824100e10116069803f003e07846fe80ed0542017a00fc003007a034c0258079007e01040b3814d003e12cc2798357092d007e0698079008200f4025803f02ce0534259816102d601241b9848b1cee36ec00f80a70132014c6f7873b0135007e0698079007e00f40258167013e007c02282ad0dc23074088807a813f034c03c8041007a012c01f816700060cec0b581510092002400e801b008a0ab460e81c303d204f203cc04b0092000c01e80d300f20f246768c07010a12cc0a481e7013e02b400d80c0813f01e4025803d010a12cc1e48049013e0dca078c0b11b7a3662056c07919da301c1e4804b0092000c01e80d301e6079c056801901830114157806c815b01e401e804b19da301c024800301e6079c0a6848b1cee070c01880091546007c05381ed1d7501e600481ab00da13cc27c8079012f0064454407182aa03f460586b7037603c2025c04901a601c405684f509f236740258d59092a0dcc0b583f108663c7a025c0ad09f2025c0258f1f1ef60452056c07101a601e404b804b0e9a023427d84b909663aec0ee80c8812f02940f0805280f3012400180d31b323564258840d03d202ec029823b183901c6024800301a613bc278848d019203ac2738d991bd210347bf82dc8093034c0a5804901b200e4278848d191a032412b80eb005e014c0f08dfd056e02b4060403981a601c40e984fb1d76029c01c407186ce069402040498dc600f40a5800303a2053403c84f3048211a400480d31b3a0cec024865b007207a400c810e809300f40a5800303a2096c157818102a2034c0a6807909e6367419d82950dc20ab4120846900d600241f2840b021e006403887e9183a070c09780971e9a056c024412f825e06ea087ca9915463d040a28a9b15262a9c0c686f681e32aa455b8aaa819f000c6468def09621e1a058c4f50972366202dc0fd02ae1a3c5f3810f07b21e42001c03d01a6000c2d384910e82323414b80c8800700f4069805b07f20fd400180b1007e033c64682710b4e0532074c30302f60e6a067c0d300b60fe41fa80030162010406780ef06d20cec01f801500260ffc1fe83e508d200f406980db00122a640ad80c300021b6c1668a9481b71ea43d540cf81a6016c1fc83f5000602c40208013007a37bc24980c91cd6017c14a877c80cf3234137814c8007000c041806681330244074866d00a5019e02d83f507f20ff4069800300ce0b7427d808d02a2018400f85a707fe00f40a98053038637c4613822d055a067c04c823901b61a740678ea70b1601046678522819f228432085e701e22fb40878001195e0c0c06788e881b7019c1fa83f909f602342d38061003e054c02981c307fa22840a880da833f20d40644153807a02446f782711e5a096a033c061003e169c1fa803d00ce05b41ef814c8213148c06dc0fd0d1e032e5f688a50211019e2d3803d0e9a06041b482af090e03ac0cf40038006032c033816b01ab0abc0c040cb8032016c1fe80d305ba0f7c6ac408d9e3e0f243a64071800600f40698167008a0ab4370818719d2307202dc65b1d7608dc2d3803d01a6016c0ee8def032609bc2ce82af0172326c004807080b700f402d8015039a020e00488a880b7196c75d823701a6016c00181111bfa1b8403dc2a10251016e2d3803d0cb609d40a6846900c2167405c8009153205ac4c18a9f04d6) (q (ReplayFast.packedGroup 6 0x4e433786290482023c07082a680170084005801f00021e7411285a301262224089802507fa0b5c17781b11199009647382d10062239200fc00b004206d40008225003e0882005c5a300021e7401088890b3a044c466842100c6002c0128ce50351018e1128141022e070c10182ef17ca0882012c88900da1e72005c8890f3a002c0368ce48017008400788890f3a2394018800a803f012400f4021804a216c0008021007501260a085a31b7e045c06f81430445009604a879c8047038c41c401f8b3a168c00f8dbe8003222445481f90002008c030859d02662bda011c0090f31000644488a90002002401288a0800322a400288a9111200040fc8009114204cc005c59d15cd0006011800b0002017a005c8a90046222400588cf00922272012c06302ed008e45488890b3a07e40598133160a03745988049000a04e40ab80c302d2227457382410cd600940e18023127d01b617781b0808f071423c83fd008e10746948d2c80d70de429c40679c420ff472f84ad1b3101962d5899c80c707e40b48107023d017e07c8bb118fa35c4248837d06760b8c0c4840f1be9017603085ab133d016e3bb818e8037006c16f405983f603d202bc73b1b89007e00f81410a72028c07f8cfc803f007c6f580a31b81014e012818e80a30e0c08e401f827e007a012c02500e5013e15a808a809716744654049849a05ea022c50501f9010e0fd8132808327ec03089f8807f0884037403d863a01ba01dc01510e500e620d815c806310840cb401f9bd6147200dcbb101f1000e01e80311e3e023400d8003003e014c0258def033201b401c82ad189900e600f80311e3e034c025808d007a006c6f7819900da004c3be401f8006006c018808d0e9a3c7c01e803b096613ec26e8def1da6064c157801f189a01b200fc01b007a00ec018808d00061d3425984fb09ba37bc00f8ed304de07ac2e18eba800700c400f803d0f42000c01f8ebb080a00e201fc03f1bde00c402087a0807f000c00d80310f4200f406a81928007006c01887a10076007c01e80030e6e3aec769826f080a07aa01dc01b007a019a001c46708ca1e8403a8003003e089401e80d31b76004c0e480310386006c3a68f1f08d2351c3b0836306ba1cdc02c824104de064c05c82990af2179c2f980fd0d1e00ec07488a11212043201dc2250401006e00f8003003611a401d83e5044a00fc022403b803e00f4018808d0e9a006c259848d09f6166c01d87a1039602e201dc0310e9a007c00d808d0966123427d87a1007a166c01ccdf10301006e018808d0e9a3c7c00f803d01a603240258039002e006c704806d061a02c42788df10c3a3c8435483728073034c064804b191a095c129803101ba00e401d8049003e08944c180310e9a0d74021817d00960cec046803d03a6102c16784e909ce37c40f5818b046a08e4027852119fd013e0ac8a98809700c4046874d1e3e196c02987a1097213ec07780eb00da0ad4055403b81a6032401880390076012675d8041846e077201dcc8d04ae094c06980c9006202343a68f1f003e00f425c803b056e07ac0d984050c3a13ec1b984e71bd100ee01882b5030100e606980c90062015c78f4031807a00c41558039191a095c0a640398072007c01882ab055e05c40698151000600f4234804109ba13646f78241052a012c19d803b06de017c450804f03860144024809d15b626245648adf0d060682028c04f0386034c01e8003003e0544234804109ba37bc120804b067600c445082ab055e05c41b784f1003636641f28d5500a1013e001801f0072010426e8def00960cec018829509b200ec02f82ab055e05c41b7848d09e20ab432d805307ca3f1c450804f02de2b72027c8a10f2a05bc4c48adf15d602fc56d404b8062010427884f308d2007c15582af02e2034c1568003007a012c0278053189a3672027c3e502a2070c613878d009e016c0594051959234fc56f404f844a22a2020c04109ea13dc25884b30097034c6cc80131b3901260e18a6d15ba1ab456640418072007c01882ab055e05c402482571bde03b40be859b055a0aac00f8003007a07ac0a44039803e00c415582af0baa05c2018c03d01a600c401c80c704e2096c3cf8031003e00f40698039008205f416180da808300e40698031007a000c00f8225018e0904138825b01ba013c19d8a990086012c2348d5909e213bc020837302ca166c2068bf6809f010401880d31b3901060188003003e089401e80d30072031c138825b01ba09042798d5908d2185424a8a990086012c19d804103560f3c2a881708097051437a8a930d622a6a01cc0310072013c742804a809f007c01888a102a2000c11280d3009e070c3678051056a029411c81e502e23aec0be8eb7081a13e422e8d9d0a9a0422028c01f044a013c0e1803901d600c40d18151007a034c0f582b7040a06ac0d6805101b202d2028c0eb1cee006c069805109f63adc0b940518676007c450822509ee0ef402480dd0aea2a644c18caf1e82048c37881468093000c01e8048809f00e4025c09100a5012624b814c8073007c112803d1bde09c412d80dd115100c600980d3007200f46f7877d003e0894018803f80d222a2018c0d30072032401e8def0efa11a4001801f006209d42cd80b907ca011201cc0d3007202c4028403981de007c11280310386) (ReplayFast.packedGroup 5 0x2c611804b055e0144026857519fe0cd2026c25f00560184152849d029e0c2c64b8845108e2104421853b00990146006802b0af215cc1c985968097003400c85ab005618fc10885790ae604a41c98c8e808f0494012c00d0306061c112802b022a37443328c3c801b16ac006879d004a22ea007c00f125d0036023800d00c216ac56540478016004c006806115ea003403080fd0cae2bc44c5801f152e00247d28d508067011c0004021837a21ca006c5a3004201444508009118a00340198999002a2a92019c8c500a22284010802b001a00240198a9f002a264a019c8c500a22284010800d001200cc5508015132900ce07286550b3a15f404180330a1a17ac34d40338afa0bbc16a833b09d6054408a812b1a46012a006c0090056003454f8aa100662a92006c8cd01861b9c015805316423e84006405381ca1c7432a859d00662ca42f585a7165a186c68280b70b7100ce0aa874301ca19541c5848119b215f409d82ef0b9a0b54287833b025600cc2754021804222f2028c021005300a4021c8bd007700144544021918a008401d88a10022010c1128051015e2a62028c1311d820392021c0111bc100ee01080510032008402182f30016014c0f1803b0b56269a029c02100a2230408980ae80a3010c00482f313061204550404380120054009800b15260054009800905e6221c0d885a5116d00ee1a18050804316ac010802b0076007c5684021858200ac45085ab044a010c54f802b00422b42021c02b162d00ee0158009153d003e007805b1139003e007805300be2302015c5ab0f3a00ac00f88ba805700ac04188a0805722ec01d802b00b2018c2ce85a315ce010c574406380c6093408080110b3a01ac0fd8133119501ae2d18a4500be000c218406382c604dc2ce85a3165d01662d3859d0b462cc40218b328043008409881af023603f407281f5010e1a3c32a801105e6061403b8dd50216144c224819500b100ee0828225006300c4549402b8b46169c031806d044a1674038802b0b4e018c1128e230b3a05046df811703c201ac710402b805600040ce803a80e30064031406d80c6009e00f8026805700ac03f4063800a2a4c031800504da2a640de80211305018e00280888003000446a4025804200c400488a1004a2324005808107a221cc0bf838b018603f40aa810302361b9c35b874303f607d40f7812d043e0b7c0e382f109a2109438b870319161dd4066862c8063007c45440258042035c00f800b004a1bec54a4025803e260c54c81bd15290086009800a803f0064005c5a300032224000879d044a002c46681fd084206e40e18a65022e049c09280fd036e))) (q (q (ReplayFast.packedGroup 4 0x22fc2b78888800b002400285e2801b00b401f400b918600062d580c31176002c006862b00020034082800507aa216c001800b008a2272005c00b10e500364508009000300042d58030801716ac009800b117500062d185ab004e16ac112859d001a00042d38141002a013c015800f003236fc6e88025001618843f486650006019c02b829d0036044c0378507130d006e005802b13ee29246188065167a2ce441d8b3a801f16ac00a800f0036007c068803c803700042d58225001a0064024400f8b56007c00740018b4e006400a85ab044a1674015800b0002018400d8b49168e2d145a18b410bd6186c072871d0b7616e40e183e507c601f422d802e803716ac112800b00362b5c010800b11b1008600580c311161b9c00580610ce600cc64e401b805616ac06186e700c20c4c0108c97006a1f7408989a101f500062d584690036005400c80010f3a00dc439401b80360f742ff840f0922121400f8061061616ac00a8c97003203dc090825f001a156403083d1065e010402e8023053d006e2d5849104be11f4242800d002a089403083d1008e05e400c804d001603dc1be86a7071a325c18583f50152012c15780511bc6006c1978041109220e2026c00d00560cd46a681a6808f1244242800d002a00ac2d582250b3a3a941ef80470032) (ReplayFast.packedGroup 2 0xe0088007000600140064007801600140018105044a22a4034885b118201544674005820a0894021800f117e041411288a90016000c002800703820e02007c0170052000c42d813510e5000e014800b020a08944548003001d004608282250075003e034889d119e030c00889b502ae2f9c4398013002e)) (q (ReplayFast.packedGroup 1 0x64475788c4800f00140048003117e002c00088cb07de00e404b88888003000446188bd000a020c00188bf0142066a001c0031142007404140059142) (ReplayFast.packedGroup 0 0x5001222a40cd800b000a001c00188bf0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24413 : (runProg 6 (evenMask 217) (s24413,get4 s24413 0) p24413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h68 h74 h85 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u16 := (R (R (R (R Z5981 u4 4) u21 21) u68 68) u85 85)
  have u80 := (R (R (R (R Z5982 u4 4) u21 21) u68 68) u85 85)
  have u64 := (R (R (R (R Z5983 u4 4) u21 21) u68 68) u85 85)
  have u128 := (R (R (R (R Z5984 u4 4) u21 21) u68 68) u85 85)
  have good : Claims4 f s24413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4627,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1381,Z7353,Z1381,Z1381⟩,Z2176,Z3109⟩,⟨⟨Z512,(R (R Z6746 u4 4) u68 68),Z512,Z512⟩,⟨Z1572,Z7520,Z1572,Z1572⟩,Z2329,Z3452⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6864 u4 4) u68 68),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1847,(R (R Z7662 u21 21) u85 85),Z1847,Z1847⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3684⟩,⟨⟨(R Z1172 u21 21),Z7094,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1984,Z7774,Z1984,Z1984⟩,(R Z2864 u64 64),Z4027⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4715,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1424 32),Z7383,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2209,(R Z3206 u128 128)⟩,⟨⟨(R (R Z590 u4 4) u16 16),(R (R (R (R Z6794 u4 4) u21 21) u68 68) u85 85),(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u96 Z1606 96),(R (R Z7574 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2347,Z3514⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6920 u21 21) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1887,(R (R Z7678 u21 21) u85 85),Z1887,Z1887⟩,(R (R Z2678 u114 114) u115 115),Z3760⟩,⟨⟨(R u32 Z1221 32),Z7120,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z7834,Z2018,Z2018⟩,(R u121 (R u113 Z2930 113) 121),Z4247⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5532,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1466,(R (R Z7430 u21 21) u85 85),Z1466,Z1466⟩,Z2238,(R Z3261 u128 128)⟩,⟨⟨Z647,(R (R (R (R Z6821 u4 4) u21 21) u68 68) u85 85),Z647,Z647⟩,⟨Z1712,Z7613,Z1712,Z1712⟩,(R u112 Z2389 112),Z3589⟩,⟨⟨Z1019,(R (R Z6980 u21 21) u85 85),Z1019,Z1019⟩,⟨Z1929,Z7699,Z1929,Z1929⟩,Z2754,Z3820⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z7154,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u112 Z2064 112),(R u121 Z2976 121),Z4387⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u16 16),(R (R Z6724 u4 4) u68 68),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨(R Z1518 u85 85),Z7492,(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u112 Z2281 112),Z3375⟩,⟨⟨Z724,(R (R Z6839 u4 4) u68 68),Z724,Z724⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7646 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u112 Z2433 112),Z3644⟩,⟨⟨Z1133,Z7013,Z1133,Z1133⟩,⟨Z1959,Z7734,Z1959,Z1959⟩,Z2801,Z3860⟩,⟨⟨(R u74 Z1347 74),(R (R Z7332 u21 21) u85 85),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u121 Z2121 121),(R u121 Z3029 121),Z4507⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1400,Z7362,Z1400,Z1400⟩,(R u74 Z2181 74),Z3121⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R (R (R Z6767 u4 4) u21 21) u68 68) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z7548,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2335,Z3491⟩,⟨⟨(R Z905 u50 50),(R (R Z6870 u4 4) u68 68),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R Z1866 u68 68),(R (R Z7666 u21 21) u85 85),(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z2647,Z3701⟩,⟨⟨Z1194,(R (R Z7108 u21 21) u85 85),Z1194,Z1194⟩,⟨Z1993,Z7789,Z1993,Z1993⟩,Z2870,Z4119⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4725,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1431 32),Z7394,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2217,Z3211⟩,⟨⟨(R u74 Z607 74),(R (R (R (R Z6806 u4 4) u21 21) u68 68) u85 85),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z7583,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u48 Z2359 48),Z3534⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6959 u21 21) u85 85),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1894,(R (R Z7682 u21 21) u85 85),Z1894,Z1894⟩,(R u49 Z2687 49),Z3765⟩,⟨⟨(R u96 Z1238 96),Z7126,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2025,(R u121 (R u113 Z2937 113) 121),Z4299⟩⟩,⟨⟨⟨Z308,Z5653,Z308,Z308⟩,⟨Z1478,Z7434,Z1478,Z1478⟩,(R u48 Z2243 48),Z3320⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R (R Z6825 u4 4) u21 21) u68 68) u85 85),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1735 u50 50),(R (R Z7633 u21 21) u85 85),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u48 Z2403 48),Z3613⟩,⟨⟨(R Z1036 u68 68),Z6986,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1934,Z7704,Z1934,Z1934⟩,(R Z2759 u50 50),Z3828⟩,⟨⟨Z1312,Z7162,Z1312,Z1312⟩,(R u112 Z2071 112),(R Z2998 u114 114),Z4411⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u80 80),(R (R Z6729 u4 4) u68 68),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u32 Z1531 32),(R (R Z7502 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2295,Z3424⟩,⟨⟨Z762,(R (R Z6846 u4 4) u68 68),Z762,Z762⟩,⟨(R u67 Z1800 67),(R (R Z7650 u21 21) u85 85),(R u67 Z1800 67),(R u67 Z1800 67)⟩,(R u112 Z2437 112),Z3651⟩,⟨⟨Z1139,Z7034,Z1139,Z1139⟩,⟨Z1966,Z7738,Z1966,Z1966⟩,(R Z2808 u51 51),Z3868⟩,⟨⟨(R u74 Z1353 74),(R (R Z7336 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2139,Z3052,Z4529⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4685,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1409,Z7372,Z1409,Z1409⟩,Z2193,(R Z3130 u57 57)⟩,⟨⟨(R u67 Z543 67),(R (R Z6772 u4 4) u68 68),(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1581 32),Z7566,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2339,Z3500⟩,⟨⟨Z920,(R (R Z6876 u4 4) u68 68),Z920,Z920⟩,⟨(R Z1870 u68 68),(R (R Z7670 u21 21) u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R (R Z2651 u50 50) u51 51),Z3708⟩,⟨⟨(R Z1200 u85 85),(R (R Z7112 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2004,Z7807,Z2004,Z2004⟩,(R Z2888 u128 128),Z4199⟩⟩,⟨⟨⟨Z259,Z4849,Z259,Z259⟩,⟨(R u96 Z1445 96),(R (R Z7399 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2226,(R Z3236 u64 64)⟩,⟨⟨Z632,(R (R Z6812 u4 4) u68 68),Z632,Z632⟩,⟨(R u96 Z1648 96),Z7592,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2375 112),Z3557⟩,⟨⟨Z993,(R (R Z6972 u21 21) u85 85),Z993,Z993⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7686 u21 21) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2734,Z3773⟩,⟨⟨(R u96 Z1245 96),Z7133,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2039 48),Z2958,Z4327⟩⟩,⟨⟨⟨Z320,Z5862,Z320,Z320⟩,⟨Z1498,Z7446,Z1498,Z1498⟩,(R u48 Z2260 48),Z3325⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z6829 u4 4) u68 68),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7638 u21 21) u85 85),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u48 Z2407 48),Z3617⟩,⟨⟨Z1095,Z6995,Z1095,Z1095⟩,⟨Z1950,Z7711,Z1950,Z1950⟩,(R (R Z2781 u114 114) u117 117),Z3845⟩,⟨⟨Z1325,(R (R Z7295 u21 21) u85 85),Z1325,Z1325⟩,Z2083,Z3009,Z4457⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z6735 u4 4) u68 68),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1547 96),(R (R Z7507 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2312,Z3432⟩,⟨⟨Z769,(R (R Z6855 u4 4) u68 68),Z769,Z769⟩,⟨Z1820,(R (R Z7654 u21 21) u85 85),Z1820,Z1820⟩,(R u112 Z2473 112),Z3661⟩,⟨⟨(R Z1143 u85 85),Z7062,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1970,Z7752,Z1970,Z1970⟩,(R (R Z2834 u115 115) u117 117),Z3880⟩,⟨⟨Z1363,(R (R Z7340 u21 21) u85 85),Z1363,Z1363⟩,(R Z2162 u10 10),Z3086,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4697,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1414 32),Z7376,(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2203,(R Z3155 u117 117)⟩,⟨⟨(R u67 Z556 67),(R (R Z6779 u4 4) u68 68),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1602 96),(R (R Z7570 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2343,Z3506⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6889 u21 21) u85 85),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1880,(R (R Z7674 u21 21) u85 85),Z1880,Z1880⟩,Z2674,Z3739⟩,⟨⟨(R u32 Z1209 32),(R (R Z7116 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z7826,Z2014,Z2014⟩,(R u121 (R u113 Z2921 113) 121),Z4227⟩⟩,⟨⟨⟨Z288,Z5258,Z288,Z288⟩,⟨(R u96 Z1452 96),(R (R Z7425 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2230,Z3256⟩,⟨⟨(R Z640 u9 9),(R (R Z6817 u4 4) u68 68),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7601,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u112 Z2385 112),Z3563⟩,⟨⟨(R Z1014 u4 4),(R (R Z6976 u21 21) u85 85),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7692,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2744,Z3799⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z7145,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u48 Z2047 48),(R (R Z2967 u50 50) u57 57),Z4367⟩⟩,⟨⟨⟨(R u67 Z332 67),(R (R Z6717 u4 4) u68 68),(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1511,Z7465,Z1511,Z1511⟩,(R u112 Z2274 112),Z3333⟩,⟨⟨Z706,(R (R Z6833 u4 4) u68 68),Z706,Z706⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7642 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u112 Z2429 112),Z3637⟩,⟨⟨Z1114,Z7006,Z1114,Z1114⟩,⟨Z1955,Z7726,Z1955,Z1955⟩,Z2787,Z3854⟩,⟨⟨(R u74 Z1336 74),Z7311,(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R (R Z2108 u9 9) u57 57),(R (R Z3023 u51 51) u57 57),Z4487⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6741 u4 4) u68 68),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),Z7512,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2316,Z3439⟩,⟨⟨(R Z773 u80 80),(R (R Z6859 u4 4) u68 68),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1839,(R (R Z7658 u21 21) u85 85),Z1839,Z1839⟩,(R u112 Z2481 112),Z3668⟩,⟨⟨Z1148,(R (R Z7070 u21 21) u85 85),Z1148,Z1148⟩,⟨Z1975,Z7770,Z1975,Z1975⟩,(R (R Z2839 u115 115) u117 117),Z3983⟩,⟨⟨Z1374,Z7344,Z1374,Z1374⟩,(R u74 Z2169 74),(R Z3103 u128 128),Z4607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4635,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1395,Z7355,Z1395,Z1395⟩,(R u74 Z2177 74),Z3114⟩,⟨⟨Z519,(R (R Z6747 u4 4) u68 68),Z519,Z519⟩,⟨(R u32 Z1573 32),Z7521,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2330,Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6865 u4 4) u68 68),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1852,(R (R Z7663 u21 21) u85 85),Z1852,Z1852⟩,Z2628,Z3686⟩,⟨⟨Z1181,(R (R Z7095 u21 21) u85 85),Z1181,Z1181⟩,⟨Z1989,Z7775,Z1989,Z1989⟩,(R Z2866 u64 64),Z4035⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4719,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1425 32),Z7387,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2211,(R Z3207 u128 128)⟩,⟨⟨(R (R (R Z591 u4 4) u10 10) u16 16),(R (R Z6795 u4 4) u68 68),(R (R (R Z591 u4 4) u10 10) u16 16),(R (R (R Z591 u4 4) u10 10) u16 16)⟩,⟨(R u96 Z1607 96),(R (R Z7575 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2349 48),Z3528⟩,⟨⟨Z967,Z6924,Z967,Z967⟩,⟨Z1891,(R (R Z7679 u21 21) u85 85),Z1891,Z1891⟩,(R Z2680 u114 114),Z3761⟩,⟨⟨(R u96 Z1229 96),Z7122,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,Z7841,Z2019,Z2019⟩,(R u121 (R u113 Z2933 113) 121),Z4251⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5542,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1472,(R (R Z7431 u21 21) u85 85),Z1472,Z1472⟩,Z2239,Z3317⟩,⟨⟨Z648,(R (R (R (R Z6822 u4 4) u21 21) u68 68) u85 85),Z648,Z648⟩,⟨Z1723,Z7615,Z1723,Z1723⟩,(R u112 Z2390 112),Z3593⟩,⟨⟨Z1022,(R (R Z6981 u21 21) u85 85),Z1022,Z1022⟩,⟨Z1930,Z7700,Z1930,Z1930⟩,(R Z2755 u50 50),Z3821⟩,⟨⟨Z1307,Z7155,Z1307,Z1307⟩,(R u112 Z2065 112),(R u121 Z2982 121),Z4391⟩⟩,⟨⟨⟨Z382,(R (R Z6725 u4 4) u68 68),Z382,Z382⟩,⟨(R u32 Z1520 32),Z7494,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2285 112),Z3385⟩,⟨⟨Z735,(R (R Z6841 u4 4) u68 68),Z735,Z735⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7647 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u112 Z2434 112),Z3645⟩,⟨⟨Z1134,Z7014,Z1134,Z1134⟩,⟨Z1960,Z7735,Z1960,Z1960⟩,Z2802,Z3861⟩,⟨⟨Z1348,(R (R Z7333 u21 21) u85 85),Z1348,Z1348⟩,(R (R Z2131 u73 73) u97 97),(R u121 Z3038 121),Z4509⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4671,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1404,Z7365,Z1404,Z1404⟩,(R u74 Z2182 74),Z3125⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6768 u4 4) u68 68),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z7556,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2336,Z3493⟩,⟨⟨(R Z906 u50 50),(R (R Z6871 u4 4) u68 68),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R Z1867 u68 68),(R (R Z7667 u21 21) u85 85),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2648,Z3703⟩,⟨⟨(R Z1195 u85 85),(R (R Z7109 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1996,Z7801,Z1996,Z1996⟩,Z2872,Z4147⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4727,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1432 32),Z7395,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2218,Z3222⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z6807 u4 4) u68 68),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u96 Z1643 96),Z7587,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2360 48),Z3536⟩,⟨⟨Z989,Z6962,Z989,Z989⟩,⟨Z1896,(R (R Z7683 u21 21) u85 85),Z1896,Z1896⟩,(R u49 Z2692 49),Z3767⟩,⟨⟨(R u96 Z1241 96),Z7127,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2028,(R u121 (R u113 Z2939 113) 121),Z4301⟩⟩,⟨⟨⟨Z309,Z5711,Z309,Z309⟩,⟨Z1479,Z7435,Z1479,Z1479⟩,(R u48 Z2247 48),Z3321⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R (R Z6826 u4 4) u21 21) u68 68) u85 85),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1736 u50 50),(R (R Z7634 u21 21) u85 85),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u48 Z2404 48),Z3614⟩,⟨⟨(R Z1038 u68 68),Z6987,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1942,Z7706,Z1942,Z1942⟩,Z2774,Z3829⟩,⟨⟨Z1314,Z7169,Z1314,Z1314⟩,(R u112 Z2073 112),Z2999,Z4415⟩⟩,⟨⟨⟨(R Z403 u80 80),(R (R Z6730 u4 4) u68 68),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1532 32),(R (R Z7503 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2302,Z3427⟩,⟨⟨Z763,(R (R Z6847 u4 4) u68 68),Z763,Z763⟩,⟨(R u67 Z1809 67),(R (R Z7651 u21 21) u85 85),(R u67 Z1809 67),(R u67 Z1809 67)⟩,Z2453,Z3654⟩,⟨⟨Z1140,Z7054,Z1140,Z1140⟩,⟨Z1967,Z7739,Z1967,Z1967⟩,(R Z2810 u51 51),Z3869⟩,⟨⟨Z1355,(R (R Z7337 u21 21) u85 85),Z1355,Z1355⟩,Z2141,Z3054,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4687,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1410,Z7373,Z1410,Z1410⟩,Z2197,(R Z3131 u57 57)⟩,⟨⟨Z545,(R (R Z6773 u4 4) u68 68),Z545,Z545⟩,⟨(R u96 Z1599 96),(R (R Z7567 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2340,Z3501⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6877 u4 4) u68 68),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1871,(R (R Z7671 u21 21) u85 85),Z1871,Z1871⟩,(R (R Z2652 u50 50) u51 51),Z3716⟩,⟨⟨Z1201,(R (R Z7113 u21 21) u85 85),Z1201,Z1201⟩,⟨Z2006,Z7816,Z2006,Z2006⟩,(R Z2890 u128 128),Z4203⟩⟩,⟨⟨⟨Z263,Z4901,Z263,Z263⟩,⟨(R u96 Z1446 96),(R (R Z7411 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2227,Z3248⟩,⟨⟨Z633,(R (R Z6814 u4 4) u68 68),Z633,Z633⟩,⟨(R u96 Z1649 96),Z7596,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2376 112),Z3559⟩,⟨⟨Z996,(R (R Z6973 u21 21) u85 85),Z996,Z996⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7687 u21 21) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2736,Z3774⟩,⟨⟨(R u96 Z1247 96),Z7134,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2041 48),Z2959,Z4335⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z6713 u4 4) u68 68),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1502,Z7449,Z1502,Z1502⟩,(R u48 Z2261 48),Z3326⟩,⟨⟨(R u74 Z702 74),(R (R Z6830 u4 4) u68 68),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7639 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u48 Z2408 48),Z3619⟩,⟨⟨Z1107,Z6998,Z1107,Z1107⟩,⟨Z1951,Z7718,Z1951,Z1951⟩,(R (R Z2782 u114 114) u117 117),Z3847⟩,⟨⟨(R Z1328 u10 10),Z7300,(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2084,Z3018,Z4467⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R (R (R Z6736 u4 4) u21 21) u68 68) u85 85),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1548 96),(R (R Z7508 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2313,Z3433⟩,⟨⟨Z770,(R (R Z6856 u4 4) u68 68),Z770,Z770⟩,⟨Z1821,(R (R Z7655 u21 21) u85 85),Z1821,Z1821⟩,(R u112 Z2474 112),Z3663⟩,⟨⟨(R Z1144 u85 85),Z7065,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1971,Z7763,Z1971,Z1971⟩,(R (R Z2835 u115 115) u117 117),Z3881⟩,⟨⟨Z1368,(R (R Z7341 u21 21) u85 85),Z1368,Z1368⟩,Z2164,Z3092,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4699,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1418 32),Z7379,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2204,Z3163⟩,⟨⟨(R Z561 u73 73),(R (R Z6780 u4 4) u68 68),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1603 96),(R (R Z7571 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2344,Z3509⟩,⟨⟨Z936,Z6893,Z936,Z936⟩,⟨Z1881,(R (R Z7675 u21 21) u85 85),Z1881,Z1881⟩,(R (R Z2675 u114 114) u115 115),Z3756⟩,⟨⟨(R u32 Z1212 32),(R (R Z7117 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2015,Z7828,Z2015,Z2015⟩,(R u121 (R u113 Z2924 113) 121),Z4231⟩⟩,⟨⟨⟨Z289,Z5266,Z289,Z289⟩,⟨(R u96 Z1456 96),(R (R Z7426 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2232,Z3257⟩,⟨⟨(R Z641 u9 9),(R (R (R (R Z6818 u4 4) u21 21) u68 68) u85 85),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u112 Z2386 112),Z3564⟩,⟨⟨(R Z1015 u4 4),(R (R Z6977 u21 21) u85 85),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1924,Z7694,Z1924,Z1924⟩,Z2748,Z3800⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z7146,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u48 Z2050 48),(R (R Z2968 u50 50) u57 57),Z4375⟩⟩,⟨⟨⟨(R u67 Z333 67),(R (R (R (R Z6719 u4 4) u21 21) u68 68) u85 85),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R Z1514 u85 85),Z7470,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2275 112),Z3335⟩,⟨⟨(R u74 Z714 74),(R (R Z6835 u4 4) u68 68),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1765,(R (R Z7643 u21 21) u85 85),Z1765,Z1765⟩,(R u112 Z2430 112),Z3639⟩,⟨⟨Z1115,Z7007,Z1115,Z1115⟩,⟨Z1956,Z7729,Z1956,Z1956⟩,Z2789,Z3855⟩,⟨⟨(R u74 Z1339 74),Z7318,(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R (R Z2109 u9 9) u57 57),(R (R Z3025 u51 51) u57 57),Z4489⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z6742 u4 4) u68 68),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),Z7513,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2319,Z3445⟩,⟨⟨(R Z774 u80 80),(R (R Z6860 u4 4) u68 68),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1843 u4 4),(R (R Z7659 u21 21) u85 85),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3670⟩,⟨⟨Z1154,(R (R Z7083 u21 21) u85 85),Z1154,Z1154⟩,⟨Z1976,Z7771,Z1976,Z1976⟩,Z2840,Z3995⟩,⟨⟨Z1375,Z7346,Z1375,Z1375⟩,Z2170,(R Z3104 u128 128),Z4613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1397,Z7359,Z1397,Z1397⟩,(R u74 Z2178 74),Z3115⟩,⟨⟨Z522,(R (R Z6765 u4 4) u68 68),Z522,Z522⟩,⟨(R u32 Z1574 32),Z7522,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2332,Z3488⟩,⟨⟨Z883,(R (R Z6866 u4 4) u68 68),Z883,Z883⟩,⟨Z1856,(R (R Z7664 u21 21) u85 85),Z1856,Z1856⟩,Z2645,Z3697⟩,⟨⟨Z1184,Z7099,Z1184,Z1184⟩,⟨Z1990,Z7781,Z1990,Z1990⟩,Z2867,Z4047⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4721,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1426 32),Z7391,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2212,(R Z3208 u128 128)⟩,⟨⟨(R u74 Z594 74),(R (R Z6796 u4 4) u68 68),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1608 96),(R (R Z7576 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2350 48),Z3531⟩,⟨⟨(R u67 Z968 67),(R (R Z6934 u21 21) u85 85),(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1892,(R (R Z7680 u21 21) u85 85),Z1892,Z1892⟩,(R u49 Z2682 49),Z3763⟩,⟨⟨(R u96 Z1232 96),Z7123,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,Z7850,Z2020,Z2020⟩,(R u121 (R u113 Z2934 113) 121),Z4259⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5547,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1473,(R (R Z7432 u21 21) u85 85),Z1473,Z1473⟩,Z2240,Z3318⟩,⟨⟨Z654,(R (R (R (R Z6823 u4 4) u21 21) u68 68) u85 85),Z654,Z654⟩,⟨Z1727,Z7616,Z1727,Z1727⟩,Z2401,Z3594⟩,⟨⟨Z1028,Z6983,Z1028,Z1028⟩,⟨Z1931,Z7702,Z1931,Z1931⟩,(R Z2756 u50 50),Z3823⟩,⟨⟨Z1309,Z7156,Z1309,Z1309⟩,(R u112 Z2067 112),Z2988,Z4399⟩⟩,⟨⟨⟨Z383,(R (R Z6726 u4 4) u68 68),Z383,Z383⟩,⟨(R u32 Z1521 32),Z7498,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2286 112),Z3388⟩,⟨⟨(R Z748 u16 16),(R (R Z6842 u4 4) u68 68),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1796,(R (R Z7648 u21 21) u85 85),Z1796,Z1796⟩,(R u112 Z2435 112),Z3647⟩,⟨⟨Z1137,Z7022,Z1137,Z1137⟩,⟨Z1962,Z7736,Z1962,Z1962⟩,Z2803,Z3863⟩,⟨⟨(R u74 Z1349 74),(R (R Z7334 u21 21) u85 85),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2136,Z3044,Z4511⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4681,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1407,Z7370,Z1407,Z1407⟩,Z2183,(R Z3126 u57 57)⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6769 u4 4) u68 68),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z7563,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2337,Z3495⟩,⟨⟨(R Z907 u50 50),(R (R Z6872 u4 4) u68 68),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R Z1868 u68 68),(R (R Z7668 u21 21) u85 85),(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R (R Z2649 u50 50) u51 51),Z3704⟩,⟨⟨(R Z1196 u85 85),(R (R Z7110 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1998,Z7803,Z1998,Z1998⟩,Z2873,Z4177⟩⟩,⟨⟨⟨Z247,Z4731,Z247,Z247⟩,⟨(R u96 Z1440 96),Z7396,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2219,(R Z3234 u64 64)⟩,⟨⟨Z618,(R (R Z6808 u4 4) u68 68),Z618,Z618⟩,⟨(R u96 Z1644 96),Z7588,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2362 48),Z3553⟩,⟨⟨Z990,Z6968,Z990,Z990⟩,⟨Z1897,(R (R Z7684 u21 21) u85 85),Z1897,Z1897⟩,(R u49 Z2693 49),Z3769⟩,⟨⟨(R u96 Z1242 96),Z7128,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2035 48),(R u121 Z2942 121),Z4303⟩⟩,⟨⟨⟨Z310,Z5857,Z310,Z310⟩,⟨Z1485,Z7440,Z1485,Z1485⟩,(R u48 Z2249 48),Z3322⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R (R Z6827 u4 4) u21 21) u68 68) u85 85),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1737 u50 50),(R (R Z7635 u21 21) u85 85),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u48 Z2405 48),Z3615⟩,⟨⟨(R Z1039 u68 68),Z6989,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1943,Z7707,Z1943,Z1943⟩,Z2776,Z3830⟩,⟨⟨Z1316,Z7171,Z1316,Z1316⟩,(R u112 Z2074 112),Z3005,Z4419⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),(R (R Z6732 u4 4) u68 68),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨(R u32 Z1534 32),(R (R Z7504 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2306,Z3428⟩,⟨⟨Z764,(R (R Z6848 u4 4) u68 68),Z764,Z764⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7652 u21 21) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3656⟩,⟨⟨Z1141,(R (R Z7056 u21 21) u85 85),Z1141,Z1141⟩,⟨Z1968,Z7740,Z1968,Z1968⟩,(R Z2813 u51 51),Z3870⟩,⟨⟨Z1360,(R (R Z7338 u21 21) u85 85),Z1360,Z1360⟩,Z2142,(R Z3075 u64 64),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4689,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1411,Z7374,Z1411,Z1411⟩,Z2201,Z3141⟩,⟨⟨(R u67 Z546 67),(R (R Z6777 u4 4) u68 68),(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1600 96),(R (R Z7568 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2341,Z3503⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6882 u4 4) u68 68),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1874,(R (R Z7672 u21 21) u85 85),Z1874,Z1874⟩,Z2671,Z3722⟩,⟨⟨(R u32 Z1203 32),(R (R Z7114 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z7821,Z2007,Z2007⟩,(R Z2891 u128 128),Z4211⟩⟩,⟨⟨⟨Z272,Z5231,Z272,Z272⟩,⟨(R u96 Z1450 96),(R (R Z7423 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2228,Z3251⟩,⟨⟨Z634,(R (R Z6815 u4 4) u68 68),Z634,Z634⟩,⟨(R u96 Z1652 96),Z7597,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2377 112),Z3560⟩,⟨⟨Z998,(R (R Z6974 u21 21) u85 85),Z998,Z998⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7688,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2742,Z3793⟩,⟨⟨Z1254,Z7142,Z1254,Z1254⟩,(R u48 Z2044 48),Z2962,Z4355⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z6715 u4 4) u68 68),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1504,Z7450,Z1504,Z1504⟩,(R u112 Z2269 112),Z3327⟩,⟨⟨(R u74 Z703 74),(R (R Z6831 u4 4) u68 68),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7640 u21 21) u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R u48 Z2409 48),Z3620⟩,⟨⟨Z1111,Z7001,Z1111,Z1111⟩,⟨Z1953,Z7720,Z1953,Z1953⟩,(R (R Z2783 u114 114) u117 117),Z3848⟩,⟨⟨(R Z1333 u10 10),(R (R Z7308 u21 21) u85 85),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R Z2105 u9 9),(R (R Z3020 u51 51) u57 57),Z4471⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z6737 u4 4) u68 68),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1556 96),(R (R Z7510 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2314,Z3434⟩,⟨⟨(R Z771 u80 80),(R (R Z6857 u4 4) u68 68),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1824,(R (R Z7656 u21 21) u85 85),Z1824,Z1824⟩,(R u112 Z2477 112),Z3665⟩,⟨⟨(R Z1145 u85 85),Z7066,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1973,Z7767,Z1973,Z1973⟩,(R (R Z2836 u115 115) u117 117),Z3885⟩,⟨⟨Z1371,(R (R Z7342 u21 21) u85 85),Z1371,Z1371⟩,(R u74 Z2166 74),(R Z3099 u128 128),Z4575⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4707,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1419 32),Z7380,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2205,Z3189⟩,⟨⟨Z565,(R (R (R (R Z6781 u4 4) u21 21) u68 68) u85 85),Z565,Z565⟩,⟨(R u96 Z1604 96),(R (R Z7572 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2345,Z3510⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6895,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1885,(R (R Z7676 u21 21) u85 85),Z1885,Z1885⟩,(R (R Z2676 u114 114) u115 115),Z3758⟩,⟨⟨(R u32 Z1216 32),Z7118,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z7830,Z2016,Z2016⟩,(R u121 (R u113 Z2927 113) 121),Z4239⟩⟩,⟨⟨⟨Z293,Z5338,Z293,Z293⟩,⟨(R u96 Z1457 96),(R (R Z7427 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2233,(R Z3258 u128 128)⟩,⟨⟨(R Z643 u9 9),(R (R (R (R Z6819 u4 4) u21 21) u68 68) u85 85),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7608,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u112 Z2387 112),Z3568⟩,⟨⟨Z1016,(R (R Z6978 u21 21) u85 85),Z1016,Z1016⟩,⟨Z1925,Z7696,Z1925,Z1925⟩,Z2749,Z3810⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z7151,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u112 Z2058 112),(R (R Z2971 u50 50) u57 57),Z4379⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R Z6720 u4 4) u68 68),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R Z1516 u85 85),Z7472,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2279 112),Z3339⟩,⟨⟨(R u74 Z715 74),(R (R Z6837 u4 4) u68 68),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1770,(R (R Z7644 u21 21) u85 85),Z1770,Z1770⟩,(R u112 Z2431 112),Z3641⟩,⟨⟨(R Z1119 u21 21),Z7009,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1957,Z7732,Z1957,Z1957⟩,Z2795,Z3856⟩,⟨⟨(R u74 Z1341 74),Z7319,(R u74 Z1341 74),(R u74 Z1341 74)⟩,Z2110,(R u121 Z3026 121),Z4501⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z6743 u4 4) u68 68),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z7515,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2326,Z3446⟩,⟨⟨(R Z775 u80 80),(R (R Z6861 u4 4) u68 68),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1845,(R (R Z7660 u21 21) u85 85),Z1845,Z1845⟩,(R u49 Z2500 49),Z3677⟩,⟨⟨Z1165,Z7084,Z1165,Z1165⟩,⟨Z1977,Z7772,Z1977,Z1977⟩,Z2841,Z4007⟩,⟨⟨Z1376,Z7351,Z1376,Z1376⟩,(R u74 Z2171 74),Z3105,Z4615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4643,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1398,Z7360,Z1398,Z1398⟩,(R u74 Z2180 74),Z3119⟩,⟨⟨Z531,(R (R Z6766 u4 4) u68 68),Z531,Z531⟩,⟨(R u32 Z1575 32),Z7531,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2334,Z3489⟩,⟨⟨Z897,(R (R Z6867 u4 4) u68 68),Z897,Z897⟩,⟨Z1858,(R (R Z7665 u21 21) u85 85),Z1858,Z1858⟩,Z2646,Z3699⟩,⟨⟨Z1192,(R (R Z7107 u21 21) u85 85),Z1192,Z1192⟩,⟨Z1992,Z7788,Z1992,Z1992⟩,Z2869,Z4067⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4723,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1430 32),Z7393,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2214,(R Z3210 u128 128)⟩,⟨⟨(R u74 Z595 74),(R (R Z6799 u4 4) u68 68),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1624,(R (R Z7577 u21 21) u85 85),Z1624,Z1624⟩,(R u48 Z2351 48),Z3533⟩,⟨⟨(R u67 Z970 67),(R (R Z6947 u21 21) u85 85),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1893,(R (R Z7681 u21 21) u85 85),Z1893,Z1893⟩,(R u49 Z2686 49),Z3764⟩,⟨⟨(R u96 Z1236 96),Z7124,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2023,(R u121 (R u113 Z2936 113) 121),Z4275⟩⟩,⟨⟨⟨Z300,Z5549,Z300,Z300⟩,⟨Z1476,(R (R Z7433 u21 21) u85 85),Z1476,Z1476⟩,Z2241,Z3319⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R (R Z6824 u4 4) u21 21) u68 68) u85 85),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1730,Z7624,Z1730,Z1730⟩,(R u48 Z2402 48),Z3595⟩,⟨⟨Z1030,Z6984,Z1030,Z1030⟩,⟨Z1932,Z7703,Z1932,Z1932⟩,(R Z2757 u50 50),Z3824⟩,⟨⟨Z1311,Z7157,Z1311,Z1311⟩,(R u112 Z2070 112),Z2991,Z4407⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u80 80),(R (R Z6728 u4 4) u68 68),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u32 Z1530 32),(R (R Z7501 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2287 112),Z3394⟩,⟨⟨Z761,(R (R Z6845 u4 4) u68 68),Z761,Z761⟩,⟨(R u67 Z1798 67),(R (R Z7649 u21 21) u85 85),(R u67 Z1798 67),(R u67 Z1798 67)⟩,(R u112 Z2436 112),Z3649⟩,⟨⟨Z1138,Z7028,Z1138,Z1138⟩,⟨Z1963,Z7737,Z1963,Z1963⟩,Z2807,Z3866⟩,⟨⟨(R u74 Z1350 74),(R (R Z7335 u21 21) u85 85),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2138,(R Z3050 u115 115),Z4523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1408,Z7371,Z1408,Z1408⟩,Z2189,(R Z3127 u57 57)⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6770 u4 4) u68 68),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z7565,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2338,Z3496⟩,⟨⟨(R Z908 u50 50),(R (R Z6873 u4 4) u68 68),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R Z1869 u68 68),(R (R Z7669 u21 21) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R (R Z2650 u50 50) u51 51),Z3706⟩,⟨⟨(R Z1197 u85 85),(R (R Z7111 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2003,Z7805,Z2003,Z2003⟩,(R Z2887 u128 128),Z4187⟩⟩,⟨⟨⟨Z257,Z4749,Z257,Z257⟩,⟨(R u96 Z1444 96),Z7397,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2223,(R Z3235 u64 64)⟩,⟨⟨Z622,(R (R Z6811 u4 4) u68 68),Z622,Z622⟩,⟨(R u96 Z1645 96),Z7590,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2364 48),Z3555⟩,⟨⟨Z991,(R (R Z6971 u21 21) u85 85),Z991,Z991⟩,⟨Z1899,(R (R Z7685 u21 21) u85 85),Z1899,Z1899⟩,(R u49 Z2698 49),Z3771⟩,⟨⟨(R u96 Z1244 96),Z7130,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2038 48),Z2946,Z4315⟩⟩,⟨⟨⟨Z314,Z5860,Z314,Z314⟩,⟨(R Z1490 u21 21),Z7444,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u48 Z2255 48),Z3323⟩,⟨⟨Z671,(R (R (R (R Z6828 u4 4) u21 21) u68 68) u85 85),Z671,Z671⟩,⟨Z1749,(R (R Z7636 u21 21) u85 85),Z1749,Z1749⟩,(R u48 Z2406 48),Z3616⟩,⟨⟨(R Z1040 u68 68),Z6990,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1948,Z7709,Z1948,Z1948⟩,Z2780,Z3842⟩,⟨⟨Z1322,Z7172,Z1322,Z1322⟩,(R u112 Z2076 112),Z3006,Z4421⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z6734 u4 4) u68 68),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨(R u96 Z1546 96),(R (R Z7505 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2308,Z3430⟩,⟨⟨Z765,(R (R Z6851 u4 4) u68 68),Z765,Z765⟩,⟨Z1818,(R (R Z7653 u21 21) u85 85),Z1818,Z1818⟩,(R u112 Z2472 112),Z3660⟩,⟨⟨(R Z1142 u85 85),Z7057,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1969,Z7751,Z1969,Z1969⟩,Z2821,Z3875⟩,⟨⟨Z1362,(R (R Z7339 u21 21) u85 85),Z1362,Z1362⟩,Z2144,(R Z3077 u64 64),Z4543⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4691,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1412,Z7375,Z1412,Z1412⟩,Z2202,(R u121 Z3143 121)⟩,⟨⟨(R u67 Z547 67),(R (R Z6778 u4 4) u68 68),(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1601 96),(R (R Z7569 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2342,Z3505⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6883 u4 4) u68 68),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1879,(R (R Z7673 u21 21) u85 85),Z1879,Z1879⟩,Z2673,Z3724⟩,⟨⟨(R u32 Z1206 32),(R (R Z7115 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2009,Z7825,Z2009,Z2009⟩,(R Z2892 u128 128),Z4223⟩⟩,⟨⟨⟨Z287,Z5247,Z287,Z287⟩,⟨(R u96 Z1451 96),(R (R Z7424 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2229,Z3254⟩,⟨⟨Z638,(R (R Z6816 u4 4) u68 68),Z638,Z638⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7600,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u112 Z2378 112),Z3561⟩,⟨⟨(R Z1010 u4 4),(R (R Z6975 u21 21) u85 85),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7689,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2743,Z3794⟩,⟨⟨Z1255,Z7144,Z1255,Z1255⟩,(R u48 Z2045 48),Z2965,Z4363⟩⟩,⟨⟨⟨(R u67 Z331 67),(R (R Z6716 u4 4) u68 68),(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1508,Z7462,Z1508,Z1508⟩,(R u112 Z2273 112),Z3328⟩,⟨⟨(R u74 Z704 74),(R (R Z6832 u4 4) u68 68),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7641 u21 21) u85 85),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u112 Z2428 112),Z3632⟩,⟨⟨Z1112,Z7004,Z1112,Z1112⟩,⟨Z1954,Z7722,Z1954,Z1954⟩,(R (R Z2785 u114 114) u117 117),Z3852⟩,⟨⟨Z1335,Z7309,Z1335,Z1335⟩,(R (R Z2107 u9 9) u57 57),(R (R Z3021 u51 51) u57 57),Z4483⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z6738 u4 4) u68 68),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1557 96),(R (R Z7511 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2315,Z3437⟩,⟨⟨(R Z772 u80 80),(R (R Z6858 u4 4) u68 68),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1830,(R (R Z7657 u21 21) u85 85),Z1830,Z1830⟩,(R u112 Z2478 112),Z3666⟩,⟨⟨(R Z1146 u85 85),Z7067,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1974,Z7769,Z1974,Z1974⟩,(R Z2838 u115 115),Z3886⟩,⟨⟨Z1372,Z7343,Z1372,Z1372⟩,Z2167,(R Z3101 u128 128),Z4579⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z4711,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨(R u32 Z1420 32),Z7382,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2208,(R Z3205 u128 128)⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z6793 u4 4) u68 68),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u96 Z1605 96),(R (R Z7573 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2346,Z3512⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6898,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1886,(R (R Z7677 u21 21) u85 85),Z1886,Z1886⟩,(R (R Z2677 u114 114) u115 115),Z3759⟩,⟨⟨(R u32 Z1219 32),Z7119,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,Z7832,Z2017,Z2017⟩,(R u121 (R u113 Z2928 113) 121),Z4243⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5368,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1458 96),(R (R Z7429 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2236,(R Z3260 u128 128)⟩,⟨⟨(R Z644 u9 9),(R (R (R (R Z6820 u4 4) u21 21) u68 68) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7609,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u112 Z2388 112),Z3572⟩,⟨⟨Z1017,(R (R Z6979 u21 21) u85 85),Z1017,Z1017⟩,⟨Z1927,Z7697,Z1927,Z1927⟩,Z2750,Z3813⟩,⟨⟨(R u121 Z1287 121),Z7153,(R u121 Z1287 121),(R u121 Z1287 121)⟩,(R u112 Z2061 112),(R u121 Z2973 121),Z4383⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z6723 u4 4) u68 68),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1517 u85 85),(R (R Z7489 u21 21) u85 85),(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u112 Z2280 112),Z3372⟩,⟨⟨(R Z721 u80 80),(R (R Z6838 u4 4) u68 68),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7645 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u112 Z2432 112),Z3642⟩,⟨⟨Z1121,Z7010,Z1121,Z1121⟩,⟨Z1958,Z7733,Z1958,Z1958⟩,Z2797,Z3857⟩,⟨⟨(R u74 Z1343 74),(R (R Z7320 u21 21) u85 85),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u121 Z2115 121),(R u121 Z3028 121),Z4503⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z6745 u4 4) u68 68),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),Z7518,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2328,Z3447⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6863 u4 4) u68 68),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1846,(R (R Z7661 u21 21) u85 85),Z1846,Z1846⟩,(R u49 Z2501 49),Z3679⟩,⟨⟨Z1167,Z7086,Z1167,Z1167⟩,⟨Z1978,Z7773,Z1978,Z1978⟩,Z2847,Z4023⟩,⟨⟨Z1380,Z7352,Z1380,Z1380⟩,(R u74 Z2172 74),Z3108,Z4623⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24413 ok24413)
