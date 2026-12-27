import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s36484 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 127557442535506) (lf 90117)) (node (lf 100066833784966) (lf 8043537100045640073232) (lf 100066833784966) (lf 100066833784966)) (node (lf 581699) (lf 141301337702408) (lf 581699) (lf 581699)) (node (lf 1827025) (lf 884744) (lf 1827025) (lf 1827025))) (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 9371864809538799108124) (lf 3288719405) (lf 3288719405)) (node (lf 990906280989720716) (lf 1157533965952270358) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675407239156768820) (lf 91268994875406) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252030385236410391) (lf 1143993478645571600) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 65424633258007) (lf 9298239971626505338924) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206611) (lf 945853789087875122) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754468896988) (lf 134150485868566) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 34636696870935) (lf 981886979388424227) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094124085) (lf 9371900864724097204300) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978131) (lf 10805526636) (lf 67626206978131) (lf 67626206978131)) (node (lf 3293463) (lf 945846089083928612) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 16509747310) (lf 13221601413)) (node (lf 128104447402149) (lf 7895909108658213191704) (lf 128104447402149) (lf 128104447402149)) (node (lf 116561655931012) (lf 747686058225090572) (lf 116561655931012) (lf 116561655931012)) (node (lf 66528037642281) (lf 82472767504396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593105863934074890) (lf 3408249) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16174686381) (lf 6863008537417445982238) (lf 16174686381) (lf 16174686381)) (node (lf 122059751022734) (lf 17248239642) (lf 122059751022734) (lf 122059751022734)) (node (lf 69826975031351) (lf 8560181040999756775438) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419859607) (lf 927828389891956766) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015642742935) (lf 8043618185729653817398) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470487) (lf 107762945048644) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153061708849987774) (lf 7305649328194964455450) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122608365592731) (lf 1080976068271767587) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091061) (lf 9298140911126400680014) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 738668406630367240) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 11141070886) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134925950981) (lf 3539285) (lf 40134925950981) (lf 40134925950981)) (node (lf 1417261) (lf 9372062965723380514840) (lf 1417261) (lf 1417261)) (node (lf 117661570228358) (lf 725164211931660302) (lf 117661570228358) (lf 117661570228358)) (node (lf 68727060930637) (lf 801717706868277260) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398537) (lf 3539325) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 8043699237328807100446) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 11006910500) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393833) (lf 90170020102166) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437539397643) (lf 1080956277062172707) (lf 32437539397643) (lf 32437539397643)) (node (lf 3825639449) (lf 9372062982216054931510) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 14093918290) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 10335764506) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 1080981565829988387) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 9372062999808240975958) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 10334978056) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 11946278962) (lf 3326247) (lf 3326247)))) (node (node (node (lf 24740957921293) (lf 3309923) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189316623) (lf 8043537106642709839900) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906181) (lf 945844441963970574) (lf 128107668906181) (lf 128107668906181)) (node (lf 1974385) (lf 6051207674188580175886) (lf 1974385) (lf 1974385))) (node (node (lf 14295441541) (lf 819734301515366416) (lf 14295441541) (lf 14295441541)) (node (lf 16443154611) (lf 8043618178033072422952) (lf 16443154611) (lf 16443154611)) (node (lf 14363033811) (lf 945847192018108454) (lf 14363033811) (lf 14363033811)) (node (lf 69827377979483) (lf 7305793441184017317910) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983952629915) (lf 981880382318559267) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064487963) (lf 8855419042361449857082) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385241) (lf 2105466) (lf 5973385241) (lf 5973385241)) (node (lf 3358987) (lf 8560172045895129923620) (lf 3358987) (lf 3358987))) (node (node (lf 98967590600869) (lf 5756068777307456864272) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564857) (lf 88520215609352) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 891810587452260360) (lf 14967070879) (lf 14967070879)) (node (lf 3162419) (lf 135253084520516) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1161964990027087876) (lf 3506497) (lf 135254024044626) (lf 1161964990027087876)) (node (lf 22542605918217) (lf 8043618164838932889616) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734143692805) (lf 10805428232) (lf 46734143692805) (lf 46734143692805)) (node (lf 1810641) (lf 999432) (lf 1810641) (lf 1810641))) (node (node (lf 918828892453707908) (lf 3506545) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288703017) (lf 9298140883638609985564) (lf 3288703017) (lf 3288703017)) (node (lf 990906280989720716) (lf 1157540563022135318) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139104933028021) (lf 7305712371992677990414) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 87421443301511) (lf 1143997876691820568) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 7600959373956556062766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416787) (lf 141299190448178) (lf 16443416787) (lf 16443416787)) (node (lf 1153060609204125884) (lf 9002956946363166375958) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52231030431771) (lf 927851479636181059) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094074925) (lf 9298140910026889052236) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185242) (lf 17247977582) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3424537) (lf 97867675353126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3539273) (lf 16509780086) (lf 10134610055)) (node (lf 128105521160357) (lf 8043492068447412797464) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027664488512367419458) (lf 10805673996) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1621361844068098088) (lf 84671790792716) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113809185431687) (lf 3506553) (lf 113809185431687) (lf 113809185431687)) (node (lf 8855234388183685070992) (lf 7527109338470707314718) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465229) (lf 1157559254988521498) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537855774774) (lf 9530343438) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 31337759301641) (lf 1080950779503992862) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 9371864823832450269238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1157552660871446598) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056893) (lf 91269800181786) (lf 1056893) (lf 1056893))) (node (node (lf 8191075032088930599054) (lf 963883575726948387) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 9372062995410194464846) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1107963581577674760) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 107764085456946) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 6715326497336932417564) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 40136939708425) (lf 747675612126429198) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441600868428) (lf 8560172032700990390284) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 97316511015053) (lf 3473791) (lf 97316511015053) (lf 97316511015053)) (node (lf 11363464596172608782372) (lf 8043735266125826129950) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948553) (lf 141298250907684) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955257345633878072) (lf 738672810448420886) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859659787) (lf 1134999473396146216) (lf 50029859659787) (lf 50029859659787)) (node (lf 8120639513) (lf 8043699252721969889338) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 1319020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 7748380198661611896868) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 1117012562409111587) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 9372026973210245202010) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 891802890870751240) (lf 6376087631) (lf 6376087631)) (node (lf 3457321) (lf 8560235103986494619698) (lf 3457321) (lf 3457321)))) (node (node (node (lf 80999653353768227677749252) (lf 3228009) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142112670088899641358) (lf 7896026204447548293148) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1044953874296258756) (lf 141296774512654) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 111225898279995991730552880) (lf 6125012664882062114830) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14295670941) (lf 927820693310300176) (lf 14295670941) (lf 14295670941)) (node (lf 12685058213) (lf 9371846801737359360040) (lf 12685058213) (lf 12685058213)) (node (lf 48933972369477) (lf 91270270533670) (lf 48933972369477) (lf 48933972369477)) (node (lf 1702429936701104218) (lf 882787997719232534) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10478020867438799962124) (lf 1144009971319816227) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11584834534455804051482) (lf 9150666026733141884986) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384981) (lf 141301337931858) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 891802893421166628) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 7895891089861657165840) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 90170758299656) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 891820483057057800) (lf 17114587343) (lf 17114587343)) (node (lf 3326259) (lf 1044942872938086468) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 872488965) (lf 3195205) (lf 134155988795496) (lf 872488965)) (node (lf 57727112241161) (lf 9371873810140984098832) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953868503918561476612) (lf 141303753916424) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2105561) (lf 1108013059601661960) (lf 2105561) (lf 2105561))) (node (node (lf 43431850270731) (lf 3309941) (lf 43431850270731) (lf 43431850270731)) (node (lf 7583703081) (lf 9372080982320913285148) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 1157560354231730198) (lf 61028197523471) (lf 61028197523471)) (node (lf 138555110105268) (lf 9002812826777043746830) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 118207768879239) (lf 981870486713819164) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 9298239972726016966702) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 13153894433) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975227999) (lf 9076843001849941131286) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86441664369572614550798358) (lf 1080973869248479267) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 9372026965513663807564) (lf 8389107757) (lf 8389107757)) (node (lf 999920078253867162) (lf 693631310173929480) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195163) (lf 108862791794726) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 9371765728147973521432) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118211393167559) (lf 1157540562351046668) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 90169349013516) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837191354318991) (lf 3244411) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1378133375302656034) (lf 8043618172535514284062) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965261) (lf 747687706754334756) (lf 7583965261) (lf 7583965261)) (node (lf 140204310192311) (lf 9530458126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416393367) (lf 1144001175226703902) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651826838) (lf 9371900852629469298742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 141300532625478) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105597) (lf 7748515301152875118618) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 1135020364117164067) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 9372081013107238862932) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 882787994900283400) (lf 14832853205) (lf 14832853205)) (node (lf 3260709) (lf 108863597101106) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006739467) (lf 3473761) (lf 1006739467) (lf 1006739467)) (node (lf 11879686285) (lf 7822131141761518780444) (lf 11879686285) (lf 11879686285)) (node (lf 99135754527527676485877828) (lf 882794047180668942) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826572574799) (lf 115458116829196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936836693155233932) (lf 711647908310794256) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101716973740197) (lf 9298140884738121613342) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1157522971909570598) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 8560036930209727168534) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404369013426366930954) (lf 927836086473162787) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16711622839) (lf 8855364999165921312826) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 2105454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 9002758795676143108132) (lf 3482023) (lf 3482023))) (node (node (lf 10773096719422698307588) (lf 1117024657037197379) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114325151) (lf 9372081028500401651824) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 90168141053960) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 9003056040948131495986) (lf 3391789) (lf 3391789)))) (node (node (node (lf 86321394720901) (lf 3244397) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702671) (lf 8043618171436002656284) (lf 11879702671) (lf 11879702671)) (node (lf 59928820162629) (lf 88520216494094) (lf 59928820162629) (lf 59928820162629)) (node (lf 140753663295664) (lf 6125057700878335901710) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 116560313417880) (lf 963849490866397200) (lf 116560313417880) (lf 116560313417880)) (node (lf 9002857885867424759972) (lf 9372026945722454507560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 91270270631974) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 8560181045397803286550) (lf 2072701) (lf 2072701))) (node (node (lf 10537361549) (lf 900819985864613942) (lf 10537361549) (lf 10537361549)) (node (lf 103916399648923) (lf 9371864833728054919240) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 141302814326888) (lf 14564368585) (lf 14564368585)) (node (lf 3293455) (lf 891802894360690724) (lf 3293455) (lf 3293455))) (node (node (lf 1324087980348203042) (lf 6862891436130552741904) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1515697) (lf 141300398063624) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 107759522054152) (lf 778329) (lf 778329)) (node (lf 3408183) (lf 13288456262) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 4630618117) (lf 3162439) (lf 16375513196) (lf 4630618117)) (node (lf 89464347826477860678582280) (lf 9372080975723843518480) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117111747289221) (lf 1157507577001721868) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445732885817342951584) (lf 7231763265011608305676) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 25840603750411) (lf 3252619) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879702673) (lf 8043555122140730982430) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 891801247240732698) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023543) (lf 8560172033800502018062) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 783713199668355102) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322675) (lf 9371864822732938641460) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 1157552660737228868) (lf 1761367) (lf 1761367)) (node (lf 115457138711701987074490430) (lf 82471560249366) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014032031895) (lf 1135017065582231619) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107357) (lf 9150548944137946316878) (lf 12685107357) (lf 12685107357)) (node (lf 122060489244826) (lf 9395339272) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326235) (lf 11140956198) (lf 3326235) (lf 3326235)))) (node (node (node (lf 22541129293829) (lf 3293523) (lf 22541129293829) (lf 22541129293829)) (node (lf 1433773) (lf 8043699234030272217112) (lf 1433773) (lf 1433773)) (node (lf 117661570236615) (lf 1157559254048997388) (lf 117661570236615) (lf 117661570236615)) (node (lf 136355549880488) (lf 747674511339733004) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 26939175854093) (lf 3391869) (lf 26939175854093) (lf 26939175854093)) (node (lf 102266796671155) (lf 9371783745845017919518) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 891802896977936420) (lf 7583965201) (lf 7583965201)) (node (lf 136356019486902) (lf 84672461881366) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1269787) (lf 900812289283219496) (lf 1269787) (lf 1269787)) (node (lf 3825655849) (lf 9298140897932261146678) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 108862456676422) (lf 122609976631447) (lf 122609976631447)) (node (lf 3187075) (lf 10335649818) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 1080980466318344259) (lf 270353) (lf 270353)) (node (lf 4228243487) (lf 9371927891819419615318) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1098960780235292680) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 891810590942085170) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 9150296715071022415900) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 9529729038) (lf 128106595147973) (lf 128106595147973)) (node (lf 1648386740367253582) (lf 134149814779916) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 10537345157) (lf 783705503086960656) (lf 10537345157) (lf 10537345157)) (node (lf 12685058227) (lf 9372080983420424912926) (lf 12685058227) (lf 12685058227)) (node (lf 1522266157712302146) (lf 11140382753) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302812360888) (lf 8560090973405255712790) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073885339) (lf 1144008871808360492) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 8043744288718243676218) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 16510099574) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 7305712384087305895972) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 1144046255204073539) (lf 95119098552453) (lf 95119098552453)) (node (lf 516145) (lf 141303619682337) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 1098969576328445960) (lf 8523603999) (lf 8523603999)) (node (lf 3408175) (lf 127556503011396) (lf 3408175) (lf 3408175)))) (node (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226767) (lf 9371783744745506291740) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 801729254424723478) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867061) (lf 7748371179367729233934) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650343447) (lf 1080943082922860560) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307680295) (lf 8043618180232095678508) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308438262711230532) (lf 11945787425) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727329235005) (lf 115458787917846) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832345229) (lf 1135007169977540662) (lf 14832345229) (lf 14832345229)) (node (lf 12819325083) (lf 9298239987019668127816) (lf 12819325083) (lf 12819325083)) (node (lf 14564270233) (lf 141302814425192) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 11006754852) (lf 3457297) (lf 3457297))) (node (node (lf 100617059360903) (lf 7379409277394614468624) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105521) (lf 1318920) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 13288128520) (lf 729121) (lf 729121)) (node (lf 3359035) (lf 945864780781600838) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 14093746258) (lf 548869)) (node (lf 100067236438150) (lf 7379481334988652527632) (lf 100067236438150) (lf 100067236438150)) (node (lf 680003) (lf 141302814277640) (lf 680003) (lf 680003)) (node (lf 2105567) (lf 901128) (lf 2105567) (lf 2105567))) (node (node (lf 774704907479523460) (lf 3441009) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719401) (lf 8043735265026314502172) (lf 3288719401) (lf 3288719401)) (node (lf 114362968211596) (lf 10805755926) (lf 114362968211596) (lf 114362968211596)) (node (lf 1675405039931916340) (lf 747675610851360782) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1252047977422454807) (lf 918817891967852568) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 65424633159703) (lf 9372026947921477763116) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804051) (lf 1157552659529269298) (lf 14832804051) (lf 14832804051)) (node (lf 140754468896956) (lf 135249997512726) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 52228882915351) (lf 981886979388497978) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094124077) (lf 8855401037858544992332) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195859) (lf 141303619682414) (lf 67626341195859) (lf 67626341195859)) (node (lf 3326231) (lf 1107975676206366756) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3375433) (lf 999534) (lf 1351813)) (node (lf 128104984289447) (lf 8043483061248158040088) (lf 128104984289447) (lf 128104984289447)) (node (lf 116561924366468) (lf 801729253753634828) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129453998121) (lf 7748308127873434304524) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593105864873598986) (lf 3424633) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879653521) (lf 8043600158137004769310) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378695822) (lf 945844442769276954) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1684415537923154006) (lf 891790798793261070) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963870386017198214) (lf 963857187447529502) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505322663) (lf 9297996782744185028662) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 13288874054) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754602934462) (lf 90170288537626) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 122606218043535) (lf 1135019264605519907) (lf 122606218043535) (lf 122606218043535)) (node (lf 12684992669) (lf 9371927887421373104206) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 801718802353078280) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 9076743931454231822374) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3440987) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416805) (lf 9372080980121890029592) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 738678859104550926) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 7305793435686459179020) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339638579237) (lf 9371864810638310735902) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 17248321572) (lf 14027432137) (lf 14027432137)) (node (lf 66528306077753) (lf 7748371183765775745046) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50029725442059) (lf 1080956277062393896) (lf 50029725442059) (lf 50029725442059)) (node (lf 8120639541) (lf 9372080996614564446262) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 17248698450) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 7231871364596804927524) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 1135024762163740707) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 9372081014206750490710) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 747687700647411720) (lf 16980353181) (lf 16980353181)) (node (lf 3375401) (lf 134152364916786) (lf 3375401) (lf 3375401)))) (node (node (node (lf 42333143965709) (lf 3342691) (lf 42333143965709) (lf 42333143965709)) (node (lf 61027123585063) (lf 9371702679952213475356) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769540) (lf 945833995731091470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856946281) (lf 6124994650483552600078) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295670937) (lf 837748699420712976) (lf 14295670937) (lf 14295670937)) (node (lf 12416622757) (lf 8855274917277769089064) (lf 12416622757) (lf 12416622757)) (node (lf 14631469267) (lf 1157540564095877158) (lf 14631469267) (lf 14631469267)) (node (lf 69827377979451) (lf 107762206408726) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119859250954395) (lf 1080959575597105187) (lf 119859250954395) (lf 119859250954395)) (node (lf 67624059232307) (lf 9150566947541339553850) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901705) (lf 1157552661676752978) (lf 8120901705) (lf 8120901705)) (node (lf 3457291) (lf 882795694300626980) (lf 3457291) (lf 3457291))) (node (node (lf 94569275629700) (lf 5829855753602429288464) (lf 94569275629700) (lf 94569275629700)) (node (lf 1564849) (lf 141296773742600) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 11945787400) (lf 14967038159) (lf 14967038159)) (node (lf 3195187) (lf 13154336836) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 14093860946) (lf 1106053)) (node (lf 57727112241189) (lf 7600959357463881646096) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926090784102505085681668) (lf 134151224066056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2105565) (lf 115456103563272) (lf 2105565) (lf 2105565))) (node (node (lf 7527046286980976582788) (lf 3539313) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 9371927859933582409756) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 1157552657650221078) (lf 1695823) (lf 1695823)) (node (lf 136905641074869) (lf 97866064740366) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100615985504407) (lf 1143997876692082712) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 9371864819434403758126) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 1157559256599134258) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089087) (lf 9076743922658138800150) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 954873077803057219) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074909) (lf 9371927886321861476428) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 1157560360539963508) (lf 121510733439131) (lf 121510733439131)) (node (lf 3473689) (lf 107763280150566) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 9003056058540317540434) (lf 11208351879)) (node (lf 828759099802173604) (lf 6715371531134182948888) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1468216364308684866) (lf 9396297740) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1621357445551554600) (lf 7748326142271943819276) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 783713206245908614) (lf 3539321) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466419) (lf 7600896314765679738910) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 1107974029354909722) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672215) (lf 9530359822) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10330573028833030774806) (lf 1080950779504255006) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9076653869361651925158) (lf 7896134305132256542774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 108862456561734) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056889) (lf 97866870046746) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104918) (lf 981897974504865827) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341815) (lf 9372081009808703979598) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 738672804676943880) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 7748515314347014651954) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061028098951421956) (lf 3375457) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11068532865974057410596) (lf 6862900449926877265948) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 57729259986953) (lf 1157516373229092878) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441600868396) (lf 9076680866765797359628) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 114908697059469) (lf 3506559) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716799950966136882) (lf 8043744273325080887326) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027399313) (lf 1157559255659610148) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554793) (lf 7231871356900223533078) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738740763) (lf 1144006672785104936) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 9298077849736501100602) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 2105452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 8560036937906308562980) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 1135026961187029027) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 9372081016405773746266) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 11006148616) (lf 8523604059) (lf 8523604059)) (node (lf 3506473) (lf 945853785531105330) (lf 3506473) (lf 3506473)))) (node (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328850567662002214) (lf 8043600157037493141532) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1044953874766045382) (lf 141296774529038) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 111225898279994892218925104) (lf 7231817309306648477710) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14295670917) (lf 927820693310562320) (lf 14295670917) (lf 14295670917)) (node (lf 134702859460773) (lf 9371864816135868874792) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610195) (lf 141298385141798) (lf 64327403610195) (lf 64327403610195)) (node (lf 1702429936701104186) (lf 882787998524538902) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10478164998020239958042) (lf 1144009971319988270) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11585104751533025091634) (lf 9298239979323086733370) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384969) (lf 1157559258746617938) (lf 14564384969) (lf 14564384969)) (node (lf 3326221) (lf 891802893555384356) (lf 3326221) (lf 3326221))) (node (node (lf 10846928735012546469922) (lf 8043465042451602014224) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1548465) (lf 91270269943816) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 13153894408) (lf 14966972575) (lf 14966972575)) (node (lf 3391797) (lf 115462009143366) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 2483101701) (lf 3260741) (lf 135255500439656) (lf 2483101701)) (node (lf 57727112224777) (lf 8043744265628499492880) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 10805526536) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 135247849947144) (lf 1777825) (lf 1777825))) (node (node (lf 25840603766799) (lf 3162487) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703057) (lf 6862945487022662680606) (lf 7583703057) (lf 7583703057)) (node (lf 12322920488879407095878) (lf 88520753365014) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 136355885252788) (lf 7305793436785970806798) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 118209782161559) (lf 1080949679992627228) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 9372080992216517935150) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804037) (lf 13154656324) (lf 14832804037) (lf 14832804037)) (node (lf 115457138711704186634747966) (lf 1044917585110171670) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550798350) (lf 1080973869248479299) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107741) (lf 9372062994310682837068) (lf 8389107741) (lf 8389107741)) (node (lf 999920078253867162) (lf 801717702841434120) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 891803993872318502) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13356032135) (lf 3195219) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432255142) (lf 8043618169236979400728) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 113812943986823) (lf 1044923633632083980) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789159081) (lf 8560027917512914272268) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354310790) (lf 3277179) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1378133375436873762) (lf 8855274911780210950174) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436448785) (lf 801730904430362660) (lf 5436448785) (lf 5436448785)) (node (lf 139654621749462) (lf 1044913186124136462) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 14563877015) (lf 1144001175226966046) (lf 14563877015) (lf 14563877015)) (node (lf 9076653868811560468630) (lf 8855401025763917086774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 1157559257941311558) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105593) (lf 108861986488346) (lf 2105593) (lf 2105593))) (node (node (lf 270367) (lf 1135020364117164099) (lf 270367) (lf 270367)) (node (lf 4228309039) (lf 8855419057754612645974) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 891795194289242120) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 891810590002561074) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1812045835) (lf 3490145) (lf 1812045835) (lf 1812045835)) (node (lf 12684992677) (lf 7895918118056491204636) (lf 12684992677) (lf 12684992677)) (node (lf 99135754527527676485861384) (lf 1157532865903755278) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574767) (lf 127552744914956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252850316) (lf 711647910458277904) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622771) (lf 9371927861033094037534) (lf 12416622771) (lf 12416622771)) (node (lf 50033618231379) (lf 882796797234806822) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641238745) (lf 747680008763654166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404369013426501148682) (lf 981879282806915107) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416622761) (lf 9298086856935755857978) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 16375513121) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 9076545771971115532324) (lf 3514795) (lf 3514795))) (node (node (lf 10773132748219717271556) (lf 1135039055815114787) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9371806279240076607646) (lf 9372081032898448162936) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054815) (lf 882796790993436680) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 9076897060438632464434) (lf 3457325) (lf 3457325)))) (node (node (node (lf 95117487743109) (lf 3211631) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524477583) (lf 8855274910680699322396) (lf 97318524477583) (lf 97318524477583)) (node (lf 59929625468997) (lf 141296774627342) (lf 59929625468997) (lf 59929625468997)) (node (lf 1153054011328954544) (lf 7231862345302922264590) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 116560313385092) (lf 981863889644052496) (lf 116560313385092) (lf 116560313385092)) (node (lf 1499191) (lf 9372062974519473537064) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 882803394304573490) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727732084845) (lf 891795196839772182) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14832345243) (lf 927841584031490102) (lf 14832345243) (lf 14832345243)) (node (lf 12685107355) (lf 9371873840927309676616) (lf 12685107355) (lf 12685107355)) (node (lf 16711885013) (lf 1157559260223012968) (lf 16711885013) (lf 16711885013)) (node (lf 3375377) (lf 115459727441956) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 8043483056850111528976) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515681) (lf 108862456250376) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 1098986069003108360) (lf 761945) (lf 761945)) (node (lf 3424567) (lf 134153707094086) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 4630814725) (lf 3211591) (lf 16509747308) (lf 4630814725)) (node (lf 89464347826477860678565896) (lf 5829873772398985314328) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 116561924391109) (lf 725164211797442572) (lf 116561924391109) (lf 116561924391109)) (node (lf 23757078562) (lf 78074720927756) (lf 23757078562) (lf 23757078562))) (node (node (lf 43433863667727) (lf 3277175) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 7379481342685233922078) (lf 16174686383) (lf 16174686383)) (node (lf 122059751022790) (lf 10335035418) (lf 122059751022790) (lf 122059751022790)) (node (lf 69827109511255) (lf 882783599538503694) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782145159) (lf 783713201077731358) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 9298086853637220974644) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 141300398391364) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310257855) (lf 1107967979624972310) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606218076311) (lf 1144024264971190339) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091067) (lf 9298122896727891165262) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 945832893064773640) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 11140972582) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133315338245) (lf 3342675) (lf 40133315338245) (lf 40133315338245)) (node (lf 1532077) (lf 9371864807339775852568) (lf 1532077) (lf 1532077)) (node (lf 963883583378350214) (lf 1157560353560641548) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 131957033337000) (lf 7231925394598193938444) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 44531361898509) (lf 3416479) (lf 44531361898509) (lf 44531361898509)) (node (lf 12215287987) (lf 7600959365160463040542) (lf 12215287987) (lf 12215287987)) (node (lf 14027448525) (lf 1157533966891794468) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371592886) (lf 6125057705276382412822) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 17044376608779) (lf 918826688060915747) (lf 17044376608779) (lf 17044376608779)) (node (lf 3825655833) (lf 9150666024534118629430) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 141300532723782) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195139) (lf 10335666202) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 1135023662652096579) (lf 1319071) (lf 1319071)) (node (lf 8523341871) (lf 9298239994716249522262) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1107967979624251400) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 115460666966066) (lf 3227943) (lf 3227943)))) (node (node (node (lf 24740152582155) (lf 3195235) (lf 24740152582155) (lf 24740152582155)) (node (lf 103915460010125) (lf 9297870667660967264284) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 10805690382) (lf 128107132035271) (lf 128107132035271)) (node (lf 1648386740367253550) (lf 135249326424076) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 12147990681) (lf 783705504496336912) (lf 12147990681) (lf 12147990681)) (node (lf 134702859460787) (lf 8855211866882985787432) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157846519874) (lf 11141390374) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445854497302812229816) (lf 801723204292198422) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073901723) (lf 819750794189783086) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 9150548933142830039098) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 17248993398) (lf 5973401625) (lf 5973401625)) (node (lf 3227913) (lf 97867541135396) (lf 3227913) (lf 3227913))) (node (node (lf 99517145063557) (lf 1135043453861691459) (lf 99517145063557) (lf 99517145063557)) (node (lf 499761) (lf 10805583994) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 1107976775717404680) (lf 14967070935) (lf 14967070935)) (node (lf 3440943) (lf 13154222148) (lf 3440943) (lf 3440943)))) (node (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015105872015) (lf 8043681221830785957916) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 1157522970835828758) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528305913909) (lf 738668411596603406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836387863) (lf 1116971880478695440) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680279) (lf 9371864818334892130348) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530437) (lf 11946696754) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658288700) (lf 127553416003606) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 1144014369366392867) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12550824091) (lf 9372026963314640552008) (lf 12550824091) (lf 12550824091)) (node (lf 16711884953) (lf 17247879276) (lf 16711884953) (lf 16711884953)) (node (lf 3490065) (lf 134151425392676) (lf 3490065) (lf 3490065))) (node (node (lf 819750800968704134) (lf 7895918111459421437968) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2105505) (lf 1056776) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 945864778902454280) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391803) (lf 9002956972751445442630) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286731) (lf 3440961) (lf 14093762642) (lf 286731)) (node (lf 1384489) (lf 7896026197850478526480) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 10805411848) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 16375513096) (lf 1826977) (lf 1826977))) (node (node (lf 918820095555379332) (lf 3457393) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719377) (lf 8855419025868775440412) (lf 3288719377) (lf 3288719377)) (node (lf 120960239378572) (lf 17248206870) (lf 120960239378572) (lf 120960239378572)) (node (lf 1675407238955171892) (lf 747675611656667150) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252047979033067543) (lf 981868287690563608) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 93694038668630720082395158) (lf 9372080991117006307372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 97867340283954) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609204125884) (lf 10067329046) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 34636696870927) (lf 1080966172666970147) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094124061) (lf 9371909871923351961676) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694811) (lf 141303753916526) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375385) (lf 90168141660196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1613957) (lf 3408201) (lf 135256305746036) (lf 1613957)) (node (lf 128105521160359) (lf 6198817661073102192664) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 891801246301208588) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 675616917167456268) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174686377) (lf 9371765731446508404766) (lf 16174686377) (lf 16174686377)) (node (lf 122059683840142) (lf 1157540563290570778) (lf 122059683840142) (lf 122059683840142)) (node (lf 1684415537923153974) (lf 115458251046926) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963870386419851398) (lf 981871586225446942) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322647) (lf 8855337975369133785142) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 17248600134) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105473) (lf 738675008666370074) (lf 2105473) (lf 2105473))) (node (node (lf 122608365592727) (lf 1144026463994478627) (lf 122608365592727) (lf 122608365592727)) (node (lf 16980091053) (lf 9298239990318203011150) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 882783596853706760) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 1107976775986495526) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 6346391615862070296604) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 1157515273717448718) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722466349) (lf 107761535320076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33538661834789) (lf 9298086841542593069086) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 945846092506480676) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 738672809643114518) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 1116985074618007587) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825541145) (lf 8043681238323460374586) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068439) (lf 15570108449) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293443) (lf 7305658340891777351716) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 1144031961552699427) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 9150666044325327929434) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 801730896981164040) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 135251876560946) (lf 3408169) (lf 3408169)))) (node (node (node (lf 42334217707533) (lf 3178857) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 8043555121041219354652) (lf 61026049777679) (lf 61026049777679)) (node (lf 972891882211819716) (lf 1157540562485264398) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856946257) (lf 82472901722126) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12147990661) (lf 900799095143686160) (lf 12147990661) (lf 12147990661)) (node (lf 134702591025317) (lf 9150422822457658785832) (lf 134702591025317) (lf 134702591025317)) (node (lf 14631485651) (lf 1157552658723962918) (lf 14631485651) (lf 14631485651)) (node (lf 68727731871803) (lf 8560172038198548529174) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119859250970779) (lf 1080959575597277230) (lf 119859250970779) (lf 119859250970779)) (node (lf 67624193450035) (lf 9298140900131284402234) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 141301337915474) (lf 5973286937) (lf 5973286937)) (node (lf 3195149) (lf 108862657576996) (lf 3195149) (lf 3195149))) (node (node (lf 98967322140804) (lf 6198790635077291409424) (lf 98967322140804) (lf 98967322140804)) (node (lf 1564833) (lf 141297310679048) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 1044932977064558600) (lf 17114587351) (lf 17114587351)) (node (lf 3277107) (lf 9076743947946906239044) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1097860) (lf 3547567) (lf 15570141288) (lf 1097860)) (node (lf 26940786663433) (lf 7896107262643771342864) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953832472922519257092) (lf 141303619682312) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1810593) (lf 1098993765584617480) (lf 1810593) (lf 1810593))) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 9298239962830412316700) (lf 7583703085) (lf 7583703085)) (node (lf 61028331806791) (lf 141297311383574) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664330421) (lf 7748434229762512535566) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171548823) (lf 774704900767768604) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957911) (lf 9371873826633658515502) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368581) (lf 1157560356110778418) (lf 14564368581) (lf 14564368581)) (node (lf 69827243729007) (lf 945838393307840534) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882882575) (lf 981894675969933347) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107765) (lf 9150666036628746534988) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 135250735743094) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 8560172046994641551398) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 115456103776338) (lf 13355835527)) (node (lf 8560118009301034123428) (lf 8043537104443686584344) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468220762355195970) (lf 17248124940) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1621361843598065704) (lf 6125057699778824273932) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927828394321764486) (lf 3187075) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 32439284441139) (lf 7822257243650597011486) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 747687700647411745) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 134149948997646) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107210760) (lf 1116979577060089886) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653869361651925142) (lf 9150512902146787754038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 141300532609094) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056881) (lf 7305793443383040573466) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104910) (lf 1080977167783411747) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 9298239993616737894484) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 747680004065902600) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 8560172053591711318066) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152083120300036) (lf 3408225) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11068532865974057410572) (lf 7379409283991684235292) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535120437257) (lf 801729253887852558) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639371844329504812) (lf 882782500966400012) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114910844559501) (lf 3539327) (lf 114910844559501) (lf 114910844559501)) (node (lf 11363716797751741530148) (lf 8855419026968287068190) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16174948497) (lf 90170759004196) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554777) (lf 91269531746326) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50031738707979) (lf 819749694678155308) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416639145) (lf 9371864826031473524794) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 901153) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 747687705345048612) (lf 3416479) (lf 3416479))) (node (node (lf 29139809902597) (lf 1144034160575987747) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819226783) (lf 9298276037806919712880) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 90167335747592) (lf 6376087583) (lf 6376087583)) (node (lf 3522857) (lf 945853785665323058) (lf 3522857) (lf 3522857)))) (node (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567662002190) (lf 9371765730346996776988) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1044953874766045380) (lf 1157559254183215118) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 140753663492304) (lf 84671925010446) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 98966516727940) (lf 954842291477438480) (lf 98966516727940) (lf 98966516727940)) (node (lf 16443220149) (lf 9371909852132142661672) (lf 16443220149) (lf 16443220149)) (node (lf 51132995625029) (lf 1157559255793827878) (lf 51132995625029) (lf 51132995625029)) (node (lf 1702428837122097210) (lf 108861718052886) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127663781805736280076) (lf 981883680853491747) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11585104751533025091610) (lf 9298276008120105762874) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885015) (lf 1157560358258262098) (lf 16711885015) (lf 16711885015)) (node (lf 3211535) (lf 9002902910864219226148) (lf 3211535) (lf 3211535))) (node (node (lf 1324083581899038754) (lf 5829873768000938803216) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1548449) (lf 97867339808776) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 945863679390810120) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 127556637229126) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 4630585349) (lf 3293509) (lf 15570255976) (lf 4630585349)) (node (lf 89462576903014139050622984) (lf 9298239956233342550032) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 112713432342661) (lf 725157614727577612) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105553) (lf 135247849963528) (lf 2105553) (lf 2105553))) (node (node (lf 43432789811215) (lf 3211639) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 8043537107742221467678) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 738678859909857306) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908508340) (lf 107761669537806) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 100615985488007) (lf 1134992876326117404) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642841255) (lf 9371765743541136310324) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443416773) (lf 13154394180) (lf 16443416773) (lf 16443416773)) (node (lf 115457138711704186634616894) (lf 82470754942998) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550765582) (lf 1117002666804314179) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107381) (lf 9372081008709192351820) (lf 12685107381) (lf 12685107381)) (node (lf 122060556427418) (lf 882782497342062600) (lf 122060556427418) (lf 122060556427418)) (node (lf 3277083) (lf 115459861659686) (lf 3277083) (lf 3277083)))) (node (node (node (lf 891803995751956615) (lf 3227987) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1044936280432255140) (lf 9297996766251510611992) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 118210990497927) (lf 141296640294924) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835670185) (lf 9002749775282748817420) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1187857) (lf 3309947) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 9150422816960100646942) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965257) (lf 1157522971775352868) (lf 7583965257) (lf 7583965257)) (node (lf 139654621749430) (lf 1107963581578461198) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 14564139161) (lf 783718698635870248) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 9298122883533751631926) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 1107994370789785670) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105585) (lf 115459056353306) (lf 2105585) (lf 2105585))) (node (node (lf 270365) (lf 1144027563506122787) (lf 270365) (lf 270365)) (node (lf 4228309023) (lf 9150566962934502342742) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 10066509832) (lf 16980353243) (lf 16980353243)) (node (lf 3326245) (lf 9002902918560800620594) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1812062219) (lf 3514795) (lf 1812062219) (lf 1812062219)) (node (lf 11611185293) (lf 8043492070646436053020) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614661) (lf 891801246435426318) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856700463) (lf 9396125708) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936845490254913678) (lf 756683906732064784) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 134702591025331) (lf 9298239963929923944478) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470404365078758056002) (lf 891803996489564198) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905641238713) (lf 97866601611286) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102815008792731) (lf 1080958476085461027) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 9371873833230728282170) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 17248977012) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 747687706284572708) (lf 3547567) (lf 3547567))) (node (node (lf 10773132750418740527108) (lf 1135039055815114819) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516157) (lf 141302814277665) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 11140382728) (lf 8523604047) (lf 8523604047)) (node (lf 3506477) (lf 108864805060676) (lf 3506477) (lf 3506477)))) (node (node (node (lf 95118293082253) (lf 3244399) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 9150422815860589019164) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 738678859641421846) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 7305649321597894688782) (lf 2007157) (lf 2007157))) (node (node (lf 116560313417860) (lf 981863889644314640) (lf 116560313417860) (lf 116560313417860)) (node (lf 31339772796967) (lf 9372080988917983051816) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200349672429731908) (lf 891810593559330866) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727329366109) (lf 9002902903167637831702) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186381) (lf 981884780365135907) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325107) (lf 8855419050058031251528) (lf 12819325107) (lf 12819325107)) (node (lf 14564368537) (lf 1157560359734657128) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 127554355527716) (lf 3408145) (lf 3408145))) (node (node (lf 96218610196615) (lf 6198817656675055681552) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105529) (lf 141300532297736) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 1107993268392067080) (lf 761937) (lf 761937)) (node (lf 3473719) (lf 135253218738246) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1155205) (lf 3260743) (lf 999532) (lf 1155205)) (node (lf 97318121824421) (lf 6198808653873847435288) (lf 97318121824421) (lf 97318121824421)) (node (lf 954875284611965060) (lf 738678858970333196) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1908841) (lf 7748272099076415275020) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879765196810) (lf 3309943) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11879686313) (lf 6862999530218191224862) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378695822) (lf 10805788698) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827109511223) (lf 9076680867865308987406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 819742003801809030) (lf 837756396606275614) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 135801968418983) (lf 9372026952319524274228) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587159) (lf 1157559257807093828) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754603131102) (lf 9076897045045469675542) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 105014032031887) (lf 927853678659469347) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685058221) (lf 9371909873022863589454) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 1107962482066030600) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 134151559610406) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666164741) (lf 3391829) (lf 22541666164741) (lf 22541666164741)) (node (lf 1532079) (lf 9298239960631389061144) (lf 1532079) (lf 1532079)) (node (lf 113263121064070) (lf 88520082276364) (lf 113263121064070) (lf 113263121064070)) (node (lf 136355079848104) (lf 97865930522636) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 26939175854089) (lf 3473789) (lf 26939175854089) (lf 26939175854089)) (node (lf 12483723443) (lf 7896107270340352737310) (lf 12483723443) (lf 12483723443)) (node (lf 14027448521) (lf 11006148641) (lf 14027448521) (lf 14027448521)) (node (lf 139654554370230) (lf 7231862349700968775702) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 32437673631771) (lf 927833887450095656) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639543) (lf 9298239977124063477814) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 14093533217) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 134150754304026) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 1144030862041055299) (lf 1319069) (lf 1319069)) (node (lf 8523341855) (lf 9372026971011221946454) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 747682203089190920) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 127555295051826) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42332338626571) (lf 3228003) (lf 42332338626571) (lf 42332338626571)) (node (lf 846773498580074636) (lf 9371657643955939688476) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128107668906183) (lf 9530515470) (lf 128107668906183) (lf 128107668906183)) (node (lf 1648379043718479918) (lf 9396240396) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14295474329) (lf 810727101253836816) (lf 14295474329) (lf 14295474329)) (node (lf 12148170917) (lf 9371765736944066543656) (lf 12148170917) (lf 12148170917)) (node (lf 120410953392339) (lf 11141128230) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302006923448) (lf 9002812831175090257942) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102265185861787) (lf 927837185984806947) (lf 102265185861787) (lf 102265185861787)) (node (lf 16711622809) (lf 9298122885732774887482) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 1319034) (lf 5973385289) (lf 5973385289)) (node (lf 3293449) (lf 7305793448880598712356) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499013) (lf 1144052852273938467) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788214909369626001440) (lf 88520081375240) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 91267652698120) (lf 14967070927) (lf 14967070927)) (node (lf 3457327) (lf 13154238532) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112710479093893) (lf 3342703) (lf 112710479093893) (lf 112710479093893)) (node (lf 855780697969049742) (lf 9371846795140289593372) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793800333) (lf 882787994900373526) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 9002749776382260445198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 1134986279256612880) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 9298140892434703007788) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368595) (lf 11946434610) (lf 14564368595) (lf 14564368595)) (node (lf 114852675792889672121417788) (lf 10067214358) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302559) (lf 1144014369366499382) (lf 1302559) (lf 1302559)) (node (lf 855787295844221082) (lf 9372062992111659581512) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9150562459341049888920) (lf 141303619682412) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3211543) (lf 135250937036836) (lf 3211543) (lf 3211543))) (node (node (lf 100067236446375) (lf 8043492064049366286352) (lf 100067236446375) (lf 100067236446375)) (node (lf 9445588753034933305504) (lf 2105352) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 14093533192) (lf 1827037) (lf 1827037)) (node (lf 3506491) (lf 108859034009670) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548875) (lf 3473729) (lf 134154512400466) (lf 548875)) (node (lf 26940786663461) (lf 9371765723749927010320) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 17247862792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 16509747208) (lf 1810649) (lf 1810649))) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703087) (lf 9150566931048665137180) (lf 7583703087) (lf 7583703087)) (node (lf 120960037978252) (lf 945838393777602582) (lf 120960037978252) (lf 120960037978252)) (node (lf 139104933028053) (lf 7231925395697705566222) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252047979033116695) (lf 1134990677303123992) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 93696104730989123407855654) (lf 9371765740242601426990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916741) (lf 97863917256737) (lf 14295916741) (lf 14295916741)) (node (lf 140754468700348) (lf 945838392368316438) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 52228882915343) (lf 918844280247222307) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107771) (lf 8855419052257054507084) (lf 8389107771) (lf 8389107771)) (node (lf 12765570287955625000986) (lf 10805526638) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3408153) (lf 7231925408891845099558) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 16375562356) (lf 13221798021)) (node (lf 128104984289445) (lf 6862900447727854010392) (lf 128104984289445) (lf 128104984289445)) (node (lf 47834058006599) (lf 9395511308) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068098120) (lf 7231817308207136849932) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 96216999387271) (lf 3473785) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686353) (lf 7379535385880762466334) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 1157552657918656538) (lf 1712209) (lf 1712209)) (node (lf 1684412239320891446) (lf 127552879132686) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1253401) (lf 981871586225709086) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 9371846809433940754486) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 1157540566243360838) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056895) (lf 9076536759274302636058) (lf 1056895) (lf 1056895))) (node (node (lf 7010483411371519295630) (lf 1144026463994478659) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091037) (lf 9372026966613175435342) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 9529573384) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 7305793456577180106802) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926016521) (lf 3539291) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723149) (lf 6641539521041959993372) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729259987013) (lf 747686058359308302) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 7748515293456293724172) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849055752) (lf 3408255) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64324987412517) (lf 9371873817837565493278) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 1157552658589745188) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445145505848) (lf 9076536757075279380502) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 32437673615371) (lf 1116985074618228776) (lf 32437673615371) (lf 32437673615371)) (node (lf 8120639529) (lf 8855337977568157040698) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 17248878696) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 91270471270436) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 1080983764853276707) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 9298239996915272777818) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 882795691481792520) (lf 6376087639) (lf 6376087639)) (node (lf 3424553) (lf 11946377266) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 61027123585039) (lf 8043591149838238384156) (lf 61027123585039) (lf 61027123585039)) (node (lf 1044949476249747652) (lf 1157552657113350158) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 111225898279995991998988336) (lf 675618016679084046) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14295474309) (lf 918813493921341456) (lf 14295474309) (lf 14295474309)) (node (lf 16443187381) (lf 8043681228427855724584) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 141298385125414) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 882787997585014806) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 1135002771931029550) (lf 1286173) (lf 1286173)) (node (lf 67623924949019) (lf 9371927876426256826426) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 115459526344786) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 7748524313849688014884) (lf 3244301) (lf 3244301))) (node (node (lf 98967590576260) (lf 6715299469142098378768) (lf 98967590576260) (lf 98967590576260)) (node (lf 2105535) (lf 88521021014024) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 97863917256712) (lf 14967038111) (lf 14967038111)) (node (lf 3309875) (lf 945863682075279428) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 15570157672) (lf 1089541)) (node (lf 31338833174537) (lf 9371864802941729341456) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953868501719538221060) (lf 135250735710216) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1777873) (lf 127550731649032) (lf 1777873) (lf 1777873))) (node (node (lf 25839664226315) (lf 3277173) (lf 25839664226315) (lf 25839664226315)) (node (lf 3288670225) (lf 9372026939125384740892) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330887) (lf 1157559254720086038) (lf 61029271330887) (lf 61029271330887)) (node (lf 138555110105300) (lf 8560090969007209201678) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 100615582834823) (lf 918820090991108124) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669491) (lf 9371909855430677545006) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443449557) (lf 891820489163980868) (lf 16443449557) (lf 16443449557)) (node (lf 69827243728959) (lf 1044917584304865302) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 52231030431767) (lf 981894675969933379) (lf 52231030431767) (lf 52231030431767)) (node (lf 4094009373) (lf 9298239989218691383372) (lf 4094009373) (lf 4094009373)) (node (lf 122060556427474) (lf 675616911396012040) (lf 122060556427474) (lf 122060556427474)) (node (lf 3522841) (lf 9076680881059448520742) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 9076897078030818508882) (lf 11208417415)) (node (lf 1044931881915957412) (lf 9371702677753190219800) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1468220762757849154) (lf 945844441829752844) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 136905372803273) (lf 7231862344203410636812) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837190414786694) (lf 3219847) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1378131176279400482) (lf 7896044219945569435678) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436448841) (lf 747687708901818404) (lf 5436448841) (lf 5436448841)) (node (lf 136905775308983) (lf 135249460641806) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10330573028833030774792) (lf 1134993975838007326) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9076626847213796245654) (lf 9371873831031705026614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 108862456578118) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105599) (lf 107762474844186) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843072142) (lf 1080977167783411779) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 9372026969911710318676) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 801723200399654920) (lf 8389369885) (lf 8389369885)) (node (lf 3227941) (lf 9076680887656518287410) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083657170948) (lf 3440993) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879686309) (lf 7526983236581629083676) (lf 11879686309) (lf 11879686309)) (node (lf 57729259970569) (lf 1157522970298957838) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441399271468) (lf 108861046964236) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 792721505079378060) (lf 702640709056036880) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11363716799950966136868) (lf 9150566932148176764958) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8855378520966094717072) (lf 801732003941990438) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905775456473) (lf 7748380190965030502422) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404369013426501156891) (lf 918828887084204067) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416639129) (lf 8043708259921224646714) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 1319022) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 747687705479266340) (lf 3449251) (lf 3449251))) (node (node (lf 88253503491431971867082756) (lf 1117024657037197347) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 9372063014101892137072) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 1107975676205760520) (lf 6376054863) (lf 6376054863)) (node (lf 3375405) (lf 945853786470629426) (lf 3375405) (lf 3375405)))) (node (node (node (lf 81000834017453136196747268) (lf 3178861) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702695) (lf 7379535384781250838556) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 1157560353694859278) (lf 1679437) (lf 1679437)) (node (lf 140753663492272) (lf 7748326143371455447054) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 116558702772356) (lf 963849490866135056) (lf 116558702772356) (lf 116558702772356)) (node (lf 16443154597) (lf 9298239969427482083368) (lf 16443154597) (lf 16443154597)) (node (lf 64327672045651) (lf 1157560355305472038) (lf 64327672045651) (lf 64327672045651)) (node (lf 1702429936633724986) (lf 7748524306153106620438) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10478164998020239958028) (lf 1080962874132160564) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107379) (lf 9372080998813587701818) (lf 12685107379) (lf 12685107379)) (node (lf 14564384921) (lf 141302814310504) (lf 14564384921) (lf 14564384921)) (node (lf 3244303) (lf 9076689887159191650340) (lf 3244303) (lf 3244303))) (node (node (lf 1324087979945549858) (lf 6198808649475800924176) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 2105533) (lf 107762944606216) (lf 2105533) (lf 2105533)) (node (lf 9371950412022486253726) (lf 1044942872669356040) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3359031) (lf 13288439878) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 2483134469) (lf 3342661) (lf 901228) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 9372026932528314974224) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 117111478853765) (lf 1157503178955145228) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712289) (lf 6051171644292049518604) (lf 1712289) (lf 1712289))) (node (node (lf 43433863553039) (lf 3228023) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 6862963501421172195358) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 747686059164614682) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135043461982617780) (lf 7748515294555805351950) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118208171532423) (lf 774706001822973982) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642841239) (lf 8043618184630142189620) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 17248583748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 115457138711704186097745982) (lf 1107967979624955926) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 87421577519247) (lf 1135017065582231587) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107373) (lf 8043744299713359953998) (lf 12685107373) (lf 12685107373)) (node (lf 120960977617050) (lf 891789696731021320) (lf 120960977617050) (lf 120960977617050)) (node (lf 3293467) (lf 127554489745446) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550791341) (lf 9371846792941266337816) (lf 12550791341) (lf 12550791341)) (node (lf 118211393151111) (lf 141296640311308) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355549880520) (lf 91268860657676) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 9346855575561) (lf 3342715) (lf 9346855575561) (lf 9346855575561)) (node (lf 102266796671155) (lf 9297996769550045495326) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436416017) (lf 882795697723179044) (lf 5436416017) (lf 5436416017)) (node (lf 1144050661371592886) (lf 7305604289999667413014) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 972878685320454294) (lf 819747495654899752) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 3825655861) (lf 9371909859828724056118) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 1157560357452955718) (lf 135804653068499) (lf 135804653068499)) (node (lf 3162371) (lf 127553684439066) (lf 3162371) (lf 3162371))) (node (node (lf 270361) (lf 1144027563506122819) (lf 270361) (lf 270361)) (node (lf 8523341879) (lf 9298140915524447191126) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 945838390622994440) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 9076689894855773044786) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1197971795471335435) (lf 3539297) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 12684992653) (lf 8855148809891132719132) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125765) (lf 1157533965415399438) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438094895) (lf 9396142092) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 936845490254913676) (lf 774698303698001936) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 103915996995749) (lf 9372026940224896368670) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522263958689046594) (lf 1157533967026012198) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445854497302812360920) (lf 7748434234160559046678) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120407194837147) (lf 1135001672419213347) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 8043735281518988918842) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 16509747233) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 7231925407792333471780) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 1144046255204073507) (lf 99517413531813) (lf 99517413531813)) (node (lf 516153) (lf 17247862817) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 945847186716147720) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 115461874925636) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112710479126669) (lf 3260783) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 12249052440094493409292) (lf 1157516373765963798) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727597867093) (lf 90169483231246) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 1080943082922598416) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 9371765739143089799212) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308438262711230546) (lf 1157533967831318578) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329366077) (lf 891795197779296278) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684861581) (lf 1080963973643788342) (lf 12684861581) (lf 12684861581)) (node (lf 105015911276699) (lf 9150666034429723279432) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 127554154348648) (lf 16711885001) (lf 16711885001)) (node (lf 3440913) (lf 11006738468) (lf 3440913) (lf 3440913))) (node (node (lf 100616656707719) (lf 6862900443329807499280) (lf 100616656707719) (lf 100616656707719)) (node (lf 1450145) (lf 270344) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 107760327360520) (lf 1056857) (lf 1056857)) (node (lf 3522871) (lf 13288554566) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 11074117765) (lf 3293511) (lf 16375513198) (lf 11074117765)) (node (lf 101716168335525) (lf 6862891440528599253016) (lf 101716168335525) (lf 101716168335525)) (node (lf 112163609419908) (lf 1157515273583230988) (lf 112163609419908) (lf 112163609419908)) (node (lf 66528037642313) (lf 7305586270103599759372) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961593097067841052682) (lf 3342711) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11879686289) (lf 8043591150937750011934) (lf 11879686289) (lf 11879686289)) (node (lf 114363102445710) (lf 10335821850) (lf 114363102445710) (lf 114363102445710)) (node (lf 66528440148023) (lf 108861181181966) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963857191877664902) (lf 927828389891694622) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 135801968418967) (lf 9372080995515052818484) (lf 135801968418967) (lf 135801968418967)) (node (lf 52232641470535) (lf 1157560357318737988) (lf 52232641470535) (lf 52232641470535)) (node (lf 140754603131070) (lf 6125057707475405668378) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 122606218076303) (lf 981896874993221667) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685058205) (lf 8855419053356566134862) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 76974001324040) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 135251071254566) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852209157) (lf 3424597) (lf 40133852209157) (lf 40133852209157)) (node (lf 12483674284) (lf 9372026936926361485336) (lf 12483674284) (lf 12483674284)) (node (lf 117661167575174) (lf 1157507577135939598) (lf 117661167575174) (lf 117661167575174)) (node (lf 1117024664621220008) (lf 7748434228663000907788) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 44531361898505) (lf 3506557) (lf 44531361898505) (lf 44531361898505)) (node (lf 12483739827) (lf 8043681222930297585694) (lf 12483739827) (lf 12483739827)) (node (lf 16174948559) (lf 11007172644) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 7305649325995941199894) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 981877083783626787) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825639465) (lf 9372026953419035902006) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 14094180434) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227907) (lf 135250265948186) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 981902372551442467) (lf 1319065) (lf 1319065)) (node (lf 12819325111) (lf 9298276023513268551766) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 882790193923571720) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 11946262578) (lf 3309863) (lf 3309863)))) (node (node (node (lf 15944059559941) (lf 3260771) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 17248141326) (lf 128107132035269) (lf 128107132035269)) (node (lf 1648386740299874350) (lf 945832894944395276) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 12147957893) (lf 819734300642795536) (lf 12147957893) (lf 12147957893)) (node (lf 134702322573477) (lf 7379535391378320605224) (lf 134702322573477) (lf 134702322573477)) (node (lf 119861130461395) (lf 17248337958) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854496202495295672) (lf 801723205231722518) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119857371906203) (lf 963865983540641827) (lf 119857371906203) (lf 119857371906203)) (node (lf 1531963) (lf 9371909862027747311674) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1056890) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 107763145932836) (lf 3326217) (lf 3326217))) (node (node (lf 810742502202318980) (lf 1144052852273938499) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564861) (lf 141296639508488) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 882803388063301640) (lf 17114587355) (lf 17114587355)) (node (lf 3506479) (lf 134153572876356) (lf 3506479) (lf 3506479)))) (node (node (node (lf 112711552835717) (lf 3375473) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 8043699236229295472668) (lf 1450033) (lf 1450033)) (node (lf 120960239378628) (lf 882787998994300950) (lf 120960239378628) (lf 120960239378628)) (node (lf 1675407239156768852) (lf 9076536752677232869390) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47832447049751) (lf 1143993478645309456) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 9150666019036560490540) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785989) (lf 17248436274) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792886373586534460) (lf 10067230742) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 17044242358287) (lf 963872580610506787) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 9372081006510169096264) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 141303753916524) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 11006853156) (lf 3277079) (lf 3277079))) (node (node (lf 95668787273862) (lf 6715371526736136437776) (lf 95668787273862) (lf 95668787273862)) (node (lf 565315) (lf 115459526115336) (lf 565315) (lf 565315)) (node (lf 1827033) (lf 15570108424) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 9076897071433748742214) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe41fa86770cf22cc458a8413226203a4244801d001a00b401980d52292020a8c0c72f0e662d0439a8b3f0e622d0c30a86110c160fd4321918115ee45bc5039185091211b4232805900fe020430e8a6d2312061c33c8b1521ca45228c4c72f0e662d042ac8b37086a00320c3c7310e5e2d0c1c985af0e6a2cfc25c829303721ccc5a0872507f6061a8c3c7310e5e2d0c1c985af0e6a2cfc25c829303721ccc5a0872507f619dc2af81878d922284451874d0e9e1e6c3bb884f02da030c2fd8139030e023489f8aa4a30b1cbc3988b4323021ccc5a08725080a104c59886770abe169c8c2861d0d9222843a6883d09f14616398872f1686104c5988733168219dc39a8b3f0c862bdc1fc83f5046a075c34b8d732307198c6c1517d818e1ddc3a78789025d063e07b87310e5e2d0c392860307f60f9c2d783930bf605b41ee818f027206ac55251798e5e1cd459f8731168618543058c070c86190457b8b2922fa45e4244805900f202045038a6d03720a4c2d7839322ea1dd43a6879b02dd46063978735167e1cc45a1864315ee1ccc5a0861107ea0d1c1a4834315ba28c458a914921b2037c8bfc02f001945f6397873316822cc43988b430cee1a3c606517580b201e450381b922e945ee8278818a2f31cbc39a8b3f0e622d0c2098b2922ef190460351758972031a8b9c293097219aa37fc3930b5e1b2437f88a122e322ec45c516f8c2a0fec1fc807901ad13de33b855f0b4e1b2427b9113114145b63d9916b909220523c7c7550f1d45a60eb822ca2cf1ccc398916585de1a428b1c5150d1d45862d7816ea2bf186c407915d915a21628adc3ef07ce0df28acc4db106f002441b88790e85455e0cb815ea2ab1854308802108d9454e02687b70eaf22b43ab50a9a10207c23e0c7c1215210b28a8c2fd20e1453e29e8440a29b00c4220514b8e5e17a430c5149853a075c11551478ab21cac19e83b30d3e0f743639145a2322012898c4c32261450e88b816ea2830a740f3513f87ce180c0d6513d8bba128289dc5ff094144e62fd87151186212a89bc7eb059d44d60f9827ca26706f41cc83bf07f944c62098464a257177489591208ce71cd42648672a25f180c30283fca25b1cd4339512b8b6216cc211512990060f72893c6630cb9448625e91210c312c2623f8084957718442ff872295372aec04b809515352aee55d80931611443e88783dca24b07d413e512383ae08d2890c4570939447e219800ca23b0a5c11f511b8eaa215a88cc74f1145445e2fd879b11762132873d0e702d11f4645d87d0a22b06f42e0808102f5444e45d883c90a71d4c42985faa22310cc01a510f9002230e46288c28efb22bc3be510587ba4414164510d91761faa885c233006611aa884c2cf220f0f74882c7eb1176200a881c3bf078244060198202a1ff054c41a879391321e4a87ec03308c943ee0eb825ca1f318d436f4c1f983e30741fe50f7837e436430883fca1eb05bc167879d21e722943f650f18e6216fc38350ef83ae43b61ce82f0a1d70e7414e83fc834f06ec0d350e98ae2130c209846ca1cf1e841ee875310111c262df8708a1cb00cc00650e385c6438610f81e4a1bf15d486c50dd85ba03b286dc1bf0af204da86cc1bf026d435e0dd83c3034d435601a800ca13b42743dc48b58dda1e5c42488b4a1a70e4c86650d18f761dbe44c876e8ff314ec2724719918a1fe22eac7270baa1c62867c7270e31433639485af07ba05bc40190cb91761e6a864c50709c5431e41a90c5913222c2861c4590871430612a8082905b21fc462882c907320e43428747112121be456886ea17f1ce44378648a17b0bbc0f350bba10207b285cc85b0c3542de3de877f90f21dfa85ac7350e621cbc5d5865317492b962c290a295c70fe41f780270042097256fc7350e662b9456f861f15c542ce424881e8e7f1cfc00450b1a0c21eda857c50709c142b600487458e8e1d123a5c74b0f8142ae3e0842f21531d2c41050a1880642823c8c17f02a6028c3c8876d915e1db2853c53d00620492838c1c520e207c2852c81f10921efa851c4030a46428621784db213f206c84ec8af1065426e02990998822425e40787390e6f1cdc004509584aa079a849c01b03a9419e0e290668f6b1d2c3da44d988061362848d04f1061411e004904703a9423e10281e2a0f7071483d508d909220e2845c0651869217e42f861aa113186c26c885f90be421e43c8836a10b008c0f3508388b218da840c61b0f7222bc42d507f8806136c159907d907221243f3507b84ca07c283cc20b03dd41de0e282ff20af186c82b82b2a0eb008400650738e661cbc1fa83e70d661ad429f8328a0e31ee439e87e3056541be01180f4a0db008c006506ba0721f8a157c2af0fc61cf43dc81eea0d30bf4648506785fe0aca832c85f0c35418e3f09061915a1eaa82fd05d20ae186a82ec2c70561416e012850701e9416639987310a121a3a82bc85f0fcb21e43f250558d3e2ea2829c7330e620b7c3485051805a0032827c8ad101d4136399872f0a761aca588c7350e6219143238b10a09700a4006504985c21a42823c7ab115a1cda822c61b085e410e42d9041915e206a3a0c741207f217430d503d8a7a139281dc89910b940e645787b8a06f10046925035838a07c2819c1c7055d135620184d4a06312d414886230cd1) (ReplayFast.packedGroup 6 0x2e5439a8b91030a075c57d864305de35f20c2c7350e5e2e4425c82930372022c02c81c90e662e4c3988b950e4a2c641c683430e7a28ec16787eb0fda1d343a7877510061e7406183dd030a45845404185811a1ccc398872f07f605c406e913f0d2e2b0c0c28ca88e7b1ccc3978b930ace0d0c3988b95071a1cd45c884b9052606e4045805903921c9430183fb07ce0b3c3f5874d0eea1e1c40180c302560f7404680f7031606bc561408b8e661cbc5c9873517221cf43108aeb011629b40ec87330e5e2e4c39a8b910c3e2dc430e86150c2211b42118515230635f256ec6150c220fe41fa910a94db022c397873517221cc45ca8afb0c8635f4440c2ef2109022e397873317261cd45c8873d0c422bac5188a0f0e622e5433c867716322e040eb81db15f6022c4404a318c2a0fec1fc80d68e7b1ccc3978b930e622e5439a8b910e7a2c6456e8a3103ae29b457d8a810c8635f40748677170128c65188af78e661cd431c4add8e5e1cf41778b1894db1cbc39e8b190e622e5439a8b910c2a0fec1fc81d703b62bec06b808b141d216639a8733044218e239ec7330e620b04348872f134a269c39e861a901f0bfc096473d90b61cf440d87b910b21ce440787330e5e2e4c3988b950cf22f6461c838d146226944d38735172218541fd83f90c7218dc10282210886035c6068ced141e00440f681ef052610348a38d1d085a11646994a318e5e1cc45ca8d6f22ce35cc3798d78940f216430d48a7a2da0742440c0e9150120a63a88884904f00ac06a47cd8ace1bfa045c1670482190c030808b186911e65fa8bf1088e300a0f5c887104d063e00f800c830f009c11a412d8e6a1ccc398872f0e4a2d0c59f8b4103d62c9c25a85630c3e061c51881b7069204b457b828d0c8619ac441874f0f1204bc0c780590e5e061c51881eb164e18541fd83f9008a035c503418f8e5e1cd459f81eb164e12d43998b410c3e1cc45a1812d15ee190c392828d0cd622143a88851100e220c3a7878911021d343cd8b2f1afa19e458a818714620d240db84790ac603a4095818f14d904b63978187146211e439a8b3f0e662d040f58b270c3e1cc45a1861507f60fe41fa83ef114e19e458a812d165219046b7882904ba03ac07487cd001a021402480d515ba00ac8a448298e6a1ccc0eb863e8f9b1cbc39a8b3f0e6245dc5a1412d8e5e1ccc5a0818714620d240db81eb164e158c39a8b3f096a2cc43e68059010201e45368a07052645d43ba87770ef21d343a787510f361e244038851031e04b23e6cb310e5e1ccc5a087311686229c33c8b15030e28c41a48735167e07ac593861f0ac612d430a860b07f20fbc244825d080a07240eb845315ba20a4148821b0eaa1f32453c72f0e662d040c38a3106922cbc39a8b3f03d62c9c30f8563096a1cc45a187250c2a182c6be86c90c82229c5948751104e2cc42298d1b080a1222598c72f030e28c40f58b27008a45bc503418788f21cbc39a8b3f0e662d040f58b270c3e158c3988b430e4a0fe41f78d7b1662038c06e8b1514da0e341a186c9030e228412e874d039244da598c4790e5e1ccc5a0873116622d0a6bdcb2f08f21cbc39a8b3f0e662d043988b4315ee190c6be8b318cf22cc2597c7350e6607ac31b8b2e9a3701643978735167e1ccc5a081eb164e187c2b184b50e4a0d2436488a30e9e061c0db877714da01d45038293018d061e02c872f0e6a2cfc3998b4103d62c9c30f85630e622d0c39286ff030e1904503807916512cbe33a84790e5e1cd459f8733168207ac593861f0ac61cc45a186150c1635bc321864115ee2ca4597848900b201e40408a0714da061c1a4834314622cc60718b14965f145423cc1eb08f22c1e012842088f31cc43978b430e662d0459886770e6a2cfc0f58b270c3e1854308860b07ea11e4594848900b246246be864315ee01e403f8081140e29b48c3834706920d0c56e8a31162a003486c802f229111e632084071a3507ae397873316821cd459f8731168607ac594864108f22cc433b868f1af92a96012842288f31cbc39a8b3f03d62ca42588731168619042d5873316821c9430a8611154a10148bc846b0c3a462c5838a07052619ac440874d105611e40318a6d01d2145458a86791af92c1e3978735167e1cc45a181eb1652190430a83fb07f2035405380a9160e2cbc32a8d7aa3172a9420b800ca2f32a9420b9178954b1cbc39a8b3f0e622d0c0f58b290c82185430883fb07f21194552918b01ae30d45038063001a039c536518b803a184430a846522f30034552c72f0e6a2cfc3988b4303d62ca4320860307f60fe41fa83ef07ce00b40188435035e43dc6468b37154a03ec51841eb8e6a1ccc30a861103d645e420991818c7211b28bcc72f0e6a2cfc3998b4103d62b74310834722f21cc45a187250c2a184430583f5166219dc2af85a70d9222843a6883d2302190c57b916f140e010c51890d909f21014244846500fe4616018800ca3031cc43978b430e662d045988677231235f20f5d181230a35f430a860b2312104c0f58488a3131ccc398868e83d74604102846f22f2110c397897d0c22139c20991311a360054205880f10221ce439e87b70eb207ac4bdc01d001907ae8bc84430e5e25ec0168033086601346348ce7165e025c0f551858e5e1ccc5a0873116861854308860b07f6)) (q (ReplayFast.packedGroup 6 0x28ee3128af0946f113c5744a2f8c422ba2507c7330e62037406d8696934b011c60144798e621cbc30a86110c060fec1fc83f507ce11e40168033006203540d790d914322b6452188850e8e444421a8bab1786025407d8c3e910b1cc4397873317a61cd45e886150c2211b45bf861f008a300a23cc7310e5e1ccc5e9873517a2185430884650e8e11e45bf47398a961aca053c739014d209e39987310e5e2f4c34f8bc28e731ccc398869101d21a3a37fc6451609029e37f84b50e661cc48b2800b0116029c04287ea814f1cc4397873317a61cd45e886150c220fec1fc873901aa2bd401680a7015218842328b13175618fc32a8d708fd71cc4397873517a218541fd83f907de035c12e8a19160a01943228c348dff462437f87ea830b1cd439781848fd71ccc39886908f9b0fe41fa83ef07ce00bc87b46ff8a1212d433a808b0e661cbc308860307f20fd41f382ef05c2038c37f8033005e152c359832d025a1f3433582348f9b184430a84650e6a1ccc39787250c7e205432087eb067a11e45748a7d0f9a28da23cc61f08f234642248d288fd71cd439986110c2a119431f872f16fa2904579804908f11bfe39a87330c2a18441fc83f5045646041fa83f904561cd4399872f0c7e205432086ff16fa290457986230fd51bfe1fa83f90456205439a87330c7e1cbc39286ff15d229f451b83470f9b18843e646ff87ea0fe4115872f0e4a158c30f8cc719ca300c1048a63145e0d2437f48158e6a1ccc31f872f179e28fc5788b7b0c4a1fae0248c02831b34348348cee830b19043238b0281171cd4399808b030a2c9c0c684b5001a18e430a861107f20fd43a390fd04551d1e39a87330c6d19ae39a87330c2a18442328636896b1454552418d964e003433587350e5e2e443988b95031a190c57d8b310fd601d450784b9052606e40b884b5055601640c2861d0e662e4c392860307f60f9c3a38b810abe19dc37c86c919522c6445188a901b61d3c3a98a3b0eee1e3409580c301ee05fc0d58ac28fd72c9c045872f0e6a2e443988b95001a2cc402c873317261c9430a83fb07f22a0404281b50b5e0e4c0b7879b0e721d3457588030522035405380a516162b0c1dc834707b91d1e0c2861d0e661cbc5c98731172a1c9406e80e914762c642b386f88e7318541fd83f907ea209c11546f98cf20e3416586c90fd622ec450466b8e661cbc5c9861107ea0d2419e8a3b025a043c86c44b58e6a1cbc5c88731172a063432181850c3a022c4d289a70e662e4c39283f507de0bc458c86790686332c3358205096a134427b8b810a0e347400d88a7082112d633587330e5e2e4c3988b9501160fd41f782f1163219e45ec8343071a2cc402c8b27030a187439286110c16180c6b584b5170a156436488a10e9a1e6c37c85171702169c269816f17162a040b885928df31ccc39783f907ea107c22c8d330456148c2928d8b191e0c9c35b44b58cd6022c1fa8b27030a184430183f90a3212d420f84590a9645fc11544b58e661cbc5c98731172a022c1fa83ef05e22c6433c8d6b0cd608145ec8ccb06860e3439a8b91031a190c0c2861d134a269c39286110c16347428b801b170207442af85a70f561ecc36487390e8e22844518831102a1d343a784db081a22e442784b50df6160c2fd466b95ee06120c6c18d164e00320c6c66b005e00ac0c6466b980e022c664872f07f20fd4597418d830a187439a872f172218541fc83fb01aa283c1498725097219ac442875110a2201c441874f114631a45eb873317261cc45ca860307ea0fbc1f38c8d21ee06bc51d8ac30ace0d240c6818b0d9217ec37c83dc96632c9c04587350e5e2e443988b9507de0fe412e8afb0c8628c4507800d186a33241fa8c07016e31a40158b2f8456339c1048aea96530bf40964b2781161cbc3988b950e6a2e441fc83ef164e007412e8afb0c86301a593c01d07ea0fe4045872f164e2bac115800b0e622e5439a8b910c2a182c1fd83ef04ba035c57d8a0f0c8630d403080b7150231a40bd8277047e05540554b2781161cbc3988b950e6a2e4430a83fb07f20fbc00e825d01ae2bec5078643199230d40e58061163203945404a6d841233920c2c08b0e661cbc5c98735172229b45758621198e06141f783f904ba00740068b2902722c9c5974b299652022c0c2872f07de0fe412e801d001a1ccc5c98735172229b4575862117aa0a441a380590e622e54392860307f60f9c653817106f62a040428b4d02ba0e4c87383ab014a04b408a81ae9653022c0c2872f07de0fe412e801d001a1ccc5c98735172229b45758621198e18541fd8b2902e202144138b2f99ca08246014b298e661cbc5c98735172229b457586211a06329c8ad8d7906ce2d32593c7330e5e2e4c39a8b9114da2bac3108ca70c060fec1f3802f0056322c0d58c6702fe2b0a58ac043180529b6045873d87f20fd411a418581161cbc3998b930e622e5439a8b9107f20fd457d86431ade188411a8aea8117022c00f81850e7a078a214c4290fdb410c30d473d84aa022a0c2c08b003e1cbc3998b930e622e540c286790cee2c645c081d701d202220c2c08b003e01640e487330e5e2e4c3988b95030a283c39e8a81011216bc1c981d716320d0c3bac1b521e91cf6045801f0e5e1cc45ca8735172201d457d8643217a35f20c2c72f0e62) (q (ReplayFast.packedGroup 6 0x1ccc5e7860b0cee157c5c284f900c6101405e40bb8b5e02ea05fc72f0e6a18541fc83fb00ee035c50b80b90e9a20ac3988bd10b5e02fc20284130116018c2598476817f1cbc39a861507f20fec03b80d7142e02e43a6879b0e622f441c985af0c1602ec03180bd89122cc205dc1b502dd02e63978735036a1ccc5e78787017228fc2b38349025502e61fc83f507de0f9c87b80770e5e1cd430a83fb07f202e406b8a1681731cbc3998735179e02f45de8559109a1e943988bd10b5e06d403b872501720f5c19e812d02162b5c2e985fb032a02fc05d8bde81732284397873501722c743998bcf017a2ef42ac8725180e037c362869f025a034e087800c817b1cbc39a80b9163a2284401873117a20e4c0da80770e662f3c392861507f60fe4086811315ae04b419e83b507ba301c07180d7175e285c2af828f05161b245788b030c3a2d3205cc8030f4a1e1c398872f0e6a2f441c981b500ee1ccc5e787250c2a0fec1fc8343170228fc3ba85f10ab22ef45ec810d02262b5c09683b507ba065404680d3142e02f439a872f0c220fd41ec80b9032a2b5c08690d8817b1cbc39a8733179e1dd42ac8bbd0be21e1c5c08a3f0686200c3d2873117a20e4c0da80770e4a3064086811315ae04b41da83dd032a02f45ef47758e5e1ccc39a8bcf06861cc45e886790e4a228436487750e621cbc39a8bd10e662f3c33c82c100ee18543058ba7191e1a5c0538c698a2a12225d3c61d0e5e1ccc39a8bcf0582059c03b861507f60fe41fa80d7142e018c5988ba7145e08cc11a802f20d92e9e30a861108da009420980f48eeb187439787330e6a2f3c1a1873117a219e41c985af00ee0fe41fa877503922f7c11a821315e12e061a181b50ace04aa5bdc1b70b5e2e1256ec7330e5e0c7435a47c9910e1f22427c01d04aa078a3a9c7310e5e1cd45e885af0b4e2a3c0748bae8beb1ccc39885050d1d16ae452878889ef20141ee4077803a01dc00643dba28a0f720c5c00b0e6a1cbc399860307f60fe41fa83e7006200b401981af04662b5c6468637177a447c07d8ba7012a30fa060c00b0e6a1cbc30183fb07ce447c0168ba717c606bc04a8ad680ef1cbc3998735179e030451f83490ace01643988bd107ea0fbc03b83db07260e341c88a8f163a2c0c0b880e9222a01d40458a1709661d3c022804316f62bc456e9149154a00cc33540778e5e1ccc39a8bcf018228fc1a4856700b21cc45e8872507f613dc2fa85af0b4e16ac5478baf011605c4074808100ee2c745818a170cf20a2c37c913f15ae062c364861d0e9e01140218b7b15ba2bc23a7c1b722f9062e0db88a311521d3c3a98777100a1e3406183dd031604aa37cc611005a00ac8988747194d13de39787330e6a2f3c0608a3f0692159c392884f170200b40158ca70c3a13dc36386c90d3219d46348c8a89ef1cbc3998735179e030451f83490ace06dc02c873117a21c94308860307f60fd41f388a111521d343a9879b0f1a2e140958a8f02e206ac56b80fb01f22ef4096854b0652134415584f70df232a65d780e91639329e30a861107f20fd4119846b102931a639a872f0c22180c1fa83e70aa20cc45de80fd02592e06427872f0e661cd45e780c1147e159c0db80590e4a1854308860b0c060fec1f381af15ae31a464280fb177a323424e854b174e4164653850708fe022c5c08d4b18be450c0c28095151e01d450b4ca780160304398872f0e6a2f443998bcf175e03bc33b8171195205fc6364c8d8e6a1cbc30a83fb07f210dc21a8ba701aa2dec50b8045012a2f8a645c72f0e661cd45e780c1147e0d242b381b700b21cc45e88c8f025619dc33c8787175e2c743a680e90f362e145474c698e5e1cd430183e707f606bc56b86150bae174c5d38bbd086e1272427c72f0e661cd45e780c1147e0d242b381b700b21cc45e887250c2a180c1fd80f7005200c409587870f121d343a7879b109e2e145478171227e2b5c64585fb0bae31a2645c72f0e6a18541fc83fb01aa285c30184ad18d312745d340c180b21cc4397873517a21ccc5e787250c2a0fec1fc8bd912f62c64087811100522f5c56b812d0d6e2ef406a8a8f03660cf41da85590ba61a7c50b85af0726434c8a180c11821301e398872f0e6a2f443998bcf0cee19e45d780e316391fde45583090eaa1fda5fac8c50fdd2f5e398872f0e6a2f443998bcf01ba283c5d7867717ad2f661fc83f507de0f9c87b4bd78e5e1ccc39a8bcf021e044409686b7177a1a7c6c5416da22e05b25eacd33191e1cd439786110c0635ac2a5852517792e4e4548b9190aa1e324d2c62313492e2e015800c970b0e4c0b74b818e6a1cbc25884a9174d28ee6858ced07ea0f9c51d8c8e96e31d4c0db878d025d2ca6181812c94770ca45944a2f8e6a1cbc517861f147528be39a872f145e2dea5a6c3f907ea448a58ac62116292d062fd80c30ea22142597c3af0bf6064c585884a964f1e24452884e8ea31d443bc4b198c220fd457d4b0b918a1e8a57dc10921b12bae35487e3112b22bc44a4ae986ce415a561c1c3038e32d253ec7330e5e29f23a1c74300112a06399872f0d6929f62a386b2855f071415746ff9a5a35942918d7e830b1cd4398872f030a1bfc5e840a7814e1ccc39886910d1e03ae075800c8fd70fe41f7825d030a1faa531c7330e624122520c0df0019) (ReplayFast.packedGroup 6 0x2dc3998bd30ace0d240dc84330c060f9c07b831b02562d0c08e87850f1206b446288a502721fbc3ce830507aa0eac0b48b6f02aa2a42401c7310e5e290c3bd86150866180c40184a1229d200e39787310c2a0fe41fd877b0e8e035450c860307ea0f9c0d78ad9012602545898bab08622f0c39c80fb0ab22f945a18043066207cc57a47cd8e5e1cc458f861507f20fec06a8a1900f21ccc5e98bb10cf6303405b8c390e7b007407941858e621cbc3998bd300ee06143108af50f0e1cf20c2c7870e621cbc1fd861107f20fd466381851486300c09b82350f9a29b457a47cd8f0e1f3421983f907ea0c6c11a82008f9b01e46b98cc70e621cbc1fa83ef05e2340c1638b1e830b1e1c398872f0e662f4c03b83fb0c2a0fe41fa80d5046a06123a3c7cd00ee1cc4397873317a62dfc30f874718051f36398872f16fe1e1c399873507f618541fc83f501aa28640238af50c6e08d23d4c4590e8d1e9684081ee8f47218c30d47a197e201e460687310e5e18443058c010f3f145c2788bb08f370d1c10d478780461dca3bdc7730e5e1cc430a83f907f6035450c8025004619ac3d04773801a10ce398872f08662dfc1fd86150c22180c1fc83f507ce035450c8773006600c409b81af14862b640228be3012609f4589477380ee1cc4397873317a610cc5bf861f1a8e1cbc398861507f20fec06a8a1908661cd4399860307ce18fc25191250df31cc43978bab00ee2c4c32a87868867185430186f90866127237cc72f0e621dcc50c83f907ce2eac37c877b005e09f43c3c7310e5e2eac589809718d51dee398872f17561be43b98a1907f6180c1f381af15b20254635477990aa1dea3b9c3fb0c2a0fe406a46f98e621cbc03b87330c22180c1fc83e70caa2c4c13e87cd03f200bc0198a4316861ad437c4753852612e406147398e661cbc35946f98aa215620c2ca19162a2bd2053c4891729020628a8b0680f3061403c87310e5e0fec30a83f907ea002c85e8081006600b411580d514322bdc3cd4081814e1cbc39986110c06298c82c87390101029e03c87310e5e002c85e873307f618541fc80290062035450c87a122c619aa040c6030c2202042a487310e5e0fd41f380a681031cc439783fb0c060f9c04040798e661cc403c868e814f1e1c1968ad916862c6437c407980f2029c30a860b18d111de35b8558810300c40168787035e2b6203cc0770e5e1cc40538079143212e414980811522007402c86750e662f4c39283fb0c060f9c3d28477027225ec3d4861d0ef21e7c5d5877315b22c640d78a4301ee1d4a3cfc6150c0612823bcc3fb0c220fd40168029026e19ac28a80ee8ee706e404a85d701861dcc3bc88c5110e1e8c3cf819307aa05a23d4c79b0f411e9639987310c2a182c177847f0a2a1a5a23bc7310e5e11dc5e583fb0c060f9c00687a515b206b401481aa8f4b04fc65047a180ee1cc439786150c220fe41fa823508d62bd44d28b7e8f371cc4397873317a601dc1fd861107f20fd40198031045a04dc57a8b15148506164bd81848f0f1cc4397873317a6184430183f507ce15341968bc3025a1a7c07f8c908eeb14f408f44b38966022a2acc7310e5e209c2ac8bc28eab139c3474753836e0d242b3812b17261b223a6c8550f411be64138bc31486156607e8c90818303045458a7902962972060c0c1157204fc5b341858c1618540c244778c16180c2ca43d9882612220c5c7550f51061624280a68183051409e8ad2817301dc3318d4a80ef11dc03b80b907b230e205cc18500ee182c39887330c2a02e4634869681731cbc39a80b9151e156450786f9001a1cbc39a8a3f0c2a0fe41fd807701ae285c0c5803115e2205402180c08df31cd439780770c1602e454780e9175e1d4c2ac8733179e283c51f83490ace061423b87250c2a1844244840509f2108441e846b0e9a187445086c88ab31ccc39880e501ce1a5a1ecc1850e5e1cd430a83f907f601dc06b8a1708ee182c60680b718da0f64012848087b31cbc39a861507f20fec03b80d7142e11dc60683d9147e010c578818507ea003401586f9005228ec11582dd01e50f66397873501722a3c30883f521b203645eb800c830b01dc1fd872f0e6a029c23b8c390c2a0fe406b8a17181a02dc63683d9030911de397873501722a3c3988bd10e662f3c33b867919510f6603b83ef014e30e404583f91afa097423a80231a3a00342118507005a00a45ea4185811601dc39a872f1606061484540b980ee1cc4397873517a21ccc5e7861507f60fe41fa83ef07ce02e407b80d721ee285c51f83d90116018c5ef804315e2029c61c8679163a11dc259c185186911de1fc83ef21f50f6630a80770c1612120b5c6110c0610f42a540bf804a003205ec2b506f902e603b860b0c2a121405c80770e6a1cbc1fc83ef01160974581818500ce30d205cc0b90e9a1e6c398872f0e6a2f442d781b500ee1ccc5e7861507f60fe406b8a17017a2ebc0b58679163a2e140308b0303ae02fc0718814817f1cbc39a80b90e9a02f405f8bae82d71cd439780b90e9a02f45d788b90f361cc45e883930b5e1c9437d872f0e6a18541fc83fb00ee035c50b873117a20e4c2d781b50c16180c5c2816b00c604e459884890a2a141c2c98d6b0b0a2f2205ec72f0e6a18541fc83fb00ee035c50b883d0f361cc45e885af036a)))) (q (q (ReplayFast.packedGroup 6 0x34c43318d2c960b1b043534b038de619fa57ec51905e61ada44dc87911352bde0e19092916721e445940e1801a038408f4a3b94762e7257ac097013627ea577caef19dd2bce6948d750a46358a576caed1aa12bc61bd82be95df335c2918ce295db124469242b3838e0aca574c40108552b7e039825c95b307543d5c61b22ba1eaa518c197146202b256bc70d1aa12ae66a18585194126964d28c728f431e843728731025a1e843718b3895231cd43988077178e1b8c5b04a8f804e078a42ec6f30c361bb4862885c951707148224a79880242ac81a4a6d8e621cbc5cd8b9d0dc22e5a3f7c7310e5e1fbc3728b5f0dc22d72531c89910e9297616e822a916340e440847ef8e621cbc3f78b588e831bbc3a088b09487071c82b4a31803a28c20f8c1f10e8b00243a287be9483071c57448b9805222e251fc3e707ea0cac3988d8919d636146848d69038a0bfc291812d166a1b8c370907e945f0f9c1fa832b1a6234ec69b8cd7101e33da50cc61b00121d144304a0f941e28bc69b4a0f9432283a450c8a10d6d28ee595869d173128be6938527190128662918529191121ce18d812481d70c6c07582ba831b21cc63b818d0602334250bc83d0e6a1ccc3e086e315be2da43128b468f831cd439987310f81283e6b68525192120f6399872f00ee28bc41e862316f9282e37790c709b526961f383f5065631ac6258c6f189e203e386880e9173065c09248a78e661cbc03b8bc10c422bb2451c19702c922861799056910b100421788838012206c457873a90bf217c26d4873831a0bfc1818c7a90c7356c692872f0c22180c4138c850aa214a4587483d8e661cbc5178af290571c3432f48278052065c0594815915e21ca401cd8b1ada17d468f47ef976e1b8c5dc47eba0a6330a3e6c0e502b91f065e68aef0c4a2de23d0c731025a2c843708b228dcb1b9c37280788f3f1e745d186e317411e76398872f169e2d543708b528f1b1cc40458b4b0dc22d223c4caf90dc62bf23c3c6570caa01da3bdc1c521751dde4da861a8ee72a6c5054747836a0d140974469899a0a9c06a446788ce183c23446fd874e1c1a37cc4c30b661862334c72d0cd116b634685bb0e09156639883570d121b6a259c3930df911e62fe8601090910ce2b585e3097a18621eac029015505be2ad80fb025505a601181e4826f06e403185ad02dd037e28484e2814f0d242b385fb164e04aa03cc7310e5e1ccc5e983fb0c2a0fe421980d7143206e409b80f700f2290c1a4856707aa22943c4812a80f318540b480df026e00a4397873107f20fec21980d7143201e43998bd30c16290458f800d01b203845488bb10cf630e403180a6826f1cbc398861507f20fec21980d7143206e43998bd30c220fd409b8a430692159c1ea88a50f1211e45bf8045025d11e6397873107f60fd4308813714860f5445287890c2a0fe421980d714321ccc5e98567069206e423c8af5008604ba23cc72f0e6218541fc83fb0866035c50c816907ea184409b8a43110a119406f802d0e662f4c3928567069218741ea88a511461b1c34c906d005a18541fc83fb01ae180c1fa83ef07ce08ac13b820301560cb40d5837b08ef097411f43d58e5e1cc430a83f907f610cc06b8a1902d2221430e807709720a4c0dc80df011a1c94308860b0eee220c0629173008a010c5bf8af5091211945ca83d5005a1fac0ec800c88670074006816908f10f563978731172a2c1403284b282d300940b4800c830b1f040f7416987f60fd406f80290c2204dc01581690f521cd4399860307f20f9c0c283d5066218e439c822b0a960b7428380f287ab1cbc39883fb07ea037c0148611026e290c0b487a90e662d0c23b87330e5e184430186b50aa10616397873107f60fd406f80290c2204dc521802b02d21ea430e873317a6180c1f383291686061407e8bc30a9641cc2a841858ace0d240db8725025631ec63b878d05fe215445486c682d31cc4397873317a601dc30a861102d206140b48025001a037c398872f07f6185430883f907ea00ac0148c0308d608cc09b8b7f15ea012452141858c3e11ac5bf416981be043601680be81bf1cc4397873317a601dc1fc83f50ef61e1c08680df0f52319c310823515e9037e398872f07f618541fc80df01aa286206fc0df0ee6139c3c3810d188a314c00d87310e5e27744ef801d01c2039c5f18c1714862a44022804300c2229c20740df80f20434636878702d21dec398872f0e662f4c1fd860307f20fd41f38bb10cf62c7c270853d035e30fc56c877301be2f8c5218045008603e45bf8af5168610c411581f30df105a60868c5300f231b4398872f0c22182c3cf8c64821b10cc398872f0e660fec30a861107f20fd406a8a1902d204dc0c2810d02162d0c35b8827182202dc4bd8c3a830b0fec39787310c2a0fe406a8a1907ce2b640498b1304fa1cc43978ad90e8e1dec30a83f907f6061406a8a19012a2eac21883f50c2205a409b8433024a024c58981f315ed05a639787310c2a0fe41fd877b0e8e061406a8a1908b21e1c03c86110c16180c1fa83ef07ce290c40187a10a2e010c3e68af505e208ac56e8169035e153456c855901262d0c0f98b1282d31e1c1fa83f90ef61d1c0c2872f0e62290c30a83fb01aa286422c88030f42010c57a822b03d201e41f7860b0c22145c3e682f10556) (ReplayFast.packedGroup 6 0x1b6a36cc7330db11b5e39986d6835306ec0d441ad837606b2391c72f0e451c8639787208e3f1cbc38f471d8e5e1c72383c7310e0d1c1639887048e071cc438147018e621c02234c1c108d1086610c866b87ba2014252c8a50f8d128e1ee85fb2236202a24fc17102c510ae40083dc882f0f74406880a87f7065c056422d838a41e20c6c61b207621d2075c4a50c02127a05cc18d1a7608b407580b90e661cbc35a87350e62185430183f507de126c20b885915ba32ec67b86390cd6416469681f303ee34cc17883fb058e1bcc62b8aed1635105e0c690370e6603ac39786b505e602e439a8cd7038a18e410287a4831b100439980eb0e5e1ad405c87390a321cd430a86030936063442c8add0c7219ac0f981f707f62284217880f10350fee1fd861507f202bc83a80d6831b1ccc075872f0d6a0bcc05c87390a321cd431b86390886081453640eb831a03ac017879c81d703ac1fa83e7065a180c30a8417094618442a888a110c6356a075c0b9031a08b430886030cd603ac15f831b0a0e15442704417831a1854305860307ea0f9c13b87b9082e0cb4518849b104e165220bc0b9031a00ac3dc822d0e6a1ccc3088603063600342a884e10c6e105c335418d8e5e185430183f907ce06346988d3b1a6e335c517870d147e126c62b827d15da0994586418d880202e439a87330c2a180c24d86370c72110c1028a5d1ac206344d28aed1aa210ac40d881f115e212442d87bf19fe071c3bb8cef162a07b20c6c60b0c062a2c2ca8a5d0c2a126c308818c95171ccc05c87350c6e1854116861109c6141c2324a5d8e6602e439a86390c16180c1fc83e7147e09f452e859506f60af411f81d716552976116873301721cd431c82050c6e110c272851914ba0bcc536ccdf0f3f10043cf4a5d87f21ccc05c87350c720fd452e82ba947f1ccc05c87350c72182c30183f907ea0f9c518859506f60af415f8331005200340ed822a94631ccc05c87350c6e08b430a86110c06139427185510052003420b8464901f22bc56190b88eef1cbc3868776831b203c2a8818d1aa1285e136887f0faf23143eb418d87ce0fd419588b91ab6063409688a78e1a3582407c029146200323f7d0410f5908b669287330e5e1844301822d0d661ad42a5811b0f391e7e0e281848f3b1ccc05c87350c6e1854308800d004a1192116c22d0f3e1fba116c6110c06152440786110c0615246a88d61045a1e723f7cd611aa2182c301858f0c22152411687ee8f3f35443cf8d60901f28fc6b083e707ea0cac66f8d5b101e33fa116cd5b0a46350a05ccd2501721ccc39786150c06100411688a70d66146424d8a6d20e62a2c450842f103622bc42d8a1719fd2a2e1fd861507f20fd413b802b03fe02bc0068235003e035a536cadd19bd28ee13b802b0165285e0e3861a941f071c83f48a7845a02e4399872f0c22180c35a86b30a960c9c66f48738922428a116c22d1ac1218e58987330e5e28ea37fc02f10e508b6301822d0c2a126c6a880b919be1bfc453422d9aa202e430a86030936337c11683ef07ce0df443188a79142351c59887330e5e185430880771752187c2358b72845b02e411686150c06126c66f83fb0c22182c1f380eb057a0afc18d855109ca13842ca86ff035e03a40ae48a195da317a431c3f507ce1ee441e832c8dff0fec30a83f904ee00ac057823f001a01cc06b40eb8c22182c301837b0b2a138c2728551005e03aa116c0b90c22182c3018549045a35442c78cdf0fde2bcc59a86fe907b09dc41347ef8c2a180c24d83ef07ce29b43f78aed0f0e0df462f8d5b04ee1c34431422d9aa21e7c116407f80fe00323dcc2770056080a3cfc6110c0615241fd879d141e00bc18d8203024a09dc578913e8f3b182c301858f0e5e1fbc1bd8d5b15721c345dc422d8c22180c2a480b907f20fd46728cef15de1c343ce88a70d8208b48298cec8f3b1ccc398872f0c16180c5df8bc10dc61b845ad8bb506f6164a3a0c70d0e811aee007800c8173358469280b9165a07a483986bb1aa21ee430586030b1e185424d879d15da33fc62f88a30c16180c2c7872f1572328454883670ca22d9a3cec79d0dca1e7a3dcc60303d241cc30a849b16321aec399872f06be1ee43c38cff20e20bcc35a47b987de0f9c1be835f038a1ccc397861b10b622bc40d87b9085e097c1328519104e228462740b99ac22cb4399872f0c061ad481b861509360bcc0e280b906f6354441e8d29161e2d0c03b87350e622ce241ec733165a1cbc35a82f31aa240dc5a387330e5e1acc28c8a8a81732cb46a88d250c0640dc30a849b0c221ccc39786b30d6a0c7c2a581e90e620fe41fa8b1f0d2217d482982b508c608b46a380b9107a194450b4b1f8e661cbc35a82f3168e2c7c05c90b51ade1bcc6b94b47838a2d0e3c390a88173182c30185950e6a2c7c85a80b90ca61b845cf479f8e621cbc3cf4b3996a21b8c5d24b358cc601dc598c70d1ab52cb66b08d511ab61c3405c8d4696570fe41fa822a95fb41043f146bb8e661cbc308860307ea0f9c194854b0d751ee6399872f10361ee42178afd20692c9e3d0835f20e12c8e0748162963f1ccc39786b50d660bcc28c8a788ee321243b84b1d8a5210ba58cc4010806349a58accef04ca3612508cac701262842589c7330e5e2c4c82a812c96271a6c3508b2c961f)) (q (ReplayFast.packedGroup 6 0x172c3998bcd0e4a18446ad870f0d3a1a6c59e8bbb0a9a03dc0898119147a2b540db8191031617ea50ad0370c3a110c3e0903b01721cc439a80770c2a182c1fc83f5046608d4019800d003e07642428c3701ae28545808065171d410e28c84da8d471c34351503ba09a02e25e4cbc90c9d061e0c3841ea06f352c3318d50830f0fe41fa8186a063006c2084d8b841607b2199c01b066536262458a789b0b182c30184dd0b1d342668482b09aff42c40f64d7d83da1d2c4364d7b85e635e616082ba98a708146294d758806350c2fa8d549ae7100c6a18d5b0bea1b046aa4d71848207426b7c1c3003634c26b6d04f081d028e0bf80a29ad710346b4d16d03a935968598ae898770fe41f3802d006609f261bcc370e1a30ea450c5191141358e45986ee9a7709940f64d3780aa42b2699c6771a63457c20741dd83ba0af2696d171100d34a60ae80710155349e0e3861a9a4b226c8324d1f838a40fa68ed0d901e5346e17e8a4295df01445774d19803607424d2c0511349343605584a09a17151c35b4d09a0fa1362681c7ad19ef40e40f74cefa17233b6426862c99d7035c0574b7196e20f72673d17b15d133961a886dc87330e640bd4ce38b62165266bc027083d334614d867099970f340d64cc98cc62f243264cc7888618ea65dc02303c532d605980ad19530a6406b4ca7a11a136a652c523085d328e37d91712251324629384d6991f0bcc1004c8d85fe07ba645c30303dd2bb657681e699131464417c4e709c11ff641787fc99030b7415e4c7b8846139c3424c7786020aca639c1ab016530c61ce829507f930be6188c2f07f931be6528ca307f931b6278868498d70bfc8194c698d821a02633c1e3040a07b2632c4c52259315e150867098a70b040f24c4f85fe312e0f78205187d311644d87bc987f2ec40f24c3985e607ba5cdc527173530d6291842c983312fc21e4c17844207fa38bd10f0e2d30461a98232981b0b7c15d42e584520b940f24c0789ce15fc26c4c0389ae110c28c843e980314642174bf18fca1d0a5f2c3a10e092f8e1a886da866710348b681d0865f0ccc1f0832e97bf097c81a4bd98a3210b25ebc21103dd2f5622c841e97a7140c2714bd18a0a108a5e7c50708412f2e1ad86da83d7114c0f58808979321bc5034bc18a0a13825dfc0c901052ee611281fe976f425c2064bb5a16610ba188c225062208025d8c2c120652ebe00a873e975712fc3384ba9a16610b25d3c6630c552e9611181fe97470c045ad4ba189ce13625cfc03316dd2e6e18181069733115421e4b9788b210f251fc209147d2e5625d841e9727004c8564b85860640d25c0c77d020d2dfe2bf88a296fb1e9c3fe4b73804a107a5b7c459087d1fb63f6842c96cf0084210841f0ad216e430c4b5f8ada1b6a5aec01b0026374a5adc2c720652d5622184e708412d4e104877a96a30b040f34b4d888e10b25a5c44b08592d1e0138241211e11bc322841f088618aa5a1c6c10d0521c6438861a9673107c211844309ce2cd62168b31a13e135a596c01521592cae3f39032963f0d341964b1b85ca438258cc4c701a92c562bd80f296270ba40f347e18d06212c3f04b0f803e2c3623e842295e70f240d74aef816e01b2576c2c105612b661608692958711242164a8b9b56005475e4a6d8afe127a52ec213147f004c0e84a318a32122c2204a2f850e13da505c443091610f24d2c0b700221cfc3b3806c918b0b1c81988bba0c60752457c01703a122b685c88a5912a1a9a450c4f109ad226642988ca911f1bc43308648911b1f743b0488782e2022243cc027084521d6018818e90e3423426b4867804e079a432c1c315b1218e2018a0a90c306d48a140a7836e029a42dc1b521991d1e2b0874682df06dc0b744b38e5212ca42ac1b5170921261a990ea908b1ccc87c441187fe1042364c72b0d911b1e39586c68e2b1c9c38a47178e4e1c5a389c7270e25102e1ff840a881f0ffc207440d87fe1032362c72b0d8907460e181d0885b100421641cf8386073a0eac1c303a9074e0e181d2818f06e406340c38372030a097c1b7025d04ae0db812a8df71ca437d46678e5a199a417c85510891ffe42a882e8f4f21543d340098ffe00223f4c7ff0fd11e663ff87988f071ffc3c1476b8ffe1daa3afc7ff0ebd1e5e42487968f0321243c0476990921da23aec8490eb91d2644387488fbb221c3ee47d3910e1f4a41fc8a5107d1fce45287f28ff722ec3fd4057918a015a42bc879111d1e5643c879490a32264438476791321d9a426c8af10cd1d664578758909722b4446481f915a219230dc8610c3517ee42b85fa901321442fd4807909a17ea3b1c84b0bf50f7640483dc8ec3201c1ee40578ec2015a3a4c76300ad00263a480088e771cec00444d78806135a26dc40309b506460d98190832706cc0c940c58372031240dc1c720b90ac60e382b083df07140f741ed838a07b2217c401085d06560d981948b5b1cc42d646fd8e621bf2407c02708411d4e0dc8752901b00c48a7480b8ae244c2402c3532291200600f90c08e131cc438447c786a643ba3cec02321c51e1e3c390b481af070406b40d183820342067c1c1019d03560e080d482f706f40bd41af837606ba0d5c1bb035519c639a86708cdf1cd4337466d8e6a19b23bbc72d20611b7e39986de8dbb1ccc36e46db8e66) (q (ReplayFast.packedGroup 6 0x4b653f8ac1027a2d2206cca451532051454b40b9840a18b2045c1c322bd01fe0e287a480fb08440f6407b838a14a4181818480f30bf481940778172022c03e8d171aa201ec6a381551a9601dc0198bfd00fe355406c807919fe419450387e5103e2e9c10282130402330c1798027187d01e65fe807f1aaa036403e8d170bea022c03d8d4702aa01dc019873307f20fd456e90531ab6330c11a8213040201e43e040d9838e070c3f58cfe80ff022c6a88d4b00f6351c33180770e6a1ccc03f81c7139e33fc3608add1ab5022e6a88d4b00f6351c33187350e6605ac4e8407f80fa345c6a88d4b00f6351c331815500ee00cc8328a070fca207c5d38627040a084c36082011986356c179802715ba07945d88cfe80fb35446a5807b1a8e198c0aa87350e661cc430a86110c160ffc202847f00fa355403f846d16ee10a46998b7880fb01f403fc01517f901f603e8cc320a633fc0e383ff1aa2352c03d8d4702aa186c503916b103e10345d38475040a213c616407d80fa355400d81c307fe01ec6a381551a621cc4399875480fb006c0e1840507fe35446a5807b1a8e198c0aa86750c36281c8b5881f081e2e9c3138677040a118a03dc7a91a2e0ffc03b88591986006c0e187350e6618dc2218639040a352c398807b0c361ed48b58d1903a62b5420782c10c8a191c2738697179a19ec6aa40799a8641943f282f300ee1ccc39886c11aaa1a3c34884e7058221c48198527167a33fa03bc0b91a961cd43998d5100f2350c8268d5b00ee0ffc68b87a91aea351c360866313a101e6201807780ee097c66f87350e661dec10286391a8e08445fe40778172337c0e287350e6601dc31c87a9040a345c03d874b187201e203dc3ff0f4501e666f80790e661cd403b8639040a18dc22187a91a2e2ff400a807b1ab600b43af874b009e01340f78127016a0c0c0578c850862048a03dc3ff038a1e8c3a581ef05e62a0203bcd511a8e01ec03b8a7d1ab501de6a58663114e01da03dcd4702aa337c6a587350e62182c30183f507ce321403d8d510cc601dc5bc807d066241346b0858f0dc22dd203ec735164a0c0c5408d5a80f732146a38cdf1a961cd439983f507ce01ec2188d510cc601dc39c8d5b06620c0c59d869b166501ee03c802d015e003430a83f922aa035a03ccd6100f233fc05c8cdf07ea0f9c03e904d1ab60cac17f807a80fb02e462f807900fa00c467f8cdf0c2a180c1fa83e71aa21284132844100fe151c195407f8c16180c2c7807f1ab60bfc593407f8e661cbc685407d99fe337c305860307ea0f9c642832905fa01ec2c787a106be0acc3f1903920f6354203dc12d0172413456b8d5a80f302e466f86150c060fd41f38d6100f241346ad8d5109421c344068c8506622ca203ccd610172352c39a87330e621c9430586030b1e350c56980f700622e0c03f8163001a036403e807b0b021b942c1878d00f21b845b58b6d146a12c4053407b80fa352c3988a91011601e4322878915c601ec57f8d1680fb1854305807d090901fe5698b83017200c46a184030c16180c2c78d610e621cbc1f381ad19422ae403f83ef01822e1c3718b68970f2d9409e8a8887df182c1f7897b02f52e0e6b08d4308060d7c1bd8ab916d3358405c81c514fa356c3a08d5080ff352c39a87310c2a182c5668ad10c82190c5608a9900fe1212569c60b0c06163c6b08c5f1a961cd439883e7035e3214569837b19422ae40bf8acd15a2190c11d8a9895a7182c301858f1ac21cc4397816519422ae40bf8ad315a21b8c55840a380aa028a59ec31b19092c463b680a081171cc40458b890dc61e32580c31b02392bfe23a8c2c95b741840e947ab83861eac0e94ad5803610320c6c18d10552a36278840e947b00cc10046a39a4a1a8a50ad065128b1f9481947c1928a33ba231cd471aaa345c39a87330e621854308860b179a1f0436084631ab641346a1851709e22eb24cbc40f22da34624c3c01d02e203d203cc0770c8201e2456c02f03fd218e0e2908120f5217e1bd816490071c3443147918a4e217a3c3c0550f211c3e0b8815e8b3f10dc00644d58a121382214c7350e62265c4c88641130d06d634d8428831700cc21f418785e61ee20b6c301115905ae20183ff1a86345c8268d7282ab358422187330e6240dc03b8d4b02aa1b84379816b02da061c0c5868f1aa9062e39a86150c1611fc5c380770e661cbc6c286b317061a6c6ad41878316061c6aa8d750e6a271c832908709ce10142fa81b50a3213546a141b580ee1cd4399872f17661a6c35984d91005061e202860b0c06163c2fa81868317185430584210836008424241878c16180c2c784d100ee1ccc3978d850d66200c3868d8282db1cd439986150c16180c5e28b8d0b1e121423f8021179d05ae6a58155206e01dc37187350e66191c0b58b6904762bfa0b5cd4b0c3a110c81b846f02aa191c312816b0e6a107c571818715b505ae68b844f17f905566a5903700ee110c39a87330e621cbc392860b0c0627545e689d30ac628542c78bc70dca172c55c8a0716d604e443786490c9612bc2cf818b0d3205b4546815515aa05ac359416d836a0e3c033816c82d71c9430a86110c0606cc1de88530ec6232c58590cf0326064404680f70942152c0b5878718762c420c5c7350e62182c301858f178e167c55c813900ee) (ReplayFast.packedGroup 6 0x10fa642c0330b2e16542ee8535088131e635e86b50a621b7a63ac5fd0c12128212cc25904b60ff261dc4d7183f424420745ad874216b25e6c03304f602ac1e49100859b441c1664b8f886230ec66b85b9101d2ca63398c19225928d614d8a350ce62f1a593c2ef03c92b5e2b686d693af1d5c02649ad805e0c84101499d8a4a135a4aac4e701dd25460b8815c928312fc336448784020f1c1a5807687532e3c4a089d7075209d4137895115ae12043378487006608044aa83fd069625724c2c46d087d257611c81e092ab094c42781e303c2009c1d08483129d121e4a889d7075209bc337894104ee2b5c0e380eb11ee08e40f0848712aa0e84878494193ae0ea413a826f15ae120410f899c91ef3a2c474cfc109223ec246fc3d10bda06b246cc4e701e50ea60e38fc112ba2e3c24089d715ae094c12783a911b225443378941038e237c3318fbc91c70f241fe48df838e3f1c4c28b2711bb16d438348d987962ca438f43a9971e254456b895d049e19bc12a825313ae250424081c7220207f43dc821f03ae033c07583fd0752236446f88d107a223744b18e4091bb071c05b8bcd1bce23746f248df838e3a2a46ec663135923660e381c511b2238c46e88f711d2237c14383810e5a195419b826b1a0e22324c8c00b03c9257611f894193ae2b5c11d823d1282076c0f1821d15ae08ec4eb823d1282076c60f839512a212040e3866f07fa0efc1e291010f7203ac4b18fc083b7002c0ed81fe928308ec8428ad6923323dc4a08047132123464ae891f123223424aec95d11b2026c474495d812624644ae495195ae275c1108c790c72317c31d85770902321460b895103fa002c0f181e5049e31d2642cad713ae088463c863918be213c240826f04ea08e41fe81e303c20e840138483129e2e3a63ccad713ae088465d848115ae275c1108253049e08e43388c1703fa183c264800b153207941a88c7587fa0c8c1778be298bf08841ab8351136326c40f249d7838e07147c449d3888e10324c2c98513ae1b8c4e94c4d8dc61b9c4e54963989a317c4b186571359317e329865112b931364da89d70caa25a261fc5770ae6203a61dc4330bc6203c2b486028c4f176c3134c398bce332a48cc097012a24624cec99d07f930de3798684986334b437d4c2d8cc218ea60fc1e706a6078a5fec44f08192c4e12a801f109e0d4c0f3499d95ae094c4ce8b12979b02dc6f084911bcd2f1e019843c978b02dc0264bbb8046077a5d9c5b90c052ec62a38122975b08840f189b1801608024d0c033088126760118ad692a3094c0058b12890f25444d686431361120e2438609090525564a889ad0c8a26724a7c9551342253c32189a2971f071c7df495592aa1914320895692ab255432389d2971b1ad435e856d0dbd2e262f48722970712ec2504b79889210325bbc5df0e452dd604988fe96db1b044e7862c96d7139c3494b698a6e13925b3c34d03fd2d26223840e967b138467184e48cd7070c0e28043068a19ac10a4b3b899a2cce15386708c4f15ac3134b2986260ff2593c9c713ae1b9c4c24b25869a2b4a584c3c902322c062f381ae95ff03ac01983c90bd603ac25081af097a046421f4ae3805e080a56fc275047d2b7612f823e95af070c0e38f5a95a70a741cb83fc957309dc01581fe9533088431e4a97869e0802548c79d07f929f6011890384a62c4a467c02b119d235e0dd81bf160112061f981c103760fb41fb83e5037e070c0e28481120629f46578a45001600744738c1f1886235c468890f192a05fc5808c74921f06ec0de837b02b9240e24081bd037e008c07748e7838206ec46744818902141c481893b11ce41b40e38d01038a333c3098605038200ac0178033189a31e467a854b17da149405b88ee9207070c65f448187e607040de83ed0c2e18341fb83e5038612044738c1f003a2c22473c1c1037a071c49d8801184512060e086170c1a071c02c8481121e24ec67984891a0a11d448188e69277008c0de81bf21b9240e0df8903004606f40e380ed03ae0b7449d804317d9243e1fb83ed0902243602c825c91af070c0e28caf038206ec5f480b71886233e13b80aa8903016430b860d090207040de88cf129e235c031890c919f0704467806700c2239a467c1c1037a243c03288ce950300740414a7f8a4a428253ec1c7038632ca53bc02501dd29160de81bf01dd01ee200807a946b12fc14d912c9443111c3158ae9139f42cc4354997899219b23b2c107085e1e0c410406d80da01343ac8764914f0f0c2f0815b0355224614f8ade90b340e4820842d0d3e07ba424c01b132d21163578be28fd715b436e45f98be617dc2fc86e30762328a3e0c53f09c11ea61ad884486870d0c33c86c48f4b17941e586b10e411e861d287068f1b15ac2bc81228eab0b6c15c473982ee1cd600e80ec8e6700c42a384408e6316cc2dc84e28e5f0224042829f01a905e630381790a061c9607a80ef06aa436237cc2250626080203bc07718611b9603b8b668c4f01dc37c443380ee10ca30cc0772255185603b88488c2301dc899460b80ee4482301c0770c310ff603b83fc8beb2e1c5684581827e29da231c051215910a600f808887f31a1426c83f5a11a22421f7c01b081e45b40e943e7840a07920c2c5d9077a44e2045c08b082105ae85c884d174d055652980f91441))))) (q (q (q (ReplayFast.packedGroup 6 0x1a243824553837606f409e86ad018207044fe84b9070a184c1f981b10ab21b745f185f515a2187433a8d8d0df622f445f882910a61c442a946ad8c0a0f943568720825b06ec0de812d07621a36060840b8c0a0f94391414187da1834383412d868604f40e081bb13fa185c1fb812d0526102a096c343027a1c5c0e081bb13fa0e140da81290c2606c420b84f7118216ac4458abf025a2a7c0a08acf0f5219d434485f509f31bec5684141868604f40dd812d153e06d40e089fd03621c5c1c284f70b560f744458abf11322b343a6842b0e32105c42088c1124e050424083ed0c1a1f1c38286750d1a2b242d48136825b06c41a1813d0e2e0e1427b85ab036a04b40974137825e04dc27c8037176d1f1e1a18385027a04a40dd81bd0bea2b4425986fb0cf2190c33a8a9f01b21f1c155836a9133185c1fb86332259222e022812e8e2f06ec396872b159a18c4567412d83760d0c09e861707ee04b4396840b8ce22b32096c343037604f44938481036a07044fe8141006e002440b8045157e0b041c28129036206f41ee874d026e04b438b8ac90816104c6904717837a06fc68047138a4a136a2d3c043051e2dc21a1c60d07da06f41a1870715110d0e0dd81bd14aa0ebc0da83870b4e2a1c1a4856706851bd60c1812a86871ca40de81c113e606ec52a81290c0a06c430b83f707ca36041a187210182176437a861d225a2a1414986630e2d1bd60dd81bd14aa176439481c113e606c43588a85052612e420b84a311561bd436446b18c2e0fdc33843438e5206f40e089f30362185c34c83430c3a1b1c455841705160a4c5328c5715090d0e34c81291b021ca40de81c113e6184c0dd81b10c2e18341fb912d1aee2a1433182930c3e18843208643082e29ec530812d14ca233445587130d8a422c1a180c10cea2a0c53387c70826145c15f86b109c9169e1c38729037606f452a83af038227cc0da81290c260fcc0d8861707ee222c0608d81113244b436e86df1aee2a1434c86750cc60a4c38988c7119a45c420b86fb0682169c533868b1505226609481bd038227cc6098045008629ec31a8a60911718141f28721037606f452a81b5025206fc35686ab14d6048407c8c92825318141f2872302511e260e081bb13ee0a4c5594751837606f455a813f14e916060dd81bd0b011a6e0dd81bd037e287c09f8a268beb04f42d78ad0836b06ec0de81bf145204f451141298c1a0fb438381c1037606f430b80c10bea42445048129036a0a2c149878918ae2d820dac1bd14e218341f6870716ca16bc1c981bb156217641de81bf1466070450487270362185c1fb875107ba105c46688ab219e1a644458b61225a18740da8b630c5e2d1425b8565094506d60de8a710c1a0fb43838b650b5e06ec55885d9037e28cc0e08a0913061c9c24081b10d36159c5ac88530d9212dc25686f3168a06d45a784311a55222e0d88417111606fc51981c11412184c1f984b90aa6128c30e85670dba2d8a3a8c1bb156217641de81bf1466070450487270c260fcc0d8834506760d241a08ae116422d8c58b863116c212e43a886dd20f21a643578b57219e2d642aa88988ea3187431a8669168a22242b288528c63185c1fb8631225904a630683ed0e0e06ec0de80c10bea42445388b650b5e0e4c55885d9077a06fc51981c114121c9c30281b10c2e0fdc3388b61052612e43288b4f09361284046909310121d8c2518751161603140948194a127156c2b28b5908622d122fac1bb037a1b9c37185f4a12306ec0de86e10b03160455b508f86960cc2831d06310422ba21b8c3710579261682e89848fdb100422387eca117157c33b86c4a11316dc0bd507f8232179c0d5507986ae1a2c36f5073853e035a834c0550011144628585110c05418e0e28008a0bb10fc25e8440a0b333cc2c290fea0af141c5524b79802a2de282ac37b1901414e2f68720a09b0b7c34a427984f209c41fe4b0d80422c32824c2bd06960afa592c3bf03ce2c940f2504588ae108281dc4fb084140de26c90c70dd9022e1ff808a9c8340fc531912696fb100c8444193875e0db45be81929bcf116431d48bb8c1a181445d84d10b1d22be12288ae9b0b097c4154d839b06014402a8c1a9b0730540298c409aeb0b7c0f24d73858235b61af82b09ad7149c5074d618a32047a6adc11d024200c42a44d55805202b26a8c35f02b9352e29282fd141d351e22182050c7934ce8528ae89a6342c40e848bb9a6207040dd81bd18b6014402a8c29193a200465f815d121e0d7c67d801d038206f40df8083048222ec16080ec9177000445d82b09a6307040dd8d31015a02ac302861711ce126c12f81bb037a34fc66d8775190625ec6148053193a0574487835f1a651dd60dd81bf0ee934c6302860d1a6216526a1c6cb0d2134ce8a88cfa9a6300ac0de81bb02ba0d7c014890f19f6001c66d8d1b190534b63798bc89a4b006c6b54d17825616ac27b4d0b87261bea683c09318852fc65f882b29a0b35b440c4d0189ce03c267fc3530696080267ac2dd02d133ce2c284da99df0ff41b8832c93d327ec07c89e88aa70a4c25c86688a9f154c2ff854e99bf17b40d74ccf87fe3f52661cccf057e435c1e181ad0a72330a667c3c9161206b4661c5e109c932ce2c284d89947080c10082bb057e0f0414b835305b60ff2650c5710ad2) (ReplayFast.packedGroup 6 0x436c2b784388cfb03b486f80f48cd720ec6594669838e2852036c01100d905b60e3816c8cb7100c4384631838e4562317c3bf19dd17ee0e1905e8bf306e433545f7801634a20a2c3ab028917d60e390688117006c0454179803a05e22f9c1c320c917c61ff8bae8ba3070c5c945cb80222bba118c401163908be11883f1045d171e230903a8b4f00744434185805e06122d1c3c516ed16861e4907e8b3315cc83c459780621dd22c0c3d120a5159e1e88cde8ac31004667455b8aee1ea22a9c56d108913e62df87a0862300bc18844b78b861bf2259c8590c59122600a844f081d102e1b782d705710e961d283d98b761c1a1ebc44715a90e4e248826514f10d0e1f183f106510b2e1b78278836b16642fe8596836314a4216418994c61eea0c2c3270405060e18f82ba8303158c30f86c682c30a1c334414587020cdc3b04143a25244341654141858e20e426b4137837606fc005811e825b1c34354412985c20af206cc4b90189031e365863681831b2c31c40bb85821a52053c8150cb5018e0de81bb02c2327405d81bd014e018c0a581c1037605144f686b114ae12e4149872d037e286c09483ed0c2e1834063870514b616841c3840b01820ec46c08641149e03642b0856514a22934209847e81b306ec0df81bd1436184c0d887630946230c19d83490e2a292452c869917c5031e05d81bd014e018c0a581c1037605144f686b114ae12e4149872d037e286c09481b10cea050452d85a1070e1bec45f88530ac2156c2b38a5114a629643458553148e03041a085f88177029c0de81bb0c0a0f942e587230181018e0e081bb0c2e0fdc09689f700c612e43388ab280c7029c34d80630ea2159c0d881bb037a04b452585a30686102c06085cb0bf60d240a181c113ee247424080bb006e286205dc78f025d018e1a181bb025a029c0de813700c602ec2e385cb155e154c0604063837604b40de8a4b014e1a6c30983f30ac2156c2b28aad155e2a9c2a980c101b21e2403180c70dba1b7c83c86af0d0e2a745508581071a0d041db885a818f03643c481bb156604dc0e089f70c0a185c30e86351526010c0638779111219a43288aab0862126a031c1bb038227dc0de8a4b0c2e183402c806307b22aa206cc61707ee036209bc1bb038227dc30b83f7097212dc5598aa701b318bc89640bb814e06ec0de812d1496168c0e089f70d3606c430b83f710a6201c2fd88bf0f96432c889878f01762acc89686310c5e2a4c5538345111502ee05381bb037a04b452581430b4607044fb869b0252184c1f983ed0c2e18343308293026e19d438286df0b02187425986410c862aa406c8181155a02ec54e834116f6222c02c83d9154d02ee0dd81bd14960e4c0c180590175060e1f686170c1a0fdc12e848903ae104c31d4181837607044fb81bd14960fb41fb867d10aa2a7402c825d0392075c5498043068a086a09bc1bb038227dc0de8a4b123a12041f6860d1a162adc38286870d122ab454e83410716222c09b412d8c1a0fb438381c1037a029c09f89f10d6229cc25c82930376102c0608727025a173434d8129036216042d08d811b0e198c6bb81810ea20d242b384a310a61bdc45486c8830307040de89f1182601140218a6f0c6a297a096c1bd03760ef434640a7825a185c1fb80a70ce22d82053c1bf025a28cc0c28b63068606f453881c1141206ec55881b107da18340538707170d029e149856706920e4c05381890306345a053c3930b5e12e414985670692128c0c080a6830b0d0c09681bf146606f453881c1141206ec55881290c260fcc0d883ed0c1a169c0da834506760d045708b21162e18c43568b61018212e42ec83d70e0a1b6c3d48b870d322d142d7856503090f5e0df8a33037a29c40dd8ab1036219d4345868916ae2e1c2d4856118610d0e0948bda836b04b42e885a7036a06fc51981bd14e2070450481bb156204a430983f303620fb430683f707ba44a427b877917220f5c8b884a5168a13e457080430e8e2d5c1a187050dbe2e1c30e862f0b5e12cc10d8b61039212e432180c7121a2be227cc12d0ba2169c0da81c1141204a431884f909722d822e8c1bb156206f41de83b501821ab459045a7837a04b453881bb15620fb4306838b07262c5c38c8b8689f306fc51981bd14e2070450481bb1562184c0d883dd22522e448b883d7168a1ea41a18b570b52158437a84a287af2e442b2888a868719d43438b870b5e1bea0dac1c114120a3c1498ae10c622d82096c129038206ec0d881bd036a0d0c09e838513fa04b42f885f70be615842ad85650ace2b245658abf159e0f5c2a980c109f2169c20b828f05262a5444c8acc8b4f184c0dd834506822a5454f868b0f5113e630983f30376233446087150d321b6c33a868709f1154e30283e50d561c821ebc1bb037a0eac1d88aa30d5a0302096c1bb068604f40e089fd070a06d40d881bd025a2a54021828f068a0f5c06086b1159a1cb425c855307562a8c3568acf0c421d3c1a2828f008606ec0de83ed07ee016403080d9025e09743c581c90f921e6a2a9c3450b4d0f5e0da8345038206ec09e89fd070a06c439383b10b4d04b60dd8343027a07044fe81b5025206c40de83ed0c1a1c5c09683d706760d241a08aa3159e2a7c3188acd09721ab406085530d321abc56585d10e2a232c42985f50e33)) (q (ReplayFast.packedGroup 6 0x1a3a892c7e511660ac405d86ec9ad70c046b551238b0a3fda3bac5270ee9448638686e89e3f07140e18f1ea237014471e51178546035288ac5e50e394446265846c998f08146634b5787fe2d5a157c2c1040a0aba887c5270602071c3a186310efe1f94083814b18ed442e18085270d552a46330865c8e8b1d1483d490392062a42883c2ff20f543fe0a68a18a1fb08840f1508180aa3a92596c3ff1659377602985f09b0f42046ee4bf1838e2fc22f8c1c707fe17c43a186310f261f946c350fb95d61a4a601c4f1180543e6102884ea1ef13c45be469b87ca18341f6837d0d35340e68181d0a1eb0f6c36250ef8bca1c8a6b8cd71047d3e8e17e83011f451ff602a817f21c21d0a2c4c4e715b10db62c487fd06d936162458d848da7117436986368c93070c1058648a1d72e1422050e785824372871c58506ce360602a817f1b021d0a5c2cb850d9610c4680cd010d652e1636580c70c7a0a945d54719970a149c38c4b9b8a4e0c040e3906514861dfc8438b9b0296136a5abc01916ad2b6635f8ad8a1c31dfc08350dfa0ca226c096482987fe20a450350dd8d961a4a869c2ef16d71b2c5b550cf84aa22025b2c01916c9433636586b2a1971b2c0f390c78d260e961d28690a183116c33850bd87fa09e485dc379047d42d61b98257047d305e0bf870d1261121e60b822103ca121c0f143e787ce07ba858ccff00ed42ae0e39081a1020bf43348c5303dd42a634a868f06ae1faa851c1c515dd427e2bb8984a13b0d9c68d40bb8de202ea84dc241047d2226273888883e30bf40f850998bd61282550c3ff08ea091455050978e461af25b2c3ff16c92fc617e8bf0a12710fc2ad86b8a123110c273840ea117097c8935079803641e283fc499092e180a83ec54109321102694c1c31a511e5e3cb82b2a0f3070c715506b80a6386a82fc7bf03dd414e1ff847500a2426281dc1c503863d12715c3ff1431363656680ae9b0f054c07f82b29b031e540a94d7d8d82149c0b64d77a1fe13626b4c2c10cd134de41d8817180534c68b5908d1807300c2074d2b8a4e196a685c2fd20f5192627383ff140e21bc40f90610cc6006c0b5862903a6101c35f82c11a161922694c01b1a430ffc5774d0b8de21a5a680c6b907962e22677c3010259339e22e8cdf8a6210fa667c2451349324e1a886de991f17fc0d74c31957e0aca60fc10702960aca600c4f10cb52f6e2238a5e910710044418a5e9633100458c4bb7803600647184baf8ed21eca5c9d0b314bd2e1e02a8e2a970317ac0d54b7b89163002037c475048a01ba5b8c20b1a62362a564c25f15921af25b3c4f113392d9623a909a96c7014c0044837838e100441b4b6194be427c4ce4b318a4a13c45988a5e96b3071c2c2836710b9274e23a89d2969313c45a44b5780a642b25a7c07920d62b423b6c76d013d1e5e0a987970fcd2d163f382b08ecb14a4180876496431bcc7aa4b1f824e0402315c663042235f43154b1d903e18b258cd15f13a52c5e17e8af98412340c0e94aef80aa2862575c6bf0c592b862008d3695a3082c5584acf96ce080a566c2a315452b26385865e957f2e043f14ab7880241a255ac57f1a112ace3798c6c95630bf40f74aaf8626080a556c2ff0f3d2a4e2928a9314bd2aae1058ba6955313c416386c8954f09dc0c24aa383fe080c1a682349443198c5104aa18c3640fc503916b10a2418456a864d0c463462507c833141e1df454fc147020d2a761808aea952b0c9c1004a93a13e136a544c8510c912a1e1b385fa950b1fa445b4a6194ba298456a4a83889213c45324a7b88922ba253cc5fd0c12126a53ac29907f929ce2c28b7c94e30c743dc4a6f863a1ae2535c525085d299e1e681aa906f20dc4ce4a65881e45ec52f43d7888e4184827881f1a320f5c530c6450c55297e292842c94b717f4303854a94b317746714a578a32268252ac48b178d294629e843e949f05c40774a4d8c1216e43974a4b898a11fa524c08316320222523c1710b2928ce1ab86de94530d54513c56f21b1288e0de81c10105287e0b38150942b0e5415f48bd873e0e7445e8a149437215c3424a1587d60e7c1ce80d50105282611183fc93fb0c740fe49f7840a074a4f9c99d002a112460f49f1898e11fa3d7c6f30dd9193e0ea864f10a21eba4f6c3fd078e0afa4c1c2d307f9251683e84d6924f11241f7491d9ad240c2486c82108592336019897a91971be486c48c7803a05dc12b80829187183c460c47f0e5d22fe1e786b4917b0224263808291570efc1fe48a984062c7c0ff4899805e04c4089820104060a5c11a488b8a5239fa444c817081d221e1e681ae90b706fc0de80ec90b30a6406a485583a625143d84853879e1c8a422c49d0bba178c27248418f6a1fa43e34839858e1f1a414d04f0911201e3d987e70f8f074c1028c8f20651ea618e82ba8f370d6c36f478f86360aea3c5c5230cb514ce018845d0a6610fa3c4c03112f51dd618181ef188a2c12297c52f09fa13823b1c1270e791d46093804e8e9b1f5c136474799ce103a38cd09d09ad1c5e3be810480f30b1c03c471586f60af237ec5470df700c421f46f7858e074a37ac36f07f91b2600d81c307fe41943d1808b10ae1ed4342864703a91ac635f86b88d5b112410483ee8d570d9c2c28a0e8d37164c031468d86ce16146844687a1b2) (q (ReplayFast.packedGroup 6 0x10268678f9c825f04bc1b0810307fe10247538a852029102629287b905e61aac80a412f86c204bc0818f9686c310241b0800f21ca0d8400a83ff1baa0bf45208e088a3b00546ff42af83ce0abc0f1440986c200546fc436186c21022257c2a516510d8625783ff06c203dc15586490a3a0154542910f2051192601982770f722ae4006834d065a0f7c88183c9047e233c0ec88908a3b3abc8858eb086c3071c1ff8aef0f8a12bc0e383ff06c23ac455c9023040a40740b5844f1c110d86257810301ee101432483610066014c28e4649806604e432447c5820612bc019813901ee10141ff9015150a3a9c324d07d0f7209ec17981ab0d5628ec28c8d01213e062a257c4af038e348228ec97b1c3512be0e383ff0f8a12bc1b38fa11d620bf4016800d20461474813901d1432218402986491cba007c7bf451d969e41b47bf44af906a3e8475884af005a147241ac3ff106a427474048358b0a0ffc0168d1b12f637546ee8e368f8b040c7cb8ea7202a00b41b3800d095e0074729440988120ffc5428ff6881310241ff8e9f0f720bcc5208ff683e3071c0f8440987fe3fdc84e8f9086c3071c71542cf97ae22c424441878416340a0a7c4c918ad040e0a78015003600640818dcb0442213c6cc414f830e0ffc0a78abf0206381c22482cf00aa014c75788411cb50b3e0e38882830f0ffc0a78103059e061c2248a6509ce43741778103059e053c1ff818708922994273912b21ba0e8417d836102060b3c0a783ff030e112453284e7225643741d082fb150a102473b4361838e0d847584409859e053c1ff8103030e112453284e721ba0b042928425080a16146798631106a20ea17dcab90056239c13d82251411061e2928e09150a1aac0c38da6859f0ffc0a78103059e088455c82fb09e22a0c41b80551b4d0bee1108ab91d5a2a1481342cf829e18740978525059e13c45b38a83106e20ec5fb8bfb1b960b1c17d42cf829e381422482cf204d076e0f081db03c50d8602a8882859f16145494103829e0b3c08183ff029e18740978abf1f3d04be1ff812f0291040e0a78103059f1874097821b802a3752097c0150036149417e84090f7e1f9c81a81ef056640cc1418361067e086c3e587c5172244341678b67166220cc222812e906b1b2c3c187b50fd2074c438820505e6030431e86b9099215ac23242fb8f061ed43f481d303aa21c4158828905ee0bec1b0821882070ffc0a781490206149466d883500aa014c7408e371baa11248678f470e2e139c89590dd07420b04173827914e6208452f4a738f6a1fa40ea82b10482283e1af823e906b0ffc0a781490a4a18c42c28fa08293149417e8835141e05340a48c30906b0bf429281c70e8618c48a78bf08207053c292810309e22d9c5418837106620ec5398dd4820720d40e385251cb2381454f844909ce10b45498883104200740a681490f061fa415881031a0b0b045cdc12701e52a7e292899d106e20cc418883b0efa413c3f4840f10e2112417e8dd894e71df43f482fd10e32a7c159483587fe071c29280530e8620dc318877f09e23e7417e8d05095d053e41a814f001e4394438414f9736149c18086ab07fe071c3fe883510e2053c07b82ab14e63ac25cdc14f01ee20d4155887107fe29cc7579029150b071c8714a7380662ae413b87b904420894006832d07be440c1e4823f112202aa438c8710a4e0c043558ff6908300ac4bd4835829e20d454280150036006400783ff1082149c18086ab14e521066e782ef10812a160a78a8507fe35ac29383010d562e6c7d04d6b9f3e40a41ff836717e212bc02a8e5b0b5e3aba542c3ff10e2149c18086ab17363e4a438c14f1fe921060f382551b3920d60a783ff1082003c00d8015106a13c44388a73838e361c6e848718b0a0d9c6598d6b10761fa415982fd1bb521060a7883509e2071c1ff865b21ee2184293858505fa3e9241ac14f204a442c8134793a1b2181c0bd468d8066006c27882c7108234da2f8c97b1cb1148600a8dc8895f0ffc00c805317e1053e0a784e709e212bc2908ff71aba409c01986cb21ba44ac37c914307420c8c1fe822303fe0a6c060452187fe409c7d090dd05fa35a2257c14f09e2139c1ff858506ce346c2578f9d1fe600cc4bd8e590032014c2f88e04895f437489582c10de20ac454286ec829f071c43884af029e3fdc0198e09002a34dc5b1851d92f639720a7c5210a3a071c2c2836719661a3481b8835106220ec394838d0f26413c3f482b301fe2d8c0a744af87fe12bc7d082fd1c120054430c1c716fa43fc52145af805a25ea257c1c714e5053e6bb814f000216bc208840f095e2182438c1c707fe21c28acc03320d9331e5488cc6a2ab148c38b5151903a20843f28c4f8e96313a1f3c52307cd331e820903915d2331c0f64c3b89e22cd238bc01b187504be097871693ef0b044fb514f8efe34160a58106957f1494180910f141e05340a48abf18ed283e2928a0f09b525162238d0517b50f9e4a284d7106620ec81c87e907ce31aa8a4c6bf0c79312e17e8c4a87cf0b0415683e6928b148c4a2906684f70c8c13d8202820306cc0db8100a28f131489b51458e4e1ca43755143840644fe35a86b90bca214a89cc63d226f0a9433851338a46135a204d0b3211a297c204899ca263139c8924b6387fe00645b1512b8d96) (ReplayFast.packedGroup 6 0x5160e3896102a2042c49281c5000a23cc04982690fb21fec4c081b312221f743eb81b904d625d44c084b713961ca41c38145085625b419d80db120909ae4c0896102a20014479810b124a024c1d4885f038a0f2c18a89cd1cd23a1409e83bd1899042e4b08151000a23cc0dc8113075212041a3810b02c630641d182bf2092238a085c1c511be2734085826b0ca6195c4e389ab097e4262085c8df139a1c9c4c083a90902071c3ed87d90fae1fcc3fd8369070a0f240d381ad07fa042c18f85ff06fe2414215836b06920d0462689c90ab225b21c2c2bf07510da61d481c7038a0f8419a81a701ee0c34464434782a2044c1d48481038e07141bd836f06ea435c1fe81ad01ee0cd418685eb12ea26ac18280970fea1f74134415187520eec1d683b9139a2604492837b11bd00160a88961038a0014135424b8226092a0a8c11302a22582002c961022600140a8c151138e092e266867082a3194c32a89cd135613042f484a0800b1f5c43f87d90fa2044c002815101a9077e1bd8162836704f41c2836882a3182425384c7099a267c4e386670c821e844e540058752044c2408953183208fc1af836f06ea0ff406781c3000a016458982491e4a3e141c8838f116a0542089c3a9038a0f8c13f83eb03be044c47982a7053e0a8c60c893f068e06cc49281a7051e3e6a0d9c3a91832254c4b081c3038a06cc1dc826b0fb2092c3e8805904920e441c789cb077b12dc4884347822623cc15389c703be25841f186530caa27345c489aa8497271c396895303861f643eb87d1032a24441c7842b0492092c19f834700ce190c4b689c9133e272c3448708832b254c0e1817b0b82170c4e5894f0722092a089c1df12c20fac13f83a9038a044c49f829d054a254c60c89c7032a249404983b904d21f7c3bc875300b201840328911133e17040bd411383be0f8c1d48113077a069c0d785671832273412884ac877b0fc408985c503be25840e1892501260ef46d045c580861f3c48243bd83be25840e2827f124a024c1dc82690fae044c10281b9049e254c0ed8c491cc60ef44ba80f9067224145f8842a83b7093c0ed43bd92a6077c4b081c504fe249404983b904d21f5c0898205037202d41d48c49077a0ad44b68389092b0cfc21543bd92a6077c4b0892507720ea442f898107060ef2089c20503be258413f83a90386071414784950b8a39c41278953183206544928c49022517160ef8961012e024c4d589250bd6046408a84a120ba03aa24ac0f703be258413f81c3038e07144ba83b306720c143fa87c90fba085410b82690086011c30e8097012624144c689ab124a04243c684bd017e11b2147c02f063607ea089c3b901ee044c3e18bf1120906560ef896107c60ea466188df035a27342e285eb0bce1ffc4d589bf092a2442089c0f70372071404983b904d21f0c3ef87d7120a1e9c21581950672174c4ba8113137d077e1f181df051e1c8c4e645d59ea63d543868f4e877b23cc49f81b90752070c0e2876112da0b7478f8e7102fe3aea147c3e303be0a5414c88f3052e24fc14d89c70e5a17540d68925077a254c1d485d90fa6241407c828f12ea0e241c18d0312d91f4e1d48295053223cc14b893f0536271c39681b912a62fc43b0896d05ba30c23e7c04721b626323b0c27f0386071c19f91048bb317641de88f30372254c13f81c3038a1f0c4828bf10f9e25b419f842b0ec22c2c3e487d3032a085405b82488f9f254c13f88f3077a1f0c4828bf1150217641de81b90752070c03082490f9e1f44585912903220ce409e89751a070ad44c04bf187120e3c4b68a8181b624423e1c3a90386071c0e28043068a0a3c10a838907061f0c4b6898117ea0ad4464c30512e917564a983a906f6217c4c081af0e460e0c4e682bf0762042c147890483bf0ea40ef885f0bd617b42ea89cc83bf0a644798297052a09bc1d488c915021ffc492897b003a2fc416e81de97e3070c0e28f1f1ce202540bf89ab1d7600c407548c98bfa254c1f583a9038607140bd891100c238b416e8bba8fff0f8c0d385fd07d62fc40bd45d593560a6468188f2895b0fac0e285fd0b8a17ac2f389ab09ca26fc681817b122212544b0826f05360a544e389530ca2018471c4495895a09fc0e181c5012e0eec32b826b0fbe1f743bc87ff1192030c24a85d500c2148c4a9824f1cf1340e1d481c320aa30c44b080970cae39ea618c1c3038a09bc7a34bf18bce26fc1d484e50bda27342f589ab038607146818c310d4225d418d8115001a007c2208bf11e91340e1d48ccf863e1af2618c1c5186209bc7cf4c3192c2025c32b8eb498330dec11f4bf18a4640ea5d9c3750e412d6600582df05762c9659282bc966313840058a7295df0f1c14d83fc8daf15dc36b40a9810a1304054872e957f16c42b485db0c052a7e19c821894e729cc2104a93962a1a4a539c4230c4e138a504c4f10e2d274e210841f0ad22eca473c45b183218da46cc5851b011d160e280510e89235e0b88a489123008c855436d820e136c1d785cd06d9220e22482090f3d21c60e18cce90c3100c5ac48378032274a41ac401215918c620186308bf31004831428f851e17e23e2c02d20f9083e01788d6841b083c10691088c930d54178451d8afe05921b0c1051a0a40ca097c12711b1040e0e383610a4a1fb409781030a39)))) (q (q (ReplayFast.packedGroup 6 0x1411f813d05a20d340ee81e4800b0ea400280c501b2071c0858481052209e20e3c2d7057904f606c8981000a0314085808d075212044b0823f049e094c0ee83fd0796273409e819583ae0af209ec3ad0752071c0e2893f1aea0a0c3818269139631343ec83870ff60daa06cc0c5021600141d4848106de0dd40ca80d9027a09e41fe81b3843a076a0cac3a9056a0dd41b7837b09020c7c187827907fa093c0f081e70546002c0a8c0ab170202ba09ec10b07520dd4062800501b20cc4089c02920d9036606c896102260eec1dc824a8227042c1a6893f01b22584141834f120a06dc1a889c90e560cd41d482b512da001404681c504d204f43eb89cb085612dc1c5891081b3042c1a683a9056a0b34062c3a90216036415a896d06ea0dbc0d98005011a12040e181c502260c7c18783fd018a254c7a68195138e0a9c1528151127d06563218645139643c44cf415191e6070c0e285c51b85031613f848103860714569829f054224fc47989c7067e171425c8215018a1de43e54113875203641ba81b3038607140a88f5281b306cc08583a9038607147a780d907960c640ca40d987520af406c81b3021600141d48481038607141a5827905b6044a06cc981000a070c0e281b3196232b4085808d075212044b0823f075a05447a9831f061e091c49f828304d21f7c3eb8779049225b41ce83fd053e0a8447989c70b8a0362124c3810929091e1d4823f0902185415e41b3821600141d48481062a09dc0d9823f157218540fdc2bd075106ce002827700560ea4085831b06160c54538848103860dec1b783fd03663b147c181fb0b4202ac10bc2a3157107ee0e184e5137e149c7c041b382160ea418a830b09020dbc1fe837b000a29c413b871f139a258418d86570ca626ac4e382a71702233a085c0050f7206cc1d4810b05720dd40fd81518d3207140e18f551e9e1c7c0a841fb92ea07ec4b083b3021625b419b8005011a071c0e283070fea1f7413482810476254a0fdc10b075208f415c41959ea63d540a8c70d1399042e19d8975032a06cc0e281c3000a09dc6568cb102160ea424082790eaa044e1d08f511e9a2c844e5410b800a0ea4240836f02260b2c11b833506aa0b541a98953120a24fc085828917ea10ac1c8838f139605444884195800a1ee400281b303f60d4c0ca827f045506560d981c5000a07ec1a9897512c20ecc04682690fbe1f643bc87d1042e06541f1822a832b0d4c1d48481038618544a98c19047e09241b7805907fa0a94151819511e6018448842178366001404683a90902070c0e2837f070a0dd456983fd12a60a941518f4d138e23cc123875283f725d44b083b3011a0ea40e181c7038a24fc141833904d21f6c25287f3042e0c1c0fd82d307520b8434c861d0386071436c8f510d8227220fdc02b03f506ce1d482dd0365092e1828924836725d4002808d07521204205814506ea044c164890503661f6c125896104f208dc1ac81e0849712040e28269049609fc1fe41b3859224144ba8145022625b419b81c7038a1fcc1838699050e0d740d989c9124a1a74182c58113990a1e4ba8145038e25b419b90f307520dd4205848103860ff41278286859325d40a2811307520dd44b68337081600140468481038a06dc164827907fa258413f824f04d2254c0f087d707120a94215872d138d0b264ba8145022625b419b8005011a070c0e3810b0fea1fc43ee910d0496258411b82878592254a125c3f1038a09a41418287050a24fc4e388f304521334896411387520dd41db83b5139a24942f6872282170ea41ba837b038e07140d98305124a03dc07e81ab0bce26fa002c3a90216092c205810b07520b741258145022612041d4837507fa042c002823705a24212166c23703c1092e0898005078e12041d4810b04960ff4148c2d1069a2572125c3c705ae44d44ae414585720ea209ec1c3038e0e3433c82cc821704f408983a90902070c125810b06160c741fe836f130205141d0871f139a31347bf41458752044c09e84810496042c18583fd06de0af2085c24b027a05140028113075212040e181c712ea0a4449283b5070a0dbc11b83fd12a60cd40d987f50fe21f24886810b12da0b261c482c882170cd41da81c3038a0d541ab8353120a272449f80f90e56085c3e1862102150a4609e81130752120414882b706760b641fe433b85a60ea2148c3a9027a25d400281130902070c1bd836f21ae30e466588df07fa00bc18889bf0c0217ac4e68123225a26ac350835d138e1adc3288f82849704f4002811304f905462e18704827b00141d481c3038a0dd41e68275079e260442f89251e3e273409e8911096e31347aa4145828a23cc1458953047200120a2c1130496271c146829112a624fc0a28255019d05160028237075212040a281f304ea185415b4145800a08dc08983a9045620141a682b6800b25840028287050a042e4e3824b11e500164b0815102260ea424081c3038a0014479810b124a024c13487db094a1fcc0a2836f06ea0ff419a81b312ea0d341a7893f120a010c10a41b3866a0ea40e381c5060a0c1c07f80f90d3226fc482835d13921a744e685e5176505164b081c502a20014479810b124a024c13487d90ff61f5c0dc81130902071c4c081b3122209ac25b89cb0e520e1c2158335028a0ff2135c3a3047d) (ReplayFast.packedGroup 6 0x15fc0b18195073e076c240885f028a0f241fe8067038609bc18d831d1832160414e82a1157212dc0ff8aff161200cc4b18f8504d207ea0edc3a905a6065638a83a880cf0ea482a806707520b440ca81db069a2eea0edc06707520b4415d419580ce0fa40ca825d04aa05ec1d482d105760d3c01180ec838f009c0f2419587520b440ed8290819b3e647c584751c6d019e1d4848100ce0654066836f06ea0ff40d98707000a15fc0e285bb0495033603383a9019a071a125c4e30429071e0e38702832b41541d4406787524154033414595e20ea2033c3a9028a019c125819503660e1418a81c7225d065600281c5042a092c0a280670c0200142bf83a909ca0afc2f185e5032a0f1c11f8c57038a258c7cd424b828a019c1d482dd07520dd4240836f07fa06cc002857f038a0aec10a819589ca14e429b8330828b00142bf83a90902071482682df0d2215cc066836f06ea0ff412781b30496089c10a86dd05761abc27240cd87520b7c15e406787521204033824f04a60ff41ba80cd078e0b740a240cd87520dd4127800503ba06541d480cd062a07f2066c57f0752071410a8f9b09ca138c15f800d0ad20c5c2a987a50632154421b843512c618f433740678752019c03ac36f038d019e03383a9090206cc1fe837515bd019e002857f0902071403a821509ca138c12e85690c06019c25d84c7098a03344008483004e078c1d481c509023e6c143823d052e27b2143c3a9047e258c1ba8722819b0ea40bd801f05ba079a033c25d0752019c0bd801f05ba320404382bb019a1842033c1c50852019c7d0425d800a15fc0e28bd30429019e0e28f991c6e1bcc03342159f2a3e842c28f2880eb07147ce4005800a08541d4807506ea0dbc24081b307fa0b440edc21f04760782033c9151346019c4ab4005850e00140e28e36811312fc6684005800a0ea403a837b03b6097410a8255003e0224153c5b70b290a1e1d4807506f60dbc0028059211208540ed83a905ba338c837425d8b661652125c2df03c1038e3e0853f063e060c0718120848f1bbc4598876842b07140e18f4703b60ea403a837506f6001410a88a7035a085e18d87b8842b091c1d4807506ea0dbc2408215119e092c185821707f9092e12387b90429091e03a85a30009085603a823d03b60ea403a837506de0dec00284810496091c8808033061616540ff83fd18ea0a9415182148497076c1d4807506ea0dbc1bd800509020c6c017811d051e0d64125424784ba091c0ed83a900ea0dd41b7837b000a12042a8831d0f521ad40fe835704970ff415282a3049509760ed83a900ea0dec00286070b29091e0ed83a900ea0dec1af81c30dfe0b3412e848b094212fc26084bd03160a1c13482471cfe3b1c793878702fe24c43298928850f070c49189c512be27044778653012639ea123c1c304d20a1c73082471d910a1e0e185291e423dc460b8e7484bb0ea416686ff0386268414341db875201d41ba836f06f6001424081c30bfa17742ef85e10bb60b5c0ed82bb04ba28ec64286ff059a0c2c1fe826f050f0b2413489631676234473a888b1cc109a67628f830a523daa12ec075000a17742ef85e10bb60b5c30083a906ea0dec1af84811e3e0a9c13482cb04b909a603a80050bba177c2f085db05ae0ea40ed82bb03860714186830f069e3aec1348286854f070c0e28305054e39c459988d0854f2ccc05841db875201d415a82d300ea00142ee85df0bc2176c16b83a906ea0dbc1bd835f09020ff40ed82a7059609bc12e8f1e854f070c0e281fd060a0a9c05888d11ce10c160e181c512c63d3a0edc5e10bba0a5c15182a50162076a16bc3a905ba0ea41ba836f0902071415d823b17760d341fe829705460a9405888d112c6087474141b384de06ca166c31d0d790b260e18923135227144af8657013639ea12ec1c3038a39c47a783a904be09f414d829905923aec12e82cd136a333c13442cd838607147a78491012a3d1447f873304d10976498825d123d0b260bf878712620976328892883f7270c4e286e312fd042e15f908f057901d608581c3038a3d1c1d4807504ea09bc24081fb07fa0c2c12e41fb83f60b641d4429187520b441858144850f24c448480fb138909a60e181c50ba9097616982b6827b0c6c15f40e5838607147a34075800a0ea40e181c5021604f415f80750bc20f2407281af06363d1a072c3a9027a306400282bd09020afc03a83c90c2a042c0e181c515723d1a03ac3a918320af41ce9049057e042c0e181c502ba01d407288cf015602c47a68f4f005a177424d88051b8612fc25e89190c76198c7a540e5873a120413480e507fa0a840ed4075853e01d412e40e58b6e163c1ce848104d20ff415080e484d30ea40e181c507960c5418c8f551e9e39c47a982478e1a25a45ba893081cb085407580e901ca167c270413d827a001210ac3a9038607144688e7b1ce2258c18e872083b7070c123413d87520afc15e834b027a076c0858481038608fc1ce83fd053e0a8410a824b048f17742ef82468497070c2ca872318ea091e46889631cf5085605580b1005a177453c859483b70afc2f085a1036a338c270413d87be042c1d481c3038a0afc15e88dd07960c5418c8f551e9a3d3c7a9870d13ba1bcc1708f50821732041d440d982ba03161e482be800b0ea408580c501b2)) (q (ReplayFast.packedGroup 6 0x38c0df831f0242146443f881d210e220c40c90612082208401e80290016060c1608401121e22ac45a81cf1b061cda0e7c8b5032a243c0e081bd1002288c64a8241039d22d60ca890f038206f400880131836200464a48ab838206f46798c710f1a00440098c3d10023332441c195041e243c64b8ce119e633c243fc19503760c7c0df8bd9024120d620087fb03d906560ca8cfa8c87181430b849b0c851fee81c87368fef24ec4868c43110631423f9c93b121a310c3568c50839f08240e741fb880607ea390c93b1989167e01481c103760f543fb80ac893b4104344432b8036074a0fdc87f09b506563f988b50b2e06ec0df832b032a0c9c17981bb037a22ac2cf8c991aa20bcc2cf8c99011a34d430281c10376185c1f289110afe127469c87211a5e1fec3868a1103f5167e5f9883500aa167c1b38d388b3f0acc3f3867907fe167a455c1c10376233c62a4835802a167e4868d0e865722d42cb87f319aa20d4195802918aa22ac45a85970fe6335441a89090b3d0cae45a82ab07e606ec1f281bf0656047a41ac7f3116a06ec0df82f305fe20d4090491589ba04822cfc59f20652176200885c8fe722d448a87f3037606fc005811d026e1374179800f117610040de80f1058219e459547f3922a22d40dd81bd037e1fcc17984011ad2216a3f9c7f30241245615583ed07ca018c1be8911837606f40af490d837a06fc2838a76921322d415583f303760f940df800b026e0cae08e853f0655241601780be91ff106427148f3814243440f647af86be1eba231c0130412118c0e948ef89e2249a43bc81b002621da471c1bd037e0b044aa8d0891bf08240f648b58fe222d246cccf70e6d23264648be091a3014c12e48c98922302245ac2ab0d3522ae3f1903920f634ba453c4590841222e0088678910b05740af835f156921fe004883a90ef19e43f3469b8c0a1a6a42ec009121920d62cb853f1a6920a6607853f17fd201630281bb037a1834031815d0b2100f60dd81bf100900e611081fc806f07040df803913fe00dc5154039838206fc01e803913cd201618f811c8fff2c143fec89b0ddd1fee69184911a9d1fde12f8d888feb2ba400488208fe7137407747f18c0a06ec0de860d0b1e057a3f6c4031a7d118e33c87b2800b0014231425d800a09723c5c0050f151fae0028c008fbf00145b147dd800a437a3edc00516ad1f6600288288faf00145b247d3800a34aa3e8c00521ed1e4600287908f9f00143fe47cb800a414a3e4c00515411f0e00290688f4f001458c47a3800a411a3d0c00515c11e360028ab68f0f001441a4773800a1fb23b0c0051a591d560028bc88ea7001450c4743800a2df23a0c0051c8105ae002816a8cb7001432d418d800a0632351c0050d451cfe0028cc88e7700143a04737800a1cea394c0050e6d1c9e002873e8e0b00143a146f5800a1e8a377c00520c91b660028a068d43001481f461b800a186a344c005217119e600290ac801300140044671800a2212333c00510b91916248842e8c8707040dd8d548bdb001459645d9800a36022eac4050b8b185c306847e8b3f0b0442d4575800a26922acc00511b115460e081bb15361544501809b13f115460e081bb0ee5140605580b1005a126a266c1330a1e03ba25cc4ad161a411430144ad8a1a144c30144a58fee1b1a24ac031176112061ad8429853a08ca205cc3f0ab6116451981c6877b1c3432c42d1843e0b444d843b78ae62c521dac44b0c5a273c21640c5878603121d4c2dd05750e7e2bf80de87230c7450a87a8871b177c272438b863a0dfa1c3c6dd0fd60e162b984e086ff080414b820286d700cc23343698e0623741488706869315bc2ba84e0859b1ad4166856d14650d1e110816886830a8c06b433b83ae1a5219ac5690b76180a186c02902450c1e79991231fd50c161e38a7485af07fc19442cb84f209dc19482cb03590b2612a823e856b0b7c59242a1856a2c8c27142918a02138a143c211089601ea134c34b1155097620190ac848f002c63341fb90561c3412341db861e0b4c15d412f8eba45ac027812f081d070e193802f040105ee07680f30b7a05ea0d3c5231559051600982091afe074a072c22303f9019e7978fd70b0a3f8a002c0050afe0ea424081c300ce051407281a909ca069c15d82bf06de0dd40ed81fb220207f41a983fd054a3de487780eb12c507ee1d481a7057e0dd41b782bb01ca1204137898283b7069c3dc80e4834f070c0028067028a06a42bf84e509c615a40d380e50902076c13b802b0166233c2f181fb0982126c3018ab90862140415185530c6e2a8a0edc1c3028a019c79183a9038600140338145035215fc27287a501ca0c7418d81a704ba3b0473b817f1262076c7bc425d8386019c7bf41db8e1a3df20d6c2d9057906a67918f7f0b0a3dca0d3c0e5028a0ea40ed81a9062a0c6c0d341a9828a03940ed81a90bce06b413a826f034e00bc09183a909021e3c15f83550de906b60a280e503b606a4300825d0386019c7bc88df12c606b457181a6835b0f8c33841a9835a332c4d681a884bb03ac57f85eb199644020edc0e5028a019c1d481c314e216047bc81db0bd61ee4125c315063606aa0fdc4bf157219c4111866c83b700ac13b8963038b2cec0574195805e0472072c06701c905160e281c300ce3d1c1d4837b000a) (q (ReplayFast.packedGroup 6 0x65464e8d13032a181430685950aa200646ae85931a7e138c27387d71a91164e09d81bb037e16140fd8ac101f628e22a8c4751a91152664e8c5b1a7e04ec2ac8d5c832b243c0ca420f8a4e07ea0e7c93b183906560dd81bd032a354468981951222073c67d813b117618140de83e5037e2fe42f687e718ee0acc1588d5905e60b0407884dd212d073e3f881958c0a0fb430683e506fa1654031413b8076320a020c01d038206f402041378f6a1bd208dc15d02be0d7c2bf88e281c715fc48840418baa021201fc443101d00f681c8688807700ec0ca890f037606fc01f831f01c600f424a812117fe00a45f9851917ce304c2c288c9214100fe01d8195121e1814306803f026e304c08d85930082216a08dc03b037e06ec0ca811f00522f840188bf3181e243c5f381c109ca2ffc2c28ae50a462b2c04a8a12807f06543098605007e002c018811b0a920aec020c2c1032a00ec0de81bf127603bc48682e117d2139c3648bee807f146401d8c0f008206ec0df811d05e600ec01f87bd113604b4609403f837606fc08e82f3007e00ec0e0907b206a097c0558be0808300ec604403f807606541078bea80770654107803b0276336a01dc1cf032a083c1f981c107ee06fc01f803b0082190c4f2413b905204ec0dd81950062165c0e78443121e18140e086170c1a10f42c98063047a343209dc1cf032a243c30281c1037606f430681bf0aa204ec023804913c2278c09f89eb0b26167c49d8cb88b3f073c0ca84490b3d04ee0ca820f07e60fdc09d8643927608aa1c9c4e7101d04ee2a88195121e18140e081bb037a183432181cf032a06ec0de81bf008a2874512813b127632e441a83931a0d15460e7820907ee065410783f3039208ac4878605038206ec0de860d0aa20114321c9ef13ea04fc2ca8a008aa306544878605037606f430681bf143a289409f859514590e4e0dd81bf1211073e0ca820f121e0fcc0e081bd07ee06fc0e78393127608ac2a8801d01de216c0428a23058209044bd80310052326466a8cb91016315402a8209002624e43d1455187ee065410783f3072624ec11581cf121e0704321808d1b061c846128cd50aa232e405b820911aa1e32390c195121e190c0468d83072624ec10783f303760fb41fb83e5037e165c018811d05e61c846178c21183a100c104801311b11e3602687570e511c863218393016e00440dd81bf032a00c408e82f3023e14642cb8721121e02346c1893b041e1e7c3c68ce108061c1484388828f1b08243c6479f837e06ec018811f0a32165c66281fb0b0a33323c6d15303dd1c861c98643032a24ec0e7820f121e06ec0df8c971932306c45a8c95006202dc104811d009a0bcc3ae905e8c87073c0ca890f0e4232643218c408e43065410781cf0c2618140e081bb037e1c8401483d5007a047c08e825f05e6190c6128cd50a92243481a8d0f0fb61efa390c19512760e4c0e7820f121e06ec0df8c551b0630546238c430b2e00c4008820918c2047412e82f320bd17e602a825c8727073c2fc801d072517e60e78bf3039e17e40ca890f037606fc2cb8031023e14643218d83032a243c5f38bff03f6161460946438376165c0e083d5047a20122fcc00f07251546612801719710e4e006803117e5073e0ca86130c0a06ec0df81cf07260bcc6ad85f90aa2190c49d8be88c87006c45545518aa206ec0df839305e6048428c887e8bf320a42a881cf037606fc1c982f30242146421688210c2618146ad878d032a004c00a859f9276243465b4551837606fc1c982f3023a00a400581cf0c2618146ad8be1032a083c623872114890e4e0ca820f084a15443218195041e0e4c2a8893b195e004c41480550b3e146442e459f8aa2065410785f919c22434669893b195e0e4c00984e109ce1d1c2488ce88aa30e4c2fc81bb037e167c28c8137023e00a42a88c6109c21c86273819510b60b043f945518b3e14641c985f90e42208457484910aa217e44868d668aa30e4c0ca820f0bf2167c28c872110422ba424581bf0376047c01484250c26185c1fb83e508ca09f42a84721832a243c302860d0e9607bc10487210b2a13922cfc3930bf210940ca86130c2e10b43cf882104121d2c81a88450b3e1fdc232890d0e411fde0e081bb141a024c55e459f8b3e06543fb8c60908b0e4c2cf81cf084a065430986050a921fdc30984250c0a073c2a4842d10421d2c81a825f0b3e185c4868465108a15421c9c5f917fe0e4c0ca820f037606fc5f08beb121300a46b0859e8c87190c6234393832a0e4c28c813709c2139c49d890d10b614245f48bef05821b2660586c918090e4e0ca820f17d60e4c60448ab921a2fba43fc42d10421e34414459f837606fc014859f05e60472414c195121e32722fcc1cf084a0654107890f0c2618140e081bb037a06fc26885491ab6047c17980291052325c5f38c41116a32ac2918c350f3e2084104874b192a40d44008af51b0617e2414c1cf1052148c6ac4829905206fc0dd8613084a18140e784d10a92047c014842d103a208484388aa9053073c6078523186a20748438908839f065448781bb037e1a6418f81210a3221fc40e9087039e2f9c414890999e6304a0e7c1bb032a038c43f8821007a00a448783f3038206f41f683f707ca073c6378c610f1a00440098c2f100233120e7c1bb032a) (ReplayFast.packedGroup 6 0xcc4c649ed898a183247fc505083623fc21049eb95d61ae24f4c5b9039d279e3ac804a93cb00c483649e3844225a24f0c2e1030527762de851693a70b8415d489f8f06227a4e7c2e10f51273645e82f08363005400d81b11b95272e00a8dca84f700ac13d47f3877e0f240ae47f1888e1fc2134c015003236620d8c0150032366400a800f139609540d990cf059243f43ce884f03ce175410282dd04d2440c1e289ad0f722e346fc81b11b5238547088e13092228820d8c015080a000c30d86f521661fa438f8daf1bca1fcc0d849cb801e06cc13a85d48e3f095400782c906be2bb2372c3030dc90f3e4138b7b117108de11b83cf05a21c8c877871f0bfe0c745378bad181a1b7a11bc3cf05a208dc03b82b9063a1c7a168c30b05a11db602880b70eda1cda4e4c17d0a3204924e3c00b138b14ec4e1c4e5138313844dfc44120ba17742d88ca1039d26d61e2872284d30e5413449b18bba12ec0e74909899624224d5c5770db526a631e90c10c71269620187369347178c306477f88b214ec21f84390016229c3cf84e486c31dfc3f28360933f1b2c86e85bb0d2113661df81e703ca0d3426c403f89ce00fa4c6cb6f172e11644c1c5e30a0126061188afd18ed0d7602a817f0a4a4162069c693004a020407982bb06ba034c86d497f88ea2de24bac6c119da1a224b6c31706ea0ada309c02314fa07940f3829d038106460c881ec83f307e4309496980462c9a4b1c2a3019d258617f8bd692bf0bbc44084f90d2925761ac82328a03009420f8421097612b2099cbc7031612ec280411f80621bec08f813308d91e9e23a87a687ab0f5442d80b292af1ecc195464f88ea0914327495582be0f0c0b14953803a05c424f90510786057a4a7c519105e103a49fc3eb07e20bc249dc475048a3492498c20b065524a6223844f1bf502a600580a8924f11ec2d349258b162f4a491c683123f212c36c47858f0a3c0c29e8ff48f0b14ec29f8eec8ba728a40774191812e0132054c171015105be18d910081f705bc1d785d301f61e145858190817b0e541df80bc874f0e9c07a40d58996035208ac11515e521fe2b5843110fd24661ac822a9223229c8418de700160d6c5af8b6e921f177c2c74037806e3032486c35b038119ce152867288c3118421046738c6619ca484c3e907d6436c06b80d5120700a44bd48f38a7a137a471c35d0af643621e1c3c3035d23662dc88c98986073a45dc57b06ba1b6a396c72d145d22d636f822f04660a74440489984060f3408e812505ba2262455c395078207022a4c02f06361522442c663174e193442888689107009c01981ff147a071c0f18613878e184a43fc4bd08d52176200849d18691816282860490b713041a0484587d60f7c13e823e906b2a7463b48299ac61bba402c49104ca23ca3fbcf011d820b1c76a47f39bbe111c6f047f1893a2ba23f6c57f02c5185601285070c291f5e4d0905d0bba073a3cfc5dd0b6213ec2cf81cf07ee2e523c6c03114a114ce018880d207a14f429985dd0c5e41742c581ce8e4317842f384e48dcb40d485b81068d930944137823e814f198c05386888d3712ec321c45f083d18be2708a5909c9189e28286148867107c23d84328c330fa41a9817a8c2b185427042b5857e0aec8818395038100de01b82b48c2f00dc5ac4615806e29ca165c0370595184e01b90b0860b00dc182460d806e274a256c03709590cd601b83348c1700dc57744b9806e12e2302c0371661180e01b8abe84d300dc13445d5806e240a243c037090d171601b90bc8b3f00dc83f4511806e144212cc03704b1165e01b862e84f300dc13c4593806e189a2a4c0371945140601b8b8e89b300dc5694077806e01da219c0370dc90ff601b843287ef00dc30c43f3806e452a1f6c0370c290f9601b860a839f00dc30141c1806e0ff20dfc015150506f618f82be8377067c65a415587fe04ee208811ba09e1b6207fc5390b1a1392071cbaf0b95017e221842080830814025403780be00da01dc24514b900de01b8041100a0d7c11e87ed00761522031c49d14d501064868040806f00dc0078a2300821814306890d00be164411d806280bf010448687f0807718140e081bb0c2e140201bc0370076017c00b801117d1017e01d8597183900ee020800f07e606ec0de83ed07ee0f940df890d127600ec6118c2f0d36046c076403b92760104486800f027600ec309860500222ffc0aa869b08b2038c5f9854b0b26149407f805e82ab010440784e70b8900de2cf80371276010448681550d35038e00781bf037a03bc27380ed058224ec020890d05e62ffc5f690330fce423407184d882ab003c0df81bd01da03bc27382c1127601044868011037624440ae857f06be073a02fc1c1037a29a402f8a0481ff04ec0e081bb037a06fc07f815500be27a20e7cbff1a122fb201bc59f0baa30940e481cf22b2308c5ee813b00760fcc1fb83e518420ca411982fd006d1756020859f07e60fb41fb83e5121a30bc6198425008204ec309861717ba11ac225880f09ce2d822e2c1bb037a06fc486893b17fe2fb434d80ed058222122c9c13b0076184c30284250a4a152c2c9459f997e005c2cbc01317b9164e0e081bb037a27ec02f8a528aa3142417086948083171402041958a4a19c2020cd13032a01046144195832a15440298c9c8aa3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4012496c3ff178a00845ff4625931a2f12310c62113a2265431189468c43188449c861f128518863128621132519de496809511f619dc47e492d925a19dc4974c0588aa108420d800b09762e6258ed00d1eea09147294b05806602fa55ac5411569287e22c8b1481eb287c07a40d7815e035c65483e318e5224e386897c8daf0ffc7ef84431fc2116c2658fd90dae1b045828bf311f6224c0218b1c856b0ffc179830306023e2c7d48a3d06fe2d6415a4c03920230063868fdc97ff100c7288dfd016e3a925fcc40107fe141c7ea4bf3820a227c3534bf18cb62d5442e4bef940e12446b2456d8ace15b21bbc4e106ee13921efd05d07be10fa5f6c7f90a760ddc270447788ea11da5eec019002a363a515c01b002a36aa4f3c0fd13cd223e4478a2b17ba084c7c646879d9636c41088ee481df03d434380ee8c6718cc2574beb857e0e5415d4be98bfe176c236843897cf0c0c6458c450d512f961ff811b08192f865f080170022371a5f0ce2f002636525eec20914552f666d68dd7020636f2343c3550d0d2f4e104832a88ef2edc206445d9c6a13c471743df88ba073a1dfc3c7077e0f8c1ef8476843b087410f81c0900b081455c45d780a202dc40245538aa60d444d5843e8927175c249490d853a24325e7ca5f16aa26725e4d101047a0afa5e2c4031fad2eee1058a50976b09bc1b781c0814f1c34053437780660dda528c3ff0db21bd4830874b14a12ece6bd81ee97632a4c3f78b4a975f13c48aa43b584260ed24f5c51913d52ea622186fc972b146426a4b8f858221525c0c3cb09c9034e17080d296fb112461d4b7b8a462de6503908d19e50dc616c837096ef112454644a58d060eac19ec33d0949235e00e88d6883b008423d841c96eb0d6482590da96cb10f450c48ab8aca04aa1a9c35311552d8e12b884496c30d3c86c4b59869a0d4c15d40d1898e03425abc311044a1b4435c8acb0c7a2d0e2b5854a81c711d412280e3115d0a2e1f1828a815302a44bd4b33889e2f12598c37503b607023fec6c10ffa1a924c1c033087a260c21f4231892208c2596c58102ba0594487c5b7121d1d061008203040a097c3a0428b8546054202dc05b05162d0254bc45719bd282e1ac8a968e831d04505816a9657080c5678aa307c60cb24a0c997128210f2593c5270602041a358c5190d612c9640a865c9647004c6d84b2185fe2be22f3c2fd0bcd18de31e91470c6d2c661088d3a962b44e431b48bb810222ea1ccc39901e92c2e64682ff040a1a9435f863e87971b2c86686b907962dda580c2c715252bf601986d28967112c108884d09652be60098af88b23177446c84e10b212bd608290b720690dde2d88ca106ed2bbe1108a3c89b3008c16e84d919012bb60128bce95d700940b8895302be18042f5872f0872430c8744a938426004c0e943d580520f523fac4010fe9143e2878a9295c7100c6be49f9880227e2327c0190c9d1db6008876c916b0d6c45a41bb8c0206ea165c3c705950b3618e82cc8973007425c4559880615620a4c40102912a162018a8491170a748b447d78802222a069c51501a50dde01987d681b30ddc06c45d580461752488c01d12212b8600d840e95bf0e6c46e49b18b6626c246cc57111b1247600d891c841b082410645d583661752569c6cb0d1e0e8486e4acb8d72179435a46d5844a1b5431c4ac18996445a51aca35147109660e08259044e2a3a52dc5250ee5179e1808f8e80934104024842c8adb1af435a8a5b1432179c2b681ce809340e43be8105009207ba55fc245147d2af62489016956f12fc2504ab58a62073a556c5090d292a862618081090524fe49f867c81bb03740ae4a9d9dba0bfc78e4a9b9e160bfc76b4a9586063f4a1e0c40304ba349a03bc3c100ed1e4620187908b2316cc2ee8590911f28ac6f7820b1ba5031e895888f018d2a0e29d843895032ea45034a778b1a073a53ac31f037a14fc39ac5a30d791b4e3d4831d0e690f36018905c824b1bf42a38031064e061454a81250c6a0f3436945d386460c4c0e043998ba6138216dc2d505b607020acc2e1057a135428480df01e21cf40ac85b7073129ce3318443132e250c0b54a69a2d642346014a678db2198c85f44bd954a2dcc25e84ac94b30bbc8374a538896359450345738ae6118215bc37b056d29460f78d7b0655291625b8690947300cc0ff489986360dfc44c81c09467009c855491182e2020a369c7330a8e2e2435b46cf88b218dc36986cf0ae6244234dc4590d3528be2008752815f02b453380ae8e130f3458043a78102009420e85bf17ca0e9c3844a2d8bfe181c2c74a2b9b8e3d841088f4294530f240e04a258412082c7074a23858e1b64425868087eb135c1fa867e944300bc50ec31b14212866300860f0a9510ce0108432942b002c2ee85e1016508ae36580c70c7a0a941154a1388061b624fac2650e811e7e3998547138e1f0481e879f13e9018e201806294230aec39ac735057d283628284e2940f100430d448185de22044b484810d25281635c86b5078a43ba39ac37f040633fc45544dd82e21cd20acc4dd02b203c2501c53509fe073a48fc91f1685280601282dd09b3136415d49ff804e229a4fdc421018e131428847cb80321f2a4fcc61b09222ed24a7c447129e2d3234dc43f087a1a6c4d149f580623284299898493df) (ReplayFast.packedGroup 6 0x2f1407784c50b85150e02384030802150c7f5443b88060ffc5e284011fd62e5c21d84c301de110221dc3ff178a100c2008feb172e10ec5b280ee808f1584283804709c10fee01483fa8adf16cc2dc84de808f1584023802d172e2e6407740478ac22fe42b7847b1542011a2b7c5610ade0112023c4010c12130c26380471bf115be2c984e28ac30ffc2008fd5005a25ec2414543805a1102023c4011fee02b47f78ff30e021bcc47e8999008e252204dc09b012e234a27cc4c710b113d60018b190422454a265c8eb11f21944480446d935e24ac04a88f888a313e438383a110cd10de28384de883b23e4472861f11f510665b78a1f001615ca0acc00b16dd03be0778403080218547f540ef808a104c20a856b0862056429a853d01de073a0acc0450826110c056840302b22ad42df8dfd2002402c80183a7129210dc3799006874f084c1088f7311063e520acc403200219b42e14045815a100c58385690c0610642dc81cf134601140ac8a03178e2ad42a190011f2a402477c83030cda1884672897712e2188c49b4159880610047f588ff0a6e16ea022cb070b7215a40e785e50832268c301846f015a14641d38a03178e379c55a85430c7a198459d86bf0806402c8018f951bfa402477c830317e61a9c0228159112e1b8454443a7960e100c2008bf91fd50ad6005860c808b23d4022898e82b31a544cd4105816e238207cc0950dc902b620e856107fe03e429d8fe10a7a3b8c1d3802d015a0ad431984311fc6081428c91151fba1c345f389b712fa27647c5865503e625aa056c0ad083a0ffc07c85610a763f8429e8ee3074e14d42958fe31fb6081428c846d222a3f7424b859f0e1a0cd489b85b913b2277c32089a6815b10741ff80f90ac214ec7f08fe31fb604141d3820508061004056859b0c12056488a8fdd226e1c34485899b137a27642b286630cca1144412911309e9056610280f9074e041420e80ad0ac214f429a84310ac2138c0bc8609005a162c06b40ad87fe158429d8fe10a7a3b8c01685350a563f8c00185190b3e073c23684cb1bd60ad436b80df02b216547d480ad20da055c7af8b8f01e1156e016859f1732073a22fc45f1e0104161d3856f06b204142ad8021209643622adc105024e0e9c07c82050802000c2ad8fef1c9e171c0148df910da110c02787590f5a22bc8368f648b8f0d64513455b86b215bc29e90d8820b049c1d380f907fe14642b08fe30a7a14ec0168ee31fc23f7415a812d113e04121d3c41d07fe03e42b0853b074e391474a8deb12c613fe05b83ff1fc23f8c88a8c0288db15841ff8bc708d9117e77e86f31e0903be2e080ee886b42a42da8a0c883b185407c43a781f20ffc20083a70a7614dc29f852d1fee3f547f78e9f086a3fcc3798bf90b8e182438089bb083a117c43f8ac10ab626cc47e8677012e1c244b34435804214145e884ff119210821d3c3a7086921b657680f8886b03e41ff84011bf237ac4368906886711ec66b43a781f210cc1d384351176241e295853d0a6a141c0bc841d039d22ee00e843307fe3f8c07c83a70a7a3b8c7f082050a320034019846d9f1630045f3443581f210cc1d385350a7a14ac1ff8519086a10c44368fe11dc611b415a86090dae142400e80df148e03ba436c5350a5611542e3c4ff039d0e9e07c83ff08023fdc7ea8fef1fea3fb401083a70ad611ac304847b17a22b5c7f987010b8d0e9e1d380f88b7710047f68ff51fde0ffc7ea8ff715ae3fcc37986c113b61c042dd85bf08350e9e2008fed1fea3fbc1ff8fd51fee141c04083a715ae3fcc2e3c6f30d82276a219c0f907fe10042198fd5004213fc57683ff08023f542e3845f039e176c86444ff89fe2c32219c0f90a5614f429a843308b605e40e7443381f214d421983ff1fc603e429e8ee31fc214d429582050a3244547ee870d13362f9c7c58bc7044a128486c84c112161a5602289008867116421940f9840a0ffc20184010a32402c7f58bc501f211646fe90050d2a402488a870d10da22ec01084330d36150c0198ef917ce3e5245dcbff12c62402436c459133600b483a843d10b6125c4808a1f008a22ec485469588060ffc5e284011fd603e422c854108660ffc5e2840108063fac22c900320160204012898d16e6401c453802d0b7203443798bff0e0223f207cc403200203e42008feb0d2a10d431985c38806402480185c320151a5620180f9201240041ff8bc52006402c34a900715ae1bcc36089db0e0216ec381880f07d2241a34ac3ff01022f121dec6630779170e80291150cc61c344ec40f9880603e480083ff178a08146fe808107fe2f1420184011fd6150422184550a222ad455284378b7e1a3c34a86bf058218b443687b51526257c7b940f98802100c7f585410a8e400c80590070de603e42e18033086e00b41198ea507d60a5c151870312ce23f404b89b28b8710042018feb0a8e1504298879b01f2400c80590070de6400480289410cc627444ea87010e0618241d085c312dd241e38183eb0469170e20084031fd62ad4801900b0de60b0433d85c3120e187c4ea85bb1371241e4cc85bb1315170e20084031fd62ad42a3854107fe2f1486d84ad01e2170c4dd40f98806400c80590070de63be480084011fd60f841f883e9069a0d643818979120e03e449781af005a2ca44ea89398cc6)) (q (ReplayFast.packedGroup 6 0x764234828d17aa002c4968b970112236a146c403200a07641ff8bc508023fac02290010cde0e9c14d893483b30ffc5e2840308023fac6f39001035e07620acc15917a909c602280430806000c043824104aa2dc47b941c5880610047f5802d07fe2f140229005052607145b78b97015a122c5488de6838b100c800900507fe2f140228043200606bc6fe81c504e209dc1468f95042218ac4a1844319ae08ba0e2c40308023fac8008293200a01148019127091600b40e283448527100c80284011fd621f43a58293068a0e3c0168940871f100c2008feb005a0ffc3124345880610047f5802d07fe2f140228965035e11645b780ad0c750a4e1ff8bc5080610047f5804504e209dc7ca81ed040a0a346f39001074e37f2146c40308023fac01683ff178a334424b8b970cdd07762568878827f0e6c1ec409b8a0a2f041fe841a81270d9c158404583ba011420184011fd50116021813f20ae04fc04d80931bce011420181af200237f40ecc3a7128506be20190010cc6400a049c0ad035e268409f80930932010c25e4093835e097c88080ad03162684019905d027e115c049840303b1024e022808d15fe2b0463a83f3051a194c480809312650a3604d88f9012624aa0d7c045080606bc016828c835f04fc05681af00190a360ee8f9504ca3a920eec06b027d076689e84371d4906be005802716de08ba04dc13f004a04fc021841f027e026c22c89968137010c09f84230802026c09fc04504be0ffc20184011faa3f5c09f8519015a14ec29e8fdb1fc628e47f08ee30e1a3e2c18182650d523a5444e8897005a1e04531810702fa02cc2458431077a19646168fd8827f0ffc2018fd708023f54022825f027e28e47c582651d2a00b44e283ff008a097c2008fd5027e28e47c582651d2a00b40d785810166126438e41af87fe3f84022825f08023f5409f8a391f16099474a802d08063f5c0d78fa909ca138400685b11fc628542ca870d07be30641bd894b1fb207741058f5e835f0ffc7f084011faa100c7eb804504be04fc51c8f8b05560bfc0d78533065e224c7f141af87fe3f8412f84011faa04fc51c80451fb206bc3868fe2835f0ffc7c5894b042237aa09fc3ff008a097c09f8f8b04ca3a541ff84011faa00b47c584031fae07647f081af1f5213942708b59001a16c450a83df0b2a3064445871483b300b44e241af840a0ffc2008fd50006323417f87b70f7a41843f282b306be08fc12081d11ebe0764828413f87fe03462018fd708020ddc7ea404587fe01147ee40a38c022fa204fc5710ad6138204dc4030a0e3faa022c06b008901b62d8858e80d7141c0218aa4808f02b40c5822e808b100c802404388061004023804301363fac752804500d62e7c7ca806d04ca4012036c4030136401404d840308023fac021804500d62e7c7ca90c3091601b43b787710f7621ec0f6865d040a19846f3406d8806100404d8feb00d6010c0228b6f0016229c14990c3008e44f422c86fb1df2122c75280070142028c5ff8aeb1e6901ae021809b08064004035806d013e11f480180d1045e3e540238ea5200a09943318965052e2c4c11940d1840a0114201804701363a942008feb0086062c4d0844307ca2b0424585eb200a2e9c331886911f224ac5318093224d027e04d84030086400c6fe84011fd60e9c49c894280db0a4c336406b8806026c6fe9001008e03445ff806d00d60a94632406d8806100404d8feb035e010a035c04701a2011404d8bff11e2010c1a2841311da155420a844311f2100c7288dfd20023a946a08d3d08023fac23783ff000e000c102804d00da1d6c3ae828d0ece1dbc435806b0c5a16a41c7841d1342122c1fb809f014223d42e683b9027e161c4238843082e20fc36184f2883b026c2019001088637f40238bff1d4a3e5427a9004868b011c068809b17fe23e42019001008a10047f580430316239420e862311aa08bc1ad8027101e08cc2cc914085270114201840101363fac030c4bb00c10116201840101363fac0218047015a011423d84c5098e379c8008dfd17fe06be1d388d481f33f1c3798fbe81df15bc261841308ae29dc26f4045808603bc22c8044813718540214095901a14f437d84130b22137a021c0430976011c63a847e8087010c1ff84031fae02542b7847e812f221c0d783c912b502561ff804308023f54030c4c30871010e03084bb008501861ff84031fae10042b08fd48087120c02c83ff08063f5c2008fd50a7a3b8c29d8fe1015a14640238e95094e130c26284c7178e3e2c18180610f4a2c2423680970526010c490809b0dc9010e049809515ea24f44c480430aca0d143a74097880223ac47288d50996234c3bb882d09250186181897311c2025c07c404787fe100402384bb00c2150c7ea843b0ac314f4241817908fd10ee02383ff0802150c7ea849900c210ec46c84e088770ffc200854308763f522a1c54300c2011c25d849b0bc6177421b45438a86011c25d802d08b201145b74543808e12ec07790af00c3100c03084011fd60ffc5e280470976011421dc02d087d0186201804708023fac80283ff178a12ec237845708b2167c6fe900108fa1704801866d1ca2198c4898061040a0e9a030c663088629cc442885b00c223e2023c3ff008e2f1420184011fd600b45cb843b0e66150c201900107fe) (q (ReplayFast.packedGroup 6 0x5b479f84131e560eb479e84f1086a105c79943ad9e520eb46e0441d89ce12021d6c0030cea0bfc64d8c9f0cd2290c34483812072323481a83ad0419105e001816d0c3634c432d80310a4e3ae2209cf2f082e3cf420e800308263c8c344903906a207ba20ecf2f05e605b415d82c1083910d62918b7c883b1fac34f8006882f104c01b8f228277000c23a813a8827000c1048413007a323220ac449175d104e1a28f2a880707bc6bd8bd288030c8c2ea43ff83b21af214ac11b081d05b679a86151e5e37040b68f330892005414a84e7081e45ac50342959e6a0a5427043fd89ca1cd415f43f794ea13921f9c44900890fa62248ae0876b0ed456c8bb087cb0b1c1de43d98ee63cda03bc03900ee2eb21e3d041207210b46a381ee877b000c33443a795861fbc5e942959e6a146414a816d1e663704001849d158505b679a816d052909f62218aec84e314ec29a852b0a0a10d460281ce82db09c48ac816c84e309c479a8f2904fa0e9a1dcc0030ff641ea1d3cf3709c2139427389bf005a3704736807d060b099479d4037804600da13ecf2902da13647958f350a7a3ae4182816d84fa3cac1388f351e6e3c8c0b68377074d05b60b68f22874f006c794816d0006082c26a83a19e7a0b1c3d5407d891222c403e4097812e10f213ecf351e4609f41388f3717763ca21cdc53d0062270481e42719e6a09c414ac6151e5d09c679a82711e560a54794827d806628441bb8bed00060bcc79f851904f90a561388f2b052a0e3e26c8f2286a3081467a429584e20a5479543458412294214aca5104123702138c2711e460a5479483318066008c24343058006224214ac00304e23c8c4f288911d7109c679a816d04e10a4e22c8aec82db14ec79f853d1d72146400183010cd205b416082c70d7e3cf4284869284fb3d043ee8f3a84e33cd46e08271058e09f479f879f1d720a345f68f28851b004c58b427d9e6a09c41638dc116420ddc79442719e6a135479e41f990ae19fa0e2c44f0c5506be0ff8cd10181041600186ee81a312ec4f440b58382088c19840ad9d4e403c2488fec81430bfc17e8f02813b000c3bd40978a56167a035cde105fa36ca034c5e90e39011e39582c7058a43d2022c0031add010e2258d3300f9001e00184f11245000e00183ff080201ac7ea80470086001c7f180451f16025c056853b0a6a14f47ed8a39147a3f8438e82751fba0cb438683e9134e0da4034409787fe01ac7f18097008b01140e290350f7a226c3dd8a6307fe01ac0038fa9013a10047ea8047001a271c7f08fdd105628c4096409d800609041ff840100d63f540238045001600b401880331dc63e2c0e2903520e21ef41af82af0fca21147af903300f20da41608aad1fbd001e001824107fe10040358fd5008e011400380d1005a00c40198e951dc63e2c0e290350f7e1dc405a80a1013a122c0be817f1e5e2bc41bd9049183221147ee860b10be16344298305099502d61ff806b08023f546f5802d1d2a002c0018241008602d405b80871c8903461ff840100d63f5402380d11f1609c44e140d1808e000c1ff840100d63f5402183770da62f240568fe10f4a0c2c18a8fdb1fc628e45da826f1fba0af40e0870d0742269c034c64713bd000e1ff840100d63f5402380691f1600cc00183770da62f240568fe10f4a0c2c18a8fe314722ed47ee82bd0e1a07e44ac400387fe01ac0828f5f08023f540348f8b0066011c0018fa901a202b429d853d147228f413a82f3065a23141f48cff06a23f7c1b485090d2d04161ff840100d63f540348f8b0066063c1ff806b1c8a01a47c581b308023f540238deb01a202b429d8ab91d2a033c27f40d187fe01ac034809781a23e2a034c3ff080201ac7ea80691dc600c404b906d1ebd01a61ff806b012e3d7c02281c508023f54034895b129a0a5412a8e451bd641b40168e95019e041204bc04507fe01ac0e290350f6e41840d7406981ee01141ff806b038a40d43de87e50f6e41843df876903d210047ea804704fa3ea419790330566271c160835f051a3cbc82887f91d2a163404b8deb02ba28fc0b38f5f00d242547224069800e000c05b8068851b0ffc03581c5008a40d43de87e504fa3ea415983671fc509f6138804709c2139c02283ff00d6071481a87b7109641840018fe304fa1c5416081d51ebe0b7c7ed8c371fbd09f61ff806b008e09c427284e108023f54797862f19c61c84220804507fe01ac0e290350f6e41840f484011faa00b474a8deb02fe28fc48d89171ebe0f1c127827c84e301141ff806b038a40d43de889b08023f5402385190a763f8c7f0812d1fb907161ff840100d63f5402381c50a7614f47f083031dc5071617983ff080201ac7ea8047038a3f8418182ff1dc63ea485384e109ca2bc43908ce2838b0bcc1ff806b008e1af40e28ee305fa3ea427084e515e207662ef8ce2838b011c1ff840100d61e7c7ea41af947e37aa0acc6b319261af2035c06b008f07140ec80470ce62b040d740478086100c2008feb07fe2f14056815919ae011a0d7c403008610047f583ff178a07640568159200237f480281c5008a06bc4968bff010e09c412082551f2a3dcc80189a114ba122c3d68815224d06be201804308023fac1ff8bc503b202b40ac9005035e23e20ecc4031bfa40140e283ff178a10047f580450086) (ReplayFast.packedGroup 6 0x60e017818305a60b6444c429b863a00cc51e838b046a33fc1ad8a05057106f60018f2300be0f5c20d8f3d05363ccc0238dc100261bbc37a861b210e1ed485983531d72070c0de82050dee3caa1a9c16d133a297c2738443160d06f60e18185030606f411183528837000c0b684d1008e0f5c02f808908da3cac79986ef210e106c17983270cd23ae423ec2c116d6267220dc0030c3642cc36586b90a32196c21684e7088644ac56990f1083511b6365831d0a9229bc5658a1916862c5215ac6b50d722b2c4298185040628645a182b481131b2c0198b9f0112239c37c85410446124c2888ad288af1d0479d44138a4600945f843f38a462fc21ebc0031e7e0f5c799816d0a46017c79180471b82004c79c86f50ea62fc43da80211c5222bc0288205157239b21ebc00300be3cfc79180471b820a6c79b82130d42298c79c8f411e76198c0b5870d0886295432c429b93de011a044c033172e28e40448de680bf3c8c0b68f2f00be0a6c79e84f107ae3ccc1f98dc087af104c10284568537000c7978f3908fa0a6c799846d1e6e0f5c36c446d88fa11b214dcf2f08fa0a6c79d80031e6e3ce40b5844f1b810a6e02380331e72006c0b681250d96339c37c829b044643642498ad309ce34c43d9832b115e0b0439c8e288927174c0e088bf22010a6e14d8a3888fb011c0b6820503863ae423e8f330926296c79b4493808e070c75c816d0d9618f422184879726281a23ec047040a28e414d8f370426370214dc0c10d960a6c4d44457808e05b401984570da63caa236cdc10892000c37a80450f6a139c873832a882705b4023801b006628f4534831d0f661f9c41c8f2a80bf3c8c79c8f3f00be000c0b686d90c36418485988af1c5211b479984131b8111b6466804680bf37041028f3b00be3d0222bc4f100360b1c69889568877000c51c8a3d04be0bcc0c687dd0916295a21bca072166104e2918ac2836b0b6c15e405f800605b402386a114c6017c28c85270a463ae479988ad1b0a453202fc0030c3642cc02387dd15860bcc51e8f32808f3cec001804700be046c7958f290d1240e401390ab1d72104c001804700be009c0da8205151e09040e382c107ce3cf437788571e723d0421ac0030ec21bcc2378c7a882734ec8258e6c87cf0bbc28a90dd0901046e5008c8080bf3c8c7948dc10412046c75c805f1e6e0ed4795800304121bd403f87b505e635e454943b585fa01fa146c2c705190e86365822b0c7a0f8409bc34d15961c8c35a405f82363ae47918003008e05b46e08025026e3ccc29286890cb64104273805f14bd04de023802502da3ca44c688a7005a139c7368003002608245a9868900fe1d4c32d808f13cd046e791811b1e56000c6e083a11e6e0ed479e813716010ed60238025036a020428a842309860ed423586cd099a12dc34743b5a23e1cca1d0c003008e004c7948209036a0e841c9c515154a44ac56990f082373c8c00181b503060b0408d8dc086a3000c37a4305860601fa167c205229106d60b68f3f1e52011c6e081b5059e3cac17f803f1e660c1479b821100fd00fe0139151007d0b3e1678f3d1b823ca40b683511e6e08441c987751d710e4e0b68dc1059e3cf41a88f371e5208441c989e51e650e4e291844b16da2d2a1a8cf2902da011c1828f330a460d441da8eb90606012403d883308860e4c26b43b599ea08a41c7c2dd12da184a182c047004e3ca40b689ff0d360d14273802d1d721c641828e6c859f011c0138f291b820b3c79582ff055e0e3c79b89610f7a1f9463582c1038e0a741198359075b009c28a80f2871f011c0138f2902da0e3c1028c8d0f7e42cc846803f1e6627fc1a284e719223ae21c7c0471e5205b40e382c118d61f8c820803f1e6611644ff868b0c7900fe01383e7007e30d21a2c0310d350b3e0698046852b000c09b8abe836b370479180131e52082479f8047004a06d47958c8d0f7e1ef43ae87e518d60b041638f3d0a2a02042218b9b009d06d67918f291b8208240da82f300fd06d66e08f231af2000c08dc0131e5208243d5407d80622632023cf2f1e520d14023807d1e7a000c0b68dc1002a06d4799844902362a320dac16d09e20a540da816c852b0bf44f28eb880fb011c0b68345075a3cbc6e080151e5201f479b82951e661074167894505e63ae4108844f002a05b42448b350e8e204428c87592072013c0c88127061a39b214acdc11e5e01f479b821100fe0bcc17e83a71d7101f6001801521a601f47998449052901f686986cb02da01f40dac00300fe19a430d820505822644698407d85e60bf435c85471d71011e0b68345075a37047978f291e4608240238f3d09e20b1c477828d07de3ccc5d48eb8808f3cbc7918f291b8208241a283ad071e08bc03f8dc11e5e0e3c79b844f041205b434c84d119360bcc17e82f905ea3ae41d38f3308ce011c27383b509a606d45734047889e0824356848900fa1c5c42488110a360a0442680470c590e9e2a38031092a26142bd86b8871f3704104838f00ff000c03f438f8d9605b417982fd0d723ae428c85471e6611241d3871705822daa1a2c3ad1e5e37047948f2b068a3cf41c7841305e6105e001820900fd104e0b684f105760b045e987b30f62423442b86830d7e228435c43459e563cbc01b8f2b1e5237041a28f22875b3cbc6e080151e52)))) (q (q (ReplayFast.packedGroup 6 0x1dfc28282eb0a6a1ff2282c6050a091ff63fe800b156e2e5a3fec45913da2f523fdc2eb143e2eac1f886da81cf00cc006853d229a0f34250913d0336057c07388f28fe33c3c2d48f108f9b0dec38a87cd001916f62c6837b0e2a2bc40748af302b916d61798af0866b16d419a84e281df14f40779056813700cc04d458b839e162c26f85bd12a90a462c582908a0b2dbc5cb85050a6a3014250409b973e2e5c29a8c751706128425f809b05d51fbe30088c08fbb0b9c86d40afa22214d405747cf8b5e395a384c5230e1109b6446826c812f14d404b47a3a16645ac3d18ac28f87014c72247bd805a26323ddc0511c9d1ede0288e448f5b01f477c47ab930e301c24f451d82fa14723d2c84b09751e8e28c882f07d118ce3198c8a8ef73fc42998efe8eef14644e147759dfe2b44807477184a207021ecc49104ca0f623b7c2650c351db6221804c8ed3091423a83328ec30154835475b889e1d6a3afc9d709e5051616381448eb708440b547558d7e1ada0e6c3bd039a01fa3a9c031017d16ee17e85ba8ea33d740818ebe8e27084459946ef8dde1c4a07ac4e709a603d22bdc2450af5187e248861e8e9f006c1048a7b0892064214dc2c705351d1e227816a877301541dc474585fe16ea3a0c013041218cc69d473f805602fa39dc55101be2b7c094467384ca20aa2ccc67314f5108e18e86d30576195400585990842108c261857708d503965ab8beb057e0dd45da80e516611ce601582771655068e2d081a316791cde50582348e6b14944fc4311805e0c4418d86d104051cc636d8be306ae0aea394c30107790ad636582b48e4f00bc36947218602118a0fdc52303f51c6601590748e13329c50347058026106a380c4e715a51bd626d86efa10e0412139c02b04e62e92372c2c7002613fc40346d98a8612ec1af90611ae11b5e188831b02de1b4613a8bb5057d1b3e12084948d670b1c35646b1892e1f9a1c8c31d07220afc32a83750da207045da822313f91ab608283510fca1ed43e346a7919e09dc5668ab88d4710c458a46a180e60dbc11f41838a7a20343c683cd227a110c0c1469b914a126234ac51908b70bcc2d44097839e116c04b468985e60ef2341cd3109391446288868e8cf32c0433bc7b506a119ce820849883b3080429d87f903b21382336c2650139177e2ef815883b3076427d81588cd300a405f4667892e2d1232ec02d0d350e8622c83a08cab281415f46478d96191a328c2fd082d191e39985471a0119068438ba1224918f682784ba814714ec3fc862f01461382319c4970f7d028e0518ce28c4b14243e043cb8a760f2c3fc40038006247a311c0030fe1029e00180a68c43000c3fe461f800627d230dc00316a518360018740807b000c01e460380061ffa2fdc00314cd17d60018a228be7000c54345e9800628ca2f2c0030ccd178e001876c8bb3000c4ba45d1800620a22e6c00310c5171e0018876800b000c00245c3800617620f8c00303e117060018d1a8b77000c3a245a980061f722cfc0032155166e00187ce8b2b000c8514593800621c22c8c0030f85161e0018a408af7000c3d14575800617d22b9c0030ec115c600187548ad7000c2f9416b800605aa0c6c003031915960018d1e8ac3000c351454980061cfa2a1c0030e7513fe00185d089eb000c39b44f380061ca2265c0030e4d12f600187048977000c36c44a780061a8224ec0030c3512660018688892f000c33c40098006002224ac0030ae911b6001886488c7000c5214457800641da20dc0030ea50fde29f83f688030bcc1e343d9902a331a1a9c4430101025604a90568643415c28390c90e62138429a859485d7379c84186cf17950a6e001846284e3000c37a87b50412004c20b821d9af6074a100c2711781070e00d844f1526084c160812e837b000c2fd4183808a139c479416d848a2bda04bc02d012e10fa099c20b00fd048e17f807e80bf047461c8122808f011c02f81330802000c0c18f33008e017c0998dc102da08141108f37089608720b6c00302da011c0de805f026637040c18f33004e2a3c0e1820104823ae401585251cda2ce4237857504aa38a210ec6d90c36207c859862d0d622d2a099cf3f02663ccc0b6805f037a009c1f9413380063cfc0de805f008e220c10282211e6e087479e8975088604cc66b421d808e017c0de8883043e0874177808121b60eb210ec047037a017c441829b06420874175825310cd0a6e0018047037a017c44182211e6e00cc22b8f38837b3cbc0018047037a017c0b6829b1e7a13c437786d90c36421c82783d91e662d9c75c81c304420d4a1ecc047006605b40d88a688537000c02f81bd03063ccc14d8f37008e370422481b102da296c3b986f51d7214643af83d7838600bc1938123040a1d4214dc0471b8211240d8816d0442434c0e18a651d7106f6001816d1e7e06f479e84f10dde421c14d91331e650a6e001816d037a3cf436c904f09e2017c023829b06a73cdc2448dc0853700cc57781b10aa62a342218a98837b05b479f805f03063ccc29183d913c6011a0c1c05f22b2011a02fc00303063cac79181bd1e6e1bd43da805f1e7a2c046e0405f9b82000c02f8f23037a3cdc36c881f0dea1ed41098a930582020428a844321f5060e001816d008e0f5c0de829b1e663cdc30d90b303063ae42928b4b1b81) (ReplayFast.packedGroup 6 0x15c04d80a3073e07a43fd8320873f015c149809b00ae0254100839f1daa1dd477f439f91123f048078b4f203d026e02b809b073e3d1c1e6803306ee28441798f7f0ffa3de42b78f750e1a18847bd439f80ae026c212839f01463e7c019837714221e145848e070026201c3e680468773141420c439f873e026c02b83210d321fea04dc3b901360f3602b80a31ef9026e34c83b900ae3d1c04a809b1eea08047bd8f7f1eb63b04180882d1ef10ee61dc805701463e7c4f7805701463f141009025202619e470343b980ae0a4c1dc8f9b00ae00cc10090751f82380c80f8e5700a21b921dcc057073e3e247d08f9707723b3429e8bc11baa19e47ce43b9860221aa1cfcb0500ad0e367d085f31f39039e3828de281c744541c6871c80af0e6c02b80e301ce3de473b8ec1073e3d1c44488431ef90e7e7bf8f7900661b4c1bb8a110d2a3df2073c05701c60e7c073884315e21c5417982c115f2381a073c05701c6039c1cf88431f3d0e7e073805701c61a6441f41d985821c52073c05701c60ddc29a803314222bcc01987cc81c7015c02380e31ef239dc7608f5f01ce3d1c1cf8f7d0a760ff417981d8873f3b040738f471ebe0c0c0ecc9cb0771039e7af81b1100d038e02380e301ce0e7c4388e951d5e14ec31e81d8873f011c1cf8047003601542c8881703b214ec8108f9f0e82381a1cfc0551fba3e2c3a08dea81cf038c0738e651d020c0c44e40e781c634a47ee8ee311123e2a071c057084a00cc369837701c63abc3c28fe10036201a071c05706ee00cc50882f30a32038c75585a91d61038e02b837700662844179851901c2006c2cd8eff0b523c12070cfdd0b523f8a02bc0e11d16015c00780e1093a125c005897b223503860708eab00ae0384007841b00a2007472b40e181c639dc07180570016039c0708e6483070b1c379864e81cf038c02b89c71d5e0c04073889d1d01039e4e38eaf11163ac2071c05701c6039c00580e11d81039e073803d1e8d039e4e38f7d060220ac7bf40e380ae271c00580e30b9a0284070c53d079a2034250913d01c1038e43680e31f16060c76640e380ae271c071839b1e05038647985eb01c1038e02b80e7087608141cd8ee3003a36d471080e31df9039e02b800f1e0a3f8c073839e90db015c4e3886d1f3e0c044358fa090db015c4e3886d1116003c20d8051003a396a445c301105521b6007841b00a2007472e477585fe17323a2c7e5020907c64d5863880af439402b87ff0eea3de47ad8e311cee3d1c028826503e23b0401889c50e8a3df23bad0e511162264436889921ca1dd244cc05721ca226474082fd113b105c6d348998ffe224444bce571127014420d489186a2106c3a580511a1638da2ddcfdd1c8a16ec7c54057a1ca015c7bc8f5b1cee3d1c01e91851d81015e872805711173e247e08e8b04ca222a446c48b101a3b52445cf890c36378a444c3030b99015e87280570eea21b68c28e648eeb0e6c7668eff0ede36d2124c3b9008d015e02c90e50d661dd47408c5d18b23ac417e83bd08c6106c03f836706ca015c10382488eeb4394359877508360154023888b110d1dd63ba886d1f3e00f4810486d860221ac7cd84171c0521ae2d485cd077a1464163878d89aa3e723bacfa10ca23822359c01b002637aa358c6b118ed137e2c88350873f2fb41cf84df1e050e7e023803309be0e7c77f44df808e14f41e6878d101a44f422184df0aea22221cfcf0506ce1acc2a1839f1e0111567cd8fc10eea3de2219c45508652096436886a8eff417441246df84be162e1af82c889f73d8c00a8dcc82b32c8c54540a38efe028c29d8bc10efe0e6c3fc84e10b1a13ec2c5815908aa2a0c3918d0107c21b7a445c53b00c1221e0b880a90b4e0214541825101a9221643280111c4d21fe17f887d80fe314c1de487b90f6006c00a8dc490f73d5c0098dde90ef3a1c00a8da290e321c46d0801b1b4921c600980151ce521b600a80191b2521ae6ef80111c7521a64348df70032367a434c011002a3932433c509090121966df80191b21218e4318df500323672431c011002a392a42cc00f0b3d073617f81cc807b00f46854849858231a2423c9c70b3d18be00f8255055d10a60f2842903cd047e04a853d079a203425085eb0a66047a19fc63d081d05a6171816884db0e0419f826c83b318bc0ec47fb873620fa378c6f109ca15fc890456f8a0a080225fc5190b5110663fe82eb0832430c25f87fa87bf181c2ff852b07bd01862b7806108fd211678c85a91e2901d60d980750381076627090910871028e0ec80a2908714ec3fc85bd09c120fe421817120aa20fa421c0d906f6042a41fc37b15e20efc08543878046142458d82ef070e1a4a41cc5ed093920be180882d8e1a1882415c7a50b5120a6406853d079a00cc04a8825a27626123d2c51906ed1a7e34f87a50d010b9601182ef05ca14242878d1c9023089c46b480780660ddc508851905e6166a306c0330c191c4e30e8a72823f0f3408f406f803201ba30cc0190e2504ee00c813a816b0d3405a447780b211da20cc60f08310c4e1898b5685170a5c14543a186b2186219ac5fd0669022604483a08b7f09d45da44518b7e11423ffcbb717c1043e0878b608df700545fe42918af22bea097c015025d03be14889c3012f14ac04b40958a7a1bec07780948ffb)) (q (ReplayFast.packedGroup 6 0x118a08cc2770f72040408c839a839b004c0e68df4873f0b1c6f9439b87aa28e219ac373047d0c0e179858685ab418450942cf8fa63b320e6c1cd0835063617f85a881db03cc4ee80ec82171f8415840d78fd2313a062cfa315363b3a02bc39b00ad02be1b38e0880e70054432405780ae00b44e28072812f3b041d78ecc80e7015c01680bf00e602bc02b802d1386025c30483350a6a0f7c4bd8551124a1cc435180d6815f015c0168073001a003c08580af20da25ec1cf80c5008e063472d424ba1c212f2057c07309b202ba03ac2d100e902be039810b0a3202bc16782711b6a0c0c1c340af85aa042c0578057012e249402386090a6a00b412583510fbe25ec71b42d5821614641dc810b0a6a02bc02b80970c1224947c5824b80ae00b4039800d04ee2f2455c824b01560c5405a86a10681042e02b802d138502be0398057005a146405781e9018a011c167807300ae00b4006800f02160b541d7c2711b690b5618183870b52082431980530f9d042e4bd810a859f3de47bf83811d810a0e16a82ba821740547828e5d04160b3a057c073073e3d1c02b8073021600b41cf80c5015e08bc0718f97050637541098a36815f10c4057410b875e015c01689c30a320ee2062c37b021603143e643b99dc60c0c07043af80ae00b44e180731f160e7e02b802d04ee2f2455c86a71546168414e8c18870f38242d48e02815f015c016852b015d0e0618185a880e7015c016906d00e50b3e029863284db084404e418786a21d2c1818c8b059e1a6a039c18700e60e047ad8fbf1c7a0a546f1418780e6015c1c08f8901df00b4080407380ae00b483680ef00e63c0c17e8f7d082e381a077c057005a41b407780731f3d03be02b802d12f60402039c3af04da01cc0c382ff077a115c78287f706ce03bc02343818b5e015a136c057005a41b402b802d12f601cc02b802d1d9a040613b87b9159e0efc1964073820201ca0a3c053008d040602b835106021e0c080810511360ef422b8381005a02344e186bb0a32051c20d4073875e01ca0c9c01f212901ce180846306a2041444d87e900e60c041418f470d522e8c28c878c80e70d7c02b802d04ee1ee4567823f065a0efc5e680730019061e1d78057005a02fc1cf819305fe015c231835f04da0d443a5802d206a097c11f8241030e3c4c3bb87f0830f061c760426d839a2a2a0c9c39f03260bfc02b802d011a167c22b8351020a0ef400783810f06002444d8101138614640a3c14704d9064e1dc839f00ae0e1c1a8874b08aa015c1a8810511361e0c17f83bd08ae0e04016808d12f6270c5db85190836051e354812d020e1c440a3819287730e7c02b838707720bfc447807e873f015c1c3839f1d990f2e23a86fa8773043402b4387870e1ce21cfc057005a41b41808057005a1ce41978f9b1f3225040348283073e3e5a1d7c057005a41b21cfc663167d0e1e016827715721ee4567832d22060f2416480b310b602aa141cf9b0e1a3e82034d11500d21102136c2fd08ae1a6c03f849d077a126439587812072041c81a83af050609b2077c057005a03ba1bbc2f30c190cc609d8e2086430814221816a838b3efc71e8fbd0f923d6a0c6c0530835028e3868834812b004400240619416436202bc06109b2015a030c061012a3abc1cd8e65138e14ec745805706ee071204ac0611d16015c0c68027012a399405181c58b3e3a020c6c061031a399429980611d4e0184745818d1cca071474082ff093240e45eb8da6838b015c1988828831b01847458eb1031a3a04755830100ae167c2d4800b0eed06360308eb11d160c0402b83311d5612fc100411f82d63bfa030c61500c1026e008841a80c3015c26c81c5013610943bd8321038a018404d8425031a1e1408f83cb0f3e1fe4270845f1daa3c0477e857f09ce04142e685e510ae0ab4342411f823e3c0a0c6c06104ca0c840e28775111a0632190c1c500c2408c7e38f050f3e1dd481441c580ae1364030805701360cc40e283211f8209944448fc50a7613847df84e70276027487c8e3c8643015c04d833100c2071401e8e03002a0bf43178896838b3ea417e862f10b216ea030c05701360cc403085331d99018602b84d90136015c1988f8b1f12375400a81c50a76271c27080611f32139c3e58e370836221c149c055008d07167cd8f9f060222441de818f803e09545a8409b884a063c04d878507363b8c77d84e109ce1f646da409b80ae13640c7809b05260c847d48fbd1f823efc13281c48643026c42380568527408401e8fc4838b07146f1418f80ae136404d818f1f823ef47e38265014e3efa0c7c09b05fe1dd4807807f0422380a04dc09b031e3e2c7cb8f9f0a7612748b584e109ce12246ea418f97da3f8402b8bed0066127470385ed00a2063c72d409b80ae136404d4075862a01d204dc05713ca026c0518f9b1d9a3e5c7c48f9d105e3e82100c0330efe2682051d15900ad026e04d8f9b1d9a3e247d0870d0602126408285a9077a2254459851905821a9435f86f10d21026e02b8699070d015e02b82930136080402b80a31d5e39dc7538e8104160d443a58c8b012a3992100c09b00ae08040518eae8403026c02b82011d5a3a9c75586c101363ac43d285608137015c149809b06423dd47bc866d0422372a190c09b00ae028c19083b92026082c33690208643) (q (ReplayFast.packedGroup 6 0x1ee455c83bf040a054455381190316110c0d58585038a3f1436c8fc0838b0c0c3dc41ab9cba1da480e415b8156058c2d782171efe011c7ad845b02b5058e10b8157015600ac13b8b8b12f6080c0ff800f008e0efc102816302a22a9c0d583071fee3fd436c8ff0835707145bd8a1320c2396c457901a82a309dc015815110b60d040d58a3a838b0d443da8e5d115e40720b1c4050352010c7ac8f6b1ee20d9c3a88543154e3dba0abc21702ad056e3dc82f3157216141b386ab0f2e14640be89a110b6233a0abc0ab0056055c05f897b008e1f0c7d487b905e60d9c15987e71716003c12e4157805602fc7f140ab87da02aa077c5270b5102ae01580bf05ae16bc82883d501de02ac0e2802b05ae16bc1ea905101de09dc55c839b01571f142d7827701560f54015816305f6339c2c7815b02ae01842d8823f073a03c216bc2d7005602fc5c5897b075e153c0e2c1c51f510ebe015897b04ee02ce059819701550b5e0158277171625ec1ea83af0bba153c14582d6875f09dc015849b0bba058c1d745dd9716007413b80b28937065c38783d4865b067c2c7428b94f2126a0ddc5dd037502ce015820311520f24055c02b016602ac42d81fe84f709ec01582730df22b4c0e040ef805609dc567910101de0cb41bc84c0842f085c1f6827700561ee455c8acf062a0a2c0e0836f057a0e7411f454f84ee00ac17d827302c642d450a854f0b1d17467e285271da9160610987468adf2c9424c41f183e218ea2b2cfc91f563f2c41b8e3e85af09ec0158aaf0406363416b454f8c1229e4675451d82ca18440af424b8a4e092c28e820e8a6b1644335413d86f604f20d5c601035512be01984af1469130613b90b5005617dc364819d159e070224dc5dd0b1d0a862db858e822b25ec1bd8af10e2a0a844a8858d02290fb613b8af10e2a306418a83ed157111f6283853520b501c603883d5832e0f5222dc655008d0c5e02183170bda372a22bca0722d625fa22ac52919dd100624e90b304fa2ba21fdc47b0c850f56014827707aa07fa038c197209628ec46784c100e2126c2c69156878f00bc83a41018cd2040218bc0430c2a3d7a14cc03d1d8104b61978e7680db1e8450340439ef23dcc096806d00860a6418b81a90fa20f1c53f8ec0878f10943488ec11ef629c429284551e8e136c365840110650c5e57882f3063a109476084551e8e149424c87eb078e1b2c7bd42999d8214947be829903521e4214cc37b1efe116c15f412d80da010c096831f15e206a43e88456825b04b418b8299008e3dfc5728f7c85330dec0cb88a302ba15fc2db87d10b1e177414c8f7a862f122c7bf8f7d0a461fac7bd8299008e06a4679880310660d7c44a856f057d0a66578871507f6209c18b829905b501b60368691008612748598620865f18cc20d412d9cee1b044fc40a389e204ea036cf731eb6010c0968103008e149452d87eb014614947ba8f7b0d9601b47a382fd02970f1c3f1883308fa40ca036c27717160bec0b18ad3142a01b2051c52501ee0cbc7be802b04ee052c2458a3b1efe3dd40ce80a317720cb2096c12d0a9e3b040218f7f1eee3d1c5038565020a0d44859908d218a1d2c2c0804703520d9c43085d10dda1a847bd45818b02209c245862194f6372a2c0c25f047a40d445182f30afe410c45c454f811a07a4352412d9d82153c7bf810511363df409682ff1e8d153e01487b9157200341798f7f0a9e161c023454f832e20f4467801d10b5010e7bc8f5f0c42010c7b9438186f6127a135c5290701010e0218f5b0a9e14947a38dcb0dea06a457882f304d5153e0218f5b0a9e29c418e869115e206a453f454f80863d6c39f842501ee153c7be852501d61a443388f7f0afe06a4386885f0b022e72021cec10c9e009482580428c9f193c7ad87271d81193e7608f5b005e00340078021042e193c360c5231ef91a967608e77154e3d1a350c6e10c8118867b986a10c421a4403146a3802238c2350c6211ebe3dcc6e586a10e7e3d1a350c52505fa09ae024849882c709dc17d837304d6058a310cf5f0d423b043108021001a00bc021c6a31b96010c7a346a38d4a3d1a310c9050c41010e73b80431ee9188635186210d4b12641ec8e768d47372c3518e171c5a010c71946a38022224c73b46a18cd23b02310cdc31c5a188404d452b80a214aa34dc7550d01144636685108ce701443eb414b94fe1d944c0814b06be19cc0234691892239da339ca7f0a3a1d92197c0f705560cbc7be85251efe028e180842501ee153c38680a3166e0d7c59641018e3200ac080464f8c9e168473b467190e639da32ac0531c61193e73b863380a238c2310ce7100a238b2051c5290145111e22385ba8bdb00542f5c4490b771264820842d19120cfa0c4d107031212ca200c4010ca9168624886708adf0bcc096456186be04a22a8c44917dd14f629f84e48a77244405289508a6b293c1aa89cc8a670bcc4e4452b802202dc58884f48a0b1f94049412d8a4604b2187c2bb061e195225fc6cb140912ce248867289431244652430f85821afc3404283861e0a0a22acf4708aa3d9222bc9e11ef511567bc8f751b96112c108816b1eed110624880550fe910c62928b7888332f7c11f43df8892005419f43cd89661262021c49104ca010a1dcc44b17dd0ebe55c839b8f722a8c179829d141e) (ReplayFast.packedGroup 6 0xef4031865b20c20eac1b182f7091e123427584ef03aa074c14484a282830504030833d06063f5c1cdcdfd0aa24012181c1e906063f740ca8e028607127424882c7216645ac2508ae914d6088c50981bd077a41841d5836303aa074c144833906120c0c5fa8d111a2a10aa19ecfdf1c0a154480f4303832a37ac5fd8bf7169208620a0c30300420ebc0308141200637f480590050cf21bcc5f790010bea110c35f839a828300848bf80610282405c39a8efc82830184057802122fe0f540f4833d0a4a27e481186f30282139c0608a4f08422424463433d9e0a0cf477f43d59c061cd46da4303875e01840f482c707aa0fb418183e91ca10fb64498e5487d30b1c1818e5d067a395a1eace01060636621d7c3af004245fc03090071e0214944fc901e875f0ebc03043bf8922407a1d7ce59073b0144517419588920b1c477819509e206fc20a8a090426205c409851b0fd2215c40d84a516b50e6e31b841e867b1bcc163849117de27e40b38063037a0ef42fa85570a460d9419e430380a215ea057c0af0606004c6f14303808e0c0c0578e8a860701b403042f1892229ea0cac4f107d105362488194815f05340098da7029a004c00d8deb0c2a0184023814d0026006c1788deb005e0c0c00980af073602042218dfd090e36d2057c0af03790e6e70687351b710536023831300c205341ccc6150683369c2f68e94829b0c4c178802f00c239940a68e9502063a920a6c02f1cca053475680810886121c752414d883642047328525037a053437a42a78bb60a9a189c4df008d0bc617d82f08607004c70142fb817e1aca178c047083625ec3b042c38896084c0b542239c1211247f141c59cde014c70e412d80aa04b20a9c4910a5504b62d0902080c301847b288cd00c200cc05f87ff0259030600e8a4f0c92261a030c06101823ec2059c8e301664362078c01d0a2a02044c387dd149d03060308e9f018201847fb8df902a625ec00e802f1dda07140238171044603c408cc509073103c60b88061003a37e400980f10232235a133c171003a181423e422385820b1c4c385091fe50716009805506ce170c2e3857f01be3fca0d7c58f0c1216cc39740c1893a01847f58153003a37e48b5908d09fe0154023817101820b0416389870f563fcc273837306f214547ea87d920623fb423780850b4e11a414f86d5038103060b8801d00c237e400981671fda25ec0178eed0e523fd4189867d117a0bc406087b10fca0ac4819835f05e615b44a840c183aa074c1208205018224420b3c6771525054e6fc8e4f00a21c12097ce4f048a3fba092c7bb092d030623480c081f71fb43a140ef860203ba078c3f1127d039e160812e813315e4235406180c23a2c03088cd2236039a030c0611d5602640788eb1006603ec09286f90d9643ac5c288e7156a2f1c0d7899f0886081411182c107de1c04249412580663abc21d897b06a2081470d87b5115e3aa207dc405038903c604c89ef1d2902660198da71d4e02fc74a82d71d5101be227875d22d6013402e86fa80c30bec13380611c06015c8029023006625ec72b8051013201bc0928ce711950266019801b00a213fc00484bd0f661f9c41d88170f2a1f1c161902101323bfc078804701f6122c5e3844308ee405a078c3670b0a33cc0a982b28133040c18086b10606011a030c2fb04ce0d040308057006625ec80181a31ca101861a0839b0d1a00cc04c812519ce0184037805112f600cc37c8e5921d61b2c47381af156a088c4cf82ed092501be019868d003613fc00484cb0f661f9c69b87670f8e139c16090dd12f603c472c816700de406204cc033003641e4028897b184e026472d439b8066006c4bd88931cb9099e582826685f72c14133834105f600cc4bd8e5305ae39521a0c033003625ec24e8333800a3662133c0331bd6004c20d897b0f6d03ee09c805109e61d5c05b80330a56178c12f817d147244045dc820504460bcc28e804b056615fc07d863082a714cc0a9409980661c3424e843b094e106c356875d0f02081453182c3058a026424580910eda2f1a04cc65f0cb2026404782670e5a2c9c025804d0b5622aa181c35f04950bee028907884bb014412e42d78426113c24e8351097645ac3da881f14c10a3e542804684e70084313425d816e1d7a00bc01b002e390a101c6a31b9507fe0288b86838b015c7568e950d1a3a920d1c4750b25062e0e281a3031507160d18fbf0e7e0c5c1228ab91f52378c102847508920cca0d1c31700561aec13b87b915720bcc102835108c61ed41af8d708317210471e4101832e0572038c0710156015c0b184a706a243143da81011f8e3f147e080f90e1a1bac1af8277171608fc0078241100a0742080c3510f6a0b1c5c5800f100a074a059c60f162901c605990250156015c7f98fc3204e126444a901f08aa3c04055805700e2071402340b3816602ac02b802b0f721ce43538071034502ce08087b905e609cc05580570166011c0c58fb1035717b46f1418b80ae062c2c38ff6831717b40578462816700ac0068277159e1ee402b80710166165c260410181561ee417981011fc22e540704163862e3d920adc63d0df5055e3548895093105463c789f7051d0466120846c815704640558047042e1ee4179900b0b0e3eea08cc21702ae056c00d80ab02c6011c2d7802b04ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2d60ab809100c6018405a8eaf1b4e06fc4e78eac816b024403180b500c1055e030809102ae3a7c73280331439055e048806300c23a7c01986d31d5e02d675885271d5616a43f582f313a63ab2048c09100c6006c03080b50e4e055c0ca8db482af018c00d8091016a018418e82bf080a0d7c030815706ba0dec023415780c2408c1118af10882011a05ac091016a018c03081571e0604f4694804682af14940a6c9f9204102d6048852300d2018c00d81810123024403080b5029a3bb43938ff4829b018401986d3029a1b5c781414d80c200cc36990211e06404c18d860d203502d604880630036018405a8ff5063a0afc578835f008e0c1c2e140b5816a00cc03180610da6055c18583150036381c189837b2036068c72d86c9038206d485a8553029902d6031806100661b4c70380330da6404c16b901a812302440e1806105720184031801b02ae1a6418a831b1e0a3bfc21d84bb040a02d40f9906103a20dbc84d41c38122018c0e18df91fde0b5c7f641c380c6101403080330402146450882f3063621141c382d71df50246048806300c2006c1398527003600cc0ab82f30b36011c1bd824b00a204a429386990aa6239c58a84430e2e13c42f84157a20228f411286d0829b07cc4d4409180c60184048800b006637e41a8849d0f6a070c7f640918a4e006c50882f30b36011c38a82c1070e0d443da8af7152625ec58e406381223f5c0488e9502ae024403186b300c20c743938af1008e01547ee814d1dc507ee5bd804682af02443598063012207ec0308157027a3b8a0fdc067008e01540fd8fe082af1494072c9f91fb9014e0298e6a8123018c04880131bfa004c6d3806102ae109407241578026381c009852300d102460ab80631d4a109403080e501220a2409e8ef88513402424e90b304624012137c31b005e16fc1aa805e82af018c212806102ae039618e80e50845055e03181571d5e40844fc841b015e0144017828882af104c031406993f2380a031c06300d2004c6fc40a792f61ffa034c06300660bea031c0631d3e018c74a89ef00c609bc7528e6500c22bf4757806115fa12bc01980690a4e041484384db0afe3ac467980471d523a9c755885f0cc618343868b091779018e0318feb014e018c0308157063a2bc402380551fee3f5418e8af1060e0ad400482bf116e3fcc3d78fee82af3fc47fb815705730c4477641579fea1c34293879102ae16d41834273893a1e442bf830707020492070c2d503a5029e0318061014e108c7ea40a780c63fd403180611fee0d443da8ff11fda37e41098a5d1fde0904053825f0db23064183406380c22bf4030806313de3f5c0708ee3093a04f42fc804681c33f847f185271fba038421d82f3044a1b44880406380c2018c18e8a3d220200cc1c58275047a0ae467f82db18f243bc849406380c2018c7eb8fe106063f747ed8fd904e63b8a181c5271fba3f6c7ec837701c1018e019806100c60c0c802900b087612ec1a8820520c216440e981d1064f011c1608241056e07cc60c40638066018c181c41b00a20a2683a8e5a80c700cc144841b20ea018a144c26f05120c0a137c03300c205bc09e831b04de017c39b8a3c86070d443da803320ea3c1421d82051dfa22bc71042898066149c20d805120ea39747298e5506ee16a2139c31b0c1901860308021062d099e40b8821129d05060a08edd16923b620a0cbdb16ce3f42057c5250a463c0a056c05500a2389a048c0472102106a031c0511cad008601080131b4e0084009801b1bd618540308021002605046fe402180423a2c031802100c2378c21288e9093a42cc53d8fa880c70084031806105ee3f02031c0211f760184010842511d2018c4828ed48043024401080611b4e18542f58e94812302440108061015e369c7528e951426112424e87572166297c21680ad1cc902be01080611b4e3a9475784371d2902460578081096a130c012802100c21094048839308d6181c2ff850f0a22086617687068123009475283f31d5d00860578021012201820c2c6cb0d1e2b4c1b44091812206147ee85ed1c0506165ca89f881232f04139851913f20e7472b402180c202bc0108dfd200a124424e90b305e22ba41a98fd6804305040c08185083601440488021032b112424e90b30eba0bc452f842d1dfe02b628c83d68043008436583931fba27e428c85250d720c9c7714021884a3f6472980ad0042018c8bf8efa830b408424e841b092242cc028806305e2396c78183c71fc1060642e849d0836112485980510942395c7ee802107e50506701849113f2129c03185190a46298c6da8e07030a0c9c5644091893a42cc3ae8213089601340488ae8815f02bc0a0839900c102be03081950432060420d80510282018472b80af0bda3f72057c0af04ce41d20c0c061032a08640308491058e0c0c0de83bd097612641af83ab20c241040ea81d305e22ba4217824105120e0c19c8d111a2a3f8c7ed823f09ee1bcc12f91190d3e17d40c0856e8607050403082f78922100210cc2c703d22fec5fb8e091c06124425d84a7037a0ef48308a6306be0d941b181d503a6090414483391c0208fc8458218832b050480f8e0500c2124424c904105e22ba413e8fde828301840a081e91d4a3ab46d381951d2a3aac17b89051cc90bde1638c5918ba14947588a13037a) (ReplayFast.packedGroup 6 0x80604a8ed483f7213c12a82270b8907e608d80bf0317062c74541b1804a116432e88a717aa139c286819508f2034486186370a321afc0d886f307e906c632e8eac817f056408d8025209606c401283452096038c53e8703017e3a2c74f8ead007e1bcc0828eaf10fa1f9442b88b303e615fc0fc82b10582184c1bc819902c907e62bf835f0dce0ab40b28685022e066c0cc84d30e462f0a0f9c2f3093a423437985e509b61ba415685190e161a6a0acc11b02b200948258eb083b307041ba82bc83873ec42f48eec83733bdc2cf8fb883633ab47458861008d06a67e7859f1e19062e2f48e6482ff02340b14095820a12648439041179d02360868042807b025401e808d008607a40c5812f004a126481c817f038640a480a8fc712c238220c5c02520aa0b740e38193074210a2097c88112d204bc14e895c812b00f40468043012a06a40f483e70236009424c8351093a1d6481c87e902fe062c7e08ff1201e380c108826d14a6112c0dc825f0e3e06420d4cff7202a187c8114095811a010c01e809482ff404480f8b191c09054e132826c812b07a40a9811b093a00940bf859f0ea636d404a8e2082ff378c71e911b0135054e08d884f08661e240c984b9182217fc2a08343116a1ae201ec08d008607a40128169007a054c0bf81a90362070c8128ff3007e3f0a0e1c18b06a2408406b8fc0835340a48058ff7007e3f1a0bfc0e3071e00d405f415382d200944538bd505d6144c2628195090900f6046804302d200940bf803d0352054c0d8d0050316401a0abc0110b29054e34c808d008605a404680430c3a00940d8815702a506fe1bc816482a7407c7f98e051cb209940a94157811a064c12a82c102ae407c7f9804707b21f8c04941b18de6062c24e81b10373380c7f886731cad06c612a8d4d036106d60288011078106c643e82f905ea0d443f48a131096079c0f182c1040a1a1434082b1013a13ac39586c706c609841ed41a9823600947e08fc3031704143368857040a07940f182c100c3090421a403d82fe05a408d808d004a11644538bd509ce144c0c586370d7e065423c84850a0213148618de70a3208140d484d700c200f480241a9906220ec3a5884b1a762c0c80f4195909e064c12a822701d229220c5cfc301f218dc08286bf03f106061bc81c082ff05fc7fb8e09030212743398e5c8303213c102866d204505fe08d802517aa01f42378fc71e0a382417e862f055e1b3c72e416f84aa055a0b4c515010225a425a82ef0c6a114434b41599f8e17a478241579022078a062c2ab01890546008825c829b17fc288407380e6221209eca2b02b101ce2028072825f0bbc1d6412d803a293a010c1c9004103960c5802e80e301c401740e3845205a2055c0ab005d016e0dc805a816b06e45a0406180ae1eb2021ce77008601847b940a98bfa1fba030c061005e3d1a030c16301c602a403080b51ef23d6c19787890531038e030808108b23de413280810886372c7ba862b1eed02d609489d306f60bcc06980b50b9a13ea05ac2491ef102a64e58f5e80db00748c2817109ba0d3c33e406180da01847bd8f7f1ebe3d6c2788dcb002a14d40238f77020a1bcc42b81d918d901b603083171eca3dec7bf8f5b1ef21d4c7608f77020a1bcc2e6888910ae0bcc1878f7c80d345ac8468411081e135c23784430a3202a421c4061862e3d947bc803d093a3b043c4806080c70dcc5b140619c62080c002405f89ce30da021c05702c500be031802f0086017c73c8057062e39d202fc061005e010c034805f1442038a02fc0b500be03dc034802f00ae3d740368f2100aa148420d406d80ae00bc03080b51ed63dbc578806d0d2a3dc2071cec300ae3afa05ac06900c20c74021802f01c62bf47b34069805e0c5a021c02f00c201a439380431ce6398436980331b4239d40df89cf1cf9010e2688043016a2bf47ae40b589a2010c18e86d3057e00cc0d889cf1eda0dec2788f71014f14d4023406989a2017e0178e77005e0c5c02f802f1ec9017e0178f73005e0184031805f006625ec3ff813d06f604a47be8ec108361f4c028845c80bf00bc7b9803300c201a418d816f147a0dfc02f8a0b0dae08d2034c02f008e00cc03181a912f61ffc02a8ec1041e3df2031c02f062e2c147b2402f80c602d4017834100d102462f68da680d3015c74f402f80c200bc09e80691dfe0244031802f13f21464036c0e500c100be0308069005e288477f402f8122011c017801b00d900be0308063012201a4661812d005e185418d878f0dfe0afc28c826f0c8a2064053906102a104b617b8ee280d3018c0308069063a038e1fe8537063a0afc3d48391136a273c166406981ee0244030806300d2038c0a6851901cb13842de84e481c7018c02b80eb00d202440308cc3008e04b428c84e109ca15fc07280e302fe170c1af82bd0b5a40a48108491158e1b8c562412d825a03960098e0680d3039404880630a5217b403440e5812214a4031861501c902d630a80628123024400d806100c612ec1a890610b22011c02b871505822bdc08a812e8123018c02b86151fa9018e0488ea5016a018c048839a816b02447f58061012202d401986d3201102d6048806300c23fac805801b200a10ec1a882050f6a16440e88327065502460ab809100c23ac405a8e650e4e3abc030813d03f5)) (q (ReplayFast.packedGroup 6 0xa260f48023001a00d453e82e305820d4443e87e905e6065c06d81c0817b02f4144837c851b1d84023428b8cb61d0c292830685130f145c6420f841e3b72143c56d029b0f4c0b2815d0e360a8209bc1e9029a0a1c09b41538bfe176c2ef41378046064c0f281e714fa0a7409b817b02a60e84059d04b16ea02ca09bca7d0046079c0f280b107c20d6c09b4287804605340f4821905820b8c174827903f6412c1a887e904e60b241af80bd140a0ac435f80071f8509ce0a884bb1096127484682730b3e2d9c7e142739e0213c422f868484b7093c0e041fb8046086417182e9033a09e482580b10b8a078c11f83e3068628145c68abb0f3502c613c824f04aa08ec05881c0833b09e403081fb038217141bc80b1833a05940ae828b0b6e02c42c7860120e505360f4825b0432064c0a6426f87c20d6c1ac834d01e603b42ff85690e461ada130c37903d2027403f825f05e6003401a819902ca057448783d284b707a412d803520d9096e12d82e905c60bbc01181e904c209bc1f18233109e05360a880a3814612740a68269023d09be1be81c104db093c88e81e284c30ba417182c106a21fa40cb81c1064a036a0cbc023049e078c10282a3052e244411f835f0562065a12dc02303d2096c86a425d904a069c745425b85c60ba417780610382008c01e832501b6096c18387d11fe5096e1608499093a0d4481c916b0fd2092c12d820304aa0ac400686df048d096e051824b89320534124c3d91c05053622480150b32053419f40db83320de40b2815d0b6e036c2c785db024108d67fd8e0d1e1240bc143902a845313c429a422789e20f7a112c019002a365a10cc2ef12d2220401190cb03fd083e76f8ab31db5080e43b8da31d222ddc74442019d1e1f646d141ff885212041ad83a483f3008c174825b03cd06ee4518029020205cc0dd858e838b1e4c33e41c3953a0bf454a41bf8a1229620dac0571d3e412c77641b1904a106a0d3d11b092d065e7d88e8b1c7a378c2eb8fc08317106c0bfc019002a366a056cf111b763c6c3ad8f1680a702b40298e1882d33bec7108db50c3239920acc59f1b69054e1d082328147386c75480a31d5904760cb8029023905467f98fef0146393a0a6c4f1077d051674e88631fca04be3db83c081c3167c77140bf804a1434822407b9d5e01ec0288e5a815f06644a8407b9cb6026c703403f840a054201ec615007e046c012803f00f6072401e904b1f7e167c77e40979f66167c779408d9e0e167c7e5407b807e072401e8ea9007e072401e807b1c02405c0a9900c80f701ec01f81c9007a400a03dc03f0236072401e802500f6213c0c9819502de081416089ff101e110c0468ea30cda3ff2046d01d1d522af45748fbf008e141440e407b807e046c0e4803d1caa3aa47df81b51c01018612782271975017e0ff81c4807f017c01f8061200a37f40698fbb201602042218515004a082404690010726229c8048feb031201ec752904b1df10236104816b2005018604b8061010212d4261844301a6145405f808d072611ac3038577029a0864349408d811a03840578a8081c33ec477680ef1fe902fe04b8061010212d42618025209602fc1c9846b029a12dc26640bf804a038405f40e99b4e062470340e187e63abc3b78e06817f37e43b78e9e811b02347fb409780c2020422180d30a2a00944538753012e082c0b58fbf06a21d2c5688efc812f3ef46ff86511df501860308ff101a63f0404084b50986110c28a8e030412069c810839308d615dc0a6869305da43c2030c0d31f82145401288a7144a1d4c1da8efe80bf017c01f8061200e3be408287e500f23eec1388dfc80c3025c07480e1004a04143f281450412105c097830505fa3f1404a8fbf1f620a5405f80611c7905166f180791c0904be10484170cda0bf474540e18fee36d4104801301c103a680f8eff1c060a347e04097804a04bc04b80e920a209c404a8df881d3126413880e92082369c6fc849114d503a61388da7093240e401282650cda173430d8d8b040a0bcc6ff8de705762f5445384c518ae11a407485130106121204bc1e9012d04be1388e0280bf00fc012904b00be401475282650c3637f202fc03f02b200948258145025e380c6d3866d0932082c6ff834507b2017a097c0252096082400981691d1604bc756416980260824336901f1f820b1c0704145a046409c7e38eb11c1209940a24159807e009482582711c06369c3368499041637fc1a283d91bf104be1a887b50ded047e1998da6821b446c745408d9f8e40a40468e0880c704c4079405f9f623fcc163802503d2412c74f8df90412004c14d81d300a201543d88e4f008e215c7f7806300be030205fc7c5005a2a5c2ad408d8412069a030c513161900fe046803d062e3da201ec1e9007a05fc01f804982d204ba01fc03f004a046c024904b1f7617a477c40499d4a00fe08d803f00920094825810d038612640829041210e2f3c77d8db50422112c08f404980923a9c74f8da70422112c0b58eaa80931d4c0c5403f8236056405f81b103f2038c0e1803f008e1614024836710c2352c78040498dde3b5201fc025040200fc0308f011c0a149417e80490fc620cc62590a5179d018653e8279004a17a4082887d1e061f9442b88b303e615fc03082b10582184c0ce81be80c30d7c1568061047d) (q (ReplayFast.packedGroup 6 0x2cc006803500e60fc407182e3026201040678467016d01ce01e806b000e07a402b8023001a00d453e8091038201cc74a40918166120c02b80eb00c2119c0484073807a001c01181e900ae01cc7ea808d9fc63f740c48fe080d7028c046806b01632c4c0ce406b80d607a401184290582023401e80b10466213c146807a8163023453e802307c60df4136408d83d2001c02b8023001a00d4035803d0166119c06b808d03d2001c02b8023001a00d4059806b007a119c53e80eb090602440e08073016102360f4800700ae008c006803500d600f40598467011a035e1f882e30262010406780b783ca13f4281834d090602dc0e780c58cde03ac26740b78a72066c090408d83d2001c02b8023001a00d4059806b007a119c53e848301d602440e080730119024601180b3049e078c4b182a5099e249429780ff039d01ae035800700ae024474f40a3800e008c2cf81b501230244003406b80d6028c058c00700ae0d443a58ff5220e3fc2051c08d06a2126412480150aea011a046c0b304d2023470180e91c11023624e916b09324104224859905e2103455e84751cad01ae003805703d2008c0718a7d00c20704039808d06a2011c02a857510fa20e4112806b032a1f02046c5ed04921262039c05706f2003401a853f0f820c940cc80dd0241019e284888112d2037c0df833b07462372031c53f0d79017e01e8fa8800f1364003404180460b8c03140078082064c160884f040a001c01e8fa906a202743f4825f0b160ac2020c041007a001c089808c808329f401e80070046017c02980671f563a5c7f38ded1c8e3cc405b801106ce13d43338759058205ec0f281270081019e01e800700be014c0d8803d000e017c033803d00a6008c01e8351093a106c43e807b0e861e64846807305820ab407a84da80f70d4420d87e910d2024c039405f80be00f40038fd680bf001c02f906d006200f424e807b1c7620940028e8680bf001c02f803d011b3ea403dc023007a038202fc03d000e3ea424e908d06a21fa4011803d000e29f406b887d05e6017c0f381e5040a0984309890d026203cc27384d70a3204840cd87230d6e051202fca7d00460b0417180db056207041af826c800f1364003805f14fa2c4c0c982c106a21fa403d8279059235b47dd407b86a21fa40c982c1109e081404e825f05920d7c1588e8d0cda3f3202fc02300be41440038fbb0046017c0038113093a167c8b58f071dde388c4bf8db680bf001c03d805f031501ee03d8197016501ee003802300f600340188ef90b3e3eea03dc00700460434051807b02fe07a404681e508520d6407c408d820a215c25390c5093a45ac01180a3035229f401e81e905820b8c17781fb04f2023411a80b10de6078c11f8681040a0d7c03f86eb018a1a742b28fb6821b01ec01181e921a901ee089800702fe01ec01181e5040a001c130861301c604c407cc0f309ce0cfc494900080f729f4011800705c60d4424e874b22d601ec7528d3b20f6081417981e301b6096a03dcff91cbe382c4bf902c800f136403d802320a2001c059884f032608141608351013a1fa412f82c906be0ac407c80151bc503e67458595008d02ce12a80231222235c15181e2800f01ec0119051021a01ec0119051001a00c400380e305c607941ac80f309ce02ca003c023000e01ec006803120a204dc177888112d219f410284b70676139c07c859f060a3f1209bc02300f600340189051026e03e42788f00826f1274011803d0b3e097207cc49d06622f7471280051ccd001e011803d03d2086400382e304de0792059c023007a126424e875902d2167c41281a70401001e0f4802300f608640068031020a1f9442b800708520b0405984f10d0a04dc1af82b101f104de03d81e90046086453e826d038208cc0f18239026e0f2428e815d0b6e054c2c7413798f20f440a64007804629f401e807b001a00c40f4821900c207041bc800703ce079433e820502e601fc1798379001a00c48288239026e159c35e86b50a62238c076413782ca0f4c38d858e800f0b040308023001a00c424c90390166001c35f89a9040a075c56e81ec8167008c780859f1f8501ee03d82dd0326008c03d82dd20aa29f40f3819d049e076203dc16f004601ec09b8a7d0166433c427819316260814160827909320d4425d904b059240e43f4884b06be07bc15881c3041e13c41454141838a05ea059c07b02de29f40898141016605420a0c02311020bbc86388e302f502ce03d802302de29f40ce811304e6050416081e5016605ea0cec02305c60e840f2416f80f605bc0cbc255004605c45df8a7d162617120b7c02300f607a4051816f032e05420b7c07b0146008c0f4816f032f22044b482ef03fd05be03d80a30283008c03d803d026e12641a8849d2096410481c87e922d642340b78825028105be625887f0159028e53e80e3033901ee03d80a303260436134828d0835028e03d813705820bbc051830706a21f443f48fff18d63ed2051c2ef058229f401e81e909320d4424e80a320721fa48b58255109e25ec123825f05920d7c1be82b107c6080c1258c1080f7008c0b78193026e00f4086887f00f505be01182ef02de29f417182c103d20d4400687e9006a065c0e08379033225440a8416f804600f414488f7021a188c2cc816f1bc90436412810d0835) (ReplayFast.packedGroup 6 0xbc1d481511d0201d40174153805e01d460641518e76015c0a982f302ae05447504157800e04cc02141539d5a07a415d8153058205340038043097641840ab89311d35055e003804300ae3a8474c801b145d054e15d8007008607a400089d31d5a053425d906101663aca0a8c00700863a9c05b8e94829b0b04758814580ae3a0400380430de6127403784bb06a2129c13890b309ce212c3a590c509c61384340857f0a32157c2f286e906be0ec415f82f3028a3a4c21681ef206a08b421784ab08a6081c32b874d1045051603784e709c615fc2f2835f057e0bcc25d83510e964184003804315ee090420c413f805e0884753820502d6112c6d34139951e3a5203bc2d10da60c743d489fd0c2e0afc11b8077059904de1aa835903c9035e3d180d68243212c279403f80b211bc0668cd7038e110c01f411386de06b2086c03d0d65042e01e8dea81f700f43ff408985560222072c0e5042e00ba077c03d1fc503a61b182c50561037e01e8eea8123009c04840b98172071a001c00316aa1762029c35f00a501c62248486804314240c24017839201c407480ab01ca015c7d881c90156185401081c901ca03bc0e480ab00ae005c55c82050f720bcc13b80df10aa0b1c7f940df805602ac28484d501be09ec3578aa30d1e0fac46e40ef90820082074cf89011302247cd40e785ce08aa044c0e7004a0724035807101d211640448bd50c6e1afc6ea8f99004a229c2738bd508de1ef407780131f423e7474086f3058e042c2c9853507f20d7c71b8a6d008d03a60e480e7045e37547cc80e901023e5c079c2130e2503a67ce82c702ce3e5a073c06b00e2039c7c58f9901d203bc5ae8dd51f423a040d18e370f1203e41478ecc81d300b42d78f991f4238dc0c18f9d170a1b2c875843d11ce2ad4221899f058224ea073cf8b00d601c407380f301d203e602b8789003a05c405481af12a503ce2d780e99f3238dc3e48f9681cf03bc02b804701ce1ccc2a386fd01d215dc68040ef80ae3e52074c0310a8e2612073c13902062f6476885811da501ae7cd8f9100e201ac0748fa11f320d44503856b0f6a1fa48468857116618547ca80e71baa004c1c98f9d058e06f45ad81f303aa0d7c2bf8245093e38da074cf991f2e0b0c6ea40e79f2a3e840238215071a0d9c8988cb280d701ac7c58f991f2e0b5c6ea406b80e2039c0358f8b1f323e545548a131f3a418436580e90582350c86e8a45027e139c07d40e986a21fa457b83bd05620904179835f227e08fa035c0471f420e347ca806b0209039e30e80e70272336466e8fa11f323e2c1a885ed0f6a1fa40748f9d058e06f45ad8af706560d941b18243153d03a624e90b300363e6466e8cd9030a2e0427385190f0e022c022813b13f210bc3a4847108e61114247880881cf011c7d0838d0b0e1b2c1a882f30fd212fc35a8acb0126214c16080e1a18e08fa038c1c900e23e240e4807101c237547cf8f9b01ce3e6c02b8f95093a009406e8ecd01de3e8206ec789209638dc06e8e8081cf07240388f9f00ae3e547c580e91d9a1ca416280e681d3072403887891c6e3e2c25d886f093a45ac1a887b51baa07247cc80cd05ae0914457847701e63e5a070c1c900e23e7c0e4807101f23e447cd8025093a423485983510fd21e0c082810d1d02412c7668ba301d20382086c49109422ba413e8f9481f3072403880f91f2207240388f8b039201c47ca80ff8bda375207cc49d2166072403880f91f2103867668f951f3a0c0407040e98e121e2c2ce852301de1ca43908301058a03a207cc5231baa2b0c7c540f38c9a08142218c2c81d3307c1b640e7893a42341a8878301de040c3e985270e420c04276836c81c31424294836081bb014427f40db82e20074481811881af1efc3d982090805034605280cb14ee057a05ec2090892039c5e940b78036082c13387b50e962ecc0e940b38416087409940b1888608aa035c36700d502b605689ff08b2064c219868b162902b602b802713fe11641a28bd50a1611e44fd854d01a2430a051cfad1f5e0f346ef40979fc21f04771409185be35d40ff81e6811b0d443ef804680f70dec5789049145101ce0a98b6880df1bcc50d810480d716143204061842201ba003c4d9000d014e4a884dd02fa2c7a003c053007a3ea4003805300ae3ec400381ab00a707a4003802300a6412c03082e510cd0186030802300a6001c8258057007a07a424c859f109a01ac7708db11dce3b94343844b174e3ba2035c3510e96008c2cf806114fa014c82581e900d6213c5898193032e08141198c8d04da02f4056406b893a45ac011859f00c2014c003904b00ae01ac04b8ef11b660f2c70f406180a6008c825803d0b3e3b8c1a887e914fa014c071827900c2064c6b982c880c30d443f480230b3e01840718a7d00a6001c825805700d606e477a8ef31c3e11d42b9824103ce171416080931d6d01ae0118007209617b40ac405380a6001c01e805711ee3ea47d885991bc5014e03980b100a601ac01e8e9480a707a4039806b0046023421482c1007a0d443a5805304aa25ec12382651fb9014e029807a811b01cc0358061007a001c0488057011a37a472181571e5902460118255032a292427182a709c1023653e81c1007a023401e80070046038429f87c10a7a0c941ff4073800e015c011803d03d2)))) (q (q (ReplayFast.packedGroup 6 0xee60c860b0c7500de00e80c1117a261a013c1710fe60ca41a7834b09b900961b8871506f60b4c3b8853a802704dc86c400985ba064a001c077000600fc7a38013002d000e00980091f16000c7ce806d00d1000e0098f89000602247a340039f2e19d40098f890976207c0048f8b004e00942738879101e130c01b83bd05e6000c7668ae3012a3e7c7c8840b1596375425c8e37029a026a001c0131f1200247c58f970976207c012803709ce21e440784c308de009c1a887e90ed6000c54782410076011c0498fa0807737548258e810b9638dc43a80990259000e0048f8b1f2e009427380131f1212ec40f8037077a010401d80f706a21fa415883ab101e110c0138cdd19b20814001862d0d860c245fa8c1104fe10ac1b18fa08077009c214403789ce203c22182c10cf602e2012cf971f423e646ea806f031e00ea009c00900263e2a004c06b010200dc040806b00ca012401f8f4700123b34018802480d7012401f8069802e3d1a032c04909e23e7427384d102520b841af90dd1f3e3e841bd8f9b042a150a024c0a709e23e747cb8dd50fb2012420e8f46809301246ea4037806e3e72024c499109a0d443da8f97089e012410987d9152618b42c48f9c807f01ac7ca80691f16019401f8f9c80d301a40388f9080d301a471b806b01223e52035c06b0c2a3e2a035c06500ce3e72034c06b00d23e2a035c01f0c2a3e540358f91068a01f4766406b8c2a3e5400f83fb01c607e412c806b09ce203c58784610886073c42e8f9f012a1c6c76683250a8a1af2035c6151f2a038c0fc8259084a007c1fd878b1f3e01ac76689031d023e6c0758bef13f21d0c22185190afe108425681a50e3617ba035c6151f2a007c04a40698812019603b8f99039201940358f9080cb13c401180651baa011c00a90511d021f2c71b8069093902466ea8023012a3b348258e810ce6127203ec4d91f1201c47c58103008e3e2c7cc803f004641447ce8e8101f213c43e58e3680e33e847cc8dd5004e11644ff8bd50cba02b427386371d023e740ca86bf0de638dc33f801100a20482036c06d1f2e05346ea806d013638da036c013002e0542032c03709e2375400a8f8902063b340188d370aea3a042d787df1c6d00de01b84d91e8d00de0098f8b09e241e403282c1006d0196202806500fa033448e40658b5e3a0402a80f9008d00de15d82bd012201b42d78036809313c40ab400981ee375400d80710506012427f89a500121ecc3ac881705c202c427390dd1f2e113c109840d14ba0134032804f0ec638da058cdd50392122457080b11f2d01c67668f9f0a4e274c1798fa10b523e6a024c2ab00923e4402b8f95039204a4038809186f6051c71b408180923e4203ece37048a3e6203bc0f31f2901266ea8449084a03fc7ca806b008a13c40248f9c80d73d1c6ea803f044e3e7201bc2931d01009600d86828027004c30a8f9480273e640698f9d00263e7c03b810510ae12748468f9709a2009476685270c06136c1798fa1042a1bcc42482b6804b004c7cf802500ee1274268806b006e3d1c06e8dd480ef004c7cf84d100d60094453807d09ce0b3a009c0d31f3a18547ca811b020a215c7cc802500263e847c886f3012a3b3418f830e80d73e542098f9080273e840128f4700d63754009865d17aa3a0423780771c6e164c7cc406b9baa0aac06981531f3900de048806b006e3e72035cf8b00d63e5402b80ff1f2101ae7c58f9709e2020201fc0491baa008c86782ef110238dc120803f20a23a0201fc03f092901267c880491f2237540358f8901a60b847c5844910ba3e7c4f08ecd14b627cc5b58f9680d73d1c155806a8093375486780491f3238dc22b8f8a82af1f647cb4151a19e3d1a079c1510c2a3e2c079821b067d054630a8f8b00ae05447c840f38c2a3e2c02b8f9109ce03cc0a8c4491ba903ce24c904100ae3e44216851909c1029e7cb80818fb2375201dce370022284c20d9061029a00ec7a340719baa3e647a38f891f3601c47cb822f0b0203cc0a88f8b01023e72038cfa11e8e375400980a71f1601c47c885af1d0203e402382290ab215847ce40a7803a3d1c6ea801300ee02547c84077803a19744538e8100ee139c05341539f363e5c7cc81518cc63d1c1098f8902ce041425d82c30582421c40f8f910c52015c33d8fa11f2a1c54659804681233e5c0488f9d1f363e642538851093221343318fa10de617ec5a3864a829b05447ca814d1ba9054630a8f8b00ae3e440008446829b38dc0288e81029a3e2c013904b1d9a02548288f90829b1014066815a828b005c05fc3171e8902f630786db1531027e10f8cff03c101de22c80250842144c5b980bf00fa0fec55a90c313622baa029c1050fca12643be8077013e0bf481982b30582014a04fc01d000e010c25d9061093a39946d39185017a3a7a03bce1b000212740038043023e0a5475440638a7a105c17980630b4608fa03ac075013e01dc0108eac80ef3aa430a8075013e0514017822100ed051603a861d1d02053400382bd0576010c1af82f31d621bcc0a284bb094e126403f886f218a40e410381cb0dd640d42b9864b077612c43298a1702c1027e04f81511d01027e03a8057005e0b440a9822103e2055c54c809f0992119462b8a8e82af2d7c1c286da82a3001c02182711b4d01d630a81511d02) (q (ReplayFast.packedGroup 6 0xd443da84992072082420b88df147e323417e825f04823fd40318eec802f009402340139172228c08085450541004645c83cf0a3208f45bf84da8017110c24c9039020a226c2538a630e1a0bfc58585a90cc2109c32c40098246000e00b80030f3a005c00185d504ea26b400180170baa008c01381e714fa45640048b8b068e06cc005867d02820de40b9801f005e004c30785ff00660044015841a8027008c00980370c2a00640e7858d0342059201bc49d216603b4008803f1bf2369c70382311b6900be28786dd218d007e00180170046009c0f285d504ea29f4004814120da07dc1bc91591716007c0338286803f005c0018a7d0012008c013814120da19f40b9915917160d1c0d9802f0c2a0dac00c801e805709a46f54011883600447278e571c360ee472940278006005c0d982e905c6070413a802305ba2e2c177802b22b2009c0244009802e008c00181b304aa00248ac90fd171629240bb803705820b8c0e08275047e0d7c02840378326005a019c48503b900be001801722b206cc53e85d50ba609d44d68379050d009e00b800303660b8c17481c104ea0b04013823f03ae1a240fe402786be009a015d0fd00720c8c019401f80e6073c27e83490a5a0edc2be40198906033c23380c4802f005c001400b8006002c00bc0ab005e039402b8217002e3d92005c00b000606cc00c802b003e213c0c982c11716003445e81f503820b241af8375004e011c02a8e8a8057000c005807d051900660058003043e2c4c55c828c8017000c0d9800b04420064129802b038209d40fe832312d200ce015822103e2053c05e8c56805700dc62f814f1531006600180330ba9002e00181b3008200ac836800b003229240ba803316260702028c3510fd20ac4024c8f71f62378c5298fbc806709d485d4019a0da000c0198041005600640288e571ca636641dc8e4e80333a9c70d8ea91d563a7c09f8019027100ae0d9802b04ee012404f85c48083000c020807d805641b2020c00304aa0904000807d00a2395c72a8e531b32152424e846f216601043db82f122b20492020ccd70082110c5f78e4e80fb3a9c70d8ea91d623aac33184bb0a9221bc23784750c963a5437988790a2a3ab203dc2c101e900de10f803680ef00543414071804a06ea00cc0190f4d018600c806080db001c07d406ba08221344f5842c80d32b6c25d40658cc6082c55586290ac61b12024c253066901064c18321110500fe810900507e63fc201bcc5f0c7100d677685c11f61009e3a282b0804b00d40b88027006e0094289804102be00fc2c74041804e0094020819b095a249c23d801d02e2021401b825101aa2dca020c037004e41d401a817100920f0c01fc601007e200488b884e807f009c01e80350156000a012c02720ea0094096898706aa00fc0848291008203c44078257018100fe096898706aa009c01b9075007a00d40b8895102be0dcc1bc8a2d03820194128847b1222445c27c810f03fa000a01bc027004a00745c5803d0b5e065c0a24027804e04b40b8801d007e00dc2dc85b100f6021201bc06b004e04b401f823b006d00fe013812d00da00d40b8801d149a02a4034402780da00d40b8801d004e02a44aa858f145a29343924037806a127c4a885b10659009e01f825704a201b401a8171003a009c27389870e4a0d5451681c106f2127a013c06d007e00d40b8801d004e28b403e8724804f009c2d7807700da01c40128171003a127c0af835f012211bc0458155006e02fa03dc08902bd009e2d7807700da01c401f82511232095c12088e3004a009c01a8171003a020424f815f06f2067c0e08355026a261c03d81cf0b7202460428089814a25ea03dc19f0a96032c042880b098a18fc391888f0d6e0d443da808300f601fc7c54083827a074475e408180da00d40b8801d010228b43924081807e00d403ec5b10b1e178411d8950807f01b40b8801d007d01ee2f38f8701463e9a03bc06d02e2007412a803f8b4e00fc23f86070b721c92038c03502e200740558b8b03660954524406d80e201b401a8171003a04b426e807704a2095c0e0834b05ce047452688c30a2d01de09685a7007e16e423f407180da05c4098807106e607040328251007e11fc2d9897b0212057a038c951021225ea036c379015d00de43d85c1027900d600e8171001a00dc28184fd006a0344042846f0106090401580250a12141c273805704aa051403686b302c501b61a887b500ae055403683171eb901b651f81d5073e377a035c5a7007e11fa01ac03709fa140c283801d02e202a40e7803f04aa00dc27e8503003a141c0b8806b0152073c01f824100ae003401a8509004a01b426e82c121da0d2c1f08071022e0d5c02187230d6e19dc57b81d500022d740e6887a80e324540af406d826204244a8839704a20602035c01d005e00dc27e85030a0e05c405481cf04aa00fe48884c70b4d00de00e800d004a01ac01f803702e204b426a8111023101ae0b882551002169c30a892513e101060848171003a24440528a4921b20f8c6474025804a0102034c58f12a901960b8801d010a0a7c2d3404982e2007424f89510bc2163c30385b1025a0424392404182e20dec0ef89510bc2163c2d885b3130e169c16c825100f500960b880d912f6009408a403f930e04b41aa897b01b6030487683950a75) (ReplayFast.packedGroup 6 0x24005c00b000600f40028fa880130054001803d000a00241048dea802b000c01e80051fc1002e0178003000a001c0058f5e801b00640028fd6801709c46f54005802a0014015800d004a000c005849d000e010c00d811e801b011c001800b000e010c00d849d0bf2369a005c49d0976418400584050006001c3ff8dcb1b3223440238715058205b4700400b8b5e0aac0018021006a382424e908d004a011c659843109e236d44f08e04800b00546f18003000e00546e58005003a001401283510036011c006802b0206005c0148db4800b00646fe8d99001600d4013849d0036000c002916b000e369c016843f088611dc7004027801600d46cc8003093a1f6c28c865b09da13a484684db0036001425d886f1c0638242c1818d1c0e151c0198e010cca11c4122864c8017000c24e90b3000e009c28c8b4d085a196c3f5844309ce380c7048e051bfe002c01b8e06804f000c24e90b3004e2d34216865b0fd6110c2738030806712743c08db517ee2fec17e85c1165e041a018c0070072381c70280371bfd009e00c8d990036023424e80050a4a00c417983e508c60d7c01380711b4d00c66cc8525003602341e0849d000a00c477e8aa9004d00c600188b900a5009e25d90611dfa009c78040179b4e15d400b40278276139c01d4015807e00c401980350006001c00a804320a2007427880271eb63de47bd8e31093a0d4441c874b0fd201840248f75008a3dfc1b185c120ce0102024c26305f240d2022c0270006001c7ad8033006a010c828801d1c623dec6608cbd093a0d4441c87e900c23dd4024820d18d60114819404986a21d2c003807f191a011617e80419efa191c7604015807e00c427484f1004e00540018209082e01a424e84bb094e027419b875d20c243141d98d1907120a0402082fd055a0114024804f036e345a024c003007e009c25390c50412027425d90611a3200540348417006213c419b83b307120a0402082ad008a0bfc17e907910de12743ae82c109d2139c0038443089a113c203804900b20a5458e901921ba406a024c28100921de45c8812b0096023c06140498faa0f741268d531aae031c6a24045a28a357a020ccf919fa050a018c04100060824013803f006600d400a8045082e12ec04e844320c2097c68c8241009242ec17986830cb600c428c843917121af405085d08093127484680470d0617e4659802d1d6101060018007007e00cc01a8043005a01da013c033006a000c0038041004e010c7bb85af027638c2020c00304e200fc2788003000e3dec1708715000600cc01a8007008602342d78e30807f00640208003007e08240198035002a101402680491f76105c03482c705fe0bcc80390090c8e0e9a026c019008200fc00186511f75012600c8ef8806f00dc86e4041800609c401fc0190006001c7b940338006001c18b859909321124001803307be18f456a85a50952082400a90410eb240e4216874f009e013446f81ef0a3215542e7812701fa0a14179803f016a017483c403f8032318c1868c868067112400a833f000600cc10484ed09d2139c2248015150212741a88be50b3201a428f875d092e1ed43a584a903220b04027804d1a32049c02e805b0e7a30aa01dc475048a00ec0b64037803202ac0734035800600f400c8feb007e3f54001849d006e006c01a80170bf23a7a01ac003006e37e41a8874b0f6a00fc0018271147e237c120825f120608fc1af8034807f00fc0018e4f1fde0a546fc403f800600de0038f6480430084015c0191bf9008670380371bc6001c6fc8bfb17ee372c086849d0056008201bc0191c0e37e46f185230ee638245bd885d1bfe011c221837b00e2061c6da40218a4642cc8468c35085e44cc26d855d095617242ce81ea803f00943ff4019806e00fc010801f0032010422484050092381411185f3002d012622484051c02381411181831b31010601b803f003616ec00c4021803200fc00185ed0082007c26a80210a3200e47034041803200dc01f80410bda37fa020c01b088d00fe00f8003006e00fc02086151fb204cc17e82ff1dc618947f04041808200dc01f801f0006041442b802f1fbe3f8c7ec82c70de601bc5a78c6909ce025a020c041000500fe001803f008300f47ed403f803e000c01b803f09ce010408288570046012407740238046000a024c2c7186d0106284803f803e000c00c803f0c2a06147f184e11fc214647ee800b150100fe01b801f00060d4408287e9116600f47ef8fe300f21bcc77184e31fba1f042bf91211fc1007e001801f00be007c0d58018807702ec2b8403985fe0e1a01bc0190067000c0038316803f00640018007062e000c013801f021500be01e800280570d443da80b2803f009c24c802b1b32205400f8019000638246da83f71206381c03a84b31c05007e0018027003600641a88a51040a00ac6cc8025008e041442b8113080a007c07b859100ea05e47018e091c021bcc07b801d000609ac70381db061e0b2c18c81c104a203240438a4b055100ae00c801b000616ec2218a51040a0d443da849d022602dc003805900560b0416981d504822c743ed804700762bc2015c49d0e2a1f6c023402784e2000a011c03d1fbd007e39d8003003200f47ef80d71c09006602b8003000e3d9400c82711bf1006602b8df900ae3ec400180071eca))) (q (ReplayFast.packedGroup 4 0x147f1800f0002002400580070b0a0d9c1a8849d0e861e643f4908d056201ec26d4009800600f400640078032001c002802f1fad001e005802f002e0024002801b00220bcc00381bd06be011c77180130016001401780471d2a009400280270005004e00c8012800f001c00280228023001c005802f002e0014008401b800e002c001802f002e001417e801187ca3f7a003c00b0006002400d8035003a1b2c00382fd0a4a052a003c02f0006005c00280071bd60a547ed4007805e011c0128005003600d40058003000e008400f801707821edc24e908d093241046ca8e190022105a013c06d025d008601780051dc50076001801b006a07a40058005005e001c4478499013a01fc820825f05e60bf400e8dbf1be236c433683cf1b490076001807f05e612640048047004a0074225806a803b000c00b8005005e3fa414a8e488037000c00b8005005e07a40058007001200741a887e90f6a126442690390cea1a644478ab100420bcc17a82f9074e3b9400d80df18fa31fc773808300ca03a412183da804301fc001401d80160024323802f000a1b2c771800306a21fa424c903905fa1704819903506be0b0412f80e08037000c00b8005005e37c43288ee880230bcc0084017800600f400a4009800600f400480158006001c0028f5e8013) (q (ReplayFast.packedGroup 1 0x540018007000a00040178595001200d474a8deb0e0a16bc3e140098012002c00080030782001c0a48595005e00143e18ee312063a52000c003007a) (ReplayFast.packedGroup 0 0x3007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36484 : (runProg 6 (evenMask 217) (s36484,get4 s36484 0) p36484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h68 h69 h73 h74 h85 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s36484 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R (R Z7797 u37 37) u101 101),(R u1 Z4 1)⟩,⟨(R (R Z986 u81 81) u115 115),Z4794,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6004 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2474 112),(R (R (R (R Z6858 u37 37) u68 68) u101 101) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z293,Z3827,Z293,Z293⟩,⟨(R u32 Z1203 32),Z5164,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1972 u101 101),Z6260,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7099 u37 37) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4047,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1376,Z5504,Z1376,Z1376⟩,⟨Z2168,Z6506,Z2168,Z2168⟩,⟨(R (R Z3205 u118 118) u125 125),(R (R Z7374 u37 37) u101 101),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z736,Z4533,Z736,Z736⟩,⟨(R u32 Z1520 32),Z5801,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2301,(R (R Z6686 u118 118) u125 125),Z2301,Z2301⟩,⟨Z3428,(R Z7548 u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R (R (R Z7813 u37 37) u101 101) u119 119),(R u65 Z68 65)⟩,⟨Z1019,Z4915,Z1019,Z1019⟩,⟨(R (R Z1762 u97 97) u114 114),Z6050,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2646,(R (R Z6924 u37 37) u101 101),Z2646,Z2646⟩⟩,⟨⟨(R Z323 u3 3),Z3859,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1242 96),Z5247,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z6320 u37 37) u101 101),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3018,Z7139,Z3018,Z3018⟩⟩,⟨⟨(R Z561 u73 73),Z4223,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1403,Z5658,Z1403,Z1403⟩,⟨Z2202,(R Z6566 u125 125),Z2202,Z2202⟩,⟨(R Z3260 u125 125),Z7402,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z766,Z4605,Z766,Z766⟩,⟨(R u96 Z1558 96),Z5830,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R Z6734 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3456,(R (R (R Z7611 u37 37) u101 101) u125 125),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z157,Z3715,Z157,Z157⟩,⟨Z1095,Z5055,Z1095,Z1095⟩,⟨(R (R Z1817 u97 97) u115 115),Z6110,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2748,(R Z6988 u119 119),Z2748,Z2748⟩⟩,⟨⟨Z372,Z3879,Z372,Z372⟩,⟨Z1307,Z5280,Z1307,Z1307⟩,⟨(R u112 Z2065 112),(R (R Z6371 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3054,(R (R Z7312 u37 37) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z626,Z4297,Z626,Z626⟩,⟨(R u32 Z1425 32),Z5706,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,(R (R Z6603 u37 37) u101 101),Z2232,Z2232⟩,⟨Z3322,(R (R (R Z7467 u37 37) u101 101) u125 125),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4677,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1600 96),Z5861,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z6785 u37 37) u68 68) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3506,(R (R (R Z7708 u37 37) u101 101) u119 119),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z261,Z3773,Z261,Z261⟩,⟨Z1154,Z5083,Z1154,Z1154⟩,⟨Z1858,Z6142,Z1858,Z1858⟩,⟨Z2840,Z7054,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z500 74),Z4003,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1343 74),Z5368,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6422,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3108,Z7353,Z3108,Z3108⟩⟩,⟨⟨(R Z668 u69 69),Z4401,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1472,Z5743,Z1472,Z1472⟩,⟨(R u48 Z2255 48),(R (R (R Z6628 u37 37) u101 101) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3361,Z7525,Z3361,Z3361⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4733,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1644 96),(R Z5958 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R Z6830 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3553,(R (R Z7746 u37 37) u101 101),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3618,(R (R Z7801 u37 37) u101 101),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z992,Z4854,Z992,Z992⟩,⟨Z1727,(R (R Z6014 u68 68) u119 119),Z1727,Z1727⟩,⟨(R u112 Z2478 112),(R (R (R (R Z6862 u37 37) u68 68) u101 101) u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3831,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1212 32),Z5185,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1976 u118 118),Z6268,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2985,Z7119,Z2985,Z2985⟩⟩,⟨⟨Z543,Z4117,Z543,Z543⟩,⟨Z1385,Z5543,Z1385,Z1385⟩,⟨(R u74 Z2172 74),(R Z6520 u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3210 u118 118),Z7380,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z740,Z4559,Z740,Z740⟩,⟨(R u32 Z1530 32),Z5809,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2319 u37 37),(R (R Z6700 u119 119) u125 125),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3434,(R (R Z7580 u37 37) u101 101),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3660,(R (R (R Z7817 u37 37) u101 101) u125 125),(R u65 Z125 65)⟩,⟨Z1030,Z4932,Z1030,Z1030⟩,⟨(R Z1786 u51 51),(R (R Z6070 u37 37) u101 101),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6938 u37 37) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3863,Z333,Z333⟩,⟨Z1250,Z5259,Z1250,Z1250⟩,⟨(R u48 Z2032 48),Z6340,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7147 u37 37) u101 101) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z573,Z4237,Z573,Z573⟩,⟨Z1407,Z5679,Z1407,Z1407⟩,⟨Z2209,Z6580,Z2209,Z2209⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7415 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z772,Z4625,Z772,Z772⟩,⟨Z1572,Z5836,Z1572,Z1572⟩,⟨(R u48 Z2361 48),(R Z6746 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3467,(R (R Z7689 u37 37) u101 101),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R Z1116 u21 21),Z5061,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1822,Z6119,Z1822,Z1822⟩,⟨(R (R Z2755 u50 50) u53 53),Z6995,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z3884,Z382,Z382⟩,⟨(R Z1328 u10 10),Z5293,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2073 112),(R Z6384 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3078,(R Z7319 u125 125),Z3078,Z3078⟩⟩,⟨⟨Z633,Z4307,Z633,Z633⟩,⟨(R u32 Z1432 32),Z5720,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R (R (R Z6610 u37 37) u101 101) u118 118),Z2236,Z2236⟩,⟨Z3327,Z7494,Z3327,Z3327⟩⟩,⟨⟨Z883,Z4697,Z883,Z883⟩,⟨(R u96 Z1604 96),Z5865,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R Z6797 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3512,Z7712,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z268,Z3795,Z268,Z268⟩,⟨(R Z1169 u21 21),Z5132,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1868 u68 68),(R Z6152 u118 118),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2865,Z7069,Z2865,Z2865⟩⟩,⟨⟨(R u74 Z504 74),Z4017,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1350 74),Z5381,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2138,(R Z6434 u119 119),Z2138,Z2138⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7358 u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z692 u10 10),Z4417,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1487 u21 21),Z5747,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2269 112),(R Z6640 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3378,(R Z7534 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z936,Z4745,Z936,Z936⟩,⟨(R u96 Z1648 96),(R Z5974 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R Z6839 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3561,(R Z7754 u118 118),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7805 u37 37) u101 101),(R u1 Z36 1)⟩,⟨Z999,Z4882,Z999,Z999⟩,⟨(R Z1737 u50 50),(R Z6024 u68 68),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2482 112),(R Z6872 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z304,Z3848,Z304,Z304⟩,⟨(R u32 Z1219 32),Z5192,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1996,Z6288,Z1996,Z1996⟩,⟨(R (R Z2994 u114 114) u121 121),Z7125,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z547,Z4169,Z547,Z547⟩,⟨Z1394,Z5582,Z1394,Z1394⟩,⟨Z2179,(R (R Z6537 u37 37) u101 101),Z2179,Z2179⟩,⟨Z3228,Z7386,Z3228,Z3228⟩⟩,⟨⟨Z747,Z4573,Z747,Z747⟩,⟨(R u32 Z1534 32),Z5813,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2343 u101 101),(R Z6716 u68 68),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3443,(R (R Z7597 u37 37) u101 101),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1039 u68 68),Z5001,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1796,Z6076,Z1796,Z1796⟩,⟨Z2672,(R (R Z6951 u37 37) u101 101),Z2672,Z2672⟩⟩,⟨⟨(R Z350 u69 69),Z3869,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5263,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2044 48),Z6351,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3044,(R (R (R Z7151 u37 37) u101 101) u125 125),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z594 74),Z4249,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1411,Z5692,Z1411,Z1411⟩,⟨Z2223,(R Z6588 u119 119),Z2223,Z2223⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7446,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z777,Z4641,Z777,Z777⟩,⟨(R u32 Z1576 32),Z5852,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R Z6769 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3493,(R (R Z7697 u37 37) u101 101),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3761,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1124 85),Z5066,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1839,Z6130,Z1839,Z1839⟩,⟨Z2795,(R (R Z7009 u37 37) u101 101),Z2795,Z2795⟩⟩,⟨⟨(R Z401 u68 68),Z3981,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1335,Z5305,Z1335,Z1335⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨Z3087,Z7326,Z3087,Z3087⟩⟩,⟨⟨(R Z643 u9 9),Z4337,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1446 96),Z5728,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,(R (R (R Z6616 u37 37) u101 101) u119 119),Z2240,Z2240⟩,⟨Z3335,Z7498,Z3335,Z3335⟩⟩,⟨⟨(R Z906 u50 50),Z4711,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1608 96),Z5871,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R (R Z6805 u68 68) u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3528,Z7720,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z284,Z3813,Z284,Z284⟩,⟨(R u85 Z1177 85),Z5143,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1936,(R Z6166 u125 125),Z1936,Z1936⟩,⟨(R (R Z2890 u118 118) u119 119),Z7082,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4027,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1355,Z5414,Z1355,Z1355⟩,⟨Z2144,(R Z6446 u125 125),Z2144,Z2144⟩,⟨Z3158,Z7364,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z702 74),Z4475,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1498,Z5760,Z1498,Z1498⟩,⟨(R u112 Z2279 112),(R Z6660 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3388,(R Z7538 u125 125),Z3388,Z3388⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4757,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1652 96),(R Z5992 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),(R (R Z6844 u68 68) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3574,(R (R (R Z7772 u37 37) u101 101) u119 119),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3642,(R (R (R Z7809 u37 37) u101 101) u118 118),(R u1 Z42 1)⟩,⟨Z1014,Z4903,Z1014,Z1014⟩,⟨Z1756,Z6040,Z1756,Z1756⟩,⟨(R u112 Z2487 112),Z6891,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z314,Z3854,Z314,Z314⟩,⟨(R u96 Z1235 96),Z5217,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6314,Z2021,Z2021⟩,⟨Z2999,Z7131,Z2999,Z2999⟩⟩,⟨⟨Z557,Z4197,Z557,Z557⟩,⟨Z1399,Z5624,Z1399,Z1399⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,⟨Z3236,(R (R Z7391 u118 118) u125 125),Z3236,Z3236⟩⟩,⟨⟨Z762,Z4583,Z762,Z762⟩,⟨(R u96 Z1548 96),Z5825,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2347 u101 101) u125 125),(R (R (R Z6723 u37 37) u68 68) u101 101),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3449,(R (R (R Z7607 u37 37) u101 101) u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z153,Z3704,Z153,Z153⟩,⟨(R u117 (R u85 Z1072 85) 117),Z5024,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6092,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6967 u119 119),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z356,Z3874,Z356,Z356⟩,⟨(R (R Z1302 u81 81) u121 121),Z5267,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2050 48),Z6366,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7299 u37 37) u101 101),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z618,Z4275,Z618,Z618⟩,⟨(R u32 Z1418 32),Z5700,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2228,(R Z6598 u125 125),Z2228,Z2228⟩,⟨Z3318,(R (R (R Z7463 u37 37) u101 101) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4659,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1580 32),Z5856,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R Z6776 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3500,(R Z7704 u125 125),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z247,Z3765,Z247,Z247⟩,⟨Z1133,Z5070,Z1133,Z1133⟩,⟨Z1847,(R (R Z6137 u37 37) u101 101),Z1847,Z1847⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7013 u37 37) u101 101),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z496 74),Z3993,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u74 Z1339 74),Z5312,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6417 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3100,Z7347,Z3100,Z3100⟩⟩,⟨⟨Z654,Z4367,Z654,Z654⟩,⟨(R u96 Z1456 96),Z5738,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R (R Z6622 u37 37) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,Z7513,Z3352,Z3352⟩⟩,⟨⟨Z921,Z4719,Z921,Z921⟩,⟨(R u32 Z1629 32),Z5942,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),(R Z6815 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3538,(R (R Z7742 u37 37) u101 101),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z289,Z3823,Z289,Z289⟩,⟨(R u85 Z1188 85),Z5147,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1950,Z6250,Z1950,Z1950⟩,⟨Z2959,Z7088,Z2959,Z2959⟩⟩,⟨⟨Z518,Z4035,Z518,Z518⟩,⟨Z1371,Z5459,Z1371,Z1371⟩,⟨(R Z2162 u10 10),(R (R Z6501 u37 37) u101 101),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3177,(R (R Z7370 u37 37) u101 101),Z3177,Z3177⟩⟩,⟨⟨(R u74 Z715 74),Z4507,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u85 Z1506 85),Z5784,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2286 112),(R Z6672 u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3395,(R (R (R Z7542 u37 37) u101 101) u119 119),Z3395,Z3395⟩⟩,⟨⟨Z979,Z4774,Z979,Z979⟩,⟨(R u96 Z1656 96),(R (R (R Z5998 u37 37) u68 68) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z6848 u37 37) u68 68) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3589,(R Z7778 u119 119),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R (R (R Z7798 u37 37) u101 101) u118 118),(R u1 Z7 1)⟩,⟨(R (R Z988 u81 81) u115 115),Z4816,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6008 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2475 112),(R (R (R (R Z6859 u37 37) u68 68) u101 101) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3828,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1206 32),Z5173,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R Z6262 u37 37) u101 101),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7103 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4085,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1380,Z5505,Z1380,Z1380⟩,⟨(R u74 Z2169 74),Z6512,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3206 u118 118) u125 125),(R (R Z7375 u37 37) u101 101),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z737,Z4535,Z737,Z737⟩,⟨(R u32 Z1521 32),Z5803,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2307,(R Z6692 u119 119),Z2307,Z2307⟩,⟨Z3430,(R Z7562 u119 119),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3652,(R (R (R (R Z7814 u37 37) u101 101) u119 119) u125 125),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1022,Z4916,Z1022,Z1022⟩,⟨(R (R Z1763 u97 97) u114 114),Z6058,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2647,Z6925,Z2647,Z2647⟩⟩,⟨⟨(R Z326 u3 3),Z3860,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1244 96),Z5253,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2028 u119 119),Z6322,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7140 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z562 u73 73),Z4229,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1404,Z5661,Z1404,Z1404⟩,⟨Z2203,(R (R Z6570 u37 37) u101 101),Z2203,Z2203⟩,⟨(R (R Z3261 u119 119) u125 125),(R (R Z7403 u37 37) u101 101),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z768,Z4613,Z768,Z768⟩,⟨(R u96 Z1559 96),Z5831,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R Z6737 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,Z7616,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3737,Z158,Z158⟩,⟨Z1108,Z5056,Z1108,Z1108⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨Z2749,Z6992,Z2749,Z2749⟩⟩,⟨⟨Z377,Z3880,Z377,Z377⟩,⟨Z1309,Z5284,Z1309,Z1309⟩,⟨(R u112 Z2067 112),(R (R Z6372 u37 37) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3067,Z7313,Z3067,Z3067⟩⟩,⟨⟨Z627,Z4299,Z627,Z627⟩,⟨(R u32 Z1426 32),Z5707,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2233,(R (R Z6604 u37 37) u101 101),Z2233,Z2233⟩,⟨Z3323,Z7491,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4685,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1601 96),Z5862,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z6793 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3508,(R (R Z7709 u37 37) u101 101),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z262,Z3774,Z262,Z262⟩,⟨Z1166,Z5087,Z1166,Z1166⟩,⟨Z1865,Z6143,Z1865,Z1865⟩,⟨Z2841,Z7055,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z501 74),Z4005,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u74 Z1347 74),Z5369,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6424,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3109,(R (R Z7354 u37 37) u101 101),Z3109,Z3109⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4405,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1473,Z5744,Z1473,Z1473⟩,⟨(R u48 Z2259 48),Z6632,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3366,(R Z7527 u119 119),Z3366,Z3366⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4734,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1645 96),(R Z5960 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6831 u37 37) u68 68) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3555,(R (R (R Z7747 u37 37) u101 101) u125 125),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R (R Z7802 u37 37) u101 101) u125 125),(R u65 Z19 65)⟩,⟨Z993,Z4860,Z993,Z993⟩,⟨Z1734,(R Z6018 u68 68),Z1734,Z1734⟩,⟨(R u112 Z2479 112),(R (R Z6865 u68 68) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z299,Z3832,Z299,Z299⟩,⟨(R u32 Z1215 32),Z5186,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,Z6272,Z1977,Z1977⟩,⟨Z2988,(R (R Z7120 u37 37) u101 101),Z2988,Z2988⟩⟩,⟨⟨Z544,Z4119,Z544,Z544⟩,⟨Z1388,Z5558,Z1388,Z1388⟩,⟨Z2176,Z6524,Z2176,Z2176⟩,⟨Z3211,Z7381,Z3211,Z3211⟩⟩,⟨⟨Z741,Z4563,Z741,Z741⟩,⟨(R u32 Z1531 32),Z5810,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z6704,Z2328,Z2328⟩,⟨Z3436,(R (R Z7589 u37 37) u101 101),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,Z7820,(R u65 Z126 65)⟩,⟨(R Z1036 u68 68),Z4940,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6071 u37 37) u101 101),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6939,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u69 69),Z3864,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1254,Z5260,Z1254,Z1254⟩,⟨(R u48 Z2035 48),Z6342,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3031,(R (R (R Z7148 u37 37) u101 101) u119 119),Z3031,Z3031⟩⟩,⟨⟨(R Z588 u10 10),Z4239,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1408,Z5681,Z1408,Z1408⟩,⟨Z2217,(R Z6582 u118 118),Z2217,Z2217⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7436 u37 37) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z773,Z4629,Z773,Z773⟩,⟨(R u32 Z1573 32),Z5837,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R Z6765 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3488,Z7690,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3758,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1117 u21 21),Z5062,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,⟨(R (R Z2756 u50 50) u53 53),Z6999,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z3885,Z383,Z383⟩,⟨(R Z1330 u10 10),Z5298,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2074 112),Z6392,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3080,Z7322,Z3080,Z3080⟩⟩,⟨⟨Z634,Z4311,Z634,Z634⟩,⟨(R u96 Z1440 96),Z5723,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,(R (R (R Z6612 u37 37) u101 101) u118 118),Z2237,Z2237⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩,⟨⟨Z894,Z4701,Z894,Z894⟩,⟨(R u96 Z1605 96),Z5868,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6798 u37 37) u68 68) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3514,(R Z7713 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z269,Z3799,Z269,Z269⟩,⟨(R Z1170 u21 21),Z5133,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z1869 u68 68),(R Z6156 u119 119),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2866,Z7072,Z2866,Z2866⟩⟩,⟨⟨(R u74 Z505 74),Z4019,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1351,Z5389,Z1351,Z1351⟩,⟨Z2139,(R Z6436 u119 119),Z2139,Z2139⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7361 u125 125),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4419,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1488 u21 21),Z5748,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2273 112),Z6644,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3380,(R Z7535 u119 119),Z3380,Z3380⟩⟩,⟨⟨(R Z957 u3 3),Z4746,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u96 Z1649 96),(R Z5978 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z6840 u37 37) u68 68) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3564,(R (R Z7769 u37 37) u101 101),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3637,(R (R Z7806 u37 37) u101 101),(R u1 Z38 1)⟩,⟨Z1005,Z4889,Z1005,Z1005⟩,⟨Z1749,(R (R Z6026 u68 68) u125 125),Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R (R Z6876 u68 68) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z308,Z3850,Z308,Z308⟩,⟨(R u32 Z1221 32),Z5197,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1998 u37 37),(R Z6290 u125 125),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7128,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z548,Z4175,Z548,Z548⟩,⟨Z1395,Z5586,Z1395,Z1395⟩,⟨(R u74 Z2180 74),(R (R Z6538 u37 37) u101 101),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3233,(R Z7387 u125 125),Z3233,Z3233⟩⟩,⟨⟨Z748,Z4575,Z748,Z748⟩,⟨(R u32 Z1535 32),Z5815,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u125 125),(R Z6720 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,(R Z7604 u125 125),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1040 u68 68),Z5007,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1798,Z6078,Z1798,Z1798⟩,⟨Z2673,Z6953,Z2673,Z2673⟩⟩,⟨⟨(R Z352 u69 69),Z3870,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5264,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),Z6358,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7158 u118 118),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z595 74),Z4251,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1412,Z5694,Z1412,Z1412⟩,⟨Z2224,Z6592,Z2224,Z2224⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7453 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4643,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1577 32),Z5853,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R Z6770 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3495,(R Z7700 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3762,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1126 85),Z5067,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1844,Z6132,Z1844,Z1844⟩,⟨Z2796,(R (R Z7010 u37 37) u101 101),Z2796,Z2796⟩⟩,⟨⟨Z403,Z3983,Z403,Z403⟩,⟨(R u74 Z1336 74),Z5306,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2084,Z6410,Z2084,Z2084⟩,⟨Z3092,(R Z7327 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R Z644 u9 9),Z4349,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1450 96),Z5730,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2241,(R (R Z6617 u37 37) u101 101),Z2241,Z2241⟩,⟨Z3337,Z7499,Z3337,Z3337⟩⟩,⟨⟨(R Z907 u50 50),Z4713,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1624,Z5872,Z1624,Z1624⟩,⟨(R u48 Z2408 48),(R Z6808 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3531,Z7730,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z285,Z3820,Z285,Z285⟩,⟨Z1180,Z5144,Z1180,Z1180⟩,⟨Z1941,(R Z6168 u125 125),Z1941,Z1941⟩,⟨(R Z2892 u118 118),Z7085,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4029,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1360,Z5416,Z1360,Z1360⟩,⟨Z2157,Z6494,Z2157,Z2157⟩,⟨Z3163,(R Z7365 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z704 74),Z4483,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1500 85),Z5767,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2280 112),Z6664,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3392,(R (R Z7539 u37 37) u101 101),Z3392,Z3392⟩⟩,⟨⟨Z967,Z4763,Z967,Z967⟩,⟨(R u96 Z1653 96),(R Z5994 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R Z6845 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3575,(R (R Z7773 u37 37) u101 101),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3644,(R (R (R Z7810 u37 37) u101 101) u118 118),(R u1 Z45 1)⟩,⟨Z1015,Z4904,Z1015,Z1015⟩,⟨(R (R Z1759 u97 97) u114 114),Z6042,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6893 u37 37) u101 101),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z320,Z3855,Z320,Z320⟩,⟨(R u96 Z1236 96),Z5225,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z6317 u37 37) u101 101),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3005,(R Z7132 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z558,Z4199,Z558,Z558⟩,⟨Z1400,Z5630,Z1400,Z1400⟩,⟨Z2191,(R Z6552 u118 118),Z2191,Z2191⟩,⟨Z3256,(R Z7393 u119 119),Z3256,Z3256⟩⟩,⟨⟨Z763,Z4587,Z763,Z763⟩,⟨(R u96 Z1549 96),Z5826,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,(R Z6724 u68 68),Z2348,Z2348⟩,⟨Z3452,(R (R (R Z7608 u37 37) u101 101) u119 119),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z154,Z3706,Z154,Z154⟩,⟨(R u117 (R u85 Z1077 85) 117),Z5028,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R Z1813 u97 97),Z6096,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6982,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z357,Z3875,Z357,Z357⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5269,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2058 112),Z6368,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3050 u115 115),Z7307,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z620,Z4277,Z620,Z620⟩,⟨(R u32 Z1419 32),Z5702,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,(R Z6600 u125 125),Z2229,Z2229⟩,⟨Z3319,(R (R (R Z7464 u37 37) u101 101) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4667,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1581 32),Z5858,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z6777 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3501,(R (R Z7705 u37 37) u101 101),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z250,Z3767,Z250,Z250⟩,⟨Z1138,Z5071,Z1138,Z1138⟩,⟨Z1850,(R (R Z6138 u37 37) u101 101),Z1850,Z1850⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7014 u37 37) u101 101),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z497 74),Z3995,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1340,Z5323,Z1340,Z1340⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6418 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3101,(R Z7348 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z660,Z4375,Z660,Z660⟩,⟨(R u96 Z1457 96),Z5740,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R (R Z6624 u37 37) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3353,(R (R Z7514 u37 37) u101 101),Z3353,Z3353⟩⟩,⟨⟨Z923,Z4723,Z923,Z923⟩,⟨(R u32 Z1633 32),(R Z5951 u125 125),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),(R Z6816 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3539,(R (R (R Z7743 u37 37) u101 101) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z290,Z3824,Z290,Z290⟩,⟨Z1191,Z5152,Z1191,Z1191⟩,⟨Z1963,Z6252,Z1963,Z1963⟩,⟨Z2962,(R Z7091 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,⟨Z1372,Z5480,Z1372,Z1372⟩,⟨Z2164,(R (R Z6502 u37 37) u101 101),Z2164,Z2164⟩,⟨Z3181,(R (R Z7371 u37 37) u101 101),Z3181,Z3181⟩⟩,⟨⟨Z721,Z4509,Z721,Z721⟩,⟨(R u85 Z1509 85),Z5785,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2287 112),(R (R Z6676 u118 118) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3397,(R (R Z7543 u37 37) u101 101),Z3397,Z3397⟩⟩,⟨⟨(R Z983 u81 81),Z4778,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1657 96),(R (R (R Z5999 u37 37) u68 68) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R Z6849 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3591,Z7779,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R (R (R Z7799 u37 37) u101 101) u119 119),(R u1 Z13 1)⟩,⟨Z989,Z4843,Z989,Z989⟩,⟨Z1712,(R (R Z6010 u68 68) u118 118),Z1712,Z1712⟩,⟨(R u112 Z2476 112),(R (R (R Z6860 u37 37) u68 68) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3829,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1209 32),Z5183,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z6264 u37 37) u101 101),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7106 u125 125),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4101,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨Z2170,(R Z6514 u118 118),Z2170,Z2170⟩,⟨(R Z3207 u125 125),(R (R (R Z7376 u37 37) u101 101) u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z738,Z4537,Z738,Z738⟩,⟨(R u32 Z1522 32),Z5806,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2314,(R Z6696 u119 119),Z2314,Z2314⟩,⟨Z3432,(R (R Z7563 u119 119) u125 125),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3653,(R (R Z7815 u37 37) u101 101),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1024,Z4921,Z1024,Z1024⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨Z2648,(R Z6927 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,⟨(R u96 Z1245 96),Z5257,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6324,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7145 u37 37) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z564 u73 73),Z4233,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1405,Z5668,Z1405,Z1405⟩,⟨Z2204,(R (R Z6572 u37 37) u101 101),Z2204,Z2204⟩,⟨Z3264,(R Z7407 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z769,Z4617,Z769,Z769⟩,⟨(R u96 Z1560 96),Z5833,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R Z6738 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3462,(R Z7632 u125 125),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3739,Z159,Z159⟩,⟨Z1114,Z5058,Z1114,Z1114⟩,⟨Z1820,Z6116,Z1820,Z1820⟩,⟨Z2750,(R (R Z6993 u37 37) u101 101),Z2750,Z2750⟩⟩,⟨⟨Z378,Z3881,Z378,Z378⟩,⟨Z1312,Z5290,Z1312,Z1312⟩,⟨(R u112 Z2070 112),Z6374,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,(R Z7316 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z628,Z4301,Z628,Z628⟩,⟨(R u32 Z1430 32),Z5712,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2234,(R (R Z6605 u37 37) u101 101),Z2234,Z2234⟩,⟨Z3325,Z7492,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4689,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1602 96),Z5863,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,(R Z6795 u68 68),Z2401,Z2401⟩,⟨Z3509,(R (R Z7710 u37 37) u101 101),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z263,Z3793,Z263,Z263⟩,⟨Z1167,Z5097,Z1167,Z1167⟩,⟨(R Z1866 u68 68),Z6144,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2843,(R (R Z7060 u37 37) u101 101),Z2843,Z2843⟩⟩,⟨⟨(R u74 Z502 74),Z4011,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1348,Z5370,Z1348,Z1348⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6428,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3115,Z7356,Z3115,Z3115⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4407,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1479,Z5745,Z1479,Z1479⟩,⟨(R u48 Z2260 48),(R Z6636 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3373,(R (R Z7531 u37 37) u101 101),Z3373,Z3373⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4735,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),(R Z5968 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R Z6833 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3559,Z7752,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3620,(R (R (R Z7803 u37 37) u101 101) u118 118),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z995,Z4862,Z995,Z995⟩,⟨(R Z1735 u50 50),(R Z6020 u68 68),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2480 112),(R Z6866 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,⟨(R u32 Z1216 32),Z5188,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1983,(R Z6276 u118 118),Z1983,Z1983⟩,⟨Z2991,Z7121,Z2991,Z2991⟩⟩,⟨⟨Z545,Z4129,Z545,Z545⟩,⟨Z1389,Z5565,Z1389,Z1389⟩,⟨(R u74 Z2177 74),Z6528,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3222,(R Z7382 u125 125),Z3222,Z3222⟩⟩,⟨⟨Z742,Z4569,Z742,Z742⟩,⟨(R u32 Z1532 32),Z5811,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2334,(R Z6710 u125 125),Z2334,Z2334⟩,⟨Z3437,Z7591,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R (R Z7823 u118 118) u119 119),(R u65 Z127 65)⟩,⟨Z1037,Z4947,Z1037,Z1037⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6072 u37 37) u101 101),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6946,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z348 u69 69),Z3866,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1255,Z5261,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z6349,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R (R Z7149 u37 37) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z590,Z4243,Z590,Z590⟩,⟨Z1409,Z5684,Z1409,Z1409⟩,⟨Z2218,(R Z6584 u118 118),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7444,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z774,Z4633,Z774,Z774⟩,⟨(R u32 Z1574 32),Z5848,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R Z6766 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3489,Z7691,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3759,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1119 u21 21),Z5063,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1831,Z6126,Z1831,Z1831⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7000 u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z395,Z3886,Z395,Z395⟩,⟨(R Z1331 u10 10),Z5303,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2076 112),(R Z6398 u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3081,(R (R Z7324 u37 37) u101 101),Z3081,Z3081⟩⟩,⟨⟨Z638,Z4323,Z638,Z638⟩,⟨(R u96 Z1444 96),Z5724,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,(R (R (R Z6613 u37 37) u101 101) u119 119),Z2238,Z2238⟩,⟨Z3331,(R Z7496 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z897,Z4705,Z897,Z897⟩,⟨(R u96 Z1606 96),Z5869,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R (R Z6802 u68 68) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3515,(R Z7714 u119 119),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z270,Z3800,Z270,Z270⟩,⟨(R Z1172 u21 21),Z5137,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z1870 u68 68),Z6160,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z7074 u37 37) u101 101),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4023,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u74 Z1352 74),Z5407,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2141,Z6440,Z2141,Z2141⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7362 u37 37) u101 101),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4449,Z695,Z695⟩,⟨(R Z1490 u21 21),Z5750,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2274 112),Z6648,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4751,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1650 96),(R Z5986 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),(R Z6841 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3566,(R (R Z7770 u37 37) u101 101),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3639,(R (R (R Z7807 u37 37) u101 101) u125 125),(R u1 Z39 1)⟩,⟨Z1010,Z4899,Z1010,Z1010⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨(R u112 Z2484 112),(R (R Z6879 u68 68) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z309,Z3852,Z309,Z309⟩,⟨(R u96 Z1229 96),Z5203,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2002,Z6294,Z2002,Z2002⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7129 u37 37) u101 101),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z555,Z4181,Z555,Z555⟩,⟨Z1397,Z5597,Z1397,Z1397⟩,⟨(R u74 Z2182 74),(R (R Z6539 u37 37) u101 101),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3234,(R (R Z7388 u118 118) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z749,Z4579,Z749,Z749⟩,⟨(R u96 Z1546 96),Z5816,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z6721 u68 68),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3446,(R (R Z7605 u37 37) u101 101),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3701,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1041 u68 68),Z5010,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1800,(R Z6084 u118 118),Z1800,Z1800⟩,⟨Z2674,Z6956,Z2674,Z2674⟩⟩,⟨⟨Z353,Z3871,Z353,Z353⟩,⟨Z1281,Z5265,Z1281,Z1281⟩,⟨(R u48 Z2047 48),Z6360,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7168 u119 119),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z607 74),Z4259,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1413,Z5696,Z1413,Z1413⟩,⟨Z2226,Z6594,Z2226,Z2226⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7461 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4645,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1578 32),Z5854,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z6771 u37 37) u68 68) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3496,Z7702,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3763,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1127 85),Z5068,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1845,Z6134,Z1845,Z1845⟩,⟨Z2797,(R (R (R Z7011 u37 37) u101 101) u118 118),Z2797,Z2797⟩⟩,⟨⟨(R Z404 u68 68),Z3987,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1337,Z5308,Z1337,Z1337⟩,⟨(R Z2105 u9 9),Z6414,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3093,(R (R Z7345 u37 37) u101 101),Z3093,Z3093⟩⟩,⟨⟨Z647,Z4353,Z647,Z647⟩,⟨(R u96 Z1451 96),Z5731,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),(R (R Z6620 u37 37) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3339,(R Z7500 u125 125),Z3339,Z3339⟩⟩,⟨⟨(R Z908 u50 50),Z4715,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1627 32),Z5930,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z6810 u37 37) u68 68) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3533,(R (R Z7733 u37 37) u101 101),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z287,Z3821,Z287,Z287⟩,⟨(R u85 Z1185 85),Z5145,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1943,Z6238,Z1943,Z1943⟩,⟨Z2946,Z7086,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4031,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1362,Z5417,Z1362,Z1362⟩,⟨(R Z2158 u10 10),Z6498,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3175,Z7367,Z3175,Z3175⟩⟩,⟨⟨Z705,Z4493,Z705,Z705⟩,⟨(R u85 Z1503 85),Z5779,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2281 112),Z6668,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3393,(R (R Z7540 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨Z968,Z4768,Z968,Z968⟩,⟨(R u96 Z1654 96),(R Z5996 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),(R Z6846 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3577,(R (R Z7774 u37 37) u101 101),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3647,(R (R (R (R Z7811 u37 37) u101 101) u118 118) u125 125),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1016,Z4905,Z1016,Z1016⟩,⟨(R Z1760 u97 97),Z6046,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2628,Z6894,Z2628,Z2628⟩⟩,⟨⟨(R Z321 u3 3),Z3856,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1238 96),Z5236,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2025 u101 101),(R (R Z6318 u37 37) u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3006,Z7135,Z3006,Z3006⟩⟩,⟨⟨(R Z559 u73 73),Z4211,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1401,Z5649,Z1401,Z1401⟩,⟨Z2193,Z6560,Z2193,Z2193⟩,⟨(R (R Z3258 u119 119) u125 125),Z7395,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z764,Z4589,Z764,Z764⟩,⟨(R u96 Z1556 96),Z5827,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R Z6729 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3454,(R (R Z7609 u37 37) u101 101),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z155,Z3708,Z155,Z155⟩,⟨(R u117 (R u85 Z1083 85) 117),Z5052,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6098 u125 125),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6984 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z359,Z3877,Z359,Z359⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5271,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2061 112),(R (R Z6369 u37 37) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7310,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z621,Z4283,Z621,Z621⟩,⟨(R u32 Z1420 32),Z5703,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,(R (R Z6601 u37 37) u101 101),Z2230,Z2230⟩,⟨Z3320,(R (R Z7465 u37 37) u101 101),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4671,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1582 32),Z5859,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R Z6780 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3503,(R (R Z7706 u37 37) u101 101),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z251,Z3769,Z251,Z251⟩,⟨(R Z1147 u118 118),Z5072,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1852,(R (R Z6139 u37 37) u101 101),Z1852,Z1852⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7015 u37 37) u101 101) u125 125),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z498 74),Z3997,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u74 Z1341 74),Z5362,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2110,(R (R Z6419 u37 37) u101 101),Z2110,Z2110⟩,⟨Z3103,Z7350,Z3103,Z3103⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4389,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1458 96),Z5741,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z6626 u37 37) u101 101) u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3357,Z7522,Z3357,Z3357⟩⟩,⟨⟨Z926,Z4729,Z926,Z926⟩,⟨(R u32 Z1642 32),(R Z5954 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R (R Z6817 u68 68) u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3540,(R (R (R Z7744 u37 37) u101 101) u119 119),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z291,Z3825,Z291,Z291⟩,⟨(R Z1199 u119 119),Z5156,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1968,Z6253,Z1968,Z1968⟩,⟨Z2965,Z7092,Z2965,Z2965⟩⟩,⟨⟨Z522,Z4043,Z522,Z522⟩,⟨Z1374,Z5501,Z1374,Z1374⟩,⟨(R u74 Z2166 74),(R (R Z6503 u37 37) u101 101),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3182,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z724,Z4511,Z724,Z724⟩,⟨(R Z1515 u125 125),Z5787,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨Z2292,(R Z6680 u118 118),Z2292,Z2292⟩,⟨Z3424,(R (R Z7544 u37 37) u101 101),Z3424,Z3424⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4779,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1658 96),(R (R (R Z6000 u37 37) u68 68) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z6856 u37 37) u68 68) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3595,(R (R Z7787 u118 118) u119 119),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R (R Z7800 u37 37) u101 101),(R u1 Z14 1)⟩,⟨Z990,Z4848,Z990,Z990⟩,⟨Z1723,(R (R Z6012 u68 68) u118 118),Z1723,Z1723⟩,⟨(R u112 Z2477 112),(R (R (R Z6861 u37 37) u68 68) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1210 32),Z5184,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1975 u101 101) u118 118),Z6267,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2984,Z7118,Z2984,Z2984⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4115,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1382,Z5531,Z1382,Z1382⟩,⟨(R u74 Z2171 74),(R Z6517 u119 119),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7378 u118 118),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z739,Z4553,Z739,Z739⟩,⟨(R u32 Z1523 32),Z5807,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2317 u37 37),(R (R Z6698 u119 119) u125 125),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3433,Z7578,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R (R (R Z7816 u37 37) u101 101) u125 125),(R u65 Z71 65)⟩,⟨Z1028,Z4926,Z1028,Z1028⟩,⟨Z1770,(R (R Z6069 u37 37) u101 101),Z1770,Z1770⟩,⟨(R (R Z2649 u50 50) u51 51),Z6936,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z332,Z3862,Z332,Z332⟩,⟨(R u96 Z1247 96),Z5258,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,Z6328,Z2030,Z2030⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7146 u37 37) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4235,Z565,Z565⟩,⟨Z1406,Z5671,Z1406,Z1406⟩,⟨Z2205,Z6576,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7409,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z771,Z4619,Z771,Z771⟩,⟨(R u96 Z1561 96),Z5834,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z6740 u37 37) u68 68) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3465,Z7688,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,Z3741,Z160,Z160⟩,⟨Z1115,Z5060,Z1115,Z1115⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨Z2754,Z6994,Z2754,Z2754⟩⟩,⟨⟨Z379,Z3882,Z379,Z379⟩,⟨Z1316,Z5291,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z6380,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3077,Z7318,Z3077,Z3077⟩⟩,⟨⟨Z632,Z4303,Z632,Z632⟩,⟨(R u32 Z1431 32),Z5713,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,(R (R Z6608 u37 37) u101 101),Z2235,Z2235⟩,⟨Z3326,(R (R Z7493 u37 37) u101 101),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4693,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1603 96),Z5864,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z6796 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3510,(R (R (R Z7711 u37 37) u101 101) u125 125),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z267,Z3794,Z267,Z267⟩,⟨Z1168,Z5122,Z1168,Z1168⟩,⟨(R Z1867 u68 68),Z6148,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2864,(R Z7063 u118 118),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z503 74),Z4013,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u74 Z1349 74),Z5377,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2136,(R Z6432 u118 118),Z2136,Z2136⟩,⟨Z3121,(R Z7357 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z671,Z4415,Z671,Z671⟩,⟨Z1485,Z5746,Z1485,Z1485⟩,⟨(R u48 Z2261 48),(R Z6638 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3375,Z7532,Z3375,Z3375⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4739,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),(R Z5970 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),(R (R Z6835 u68 68) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3560,(R Z7753 u125 125),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,(R (R (R Z7804 u37 37) u101 101) u119 119),Z35⟩,⟨Z997,Z4875,Z997,Z997⟩,⟨(R Z1736 u50 50),(R Z6022 u68 68),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z6870 u68 68) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z303,Z3847,Z303,Z303⟩,⟨(R u32 Z1218 32),Z5189,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1994,Z6284,Z1994,Z1994⟩,⟨(R (R Z2993 u114 114) u121 121),Z7122,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,⟨Z1390,Z5576,Z1390,Z1390⟩,⟨(R u74 Z2178 74),Z6534,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3224,(R Z7384 u119 119),Z3224,Z3224⟩⟩,⟨⟨Z743,Z4571,Z743,Z743⟩,⟨(R u32 Z1533 32),Z5812,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z6715 u68 68),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3439,Z7595,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,Z7830,(R u65 Z128 65)⟩,⟨(R Z1038 u68 68),Z4951,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6074,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2671,Z6949,Z2671,Z2671⟩⟩,⟨⟨(R Z349 u69 69),Z3868,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5262,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2041 48),Z6350,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3035,(R (R Z7150 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨(R Z591 u10 10),Z4247,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1410,Z5686,Z1410,Z1410⟩,⟨Z2219,(R Z6586 u119 119),Z2219,Z2219⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7445 u37 37) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z775,Z4635,Z775,Z775⟩,⟨(R u32 Z1575 32),Z5849,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z6768 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3491,Z7695,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3760,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u85 Z1122 85),Z5064,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1834,Z6128,Z1834,Z1834⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7001 u37 37) u101 101),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z400 u68 68),Z3977,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R Z1333 u10 10),Z5304,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2079,Z6406,Z2079,Z2079⟩,⟨Z3086,Z7325,Z3086,Z3086⟩⟩,⟨⟨(R Z641 u9 9),Z4333,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1445 96),Z5727,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2239,(R (R (R Z6614 u37 37) u101 101) u119 119),Z2239,Z2239⟩,⟨Z3333,(R Z7497 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z904,Z4709,Z904,Z904⟩,⟨(R u96 Z1607 96),Z5870,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),(R Z6804 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3527,(R Z7717 u125 125),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z272,Z3810,Z272,Z272⟩,⟨(R u85 Z1175 85),Z5138,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1924,Z6164,Z1924,Z1924⟩,⟨(R (R Z2888 u118 118) u119 119),Z7075,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4025,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u74 Z1353 74),Z5413,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2142,Z6444,Z2142,Z2142⟩,⟨(R (R Z3131 u53 53) u57 57),Z7363,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4455,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u85 Z1497 85),Z5752,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2275 112),(R Z6656 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3385,Z7537,Z3385,Z3385⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4752,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1651 96),(R Z5990 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2453,(R Z6842 u68 68),Z2453,Z2453⟩,⟨Z3572,(R (R (R Z7771 u37 37) u101 101) u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3641,(R (R (R (R Z7808 u37 37) u101 101) u118 118) u119 119),(R u1 Z41 1)⟩,⟨Z1011,Z4900,Z1011,Z1011⟩,⟨Z1753,Z6032,Z1753,Z1753⟩,⟨(R u112 Z2485 112),Z6887,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z310,Z3853,Z310,Z310⟩,⟨(R u96 Z1232 96),Z5211,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,Z6298,Z2010,Z2010⟩,⟨(R Z2998 u114 114),Z7130,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z556,Z4195,Z556,Z556⟩,⟨Z1398,Z5603,Z1398,Z1398⟩,⟨Z2183,(R (R Z6540 u37 37) u101 101),Z2183,Z2183⟩,⟨Z3235,(R Z7390 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z761,Z4581,Z761,Z761⟩,⟨(R u96 Z1547 96),Z5823,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2346 u101 101) u125 125),(R Z6722 u68 68),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3447,(R (R Z7606 u37 37) u101 101),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z152,Z3703,Z152,Z152⟩,⟨(R u85 Z1070 85),Z5020,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1809,(R Z6088 u119 119),Z1809,Z1809⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6963 u37 37) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z354,Z3872,Z354,Z354⟩,⟨(R (R Z1301 u73 73) u81 81),Z5266,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z6362,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3048 u121 121),Z7298,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z616 u68 68),Z4267,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1414 32),Z5697,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,Z6596,Z2227,Z2227⟩,⟨Z3317,(R (R Z7462 u37 37) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4647,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1579 32),Z5855,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R Z6772 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3498,Z7703,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3764,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R u85 Z1129 85),Z5069,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1846,Z6136,Z1846,Z1846⟩,⟨Z2807,(R (R (R Z7012 u37 37) u101 101) u119 119),Z2807,Z2807⟩⟩,⟨⟨(R Z405 u68 68),Z3989,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1338,Z5309,Z1338,Z1338⟩,⟨(R (R Z2107 u9 9) u57 57),Z6416,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3099,Z7346,Z3099,Z3099⟩⟩,⟨⟨Z648,Z4361,Z648,Z648⟩,⟨(R u96 Z1452 96),Z5733,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),(R (R Z6621 u37 37) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3351,Z7512,Z3351,Z3351⟩⟩,⟨⟨Z920,Z4717,Z920,Z920⟩,⟨(R u32 Z1628 32),(R Z5934 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),(R Z6811 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3536,(R (R Z7741 u37 37) u101 101),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z288,Z3822,Z288,Z288⟩,⟨(R u85 Z1186 85),Z5146,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1946 u37 37),Z6244,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2958,(R (R Z7087 u37 37) u101 101),Z2958,Z2958⟩⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,⟨Z1363,Z5453,Z1363,Z1363⟩,⟨(R Z2159 u10 10),Z6500,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3176,(R Z7369 u125 125),Z3176,Z3176⟩⟩,⟨⟨(R u74 Z714 74),Z4499,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1504,Z5783,Z1504,Z1504⟩,⟨(R u112 Z2285 112),(R Z6670 u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3394,(R (R (R Z7541 u37 37) u101 101) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z970,Z4773,Z970,Z970⟩,⟨(R u96 Z1655 96),(R (R (R Z5997 u37 37) u68 68) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),(R (R Z6847 u68 68) u125 125),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3579,(R (R (R Z7775 u37 37) u101 101) u125 125),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3649,(R (R (R Z7812 u37 37) u101 101) u119 119),(R u65 Z67 65)⟩,⟨Z1017,Z4910,Z1017,Z1017⟩,⟨(R (R Z1761 u97 97) u114 114),Z6048,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2645,Z6923,Z2645,Z2645⟩⟩,⟨⟨(R Z322 u3 3),Z3857,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1241 96),Z5242,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z6319 u37 37) u101 101),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z3009,(R (R Z7137 u37 37) u101 101),Z3009,Z3009⟩⟩,⟨⟨(R Z560 u73 73),Z4221,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1402,Z5652,Z1402,Z1402⟩,⟨Z2200,Z6564,Z2200,Z2200⟩,⟨(R (R Z3259 u119 119) u125 125),Z7398,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z765,Z4601,Z765,Z765⟩,⟨(R u96 Z1557 96),Z5828,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R (R Z6730 u68 68) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3455,(R (R Z7610 u37 37) u101 101),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z156,Z3710,Z156,Z156⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5053,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1815 u97 97) u115 115),Z6108,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R Z2680 u114 114),Z6985,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z360,Z3878,Z360,Z360⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5272,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2064 112),(R (R Z6370 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3052,Z7311,Z3052,Z3052⟩⟩,⟨⟨Z622,Z4293,Z622,Z622⟩,⟨(R u32 Z1424 32),Z5704,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,(R (R Z6602 u37 37) u101 101),Z2231,Z2231⟩,⟨Z3321,(R (R Z7466 u37 37) u101 101),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4673,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1599 96),Z5860,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z6783 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3505,(R (R (R Z7707 u37 37) u101 101) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z258,Z3771,Z258,Z258⟩,⟨Z1148,Z5077,Z1148,Z1148⟩,⟨Z1856,(R (R Z6140 u37 37) u101 101),Z1856,Z1856⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7018 u119 119),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z499 74),Z4001,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1342,Z5363,Z1342,Z1342⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6420 u37 37) u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3104,(R Z7352 u125 125),Z3104,Z3104⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4397,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1466,Z5742,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R (R (R Z6627 u37 37) u101 101) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3359,(R (R Z7523 u37 37) u101 101),Z3359,Z3359⟩⟩,⟨⟨(R Z930 u81 81),Z4731,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1643 96),(R Z5956 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R Z6829 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3542,(R (R Z7745 u37 37) u101 101),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z292,Z3826,Z292,Z292⟩,⟨Z1201,Z5160,Z1201,Z1201⟩,⟨(R (R Z1971 u101 101) u118 118),Z6255,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7093,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,⟨Z1375,Z5503,Z1375,Z1375⟩,⟨Z2167,(R (R Z6504 u37 37) u101 101),Z2167,Z2167⟩,⟨Z3184,(R (R (R Z7373 u37 37) u101 101) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z735,Z4529,Z735,Z735⟩,⟨Z1519,Z5788,Z1519,Z1519⟩,⟨Z2295,(R Z6684 u118 118),Z2295,Z2295⟩,⟨Z3427,(R (R (R Z7545 u37 37) u101 101) u125 125),Z3427,Z3427⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4787,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6002 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2473 112),(R (R (R Z6857 u37 37) u68 68) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3613,Z7794,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36484 ok36484)
