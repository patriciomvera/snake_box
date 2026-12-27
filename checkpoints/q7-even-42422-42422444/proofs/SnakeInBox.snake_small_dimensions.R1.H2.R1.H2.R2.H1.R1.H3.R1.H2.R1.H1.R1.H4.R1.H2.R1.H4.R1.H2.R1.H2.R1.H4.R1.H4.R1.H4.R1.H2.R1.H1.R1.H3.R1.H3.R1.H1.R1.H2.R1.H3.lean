import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24129 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1071984262045827105) (lf 1138821) (lf 1138821)) (node (lf 105015105904807) (lf 891790799464349710) (lf 105015105904807) (lf 105015105904807)) (node (lf 65426781003847) (lf 882796794214907942) (lf 65426781003847) (lf 65426781003847)) (lf 3506491)) (node (node (lf 927837190414786698) (lf 8707628889501600137224) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639129) (lf 945837293393559572) (lf 12416639129) (lf 12416639129)) (node (lf 132506789159081) (lf 93466408157226) (lf 132506789159081) (lf 132506789159081)) (lf 3359103)) (node (node (lf 981886983952629915) (lf 945840589646282764) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 8707773012386257649686) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16175194349) (lf 1044946172009840714) (lf 16175194349) (lf 16175194349)) (lf 6198817661073102192664)) (node (node (lf 128104984289447) (lf 7305577264003856629774) (lf 128104984289447) (lf 128104984289447)) (node (lf 8043708269824413548682) (lf 1071941381495046170) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140204511707326) (lf 8855337970971087274030))) (node (node (node (lf 319503) (lf 74774575415304) (lf 319503) (lf 319503)) (node (lf 3288719401) (lf 1071934784425279502) (lf 3288719401) (lf 3288719401)) (node (lf 104576584816600607743361050) (lf 1044926380934758438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260747)) (node (node (lf 117108257235077) (lf 7748542312855034740744) (lf 117108257235077) (lf 117108257235077)) (node (lf 16845873339) (lf 693636813771980822) (lf 16845873339) (lf 16845873339)) (node (lf 15772246187) (lf 8560235113882099269700) (lf 15772246187) (lf 15772246187)) (lf 963886881576763476)) (node (node (lf 86440483642843358226989070) (lf 1071947978161569804) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 178126521466949) (lf 9224434968838395494422) (lf 178126521466949) (lf 178126521466949)) (node (lf 68727597867061) (lf 1062964968700084306) (lf 68727597867061) (lf 68727597867061)) (lf 6641539521041959993372)) (node (node (lf 1400875) (lf 6272586617472006963214) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 7305676355290286866468) (lf 61028197556295) (lf 61028197556295)) (lf 3293453) (lf 82465586855948))) (node (node (node (lf 92919001391241) (lf 7748299118475156291592) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550856885) (lf 6272640663966070390804) (lf 12550856885) (lf 12550856885)) (node (lf 729121) (lf 882798993238163498) (lf 729121) (lf 729121)) (lf 3211625)) (node (node (lf 118209782210711) (lf 1062924286769856520) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 8707610882799672016918) (lf 8389107741) (lf 8389107741)) (node (lf 8855504637150434525356) (lf 8560199086184591867974) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 8855139796094808195088)) (node (node (lf 160532187643941) (lf 909835981346619404) (lf 160532187643941) (lf 160532187643941)) (node (lf 1035941177416278210) (lf 747682208457998362) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 69827377979451) (lf 1126029657402933356) (lf 69827377979451) (lf 69827377979451)) (lf 7379472334386467536924)) (node (node (lf 1417261) (lf 8781388847497343172622) (lf 1417261) (lf 1417261)) (node (lf 1695949) (lf 909817292601770020) (lf 1695949) (lf 1695949)) (lf 3162395) (lf 891794094777704468))) (node (node (node (lf 24740957921293) (lf 693629117324804104) (lf 24740957921293) (lf 24740957921293)) (node (lf 846777897163456660) (lf 7453367392674450538516) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16040927463) (lf 909820591136653354) (lf 16040927463) (lf 16040927463)) (lf 3539313)) (node (node (lf 50029859676187) (lf 675621309442588684) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 8560172038198548529174) (lf 8523341871) (lf 8523341871)) (node (lf 132507191861423) (lf 1062958371630317638) (lf 132507191861423) (lf 132507191861423)) (lf 9371864802941729341456)) (node (node (lf 100067236446375) (lf 115456506216460) (lf 100067236446375) (lf 100067236446375)) (node (lf 13490512009) (lf 891797396534116378) (lf 13490512009) (lf 13490512009)) (lf 68727732084845) (lf 6641602572536254922782)) (node (node (lf 1062952877763674276) (lf 8707628892800135020558) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 90167873273892) (lf 1744981) (lf 1744981)) (lf 3211559) (lf 945849385739436065)))) (node (node (node (node (lf 10000343173) (lf 137447141703713) (lf 10000343173) (lf 10000343173)) (node (lf 131404458746027) (lf 9224281842053018107918) (lf 131404458746027) (lf 131404458746027)) (node (lf 118211661586583) (lf 8707755006783841157158) (lf 118211661586583) (lf 118211661586583)) (lf 3440961)) (node (node (lf 9346855575561) (lf 7748515291257270468616) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622837) (lf 1062930883839623188) (lf 16711622837) (lf 16711622837)) (node (lf 9150634525732254580904) (lf 7748524331441874059332) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 878287698908119056)) (node (node (lf 15944730714125) (lf 747687700647411724) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548473) (lf 9224281846451064619030) (lf 1548473) (lf 1548473)) (node (lf 1085498367919587504) (lf 1062960570653573194) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 6862900447727854010392)) (node (node (lf 97318121808009) (lf 6124994650483552600078) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 1125984577426210842) (lf 1679437) (lf 1679437)) (lf 1056889) (lf 8855392014166615818286))) (node (node (node (lf 581671) (lf 5682236760618164142088) (lf 581671) (lf 581671)) (node (lf 7583703057) (lf 1125977980356444174) (lf 7583703057) (lf 7583703057)) (node (lf 138003407790235) (lf 9224434977634488516646) (lf 138003407790235) (lf 138003407790235)) (lf 3424597)) (node (node (lf 117110136348821) (lf 909801899438981128) (lf 117110136348821) (lf 117110136348821)) (node (lf 16845889723) (lf 7453223278585886048278) (lf 16845889723) (lf 16845889723)) (node (lf 62129722466349) (lf 945863681806843972) (lf 62129722466349) (lf 62129722466349)) (lf 6420151563962208682000)) (node (node (lf 105014031999119) (lf 891806189405683724) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412634141899923931268) (lf 82471291879446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121147447) (lf 115456640712786) (lf 8121147447) (lf 8121147447)) (lf 7600770212876601507868)) (node (node (lf 163831125213227) (lf 8559982882616152113166) (lf 163831125213227) (lf 163831125213227)) (node (lf 61028197523471) (lf 7305793448880598712356) (lf 61028197523471) (lf 61028197523471)) (lf 3440913) (lf 108856349040652))) (node (node (node (lf 756688309946753156) (lf 7231799291609604079624) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1523894) (lf 8560036929110215540756) (lf 1523894) (lf 1523894)) (node (lf 1876163) (lf 7748524317148222898218) (lf 1876163) (lf 1876163)) (lf 3244397)) (node (node (lf 117659959279767) (lf 1125974681821560840) (lf 117659959279767) (lf 117659959279767)) (node (lf 16980091067) (lf 7231889371298733047830) (lf 16980091067) (lf 16980091067)) (node (lf 1957999) (lf 909835984299442246) (lf 1957999) (lf 1957999)) (lf 6346391609265000529936)) (node (node (lf 125906229502117) (lf 1071965570347876364) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 8781415875692177211418) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523833403) (lf 1126030756914577518) (lf 8523833403) (lf 8523833403)) (lf 9150359765465805717532)) (node (node (lf 59926403915789) (lf 6272640660667535507470) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679561) (lf 945846089486581796) (lf 1679561) (lf 1679561)) (lf 3293467) (lf 765694402843910166))) (node (node (node (lf 1206988891270283277) (lf 738665113464373256) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12819292327) (lf 7748524305053594992660) (lf 12819292327) (lf 12819292327)) (node (lf 16040911015) (lf 945849388021465130) (lf 16040911015) (lf 16040911015)) (lf 3408249)) (node (node (lf 1270064576834273307) (lf 738672804676943884) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325087) (lf 882787998256103446) (lf 12819325087) (lf 12819325087)) (node (lf 8855513644349823500462) (lf 9224444002425929318470) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 6420169582758764707864)) (node (node (lf 126456052433063) (lf 1071984262045827084) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595131529) (lf 8560235090792355086362) (lf 128106595131529) (lf 128106595131529)) (lf 16980590828) (lf 8855211861385427648542)) (node (node (lf 25841409253391) (lf 9224137726864941989902) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 7305676356389798494246) (lf 64327403610181) (lf 64327403610181)) (lf 3522857) (lf 945863679390810145)))) (node (node (node (node (lf 13221666949) (lf 765686706262343688) (lf 13221666949) (lf 13221666949)) (node (lf 131404458745999) (lf 945833994858676238) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211594469526) (lf 8560199068592405823526) (lf 118211594469526) (lf 118211594469526)) (lf 3293509)) (node (node (lf 11879456911) (lf 882780301674709000) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 81371780251668) (lf 1531963) (lf 1531963)) (node (lf 16846266603) (lf 891820486144081988) (lf 16846266603) (lf 16846266603)) (lf 878296495538143256)) (node (node (lf 103914386186389) (lf 1044925280483049484) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 945838392905187350) (lf 1614019) (lf 1614019)) (node (lf 1007735) (lf 1126010965705261130) (lf 1007735) (lf 1007735)) (lf 7822131139562495524888)) (node (node (lf 128104447385737) (lf 7453160223793056235534) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132458639373) (lf 7453232293481722200100) (lf 51132458639373) (lf 51132458639373)) (lf 3449251) (lf 9372026963314640552008))) (node (node (node (lf 4899086345) (lf 7231763262812585050120) (lf 4899086345) (lf 4899086345)) (node (lf 16174686383) (lf 8781325800401094754324) (lf 16174686383) (lf 16174686383)) (node (lf 6241820701) (lf 1125991174495961126) (lf 6241820701) (lf 6241820701)) (lf 3162463)) (node (node (lf 954862087519248516) (lf 945830696323792904) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16845856923) (lf 738672810045767702) (lf 16845856923) (lf 16845856923)) (node (lf 1639378441399271468) (lf 1062957271984472132) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 9297843639466133225488)) (node (node (lf 104464276177038) (lf 93466273333260) (lf 104464276177038) (lf 104464276177038)) (node (lf 47834058006599) (lf 738675009069023258) (lf 47834058006599) (lf 47834058006599)) (node (lf 113643749955257345633878072) (lf 1062977063327989864) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9150296715071022415900)) (node (node (lf 129204361732267) (lf 6125057700878335901710) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 7453376408669798318116) (lf 16040714439) (lf 16040714439)) (lf 3178773) (lf 7784898572))) (node (node (node (lf 900812294652559497) (lf 8559964864919107715080) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363464596172608667668) (lf 9224119715764967358484) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 128658297356482) (lf 891806192492920874) (lf 128658297356482) (lf 128658297356482)) (lf 3285391)) (node (node (lf 84122774184073) (lf 747675606019325964) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 8560054944608236683286) (lf 12684992669) (lf 12684992669)) (node (lf 69826438094895) (lf 8781596043866528170054) (lf 69826438094895) (lf 69826438094895)) (lf 9297870661063897497616)) (node (node (lf 1026919682362613892) (lf 945866977925742604) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57730333745221) (lf 7748515301152875118618) (lf 57730333745221) (lf 57730333745221)) (lf 140204578660539) (lf 7379517370382741323804)) (node (node (lf 103915460059301) (lf 747675611254013966) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646737) (lf 1044925281423130660) (lf 1646737) (lf 1646737)) (lf 3359007) (lf 84671053348890))) (node (node (node (lf 1171471) (lf 7305658325498614562824) (lf 1171471) (lf 1171471)) (node (lf 855785096552431766) (lf 891794097865015316) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66528037642313) (lf 1044928579958013994) (lf 66528037642313) (lf 66528037642313)) (lf 3187075)) (node (node (lf 102814874558603) (lf 945838390622994444) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325175) (lf 8560181045397803286550) (lf 17114325175) (lf 17114325175)) (node (lf 1974385) (lf 8560235117180634153034) (lf 1974385) (lf 1974385)) (lf 7526974227183351070744)) (node (node (lf 57727112224777) (lf 129750291808268) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 945840592062660634) (lf 50033081294923) (lf 50033081294923)) (lf 69827243729007) (lf 7527055302971760164908)) (node (node (lf 61026049777679) (lf 8781532962685419290638) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 8781415882289246978086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3309867) (lf 1062958370958917665)))) (node (node (node (node (lf 188425) (lf 945830694041518088) (lf 188425) (lf 188425)) (node (lf 8781505959783715651726) (lf 1044913186795225102) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232909905947) (lf 8781596026274342125606) (lf 52232909905947) (lf 52232909905947)) (lf 3490121)) (node (node (lf 1243039680132513813) (lf 8781541966586139164680) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 11585104751533025091610) (lf 7231817313704694988822) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16040943819) (lf 8560199085085080240196) (lf 16040943819) (lf 16040943819)) (lf 954870333855924252)) (node (node (lf 12617752730) (lf 765703198936973324) (lf 12617752730) (lf 12617752730)) (node (lf 1613893) (lf 1044917584841736214) (lf 1613893) (lf 1613893)) (node (lf 8389566549) (lf 1044950570056351826) (lf 8389566549) (lf 8389566549)) (lf 9371657641756916432920)) (node (node (lf 8560081976655523119240) (lf 675618017215954958) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871749) (lf 747687705881919524) (lf 130305886871749) (lf 130305886871749)) (lf 3358983) (lf 74775447830536))) (node (node (node (lf 92918464454789) (lf 639585921796259848) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653521) (lf 8559982885914686996500) (lf 11879653521) (lf 11879653521)) (node (lf 8523603999) (lf 7748515309948968140842) (lf 8523603999) (lf 8523603999)) (lf 3375457)) (node (node (lf 10256777044239291973655) (lf 1044909888126124040) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4094124077) (lf 7231871356900223533078) (lf 4094124077) (lf 4094124077)) (node (lf 139104127590605) (lf 107760059318340) (lf 139104127590605) (lf 139104127590605)) (lf 6862891436130552741904)) (node (node (lf 270353) (lf 945863679390810124) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 7305658335394219212826) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712007864) (lf 1126027458379694184) (lf 16712007864) (lf 16712007864)) (lf 9150341751067296202780)) (node (node (lf 1053944579064430763) (lf 7453223274187839537166) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 113813078204559) (lf 8781541981979301953572) (lf 113813078204559) (lf 113813078204559)) (lf 3293461) (lf 1062927584633036814))) (node (node (node (lf 11476885643) (lf 675614718815289352) (lf 11476885643) (lf 11476885643)) (node (lf 12685058197) (lf 7748398204264028389396) (lf 12685058197) (lf 12685058197)) (node (lf 15906676933) (lf 8560199070791429079082) (lf 15906676933) (lf 15906676933)) (lf 3441009)) (node (node (lf 101165338640520) (lf 945833992576417804) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341815) (lf 9224137731262988501014) (lf 4228341815) (lf 4228341815)) (node (lf 132507192090831) (lf 1044943973120802886) (lf 132507192090831) (lf 132507192090831)) (lf 9371720687753653223440)) (node (node (lf 1324087980348211239) (lf 111058593857548) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13490512069) (lf 8560181047596826542106) (lf 13490512069) (lf 13490512069)) (lf 1144052860663316666) (lf 8855355975473992138780)) (node (node (lf 130304812884133) (lf 7305676343195658960910) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410953392339) (lf 1062939679932645412) (lf 120410953392339) (lf 120410953392339)) (lf 3260709) (lf 1044925280483049505))) (node (node (node (lf 96217938927759) (lf 747672312853348360) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 909808496374530068) (lf 8120639541) (lf 8120639541)) (node (lf 1621357445551554600) (lf 9224434979833511772202) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3416479)) (node (node (lf 120409073901723) (lf 82471156891660) (lf 120409073901723) (lf 120409073901723)) (node (lf 516129) (lf 891795197510860822) (lf 516129) (lf 516129)) (node (lf 13577380161132323242032) (lf 945866980341727306) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 8855139800492854706200)) (node (node (lf 101716168335525) (lf 137447141703692) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206509478091) (lf 8781713113267584204826) (lf 129206509478091) (lf 129206509478091)) (lf 140204578824383) (lf 8855355984270085161004)) (node (node (lf 131403519221931) (lf 8560181040999756775438) (lf 131403519221931) (lf 131403519221931)) (node (lf 14295908500) (lf 7305793449980110340134) (lf 14295908500) (lf 14295908500)) (lf 3457327) (lf 1071967770646528074))))) (node (node (node (node (node (lf 1597573) (lf 1071986461069115425) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 9224263827654508593166) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 882796794349125670) (lf 47834326425623) (lf 47834326425623)) (lf 3350935)) (node (node (lf 927837191354318991) (lf 765686711228645384) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622839) (lf 945837293527777300) (lf 16711622839) (lf 16711622839)) (node (lf 9150666052579048063176) (lf 1125993373519216682) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3383707)) (node (node (lf 981886983818403978) (lf 1062934181702746124) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564861) (lf 8781559988681230073878) (lf 1564861) (lf 1564861)) (node (lf 132507192107185) (lf 1044946172144058442) (lf 132507192107185) (lf 132507192107185)) (lf 6346391613663047041048)) (node (node (lf 101716168335497) (lf 7748299121773691174926) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634004080183119200394) (lf 1071941381629263898) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114710206) (lf 9371846805035894243374))) (node (node (node (lf 581647) (lf 74774709633032) (lf 581647) (lf 581647)) (node (lf 3288719377) (lf 9224443971639603740686) (lf 3288719377) (lf 3288719377)) (node (lf 138003407855819) (lf 9224416963235979001894) (lf 138003407855819) (lf 138003407855819)) (lf 3293515)) (node (node (lf 117110136316053) (lf 8560199052099731406856) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916399583387) (lf 693636813906198550) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224444023324234301610) (lf 8707809066472044118084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 5756068777307456864272)) (node (node (lf 86441664369572614550798358) (lf 91267250044940) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125908377247941) (lf 1071939182471790614) (lf 125908377247941) (lf 125908377247941)) (node (lf 68727329169461) (lf 1071972167820623954) (lf 68727329169461) (lf 68727329169461)) (lf 6862900449926877265948)) (node (node (lf 32438747504683) (lf 7231817309306648477710) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 7748398213060121411620) (lf 43435743043599) (lf 43435743043599)) (lf 3326221) (lf 90162369667084))) (node (node (node (lf 110511187435657) (lf 6051207670890045292552) (lf 110511187435657) (lf 110511187435657)) (node (lf 12483739828) (lf 7231871355800711905300) (lf 12483739828) (lf 12483739828)) (node (lf 12987084340327049003040) (lf 882798993372381226) (lf 12987084340327049003040) (lf 12987084340327049003040)) (lf 3309929)) (node (node (lf 100066162573463) (lf 1071931486024613896) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685107381) (lf 747680009300525078) (lf 12685107381) (lf 12685107381)) (node (lf 9298240007368015970476) (lf 8707773038774536716358) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 9150287701274697891856)) (node (node (lf 160532187676709) (lf 945864778902454284) (lf 160532187676709) (lf 160532187676709)) (node (lf 1035945575462789314) (lf 7305676349792728727578) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8389615707) (lf 1126029657402949740) (lf 8389615707) (lf 8389615707)) (lf 7527046286976412385308)) (node (node (lf 24741897609229) (lf 738668411999256590) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695945) (lf 9224281854147646013476) (lf 1695945) (lf 1695945)) (lf 3195163) (lf 945837291111456788))) (node (node (node (lf 42333143965709) (lf 6125057697579801018376) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 7748515297854340235284) (lf 1499191) (lf 1499191)) (node (lf 15638257863) (lf 8560235099588448108586) (lf 15638257863) (lf 15638257863)) (lf 3178869)) (node (node (lf 50031738724379) (lf 909808493555515404) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 8707745990788493377558) (lf 8523341855) (lf 8523341855)) (node (lf 140203773452463) (lf 9224434995226674561094) (lf 140203773452463) (lf 140203773452463)) (lf 5829873772398985314328)) (node (node (lf 1035927981531660455) (lf 115456640434188) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595147913) (lf 9224263834251578359834) (lf 128106595147913) (lf 128106595147913)) (lf 114852675792889672658288700) (lf 7379472335485979164702)) (node (node (lf 1062952877965025444) (lf 8781415869095107444750) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 64327135158341) (lf 1125990074984333348) (lf 64327135158341) (lf 64327135158341)) (lf 3227943) (lf 1062942977795899425)))) (node (node (node (node (lf 11074084997) (lf 675614712372756488) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971407) (lf 8560235084195285319694) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430126278) (lf 8781541983078813581350) (lf 14430126278) (lf 14430126278)) (lf 3473729)) (node (node (lf 10035244966473436872712) (lf 8560172030501967134728) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416524441) (lf 9224434967738883866644) (lf 12416524441) (lf 12416524441)) (node (lf 9150666052579047833768) (lf 8560181070686570725444) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 878288798419763216)) (node (node (lf 33537051025421) (lf 765702099425329164) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548465) (lf 8560235088593331830806) (lf 1548465) (lf 1548465)) (node (lf 974965) (lf 1071967769774112842) (lf 974965) (lf 974965)) (lf 7379409281792660979736)) (node (node (lf 128104984289445) (lf 6272568603073497448462) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551710789) (lf 6272640672762163413028) (lf 59928551710789) (lf 59928551710789)) (lf 1056881) (lf 9150539919346505515054))) (node (node (node (lf 9666409167489918418952) (lf 6051171642093026263048) (lf 9666409167489918418952) (lf 9666409167489918418952)) (node (lf 11879702701) (lf 6124994653782087483412) (lf 11879702701) (lf 11879702701)) (node (lf 120410617757850) (lf 1071947978564812838) (lf 120410617757850) (lf 120410617757850)) (lf 3473749)) (node (node (lf 810733705035423876) (lf 8560235080896750436360) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 138001528610987) (lf 7748371183765775745046) (lf 138001528610987) (lf 138001528610987)) (node (lf 68726792233005) (lf 9224317900536851087428) (lf 68726792233005) (lf 68726792233005)) (lf 6862873421732043227152)) (node (node (lf 87421510402190) (lf 945849385739436044) (lf 87421510402190) (lf 87421510402190)) (node (lf 8412670170696942895236) (lf 1125982378402938902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69827109511255) (lf 1126015363751772242) (lf 69827109511255) (lf 69827109511255)) (lf 7822131141761518780444)) (node (node (lf 163831125229611) (lf 8781343811501069385742) (lf 163831125229611) (lf 163831125229611)) (node (lf 13893198023) (lf 8781532974780047196196) (lf 13893198023) (lf 13893198023)) (lf 3457297) (lf 127550328414220))) (node (node (node (lf 900803498022609028) (lf 7305586267904576503816) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1482805) (lf 8781397857995132813332) (lf 1482805) (lf 1482805)) (node (lf 1925351) (lf 8560181056392919564330) (lf 1925351) (lf 1925351)) (lf 3309933)) (node (node (lf 1253401) (lf 675618010907656204) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 7305676347593705472022) (lf 12685058221) (lf 12685058221)) (node (lf 69826572574799) (lf 9224281872839343685702) (lf 69826572574799) (lf 69826572574799)) (lf 6641539514444890226704)) (node (node (lf 810742502202318980) (lf 108859436351500) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259987013) (lf 765696606833295386) (lf 57729259987013) (lf 57729259987013)) (node (lf 140204713140443) (lf 137447141720180) (lf 140204713140443) (lf 140204713140443)) (lf 9371720694350722990108)) (node (node (lf 90673421238059478307651620) (lf 7231871352502177021966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1974477) (lf 945846089620799524) (lf 1974477) (lf 1974477)) (lf 3326235) (lf 1062931982679547926))) (node (node (node (lf 1207006483456327693) (lf 738665113598590984) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12819292311) (lf 8560181044298291658772) (lf 12819292311) (lf 12819292311)) (node (lf 15503777959) (lf 945849388155682858) (lf 15503777959) (lf 15503777959)) (lf 3424633)) (node (node (lf 87421711769739) (lf 882787994900283404) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325179) (lf 9224254824853300346902) (lf 17114325179) (lf 17114325179)) (node (lf 9372026984762365821102) (lf 108859570946118) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 6641530511643681980440)) (node (node (lf 1384489) (lf 127551134302220) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 8707809043382299934746) (lf 15638012041) (lf 15638012041)) (lf 16980590780) (lf 6862972508620426952734)) (node (node (lf 61026049810471) (lf 7305793436785970806798) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 7453250308979743342630) (lf 48933972254741) (lf 48933972254741)) (lf 3162411) (lf 107759924707361)))) (node (node (node (node (lf 13221798021) (lf 882780298318807048) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 945833994992893966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385289) (lf 909818391979180070) (lf 5973385289) (lf 5973385289)) (lf 3342661)) (node (node (lf 1220629) (lf 7453376393276635529224) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 1125981278891311124) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906726091) (lf 891820486278299716) (lf 15906726091) (lf 15906726091)) (lf 878297595049787416)) (node (node (lf 103364630364308) (lf 1062939679260966924) (lf 103364630364308) (lf 103364630364308)) (node (lf 1630403) (lf 945838393039405078) (lf 1630403) (lf 1630403)) (node (lf 974931) (lf 1126010965705277514) (lf 974931) (lf 974931)) (lf 8855148807692109463576)) (node (node (lf 128104984289417) (lf 7748308128972945932302) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 7748380198661611896868) (lf 59928551661581) (lf 59928551661581)) (lf 3482023) (lf 8855392030659290234956))) (node (node (node (lf 40133852274697) (lf 7305550239107557474312) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 675621315885056020) (lf 11879686313) (lf 11879686313)) (node (lf 8389369885) (lf 1125991174495977510) (lf 8389369885) (lf 8389369885)) (lf 3293535)) (node (node (lf 1237015) (lf 945830696458010632) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 738672810179985430) (lf 138001260044443) (lf 138001260044443)) (node (lf 132507057823949) (lf 9224434994127162933316) (lf 132507057823949) (lf 132507057823949)) (lf 5829873768000938803216)) (node (node (lf 270367) (lf 93466407550988) (lf 270367) (lf 270367)) (node (lf 5302198343) (lf 738675009203240986) (lf 5302198343) (lf 5302198343)) (node (lf 2040040) (lf 9224435013918372233320) (lf 2040040) (lf 2040040)) (lf 9297870667660967264284)) (node (node (lf 102815948431499) (lf 6272631653468280750094) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165199) (lf 7748524313849688014884) (lf 13893165199) (lf 13893165199)) (lf 3195157) (lf 738668406630522894))) (node (node (node (lf 10403045515) (lf 8707538817509052563464) (lf 10403045515) (lf 10403045515)) (node (lf 12416622757) (lf 7231889370199221420052) (lf 12416622757) (lf 12416622757)) (node (lf 15906709733) (lf 891806192627138602) (lf 15906709733) (lf 15906709733)) (lf 3309935)) (node (node (lf 101715094462613) (lf 765690004797243404) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 8707628897198181531670) (lf 16980091053) (lf 16980091053)) (node (lf 1648386740367253582) (lf 945864781184254022) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 6862963493724590800912)) (node (node (lf 1026919682631049348) (lf 1044946171204288524) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 882790197145141274) (lf 57729259970569) (lf 57729259970569)) (lf 138004481663163) (lf 9150485866255372320796)) (node (node (lf 130303739125925) (lf 747675611388231694) (lf 130303739125925) (lf 130303739125925)) (node (lf 1974417) (lf 9224416962136467374116) (lf 1974417) (lf 1974417)) (lf 3178789) (lf 747687700647411745))) (node (node (node (lf 3154255887) (lf 7453232278088559411208) (lf 3154255887) (lf 3154255887)) (node (lf 3825655861) (lf 891794097999233044) (lf 3825655861) (lf 3825655861)) (node (lf 66528037642281) (lf 8781713122063677227050) (lf 66528037642281) (lf 66528037642281)) (lf 3219847)) (node (node (lf 120407060603019) (lf 1044917583901540364) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819226783) (lf 8707754997987748134934) (lf 12819226783) (lf 12819226783)) (node (lf 62129856946281) (lf 8707809069770579001418) (lf 62129856946281) (lf 62129856946281)) (lf 7600761203478323494936)) (node (node (lf 89464347826477860678582280) (lf 130849669234700) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 181424653697099) (lf 1044919783730774042) (lf 181424653697099) (lf 181424653697099)) (lf 69827243663455) (lf 8043564137036567134252)) (node (node (lf 91277957943850287122137102) (lf 882783600075374606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400518164) (lf 765703203903062054) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3326251) (lf 1126008766681628705)))) (node (node (node (node (lf 319497) (lf 1044909887320064008) (lf 319497) (lf 319497)) (node (lf 8781505959783715618958) (lf 9224416950041839468558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 50033349713947) (lf 945847188998209574) (lf 50033349713947) (lf 50033349713947)) (lf 3162443)) (node (node (lf 99516339658901) (lf 891787500795248648) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558541550600218) (lf 7305604289999667413014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040943787) (lf 8781560013969997512772) (lf 16040943787) (lf 16040943787)) (lf 900827138461597726)) (node (node (lf 12617752724) (lf 882796790993436684) (lf 12617752724) (lf 12617752724)) (node (lf 46734412161093) (lf 9224416954439885979670) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389566517) (lf 1044950570190569554) (lf 8389566517) (lf 8389566517)) (lf 6198817663272125448220)) (node (node (lf 8560118005452542083208) (lf 675618017350172686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906480325) (lf 747687706016137252) (lf 15906480325) (lf 15906480325)) (lf 3178765) (lf 891787497707937800))) (node (node (node (lf 110510650499205) (lf 9224011622776840503304) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686377) (lf 8781343814799604269076) (lf 16174686377) (lf 16174686377)) (node (lf 105785658223678075989245982) (lf 8560172049193664806954) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408225)) (node (node (lf 100615985504407) (lf 1044909888260341768) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 7305658333195195957270) (lf 4094124061) (lf 4094124061)) (node (lf 139104127590573) (lf 1126007667170377796) (lf 139104127590573) (lf 139104127590573)) (lf 7379400270195359711248)) (node (node (lf 1351717) (lf 1044942872669356044) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 7748380193164053757978) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056315) (lf 1071986461471785068) (lf 2056315) (lf 2056315)) (lf 9371702679952213475356)) (node (node (lf 1053937981860438154) (lf 7748371179367729233934) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 131405532717199) (lf 891802893958037540) (lf 131405532717199) (lf 131405532717199)) (lf 3326229) (lf 1071934784021995534))) (node (node (node (lf 13624369291) (lf 9224047651573859532808) (lf 13624369291) (lf 13624369291)) (node (lf 12148056213) (lf 765693308298412052) (lf 12148056213) (lf 12148056213)) (node (lf 15906676901) (lf 8707773023381373927466) (lf 15906676901) (lf 15906676901)) (lf 3457393)) (node (node (lf 101165338624136) (lf 1062927584632881164) (lf 101165338624136) (lf 101165338624136)) (node (lf 4228341807) (lf 7305793441184017317910) (lf 4228341807) (lf 4228341807)) (node (lf 132507192090799) (lf 9224416980828165046342) (lf 132507192090799) (lf 132507192090799)) (lf 7527109330774125920272)) (node (node (lf 100617059377319) (lf 1044950569250865164) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 8707755000186771390490) (lf 128106595147973) (lf 128106595147973)) (lf 1135045110511911098) (lf 9371864809538799108124)) (node (node (lf 846773498580123812) (lf 7453250295785603809294) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 117661972979906) (lf 1071946879053185060) (lf 117661972979906) (lf 117661972979906)) (lf 3309861) (lf 1062939679260966945))) (node (node (node (lf 113810124972175) (lf 7305676339897124077576) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639513) (lf 8560235087493820203028) (lf 8120639513) (lf 8120639513)) (node (lf 1621361843598065704) (lf 1071950177588068394) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3441021)) (node (node (lf 120409073868939) (lf 82471291109388) (lf 120409073868939) (lf 120409073868939)) (node (lf 499745) (lf 9224263832052555104278) (lf 499745) (lf 499745)) (node (lf 13577380161132323209264) (lf 9224317903835385970762) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 9150287705672744402968)) (node (node (lf 92919941079177) (lf 137447141720076) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455051) (lf 1062934182240288794) (lf 113813212455051) (lf 113813212455051)) (lf 17114808558) (lf 9298077842039919706156)) (node (node (lf 97318524477583) (lf 8707754993589701623822) (lf 97318524477583) (lf 97318524477583)) (node (lf 117112082825364) (lf 7453367402570055188518) (lf 117112082825364) (lf 117112082825364)) (lf 3473717) (lf 111058459639841))))) (node (node (node (node (node (lf 1597579) (lf 1126029657402867745) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 909805197839646734) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003799) (lf 9224254833649393369126) (lf 65426781003799) (lf 65426781003799)) (lf 3375425)) (node (node (lf 927837191354310794) (lf 765686711362863112) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622761) (lf 1044916485195890708) (lf 12416622761) (lf 12416622761)) (node (lf 9150666052579048063144) (lf 1125993373519233066) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473791)) (node (node (lf 981886983952621706) (lf 84670180179980) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564857) (lf 909809595886157846) (lf 1564857) (lf 1564857)) (node (lf 16175177961) (lf 8781713139655863271498) (lf 16175177961) (lf 16175177961)) (lf 6420178589958019465240)) (node (node (lf 128105521160359) (lf 666610817961197582) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058123378647646346) (lf 84670315135002) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1056895) (lf 9150512897748741242926))) (node (node (node (lf 319511) (lf 1125974681820692488) (lf 319511) (lf 319511)) (node (lf 7583703087) (lf 78073245368334) (lf 7583703087) (lf 7583703087)) (node (lf 120410684874907) (lf 1062940779310055462) (lf 120410684874907) (lf 120410684874907)) (lf 3342667)) (node (node (lf 99516339626117) (lf 8781559980984648679432) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819325099) (lf 6125057705276382412822) (lf 12819325099) (lf 12819325099)) (node (lf 1941613) (lf 8781596042767016542276) (lf 1941613) (lf 1941613)) (lf 5829855753602429288464)) (node (node (lf 86441664369572614550765582) (lf 91267384262668) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670172896167502018) (lf 1071939182606008342) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13724936103172250435636) (lf 1071972167954841682) (lf 13724936103172250435636) (lf 13724936103172250435636)) (lf 7379409283991684235292)) (node (node (lf 1342104577880981547) (lf 7305604285601620901902) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028197556239) (lf 765702104391434276) (lf 61028197556239) (lf 61028197556239)) (lf 3375377) (lf 93461307203596))) (node (node (node (lf 110512261177481) (lf 6124994647185017716744) (lf 110512261177481) (lf 110512261177481)) (node (lf 1491124) (lf 7305658332095684329492) (lf 1491124) (lf 1491124)) (node (lf 1892581) (lf 9224254835848416624682) (lf 1892581) (lf 1892581)) (lf 3178861)) (node (node (lf 117658348617879) (lf 74774710485000) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685107373) (lf 747680009434742806) (lf 12685107373) (lf 12685107373)) (node (lf 9298226494919463764140) (lf 8781560015069509140550) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 9371648630159615164432)) (node (node (lf 99517413531813) (lf 1044943972181000204) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865442498) (lf 7748398207562563272730) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389615675) (lf 130849803501678) (lf 8389615675) (lf 8389615675)) (lf 7822194192156302082076)) (node (node (lf 59926403964965) (lf 738668412133474318) (lf 59926403964965) (lf 59926403964965)) (node (lf 1974479) (lf 8707809048879858073636) (lf 1974479) (lf 1974479)) (lf 3244315) (lf 81371645354004))) (node (node (node (lf 42334217707533) (lf 7305649318299359805448) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639143) (lf 8707745989688981749780) (lf 12416639143) (lf 12416639143)) (node (lf 15638257831) (lf 8707809052178392956970) (lf 15638257831) (lf 15638257831)) (lf 3252619)) (node (node (lf 1270046982769180699) (lf 945837291111350284) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325111) (lf 8781532967083465801750) (lf 12819325111) (lf 12819325111)) (node (lf 9372026984762366017742) (lf 1071965570750857286) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 6198808653873847435288)) (node (node (lf 126455515512999) (lf 1126015363751493644) (lf 126455515512999) (lf 126455515512999)) (node (lf 15638012101) (lf 909811794909413402) (lf 15638012101) (lf 15638012101)) (lf 114852675792886373586534460) (lf 7527046288075924013086)) (node (node (lf 1433647) (lf 765690009763528718) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1125990074984349732) (lf 46734814781461) (lf 46734814781461)) (lf 3424553) (lf 93466273333281)))) (node (node (node (node (lf 13221568645) (lf 738665108095467528) (lf 13221568645) (lf 13221568645)) (node (lf 105015105872015) (lf 8707809036785230168078) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430126230) (lf 891803993469665318) (lf 14430126230) (lf 14430126230)) (lf 3178821)) (node (node (lf 97316511015049) (lf 8707745983091911983112) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622825) (lf 1071938082960162836) (lf 16711622825) (lf 16711622825)) (node (lf 9150666052578913616040) (lf 8707755023276515573828) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 878287699444989976)) (node (node (lf 51129237069837) (lf 891802890870751244) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 8707809041183276679190) (lf 1515697) (lf 1515697)) (node (lf 1007733) (lf 1071967769908330570) (lf 1007733) (lf 1007733)) (lf 7526983234382605828120)) (node (node (lf 101716168319113) (lf 7231799294908138962958) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 7231871364596804927524) (lf 42336231399437) (lf 42336231399437)) (lf 3252619) (lf 8855365006862502707272))) (node (node (node (lf 1122313) (lf 6124958618387998687240) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 6272568606372032331796) (lf 11879702697) (lf 11879702697)) (node (lf 137453651968154) (lf 1071947978699030566) (lf 137453651968154) (lf 137453651968154)) (lf 3539285)) (node (node (lf 954848893111279748) (lf 8707809033486695284744) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12550758555) (lf 8560027923010472411158) (lf 12550758555) (lf 12550758555)) (node (lf 1639378441600868396) (lf 8707908145663846449220) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 7526956208386795044880)) (node (node (lf 104464276209814) (lf 1044928579017981964) (lf 104464276209814) (lf 104464276209814)) (node (lf 8412670172895966150788) (lf 1125982378402955286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13798732086666477617206) (lf 1126015363751788626) (lf 13798732086666477617206) (lf 13798732086666477617206)) (lf 7895918118056491204636)) (node (node (lf 102816082665643) (lf 693632415725469710) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 882795694703280164) (lf 16040714443) (lf 16040714443)) (lf 3490065) (lf 129749620105228))) (node (node (node (lf 900812294115631236) (lf 7453160220494521352200) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64325524299813) (lf 747678909788897300) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892547) (lf 8707755008982864412714) (lf 1892547) (lf 1892547)) (lf 3342701)) (node (node (lf 13745439023113) (lf 693632409685573644) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 7453250300183650320406) (lf 12685058205) (lf 12685058205)) (node (lf 69826572574767) (lf 8560235114981610897478) (lf 69826572574767) (lf 69826572574767)) (lf 7526983229984559317008)) (node (node (lf 1026919682631073957) (lf 108859570569228) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 40136939708425) (lf 765696606967513114) (lf 40136939708425) (lf 40136939708425)) (lf 140204713140411) (lf 7527055294175667142684)) (node (node (lf 97318390292645) (lf 7453232281387094294542) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679505) (lf 9224317882944665042980) (lf 1679505) (lf 1679505)) (lf 3375389) (lf 765696601867165722))) (node (node (node (lf 1207006484530069517) (lf 6272640657369000624136) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12282290327) (lf 8707754996888236507156) (lf 12282290327) (lf 12282290327)) (node (lf 1071984270166769830) (lf 8707908131370195288106) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3449251)) (node (node (lf 102815008792731) (lf 891795194289242124) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 7453376400973216923670) (lf 12819292335) (lf 12819292335)) (node (lf 9372026984762097385646) (lf 1126008766682005574) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 6862891440528599253016)) (node (node (lf 22542605918217) (lf 127551268519948) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 8781596019677272358938) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139105000063164) (lf 9371729702649489375262)) (node (node (lf 61027123585067) (lf 7748515294555805351950) (lf 61027123585067) (lf 61027123585067)) (node (lf 64327672045637) (lf 7748398214159633039398) (lf 64327672045637) (lf 64327672045637)) (lf 3195179) (lf 909835981346619425)))) (node (node (node (node (lf 882795696851320965) (lf 891787497707765768) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 8781505959783715651750) (lf 9224317870850037137422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901657) (lf 909818392113397798) (lf 8120901657) (lf 8120901657)) (lf 3408201)) (node (node (lf 1243022086335823893) (lf 7748524298456525225992) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 34638576050203) (lf 1125981278891327508) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906726059) (lf 9224263857341322543172) (lf 15906726059) (lf 15906726059)) (lf 878304192119652376)) (node (node (lf 10537353364) (lf 90167738400780) (lf 10537353364) (lf 10537353364)) (node (lf 1663171) (lf 8781695096670051434518) (lf 1663171) (lf 1663171)) (node (lf 1007699) (lf 8707908153360427843666) (lf 1007699) (lf 1007699)) (lf 9150296712871999160344)) (node (node (lf 6789194545579406164104) (lf 8707538820807587446798) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980293) (lf 8560036937906308562980) (lf 13758980293) (lf 13758980293)) (lf 3514795) (lf 9298113888429124780108))) (node (node (node (lf 40134926016521) (lf 8781289765007005958152) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686289) (lf 9224047658170929299476) (lf 11879686289) (lf 11879686289)) (node (lf 6376087631) (lf 7305793452179133595690) (lf 6376087631) (lf 6376087631)) (lf 3318163)) (node (node (lf 30238650343447) (lf 9224317867551502254088) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227824150619963546) (lf 9224110709665224228886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139104396091565) (lf 1071964471239229508) (lf 139104396091565) (lf 139104396091565)) (lf 6346382602065745772560)) (node (node (lf 270365) (lf 1125993373518610444) (lf 270365) (lf 270365)) (node (lf 5839069255) (lf 6272640667264605274138) (lf 5839069255) (lf 5839069255)) (node (lf 16712007864) (lf 127551268618344) (lf 16712007864) (lf 16712007864)) (lf 9371657643955939688476)) (node (node (lf 102816082649227) (lf 7231862345302922264590) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714383) (lf 8560181053094384680996) (lf 16040714383) (lf 16040714383)) (lf 3227925) (lf 765690004797399054))) (node (node (node (lf 11476787339) (lf 8781325793804024987656) (lf 11476787339) (lf 11476787339)) (node (lf 12416622741) (lf 7305676346494193844244) (lf 12416622741) (lf 12416622741)) (node (lf 15638241477) (lf 9224263843047671382058) (lf 15638241477) (lf 15638241477)) (lf 3342703)) (node (node (lf 101715094446217) (lf 882783596853706764) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 765694407810039830) (lf 16980091037) (lf 16980091037)) (node (lf 1648379043718479918) (lf 945864781318471750) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 7379472327789397770256)) (node (node (lf 1368103) (lf 1071967769371164684) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 882790197279359002) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1144052860663447770) (lf 7822338307344378200092)) (node (node (lf 130304812884139) (lf 9224119712466432475150) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728595) (lf 8781713118765142343716) (lf 1728595) (lf 1728595)) (lf 3195173) (lf 882795691481792545))) (node (node (node (lf 5301854223) (lf 8707610875103090622472) (lf 5301854223) (lf 5301854223)) (node (lf 3825655833) (lf 7748542319452104507412) (lf 3825655833) (lf 3825655833)) (node (lf 62129453998121) (lf 1062942978333311018) (lf 62129453998121) (lf 62129453998121)) (lf 3375485)) (node (node (lf 102815008776331) (lf 1062931982679457804) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325167) (lf 8781541974282720559126) (lf 17114325167) (lf 17114325167)) (node (lf 62129856946225) (lf 8781596046065551425610) (lf 62129856946225) (lf 62129856946225)) (lf 7895909108658213191704)) (node (node (lf 89464347826477860678565896) (lf 130849803452428) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181425459003467) (lf 1044919783864991770) (lf 181425459003467) (lf 181425459003467)) (lf 115457138711704186097745982) (lf 7527109346167288709164)) (node (node (lf 97318524510375) (lf 882783600209592334) (lf 97318524510375) (lf 97318524510375)) (node (lf 117112149942421) (lf 765703204037279782) (lf 117112149942421) (lf 117112149942421)) (lf 3440941) (lf 1062960569982205985)))) (node (node (node (node (lf 581641) (lf 1062924286097981448) (lf 581641) (lf 581641)) (node (lf 8781505959233624260750) (lf 1062927585170522126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072629275) (lf 945847189132427302) (lf 67626072629275) (lf 67626072629275)) (lf 3195211)) (node (node (lf 117108525703317) (lf 891787500929466376) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107371) (lf 7748326147769501958166) (lf 12685107371) (lf 12685107371)) (node (lf 16846250187) (lf 909834884653596740) (lf 16846250187) (lf 16846250187)) (lf 918841536971112478)) (node (node (lf 17044242358287) (lf 945847186716147724) (lf 17044242358287) (lf 17044242358287)) (node (lf 178125984563269) (lf 1062931983217033238) (lf 178125984563269) (lf 178125984563269)) (node (lf 7852433461) (lf 9224416987425234813010) (lf 7852433461) (lf 7852433461)) (lf 6346391615862070296604)) (node (node (lf 8560118009301034123400) (lf 9224047654872394416142) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129756131049668) (lf 9224119724561060380708) (lf 129756131049668) (lf 129756131049668)) (lf 3244301) (lf 891787501667663880))) (node (node (node (lf 92919001325701) (lf 6124985639985762959368) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686353) (lf 693635714394570772) (lf 16174686353) (lf 16174686353)) (node (lf 778273) (lf 8707746001783609655338) (lf 778273) (lf 778273)) (lf 3473761)) (node (node (lf 118208171548823) (lf 9224416946743304585224) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 7453232285785140805654) (lf 8389107771) (lf 8389107771)) (node (lf 9298240007368016167116) (lf 1126007667170394180) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 7526974222785304559632)) (node (node (lf 29140078370853) (lf 1062957271447273484) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 8707610884998695272474) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523849851) (lf 1071986461606002796) (lf 8523849851) (lf 8523849851)) (lf 6420241642551826022428)) (node (node (lf 1053944578930204810) (lf 8560027918612425900046) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131405532684431) (lf 891802894092255268) (lf 131405532684431) (lf 131405532684431)) (lf 3211543) (lf 765693303332282388))) (node (node (node (lf 13624500363) (lf 7305604282303086018568) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 765693308432629780) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369543845) (lf 8781559999676346351658) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 1269787) (lf 78073110315020) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 7453367393773962166294) (lf 4228341791) (lf 4228341791)) (node (lf 140203907735783) (lf 8781713137456840015942) (lf 140203907735783) (lf 140203907735783)) (lf 7822338300747308433424)) (node (node (lf 127005875314855) (lf 1062964968028782604) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 8781541976481743814682) (lf 110514274869385) (lf 110514274869385)) (lf 1144052309766652090) (lf 6346436652957855711262)) (node (node (lf 1062946280693907620) (lf 7748398200965493506062) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119860996235458) (lf 1071946879187402788) (lf 119860996235458) (lf 119860996235458)) (lf 3326245) (lf 882798990016725025))) (node (node (node (lf 783713206245908618) (lf 7748398197666958622728) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639157) (lf 8707809040083765051412) (lf 12416639157) (lf 12416639157)) (node (lf 132506789388489) (lf 1071950177722286122) (lf 132506789388489) (lf 132506789388489)) (lf 3473789)) (node (node (lf 837756402579759242) (lf 1125982378402168844) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 466977) (lf 7748542320551616135190) (lf 466977) (lf 466977)) (node (lf 13577380161132188991536) (lf 8707908148962381332554) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 9297861658262689251352)) (node (node (lf 128104447402149) (lf 5682263785514463297550) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410282221707) (lf 1062934182374506522) (lf 120410282221707) (lf 120410282221707)) (lf 140204511707326) (lf 9371864818334892130348)) (node (node (lf 131403519221927) (lf 8781541969884674048014) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295793812) (lf 7748515307749944885286) (lf 14295793812) (lf 14295793812)) (lf 3359035) (lf 115456506216481))))) (node (node (node (node (node (lf 13020250244) (lf 1126030756914511905) (lf 13020250244) (lf 13020250244)) (node (lf 105015105904783) (lf 909805197973864462) (lf 105015105904783) (lf 105015105904783)) (node (lf 65426780905495) (lf 7748524314949199642662) (lf 65426780905495) (lf 65426780905495)) (lf 3408193)) (node (node (lf 1187857) (lf 7305793433487435923464) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 1062930883705405460) (lf 12416622745) (lf 12416622745)) (node (lf 8855486620552901755048) (lf 7453376426261984362564) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 878285499884830736)) (node (node (lf 1286173) (lf 84670314397708) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 909809596020375574) (lf 1564849) (lf 1564849)) (node (lf 16175177905) (lf 1062960570519355466) (lf 16175177905) (lf 16175177905)) (lf 6641539518842936737816)) (node (node (lf 128104447402121) (lf 6051207674188580175886) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478159274122) (lf 1125984577426194458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1056893) (lf 9298086850338686091310))) (node (node (node (lf 581655) (lf 5534662808028219293704) (lf 581655) (lf 581655)) (node (lf 7583703081) (lf 1125977980356427790) (lf 7583703081) (lf 7583703081)) (node (lf 138003407855771) (lf 1062940779444273190) (lf 138003407855771) (lf 138003407855771)) (lf 3391829)) (node (node (lf 117108525670533) (lf 909801899304763400) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819325083) (lf 7231862349700968775702) (lf 12819325083) (lf 12819325083)) (node (lf 68727060930605) (lf 945863681672626244) (lf 68727060930605) (lf 68727060930605)) (lf 6346364587667236257808)) (node (node (lf 87421577519247) (lf 1125991174495322124) (lf 87421577519247) (lf 87421577519247)) (node (lf 7822338331541218279556) (lf 9224443976037650251798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523817079) (lf 9224444009022999085138) (lf 8523817079) (lf 8523817079)) (lf 7526983236581629083676)) (node (node (lf 163830319906859) (lf 7748326143371455447054) (lf 163830319906859) (lf 163830319906859)) (node (lf 61029271330887) (lf 765702104525652004) (lf 61029271330887) (lf 61029271330887)) (lf 3408145) (lf 107756703195148))) (node (node (node (lf 110512261243017) (lf 6272568599774962565128) (lf 110512261243017) (lf 110512261243017)) (node (lf 1523892) (lf 7748380189865518874644) (lf 1523892) (lf 1523892)) (node (lf 1925349) (lf 7453376411968333201450) (lf 1925349) (lf 1925349)) (lf 3195245)) (node (node (lf 117659959230615) (lf 1125974681821544456) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107357) (lf 9224119716864478986262) (lf 12685107357) (lf 12685107357)) (node (lf 9298240007367613317292) (lf 909835984165224518) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 6198817656675055681552)) (node (node (lf 99517145063557) (lf 1062958370958917644) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 8707628899397204787226) (lf 1646665) (lf 1646665)) (node (lf 68727731871803) (lf 1126030756914561134) (lf 68727731871803) (lf 68727731871803)) (lf 7895981168451274506268)) (node (node (lf 59926403964941) (lf 9224110705267177717774) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695889) (lf 8781596025174830497828) (lf 1695889) (lf 1695889)) (lf 3277083) (lf 738672804677034006))) (node (node (node (lf 42334217805837) (lf 7453223270889304653832) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639127) (lf 7453376399873705295892) (lf 12416639127) (lf 12416639127)) (node (lf 16040911047) (lf 8781596028473365381162) (lf 16040911047) (lf 16040911047)) (lf 3342711)) (node (node (lf 1270064574955225115) (lf 81371645247500) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325103) (lf 882787998121885718) (lf 12819325103) (lf 12819325103)) (node (lf 9372026984762366017710) (lf 1071965570885075014) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 6346382606463792283672)) (node (node (lf 126456052383911) (lf 1062977062656868364) (lf 126456052383911) (lf 126456052383911)) (node (lf 13490495625) (lf 909811795043631130) (lf 13490495625) (lf 13490495625)) (lf 139105067180221) (lf 7822194193255813709854)) (node (node (lf 34637770743847) (lf 765690009897746446) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327135158293) (lf 7231889380094826070054) (lf 64327135158293) (lf 64327135158293)) (lf 3457321) (lf 1125993373518610465)))) (node (node (node (node (lf 11074183301) (lf 747672307484426248) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 8781596013080202592270) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430027926) (lf 891803993603883046) (lf 14430027926) (lf 14430027926)) (lf 3227973)) (node (node (lf 9731956873) (lf 882780301540491272) (lf 9731956873) (lf 9731956873)) (node (lf 16711622809) (lf 1071938083094380564) (lf 16711622809) (lf 16711622809)) (node (lf 16040960235) (lf 8781541999571487998020) (lf 16040960235) (lf 16040960235)) (lf 878288798956634136)) (node (node (lf 85837127663781805736280084) (lf 945846087204503564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104466222612656) (lf 8781596017478249103382) (lf 104466222612656) (lf 104466222612656)) (node (lf 958547) (lf 111058594201674) (lf 958547) (lf 958547)) (lf 7600770210677578252312)) (node (node (lf 128105521160357) (lf 7305586271203111387150) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710733) (lf 7305658340891777351716) (lf 59928551710733) (lf 59928551710733)) (lf 3350935) (lf 9371873840927309676616))) (node (node (node (lf 1677860873) (lf 6272532570977943535624) (lf 1677860873) (lf 1677860873)) (node (lf 11879702673) (lf 7305586274501646270484) (lf 11879702673) (lf 11879702673)) (node (lf 8389369941) (lf 91267384901670) (lf 8389369941) (lf 8389369941)) (lf 3359067)) (node (node (lf 954862087250813060) (lf 8781596009781667708936) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16845856939) (lf 8707601875600417259542) (lf 16845856939) (lf 16845856939)) (node (lf 1639371844329504812) (lf 1044942873474957380) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 8043465042451602014224)) (node (node (lf 104464276209806) (lf 1071950177184858124) (lf 104464276209806) (lf 104464276209806)) (node (lf 1630279) (lf 7748371185964799000602) (lf 1630279) (lf 1630279)) (node (lf 66528440393833) (lf 1062977063193772136) (lf 66528440393833) (lf 66528440393833)) (lf 8855148809891132719132)) (node (node (lf 96218878664843) (lf 693632415859687438) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893197967) (lf 882795694837497892) (lf 13893197967) (lf 13893197967)) (lf 3522833) (lf 130849265950732))) (node (node (node (lf 900812294652502148) (lf 7748308125674411048968) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987297813) (lf 747678909923115028) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925315) (lf 8781541985277836836906) (lf 1925315) (lf 1925315)) (lf 3211631)) (node (node (lf 84628054252200188107210760) (lf 738668406630367244) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 7748398205363540017174) (lf 16980091061) (lf 16980091061)) (node (lf 62129856700463) (lf 8707809067571555745862) (lf 62129856700463) (lf 62129856700463)) (lf 7822131135164449013776)) (node (node (lf 1026915284316102788) (lf 1126008766681628684) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259986953) (lf 7305793443383040573466) (lf 57729259986953) (lf 57729259986953)) (lf 139105067032763) (lf 7822203199355556839452)) (node (node (lf 130304007577771) (lf 7748380186566983991310) (lf 130304007577771) (lf 130304007577771)) (node (lf 1974473) (lf 1044925281288912932) (lf 1974473) (lf 1974473)) (lf 3490077) (lf 84670314455066))) (node (node (node (lf 1207006484530167821) (lf 7231871349203642138632) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 105015642742935) (lf 8781541973183208931348) (lf 105015642742935) (lf 105015642742935)) (node (lf 1908841) (lf 1044928579823796266) (lf 1908841) (lf 1908841)) (lf 3506553)) (node (node (lf 120407194837147) (lf 909809593067159564) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 7748524306153106620438) (lf 12819292319) (lf 12819292319)) (node (lf 9372022478413690945710) (lf 1126008766682021958) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 7379400274593406222360)) (node (node (lf 57727112241189) (lf 129750157590540) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 945840591928442906) (lf 1663051) (lf 1663051)) (lf 16980476092) (lf 9371783745845017919518)) (node (node (lf 61026049810447) (lf 8560172033800502018062) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 8707628905994274553894) (lf 64327135043605) (lf 64327135043605)) (lf 3244331) (lf 1044943972181000225)))) (node (node (node (node (lf 122889) (lf 909801896485683208) (lf 122889) (lf 122889)) (node (lf 8781442908838841073806) (lf 1044913186661007374) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1794139) (lf 9224281855247157641254) (lf 1794139) (lf 1794139)) (lf 3424585)) (node (node (lf 1243039678521868309) (lf 8707754990291166740488) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 67623924883483) (lf 6272586621870053474326) (lf 67623924883483) (lf 67623924883483)) (node (lf 16846282987) (lf 7748542345840383574084) (lf 16846282987) (lf 16846282987)) (lf 878288799225069596)) (node (node (lf 103364630364308) (lf 90167872618508) (lf 103364630364308) (lf 103364630364308)) (node (lf 1728707) (lf 1044917584707518486) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 8781695129655400267858) (lf 8389599349) (lf 8389599349)) (lf 9297870665461944008728)) (node (node (lf 8560118009301034123428) (lf 8781325797102559870990) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480331) (lf 8707610890496253411364) (lf 15906480331) (lf 15906480331)) (lf 3547567) (lf 74769005379592))) (node (node (node (lf 84122371432581) (lf 639585921662042120) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686381) (lf 7305604288900155785236) (lf 16174686381) (lf 16174686381)) (node (lf 6376054815) (lf 7453367404769078444074) (lf 6376054815) (lf 6376054815)) (lf 3342687)) (node (node (lf 47830836387863) (lf 8707908112678497615880) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 6272640665065582018582) (lf 4094124085) (lf 4094124085)) (node (lf 132507057627309) (lf 1071964471373447236) (lf 132507057627309) (lf 132507057627309)) (lf 6420169578360718196752)) (node (node (lf 270361) (lf 891820483057057804) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 7231871359099246788634) (lf 118211393167559) (lf 118211393167559)) (node (lf 2039992) (lf 1126027458379677800) (lf 2039992) (lf 2039992)) (lf 7895963154052764991516)) (node (node (lf 837765199746654346) (lf 7305649321597894688782) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131405532717255) (lf 8707755005684329529380) (lf 131405532717255) (lf 131405532717255)) (lf 3277077) (lf 891790796242821134))) (node (node (node (lf 13624270987) (lf 675614718681071624) (lf 13624270987) (lf 13624270987)) (node (lf 12685058213) (lf 7453250299084138692628) (lf 12685058213) (lf 12685058213)) (node (lf 15638241445) (lf 7748542331546732412970) (lf 15638241445) (lf 15638241445)) (lf 3375473)) (node (node (lf 101165338640532) (lf 891790796242665484) (lf 101165338640532) (lf 101165338640532)) (node (lf 9298010295745849426076) (lf 765694407944257558) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1648386740299874350) (lf 1044943972986585158) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7822194185559232315408)) (node (node (lf 3154452519) (lf 111058459639820) (lf 3154452519) (lf 3154452519)) (node (lf 12101532535098123517960) (lf 7748524308352129875994) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1144052860663447738) (lf 7896125283639350624284)) (node (node (lf 130304007577765) (lf 7231889366900686536718) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 1062939679798427684) (lf 6107603027) (lf 6107603027)) (lf 3227941) (lf 891802890870751265))) (node (node (node (lf 87420906365067) (lf 747672312719130632) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639465) (lf 8781559987581718446100) (lf 3825639465) (lf 3825639465)) (node (lf 66527500509225) (lf 1062942978467528746) (lf 66527500509225) (lf 66527500509225)) (lf 3391869)) (node (node (lf 120407194820747) (lf 1071939182068416524) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325151) (lf 891795197376643094) (lf 17114325151) (lf 17114325151)) (node (lf 13577380161132323242088) (lf 945866980207509578) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 8043483061248158040088)) (node (node (lf 97318121824421) (lf 7919796236) (lf 97318121824421) (lf 97318121824421)) (node (lf 181425459019851) (lf 9224416956638909235226) (lf 181425459019851) (lf 181425459019851)) (lf 115457138711701987074490430) (lf 7822338316140471222316)) (node (node (lf 97318524510351) (lf 7748524301755060109326) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295908548) (lf 9224137740059081523238) (lf 14295908548) (lf 14295908548)) (lf 3359023) (lf 1071967769371164705)))) (node (node (node (node (lf 188431) (lf 1071931485486940168) (lf 188431) (lf 188431)) (node (lf 1450033) (lf 1062927585304739854) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 1044926380800540710) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244363)) (node (node (lf 99516071190661) (lf 9224263824355973709832) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685107355) (lf 8707556839604143472662) (lf 12685107355) (lf 12685107355)) (node (lf 16846250155) (lf 9224281871739832057924) (lf 16846250155) (lf 16846250155)) (lf 954870333990141982)) (node (node (lf 52228882915343) (lf 1062940778772611084) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521434181) (lf 1062931983351250966) (lf 178126521434181) (lf 178126521434181)) (node (lf 68727597867093) (lf 1062964968565866578) (lf 68727597867093) (lf 68727597867093)) (lf 6420178592157042720796)) (node (node (lf 8560118009301034107016) (lf 6125012664882062114830) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695823) (lf 7231889378995314442276) (lf 1695823) (lf 1695823)) (lf 3260685) (lf 78067540279308))) (node (node (node (lf 110511187370117) (lf 7305577260705321746440) (lf 110511187370117) (lf 110511187370117)) (node (lf 8855234388183685070992) (lf 6125057704176870785044) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 761889) (lf 8781532978078582079530) (lf 761889) (lf 761889)) (lf 3514795)) (node (node (lf 118209782161559) (lf 1062924286635638792) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 7748380190965030502422) (lf 8389107765) (lf 8389107765)) (node (lf 9298240007368016167084) (lf 7748542346939895201862) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 7822122127965194256400)) (node (node (lf 160531650773029) (lf 1071964470836232204) (lf 160531650773029) (lf 160531650773029)) (node (lf 963883583378350274) (lf 747682208323780634) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 69827377979483) (lf 129750291873900) (lf 69827377979483) (lf 69827377979483)) (lf 6862963500321660567580)) (node (node (lf 1053944579064422538) (lf 8707601871202370748430) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1071970524325265550) (lf 909817292467552292) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3424537) (lf 882786895388745748))) (node (node (node (lf 909820593553129611) (lf 693629117190586376) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103915996881045) (lf 7305793440084505690132) (lf 103915996881045) (lf 103915996881045)) (node (lf 1062977070777794724) (lf 909820591002435626) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3506545)) (node (node (lf 32437673631771) (lf 78073244532748) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 7748515298953851863062) (lf 8523341883) (lf 8523341883)) (node (lf 140203907735727) (lf 1062958371496099910) (lf 140203907735727) (lf 140203907735727)) (lf 7896125277042280857616)) (node (node (lf 127005875364007) (lf 1071972167417741324) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 891797396399898650) (lf 15638012103) (lf 15638012103)) (lf 2072701) (lf 6420241643651337650206)) (node (node (lf 1062952877965025450) (lf 8560054940210190172174) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 119861130453186) (lf 9224443983734231646244) (lf 119861130453186) (lf 119861130453186)) (lf 3162407) (lf 909820588183601185))) (node (node (node (lf 927828394321764490) (lf 8560054936911655288840) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639145) (lf 8781596016378737475604) (lf 12416639145) (lf 12416639145)) (node (lf 132506789388457) (lf 9224443987032766529578) (lf 132506789388457) (lf 132506789388457)) (lf 3506557)) (node (node (lf 981871590655615114) (lf 891797393312530444) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 401441) (lf 8560199059796312801302) (lf 401441) (lf 401441)) (node (lf 132507192107241) (lf 8781695125257353756746) (lf 132507192107241) (lf 132507192107241)) (lf 9371648634557661675544)) (node (node (lf 97318121824393) (lf 6124985643284297842702) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478226456770) (lf 9224434971037418749978) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 17114808510) (lf 7600959373956556062766)) (node (node (lf 131403519221903) (lf 891790799330131982) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 8707745999584586399782) (lf 1761367) (lf 1761367)) (lf 3473723) (lf 1062977062656868385))))))
set_option maxRecDepth 524288 in
private def p24129 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3614685369cbb35cc0d34e5b862211542284e5981a200240274e579ab60dca72ac41706e9394e167856e9ca305ec0a54e4f8542091a32ec45d0cb9097e12f81529c9b0a440d446698cd219dc2b14e4b88d207f4724c17702c9391e044806c9c83071472046658cca0d02722c38b1c870f941904e4182e204fa71fc1a90286190614886409c7b105c2ad4e3b8b4217c271cc20f02c93876169856e9c130a446e5c26d0491368e1368de48d07183c31e84b08cf3069c0b581e502c919ce16281de8ce3071c1c784b08ccb0e7c1b946638562091a32ec01302a519461ae804a8c930e3c1b946418496091a31fc2cb1c3918d60068e088c33162433c4585850a368a298c5890a61043e09a810e8aeb16142ba44f78b1613da27ec58b09f9033e09b80ce8ac7161c2b144f98b1613e2301c63f0c31172e30185ca8b77180c2dd45a38c06168a2ccc6350b31172631a85c88b7318d42dc45a18c6a16822fcc65d0bf100ae341802a8c5f1a0c31745c78ca2171a2dbc6510b6d18f633286488b3b19942ce463b8ce6190231bc6710cc5110e31e84428c6718ec221443b8c6e10ea318c63108751666319843a8057166401541238266048a090c1330241022e09c808a824b04cc09245238622372a0d6c2c503590afe15f85229c2f002c70b4dfb862237ea6ddc3111b750ca6188832887070c541c1432786220c9a196c31106590f6e18b83da9a9b162c6a6432586220c921a1c31306850cfe189833e86830c4c1a043dd862e0f721efc31707bd0dfe18a837e870f0c541c34381862a0e021c2c315070937e61888df89b1b0b4408c466d80ba36322f2c66d0bc91816278839f09d10c0618082990bfa181271bc467077a0d1210ec1270209085e10b8307043917de34185f69c6b015410180849c2301547084e3380b20ab40df4e31840605a2717c0a504c1381e18a8e069c5b015404240a1800e02840624e2b883a0dda714c00904c11cfe2b884d68c9f19cc32746d38eea1cfc03186d29c4f0e3c0e3878e9c4b0d2c18e4d8182f6053a3c7cd8103511e3615785568eff1dfc3c784cd0f19194e05382d10235089e2c5822708ea13f226ac4d506e6188c3294e2384d6092417480c28adb0b542b64e218012045227dc58b09f506b60d68dc89c3f08d40ef4e1d861e094c0ed4df9801a11546fc4e1b817e386614080d69b97116419445ab888616ac0924565801e372a291c587085e148c2b24e17811a06240264e158026001a709c011000d384610181be9c1f09b412244c7898e0c7a706c1b5048d382e32f85ad8c7e16b204fc09f000d19fe189800d06ba0ca22e7c67f0c7e173a704c35d009d381e25084509a9f0c4c6a7474b852e06a236cc46709c91b163a586c500ce1b623a5c06300ca1d2a702c009000d380e1ec840c8bcf19742f346098602033c30485bf8cda16fa2d4c5bf0cda16a2700c057000d37fe05f80d88cf3148433c4639889612fa2d5c5d10c71164e2c985aa8ba31a0c2e84deb81ee001a314cdeb0c5137f602e80069bf700441964d7f9afe0c7a6fcc369065137de190865b9afe05022d7c055000d165e2cb85ae8cb30c74263cd7f027d130e2c9865a891b131c22384c289171234222848a8c2f185c33686589beb002c00345e98b2e17a26f9c191029d19e615f85648cef19e433b4df1864237be3098ded9aee050a6bfc5db0c2318d430845dd8bba35fc1904deb8cda19ea276c261048913ae276844b09d537a615682489bcf01640034de585620922082c0530209378e15880fc9bc3119c1a240ff824e03fa6efc4090689377602980069bb7093c0a14dd985d203d4097434586260d126ebc0f1000d375614382448cd70b343354dd3858e3746172830e9b9f0a1c14082449b9b11740a84dcb88ae05426e4c22b03bd181e30383009b8f0bb41244dc589e613526e1c195033e11940b4432b86220caa6e0c2ef05d209220a2c145033d16562e782990b2a1802335c0a9023516462c8866a9b7f0a1413f82449b7b126422846278cf2189a340c6830d01170e2e185bd8ce616f22e2c6650b8936ee22a832a9b7308040df4db788d611426dac2a91b6709a41244db18e2e148438a4daf892213026d6c233059605140ed4dab858a091a6d4c49f08a1369e23284509b4b114c2284da385963686119830e9b3f12442284d9d892e36426cdc56f0ab536662878a5a9b2f2f045dfc50b177d365612087089abf0dcc6af81a89b270b9c15a4d9188ce11426c7c27d04e1363618a84a1070d362e24f8d8a8bfb1a0c2fe4d87862e361a6c5c2af037d362624b84508aef16142bb460b8b1613ec180865b0cba182a256c5870b1612b26c3c3f507b93616221862f0d0618e26c1c5eb0c8b19c43224d819abe0dd22f9c2910491163e2c785f29aff163c3094d7d86ee357c0d54d7b8016053a6bcc00f000d187e00680068bdf199430f458d8bde04fc2c685d69aef163c2ee4d75828635ce2e985ea9ae3042407480990b8216c633885b09adf04240744d6d86b6120a6b5c1eb034d35a608480988ba719c42e9459b8ce2166a6b3c01107ea02c26b2c62306ed358e1c583751ac3356c18e4d5f8be2188e31a86229abb0dd41908d5b8c361836338860c9ab30e8426a4d5783920e3c6aac10900dd354e1c583209aa319942f74d4f88120f7a2f0c6730bc13536113847509f5) (q (ReplayFast.packedGroup 6 0x401e14580d69b6f0c4c6db5005873219fa801c47b0489400612482c304c1081e14e82069fff112c176822d042a086c1878055053a091c2c281bc9ffb08ac1094ffb844a13ea7fcc4cf09f53fde11682ed02b6084a7fac44b088a0e5419483c3070518262cb808a882b105413d86089fe7074c0dc4ff188c2396a7f7c48f09fe11842734fa5891e3e9227cc22909f13fb62fe82989fd70e940f78e6c8cdf19bc29846698cd214c27f4c49f0ab53f9e24e84509fcb08ac0f14fe3853e091a7f0c3cf079212327efc1c3027d1c9609a813902661acc02187249fbb04d409c80689fb70a1c05180da9fb3080c0b24fd785aa027408d4fd5818204b27b5c4a11ed53f4e14485388417126c10581be9fa30f247584fcf86860f0c1a24d759aea06a27e6c3c707a613aa7e5c22b03b50e161c28fc987820e1a7e3c257048d3f1600683268c7718ec2ea4fc3855a3afa7e0c3e1016103fe00080fe805f00bc04b4207840e07dc1874fbf848e3ef613e82489f77127474645d9838635a40a185b70bb13ee6231835b08aa121a7dbc1c9027d3ed61dc807e9f6705b432c45cd8a8a12c2091c10f024617442e64fb18582158a7b4c2a10aad11ee142827d02cd0c7e1a9852f063e190c23d456584b615920c6c44b088a063418781d11ed206f27d7c29f061d3eb602981271f57046c07e4fa986c60d027d3c04907a2013a0f0c245058609220eec1dd061607827d2c4531d7939d61c68e749f470c34184827d02a2052c22d81de9f4308a427d45a984f6105406785a901153e7e13f822d02b60672438c021002e21c27cecf9904923e6e174812e9f330bbc09741d783b2075c18746438c22190a7cbc05707720e0a7cac4e909d6125c7704f93879e3a9a7c8c3c5079e3cda71cc4691c713e3e1e783d300993e3624c83bb070509be13781689f1716ec3094f6582ce0bb413e8eb29e07002c781828705023d940a84f0380920f447814147828e05927c4c1bb00023e240b24f3188d23cc27c4c445029d15462a8857e9f0f128417682e51e113e162508f6b07920d027c1c4f3095d3e061c6831c898b074c22d84c49de73bcc2b14f7f893606ea7bec38d1caf395c1904f7b89423c2c0dd82e7045a0c3a7bcc153050a053a7bbc00b031a05427bac35306393dce20783de8b97172c3124f71801605ec7b64f6f88d2083c0b44f6d829e0b2c0a84f6b80ba0e0a7b4c2c302a53d9e6c0817b1ecb11140b34e51801639427b1c04101b53d861a6831c9ebf060c0b04f5d88d605a27adc42307bd3d660df82c503753d5e0fa823b02c93d560c381649ea70e941bb4f5188d605947a681be9e9f0174250846b1e1205947a6c1bb1e970b947a4c27f1e853d1e0df8f4303753d1617780c102613c2e2508f0a9e8708cc162830e9e8305f423284889e7f05940b0844b05ca06fa79ec20300f93cee25f8f39859e15aa79bc46b06813cd622584451e6713141e584be9bf70fd46fd83c906553cc627383c509dd3cbe21183849e5b0e2c1b9460785d203e409642d9859636aa139c2d904e6181a795c0bb01ad3ca6041808101823c9e177805302593b86178857e8e8308d40f146d587323b82017c02f00d51aee35d806300ce1b5235dc74100ca1aea792c00902353c8e0e38e9f1c76069a790c42307b93c7e27f84c09b4b12446d24f1d839e06ea3cac1bb02ca05a40e7877584fe0c3a32dc65b063d129e25387948e871dd43a180df0ec9357e0e38d5e9e37127c15981bc9e33004c0a74e1586223852777c49f1ddd13b613884ec9e2f107414b8d7c9e2b191430d4f1388923772788c05f000d3c3e1f1831e9e1b18f42574f0b80ba06f2784c05d037d3c1e0b282709e0b00441944f03801605ec0274d8180163602780c31d0c1a17aa77fc3171dc93bf624784509cdb39b41b94efb892a114277cc4951dc937be6f7831c9def00ec0034ef58b1a06a2779c6770c653bc66b285f09ddf016415981be9ddb070c2e9813e8d0b130c3424eeb82f60592774c0fb000d3b9e6a881aa9dcb116c2284ee3891e1392770c49307053b7e14185389dbb045408c82cd015d3b6e16381189db3004c1944ed785e604ba023c0470516036a76ac42707b93b4e00d88949da3006c4444ecf803600944254ecd87420dca765c5a30c493b2606d80c29d8f0e2c1908ec586ea3b0e1f0841707b93b062b78e909d7f096c1234ebd88c2114275dc34d12893ae621383de9d6f08cc0ef4eb5862e3772759c2cb04560c3a758c46706813abe72985569d5b14bc23d4eab87c62932754c38f0716246a752c2571c9d36162328ea4883f361420f4ea7878a0d02752c17d02c93a8e2f783749d43041c0374e9f838e01b274ec45703220d8c2434e6d9cda189274dc445068119562c786549b770da46dd4e99882e0f7a6efc4091bbe0f0c1a14e9786420f841ee4e9588fe13a2749c3b11cd13a462ab8e8f85e2160a746c55d0aaa3a2e164856e9d13056c2454e87850614da742c3b11d070d7c1a04e818bae35440d44665868e199273fc55b0ade0c0c2c1447989e611e273ec46503fa39ee0c081649cf3005c4c64e77817e013a73ac31d00da39ce2d186129ce30d141a1839f068e39be6b083729cdb163c0d34e6b801a0d741954e6986b20d02733c46306b60d02732c1ef034d36ee0068dba9cc70f041944e61803a211272fc4870906) (ReplayFast.packedGroup 6 0x44ae15282af0afd3e260e681f51f1144a6169856aa24f112c1c25123a2460caa892c38d06e9448e1e4832c9d4f0d7c7538482a24307a40f78c18a1830f8c860511f8a2624ca88ec51512f1446e2878a208acb06442b24d9b814a046a0c6c18903190ace6cd82b29fff057c7ff42ab80aa0aaa7f3c3151fcd3cbe24e8f2e9b0b115c6c241d1801e074288cc3171b5140ee234903aa037126c80d5053893e414a328c00d0ca10e1e02d838685470164151511783d628826fec3151bf9438e102846902c907e60fc830e9f2711ac7c990e2a22b00e48324f5180aa3d42889c0051b5137861db8de0828f05340a3814ea027119480942ab893e1194155511186263812887c4951c2144360c8910b801605427a6c0551e9936160018d84a1e70ee48795109862a3802883c3b906894416010898e8557080c7088fd903760aac0c28f429e7f3dc40bd8d81039a3cfa1c3c49d070d40c612590308c2f17f414d4097826a04dc04b44f786aa185c27b4f3f9e7e0c3a6c2c4651b09440e23281871fb10a8e24a81d5054606f2880c50f0a262e1287fc4ff090d43f60f48a0e85ef0bdc2c150fb8472065a87cc38d123d1e3e1c681c30f1d23d61c688f4a1ef160c2aa502ba05604fa87ac13f02ae069a332c6130c4a1992879d0f30681097e289850f17c107460e8825ea1e70f247cb50f1893e06fa877c41d06e943b67b88eeb02f636040b3815104560bb423d830e9ecb0ef47d44665871619926c2cd8502fa05447b2814ea1d7005c42350e988f63aca873c019004a21ca872c2eb0b05438e1de820f056e3dba7a8c2031ea1405e24c90169ce30e2c73850e1983a142c60d50df96262c462858b10a1bb31ac2858c68a1b7258c86cc50b12c1410e8218d26a1af2a0c2858a809a5b2dbc2858b709a5734b428585111a553496692850b1a45435667c90d38a1633da67dccfb0a1a33da667cccd08a6333a868c3e5219f106c6ae50cd88360e2c6ae45898a1e266220ac5890829432e6c184aea193142c4595067a17a419a863c24f07de3e2a862c1c5034d3e2e1c68f8a8cf319e47ef50c39e5a356c6a950c187de296285fcc7508a631ba31dca1d08a6285a23cc63b08f142f61c590b6a17707bc0d550b98bb642de30886230ccb199418e50b58a1e2d7a859c1c9215d42c600c882aa15f0e4c0848e73064140767868320930b143c4c244d5874a1352809d01d202542b61e48f36a157142c65450a98a163482284c509079e08f411d804c9d970e3c6ab8ecb06e9429e2878d00a14b143c5b94d2f85d204b2657c50f19612f5e657845508b234ba5e7cbd708b6114c5e750a39ab63892850cb1d08a62c5a84fc135026e025284ecc2508a6307a5ebcbd708ae34ba84dcc6308a63192542ca8708a62a1284ccd0108a6341a84bc34b18b142561c98f8b9ad23e2c19050938b42176a848c1c7035139ce739806ea11f114c4b54ded839237b2846cca708aa3462845cb7308a62dea844cd1908a6347a843c393039201ba7f2c16f1fbd3bbe0e38d548567111c78d82b31dde10a47f282d30ab542160e18ddaa107093c2ec50818a1e23e2473c50f11cd41fe08982c720fb0b440de4d9b88b6111c2148f1b056607446cd4f31841e3cc2839c3e520e541ee1f283e3150d41e62f48660a0ef0e4c712507597de072448c507387c6296a838c01d004e2122837c01d004e215a836c19d029541ae0138aa4870f10a41c35069838a35d2833c1c50bb617c433c813e9397008c01489ca995f32c42298cae9e9b111c22282031c623f647a68e109d2b111c222820f1d2a38e2832c16502d209fc0cf502ba05612ba831c3e3098d41862878af6a0bf335c2298cdea0bb143c44d505b8a1e331a82cc50f1609415e2878b30a0ab0fbc68f5053855e06f2828c50f14f1413e2878ae6a09b143c42f504b8a1e229a824c50f1561401e803804ca08f056c822c0d700913c36786860ea083411468e4d2da08234b2822c5111a35410e2868d22a0831434694503f845e0c3a751c50f19210bce179812c9c8b106c722838b1d46183a81ec26502d140ee1028168a07300944c7501d9f52061c0b38e87203940de22382a504920bb40df5035850e0362819c1710cb540c60b58140a05f0b2c130502d828612c4815c63d0bad3ef613082af1f7940161768eb289cb111c22283b10a0213942a5848c930740144c14f5d85ca0b9c7ae5029858e045a2a7c54f059215aa813c447088a140c0fe84e8a04b14bc5005023849e2882810c3fd07b5407e1d88501056d407619b83c50915406e1028f58a03308140b25017876e3f441c1501583d627727e4c2af048d3cbe2118fc91e5d404e1b18342a0230ab4123498393060fbc508500f81b202aa806c63d0c1d40161f183e513091e5624a8794831b002c0c64fff84fe3ffa20ac13708293ebe1728fae9f2b118c6ef4f0382f63c0a15bc4671f2909ce15b82729ef701747bd4f519ea23d727fcc2251ff13e8e13f8fa29e7f080479f4f4f9e9e3d727f9c4951fe53ec622c9004833710cc7d8419983360c340cc4871804621c27dac0571f693cae1408f2a9e5f1274797500b838e069a79ec0551e793d0622b8f409d3b118c74e4e8588ce3a127eac2ef1fa9082e02a820a9f53118c7d4500985ee15fa147c28f0a713c6e02c8f1a8aa30bac2a84f0989423c2276cc45d1db1))) (q (ReplayFast.packedGroup 6 0xa6c38b851f0cd211dc239870b0e2600ec7c744b5826604dc3838715026a1b8c220843f05fa12d438b851f0c3219ec2c8853108e61c4c26f857c896b0b442b541b1827200f409981370d4a01ac09a86e301ea1c2438c81b1092a06f42e282d1050609f413f87150e0e1c0425a856b026604dc141827d09ed12d609b813502661b8c16884a50e1210fc17d82f90a760a6c38b8619023219d406e8616853704dc09a81330dc60b4425282ff05f60be425a81190e26037423984fd20fa0a6a0d8c137026600f438c806b026a1b8c09c86a501ea094438481b1037a1714168828304fa15042d8c56f0aad150609b813502661b8c2b684f78e2e147c27b41b1827204cc09b86a5026a1b8c24f81b10ada1c0c38b8541100a12ac1e6870c84a306fc0db8447092a08d41688741061e09f47bb40f5826e04d409986e305da0b941788705037e43c43848719092a126c2b687170a82201c26884cd0e1e0f14389403d80d600f42d880f506063e1c17682e505e209440df844f1c0913de2a0880884a3110409a8133005a016402a825100820f4c1e384eb079a0464392871b0e5e1ca4393871f0e6a11d426687f70f5e1eec1c783a309ed094609a81390266046435940f580d600f42d88135027204cc2e182510d66026c07a81b3048d03d601e81390b6204cc09a82510d66026c02a805900120a0470685e70296062407a45e7827204cc01e85b10d9204d435980d10bce17ec329801f0f7207243cf46538f4207243e545fb892a3b6c0dc425184a20f4c0218041007a16c414081350266091c12c809b04b60c3c392871b0e5e08d411784750e3a06e42258447092a121c3ec87ab03921ffa128c3d30082016401e85b101260bfc17e82fb026a04cc01681b31db60904392871b0e5e1c7412887208bcf1f1c00f87b28b8701ac01e85b1050204d409c81330b86113c34b868b0b8a374c11a822f037517160df81bd045e0b4418745c380d6381401e4251827a11d412881750bce17ea2d9c09b048d16c606882ef02620bbc06882810b6616c409645b38012113c2d7403d9e5600f22d8c055055a38cc1238eb3037900f670d8135026600b42d8803d1bfa16cc02080430b861a5c392871b0b5e001c32985c48d8f0cc43f74653826a04cc3968441035e1c7c1e383cd07a60cfc39487270e5e0cc426784750fda1ea41c784f68b8b04d4099872d08821c741e3833f0e520f341e983310e4e1cbc3db87ed08ea12a41d284f68b87045408d8059058e001c2278eaa807b04e4099800d001600f401b8dff0d8e194c7eb86c90da23c9471085c1058e0a8c3658f0b073a04f436684ab0fb516c670d8139026616c400680370e221b3a2d8c1350266170c395869f0b61170e2e18e1b07b6171419580430b651c461ed85c48b87386c1ed85c300b21c441a381150e491c4609a813902660454359872b079a0c9c2e2c5c50fd21f0c1f787fc8b8b17143df83e70fd517161f183e50f89170e22480068b7b07340c4814e8b6704d409c81330d161acc2d8c00700b20452290c59d0b6902e6168830f046602e207acdd3048d02e611a8048815311ac876406b80d61f8428787e480d7098c03580a90f9a03d412a82590172046409b8135027204cc37186a305de3e74046830e817304dc09a8133014603441ed83dd0f920ffc20b80b90b86039a07ac0a900d6002412380f51db602c207ac06b015203d412382e5001204d409c81330fca3a1c29082c91db6452c35980d501a20c3c3e4808d003e1ed207ac24700123f541ef86071db6034405540a980d6002418b80a9048e3f8c3318ee907ba1f94743856b0a4203d40034521826a04cc28f809d0e421ccc29087308a3f04dc0998db10e0d02a60358317026e04cc12c82410fca03ec213856b0fce16c42d980a901361c4438b8e870a3e1c522d9c13502661c8c39985411dc21cd22d8c0091bd503ee12083df07ba02a4080810300a63d12035c7bd01f6092c84f85b10f4a16d42ce8135027216cc21284270fbe3ce4034806b03820e241c6838f0fba1f8c006848d079e148a2d9c5b10f7a03ec125909f0b6616f412081370266098c1ef83ff01721f2406081010b830b3408d45b18f7a03ec125909f0b6a171409b813502661f34073841707be3f5470d86e3059a045a07dc1350266091c14880fb0f9a03942e085b120521ef407d914f1faa414a8a7c7bd026e04d409986e31c36414e1ed83e1012d03ee123831720a6453c07d80f91bfe001a8a7c137026a04e409983df1c361a8c371808f1e89414e7f1811a9bff04dc09a813902661b8c01b86b28dff0a046ff453f826e04d437b86fd0a7e1bfa774c0091dd1374613e8dd09c9307ec724500584fa414c8028d8aa197432c0d3514d801203447d3514b823202aa8a4c291048d451e2318450a28b028c06b5143893e15720fcc20903f14506134826d025936e6250805d054a36e289fc3fd07b937360098dcca27b09a40b044c5892a131289dc05d094206ea89cc265226e09120a3c1f5028d187630e873f8c9e1cfa83ec4c30bfd363e1248d8f048d3aae02c907d01f9291e5238bfd18020f9c5214a47a2723aac523513987de0f9460d513784ce0a1c061513581fa0bbc124414782ee051a899c12d00f93e260f18495037d051e0e68f890896111c0a3513184da0582897c2ad00b206da896c12d0105) (q (ReplayFast.packedGroup 6 0x7a423082170dd1010e1e986f908ea07741e384a50de6089c198865f0c060d52015c135026e00dc09c86a302661b8c346803d034200b4038807900f601dc37486f3008602cc0608e05000e1bd4005803900761b94377833f06621ea43e087d703861b9c7ee82a303ba167c16982cb094a16dc37e86eb012e055c0158675057d010e01b8135026e04cc37181390d4601ec37980790dd201dc04682ef0d1a00f402186e703461bb43038045061e0b2414f82a1000e3f54804803b0dea14fc377833f06621fca022c135026e00dc13e86eb00861b9c13f86e5027a04e435181330dc601dc346826501e6001a021c03d0342010c184809c808700dc09a813702661b8c09c86a3011a0bbc16c830e806f026c01b82ef007a04dc022827d059a0c3c12080b9046a023409780eb008601141668f248173072c04d8037059a04dc09c803d04820bbc13e830f01ea02e407841cb859a09f40058e28820b03ac0974045806e11cc12340438086011411780f5845a0122022c045000d03ce00587d3004a1f1a078c6a90d4e068c35540ed888a112c25e409d861a076c0058fa2813700dc04d809d01da091a04dc09b1e55027601b82ef017604b2035c1f70fb6070c3d640458d22068c34940438d2a001a01bc139026604dc01b86a50086002c07a8137026600dc021800b007a06847d181390d4a01ac381823505a20c3c17882b30e0a01140c8870b07a60f1c7e685390e261c3c38a84cf08e22002035c043001604cc09b80370d1e075401e81a101e2375c384809d00d503c60e08043001600f40d08fa3027204cc09b80370d4a052c16682b30e0a068c6ca404383aa010c1668fe2813b03cc7fb4043807a075401b8133026e068402180f10e0602743478dd7007a00dc09981370342010c0788703013a04e4352870903461c14159827f01eb03d414d40f381e6041207ac347009d03c616881da813b04cc09b81390d4a00e4380803b0e1600b40fb8f25059a1c1c09e817507a61c4a021c139026604dc01b86a5007a0c2c11a822f0e061c140d187091e4a07540998137006e1a3c6eb403783aa00f40d080f50222026c04e82d503960a8c021824701e200da0e5c041013600240e5814b08b6387a16ac0f5026604e434581d50012375c2d980f482eb0bfc17e8475044e41e40ba4037879a00da159c2ed207d010e0218041013a026c0498441087e04cc01683d30eba1d8c3b387610ed211d415983570c2a189c28e83f285670c6c1e68764854708d40ed42839fda19d207ac0f5023503ce079800684a30b941384037838204cc01b80410086052c193825105060a8c18d869d000d0a8e34f800685071a6c00342518f4e070c3ea41f7838a071c3d141d5823203d616380f48397010404d815081eb0b3412340ef88ba053a035c1a30e0900f609b8139026601ac01e80ef00ba016402a80f503961a941e38133026e04e435283d30e261c3c0ea83cd02321c3416882d50e06123425487b90fea0e941d188031d621fc20eac133026e04e41e886a4839701ac077805500b23e6207ac06b01de015402c803d026e04d40998f990dc503be01e8137026a04e407786a3011e04d409b8139007a03bc351868d039603d40358f450dea001c01d86ef079a0f1c3788f6b0de60cfc19887a90fe20e3c3f640ef81ea0bbc03580ef03aa07dc004812f022601e4163825083ef075407780f5007a01ac76d81f683ab03bc07a803d00d603b40ea81f785de0f44003804f089e09fc2e241d581ea03b400485c1048d03be0e580f5007a01ac09b81390d0e075414180ef0d5e0a8c2d7800d03ed0a8e710803d026e04e4343800681df03bc7108006850701ac01e80f505de075409b81390d0e072c003800d025e03bc35781f7826e04e43538f1b01da15b43558f0b0d620e742a386ad095620120eac0f505de00f40ea804904fe02e20eac2d11e49072e07a82ef007a01ac24a81cb037e06f411581d5061e0a0c13f81f70546046c0048048854701e408d914d026107de09b813502721a8c03c83d103ed072e07a803d026e04d409c84730d4603d4177806b0396073c0ea830f04fe0a0c6e881d3007a04dc09a868d0dd61bec37282a31faa3e6403d8007026a04dc37986f508820bf4016800900761bbc19f847706621f041aa87d7049e180c33742a3855a01aa0fbc135026e1bec37286ef08ee3d141e983c70dea122c379833f0d8d072e0358495094a03d4177803d05fe0bf417d8137026a00b40dd81f7096a01e4159868d0dce3e641518dd1061e1bac141827f0df61b9409e81cb0bea17940ba84771dee1bba159c07905de0aca25ac03d026e04d409c86a308e703b476d41f7826e04d409c822f03ee1a8c159c0ed025d0a6e1e8870a81eb04dc01e813502661b8c07a82c700d60ab408c41b19bae3b6a07ac06b007a03d40d882b30536126c2c0429b807a04cc09b829b026a1b8c159856d0e2e1c2403580f502721a942e2828304fa147c2a2880885670a6c035803d01ea04e409981370d4a04d4371849f037a17140e082d10e820a0c13e827f1eee1c046e6856f026e04cc38a853b026a1b8c220843f05fa0bec09c87170a3e19a43d887eb023211dc73a82b30ff50a6e0d88139007a04cc09b86a500d604d437180f504a21c24220843f05fa0bec2528495037a1714141827d04fe1c5438084b50a76) (ReplayFast.packedGroup 6 0x19546e245ad8b3618340378321020e3f02170c5ad01150b7e16f82e305c21daa3b2c00100951d8e177830e89bb13742c1476182da05bc43f45c58b9a17146344073859a366a018c031044601cc045475d84da18723a2c60f0bde3b323a0c3b30e6b0d6419f47298e523afa30ec61d048911061d584408c33114c76f4169813605a423d86188e6711542ba473184b2393a341c39303921a0c190472f80ae3cba396c40901911cae008845d0e53096c375c6eb04891c961e183d100fd1c8e43e87218a1e220a38fc3af07051c6e06880c28e3303fc10e82c702351c5e078825b0e26091c122900f05ca1bac1638dd3088a116c3848147029637240b2471590d6142c434471384b6383a388c51310451a9601c86a5000d1c3e2858511118d1c361e684c08e170c5c0e5470984e205dc18747078a2a144c6a547038e0632ec28a8ca68e0714342878caa8e03143c68546fd8a162dba37dd05b197d1be656d801f13d51bde7e3830e8deb143c62840f184ca03c2379c2531d651b960c386e48c53158c31483f08de3125478e44fd88aa003427e8fa88ddf115c6c28da68ddb0c4c8a346eb85ca054c7a481508dd3144c63b46e586d200346fc83cd00991b8e1c68e6e8daf07ec0b046d581ae38646ea46d19122142c44746cf86060c2c10946cb8726071c25846ab855e1a7e12386ab04910d6e733835b0d3d1b1e1c98f608d67119c1db8f848d630ef42fd83d3056d1abe1d2838d06e51aae13e8f091e163e1c75946a984823a42121c26b054a090a353c00f03a205446d0815282cf11ac0b346a5889e11240de81bb02a63de411686188d3f0044731469d80ba3cba34dc393039240b234bc38b11e90bae27482eb0db11a561a9903317611a4e20b8e968d230e4c0e48dee8d1f05bc0a0468d88121132345c3f51da91a26583840919911a1e76e80ac8d0b40d40564681888e109402d83848cf3091c7df8eb28cdf01646f29005202119a611d877482470aec06f80b702451986154855d05e20922298c3030616086217ac67f06ba3a6a175c2f50afd0a3622a8d6d051a3ee213cc3b7072e0dfa13acfa11c1615da021c23d0085033e13c8530816b02d413a80ce81ff03fc6ee403785d600da32fc65f0cae31340e489288cbf2edc48681c71741195e0e281c3128d194e4e7912117d918760b4809b08f6092430cc2c305ce0c3a30bc1c9071e1856279902a8c0711a481e45fb877a3ca471b40ef802611ac0b281671b9a03bc17690e88beb111c2258e5e88f305c423c8e408bd30c2c18181bd036e126c10d45e788c2114c87f440195762b142008abe8b4f19dc2d345e59afe050a01ec03d025d173e2e7810e8b9b430461c83e714a517168398c4081d317c42e480e88b87299483d8a7c8b67070c48f458196f607145a5457d98b60e3461e45778452022a2bac0111bf515b62138de501f6198a2a6c1c30cf1151e2358fce85030f0c73140c9818a0a040644541824e031229fc3a50c3a0dda28fc0d10189060e0bf8183061d13f61e08365065113de21683de89bf0c5c6d244b786c6013225ac309050a452a255c9dd0a26279a254cba70a262e8a243c49d21e5000e001845088ef09241228f5d05860c3a23aceaf048d11ce5d2850b174d11362228fce88830e542208001070511061ac83951d360ca21a1c01301de373476c84b709160a2429b42818502036a19cc00d06ba102419f834307820ce221fd0931c8d10f61fc832c8673111419c832887e7117478c43a388b23bf21b8c45907321b54000832886af0034884435587460dca198c4631b490c6e2318e5a85ff0e8471542fd8732124c25e42fb874a0dca020c00b00810be602b8f8c85ab002488442d383863a047ef42c9891e364215fc5f10c9617340d442a3840a3dfa14dc1c3034d08be1488d74844f114c77d41f7a10a070c740403983a600e20eac2af0491072e2308d88836b1d1403186d68347127c0da82051d21067627990ca82e711a40b94175862636720b9c48f1dc9055e2488ee4827b14bc3c241399de2069a098cd51229206a2095c3e31bed03de1898d9081eb115c88640f384660672078c253048903ae0ae82448177092418382e71c4644c40688dc281730dd42f785b481670e346ae409d881e408204dc167045a05a203dc4911d2101e60bf81fb02c901ae0fe816504760ada020c4571be500f617780c7025500de2a6857e805701ac177802b050202ec1388139026a00dc015803d00d6010405d8f27000e00247954041889a1a24020807902c901ae0998135006e00f409c808f0d6500f60158037007a04d409c8133005a01ec359872500820f4c38d872f00d60f1c394406b88ea04e409981350d66068422082ff05fa01ac39a82f101363fe46a6871f099208bc10c409b85e20a0432f86610c0617a41aa8173066205543968097817e09c2035c47505fe0be421e84cb00d613ec32b86810a2215da03dc02b05de02ec098406b85fe0be421e84cb09f601163428574808708bc275403988b6053a015c03d006e00ac09a813702661b8c7a286f500720bbc09c86a30d1a001c1e383d1079a1bcc19f86ef025e1bc4198805b01ee1fb41b886f6807304d409b81390d46068422082ff05fa00b4005803900760f4c37286ef0df211d402186e703ee01ac0ba8227038619843cf87ab0bd2114c0b9848702aa)))) (q (q (ReplayFast.packedGroup 6 0x91c1788eae89ef1a3420491191c0e13da5e8c50b0a26329a3eec7dd17a12b9e573850b15d1256628989589b2b0a746ca457f888e11142bf84e69b2b0b2c0dc4d918a2225323cfc00b039a1e7a4b0c50d12c13616384814a9aff24cc2858930922f245c48ac50b122935b60e28ef49a9b237c28588dc987b353447d4bed83ea2f3e14e830e94bb24cc288893492df071472e8142880b25bc285840492df2fb44bb469791d61a5c47741ad8fee0994401844514ca3bac52e81ad1003096c06b41ad9ca206b41234717801e1c5a3cbc5cf089b01dc2248445088e3b9448b850b00ee1124223844512de3b9448a407780ee11342898976889b143c03bd0db0b9e2004237879702761114346844d07ba30f403b8bcf19560d04012801b06c2202a5e7c68d07820ecc1e287cd180e36fc0cb830704662f3c6c74d4d8a2223f247cc50b11f132ae2858922980f11141b08341078e01440268dcf195501de3cb8c3d180e0ecc28587970d1a01da603c797187a1a3479b8361180d32762858bec987b1a3447d8c3d003e006446f88230766353261ec68d1ada23ea226c797187a113464e4d6d804a249264ec68d11f611141b083410766007c46f444d8a161e5c61e844d0d1a173c47c8025124632746a6c3611e6d327619b8c9c9957002406b4c9d888a0d0404d868d1c063274223851112f215741d88e8e993b111404d8459048211141a0809b04d20ff41e38009009a14440bf87e512f130f63cb868d187a313647d8019104530f63cb868d180f142c47c801910412fb62888978889b11343cb4bd782e20c7a5e9c2470492363c13e830304c12ec62b38f688f2f1e5c5d8894b1006009c47c4bcf8a9e12325d8c7970a162534401802711f51e5e563802902091bc614e80550de20c3a015c02b0f2d2e9e02e8384974b111c74648018b9e18ec2298800958f248c55fc50b12492a1612482450522092c0a08ee70bad04164a580ab8a16253203bc8f9003e2372027c0d10ece013c11c8077032e0c141428105015529962248df494bb05ec4dd4a5b868e1ee24e7c50f12dd26ee0008fa68ab309242ad8559092e3a3a4c4c56f11eb0b3c727442980020ac4331842900e6040a46dc17f0dad233e7a382a51c2122e612c8fe281f70924123810301f61702404c05b1e5d06c6000844904b6091c0d880aa900f073c0dc48018a1625b2099c133026a039a31dc54d0c762004010909c9003153431d8803003e42822a6c809213a3d3485f880121322f3c5eb8807071a22e482f854d0c22188c18e833306e5153622285db0be2153245cc38d088a2116422882da16e05ac2f8816503ca0a6a404c80121322f5c222802920be201c1c68809217e42dc45c4809900242645eb801b105a201c1c6802920be0094850868d211201548888a8521a2202245cc5f10bb61ff45e74845888a20161c690b91fbd2006223844510024274010863b21e600a482f4801900a111c222801f004e2002416c8b908a622fa404c7ff2115201e847896e900b4284401c26d0fed200631d90f320bd1ffe2238059206e06f23fec1c31c7d1fee3098ec68fef111430e47f585163d8a0cac27f032916ee2c28244805f16ec084802e887f0e4c0e4843f1f6d1f4e18387d28fe7123c2298f1e8fe3060c0b247ef828a09123f6c447225606e42c282468fd70e940f78d7c8fd30fd422f4477838e432a04dc09b200611da3f3c38f1ddd1f96727824504ca0c3a3f1c731061e09543f0c26704891f7e00e802910c51f762888bd28fb70a5c39f47d98a1e2f6a3ebc51319d51f5642f850b10c11f4e11c91328f9b1f4c01287cc8fa71f4c4c4801b104d1f4e010801f002e21123e6c01f003220b23e5ca5b0a1629723e4c50f19710d16222840d06891f1e2878c9c8cab0e9432a47c58a1e144c65c47c38a1e31023e0c3cb090519b6250866d1c6a181c70846858d0a02c227cc8d9038626ea022c04509f10656116815b03291bae375824685bb05c40a0412385ba048a05dc26b01751c2613f870884f3127413c47b58f6a1972201c2c1080503de24e80f685c70a9c89a406b88d201aa092c2e30249051614281448e0f143c383435b88aa0d6a054c00b01510bf622c82fc8f7f119c74945bd801616f23dec29d1f8d1eee00590ec8f730ef475847b788ca3d523daced91e720f3c24643018622384a13bc2450146030a126c66121ed08860e285db0be204fc0a181a9034e09dc110824d05b60c023d3c7a70386071446d434d838607244f04275869a0d2c13a443987263c8a092c43902491c361e9870c8f6720dc28588388b9f25c4285896e880f143c4bb44058a1e258a201c19b0866173a200c22d04290ba620082e9181e100c60e42e9880a101c60340f985d203e409747b185ce3aca0a2c233028918a621786288f5f18942c7861b0ba6071471f47ad83aa19e68028fc8837b01641568e330cf206f2088c26d00a6049c89c811104920a9c18786d703f608e403e411182220a7c07e47ab80123ad23d4c49d08460dfa3d3c8cf038e26fa3a5c057202d1cfe85d81ef0e7e17b2074c74b052e03a23d2cac70a1a2b0a3d1c28722891e86561850b15891e7e0c4814a8eeb0ab434f476b845a0bb40ad82148ed311ac0b2434383220da41a14381884a016c1d58380851b118c146476781a21d92179c07f05e6020232ac1ef1cca) (q (ReplayFast.packedGroup 6 0xc5c7208b7d092211442f9c029004a2d843468aa28b03070c48342099cea2d942c08a991cba117c2f98b651532397433c8055041213de01089a6841317cc33c8055041200a425dc02113490826157849f09ee08246c7807b05da12ec0dc4e5da2321bf254ccb311cba39d42858a9916de39045a54e5d9cea12447318b349cb3142c72e4d6d8c8206aa54ccb6b004a35b46ef8a9e84130abc6ef8d8f0412407a2c0d1010b011a6e88986788b0314ec5b285810f9e1f445998b5516e2137c5be8b8515322d345c28b7d07160abc7e489891fd2092c20b89071aba146434d4a99844218443118ec68b032d4c73a86fd16ca16045988a991ca22d947e4824b1ada1fec2858d77120a07240a14e519c8e3944720c38b0f5e07147204d6d80522d6a2c0cb6516620c4c6d2850b1ada2dbc1c58f951676391c2c087af1c833b140984d6d862636947284b3ba2320abc6cd8d8e8be717cc59d8b6116a300a45a04b3b8be639d459ac50b00522d7a117c2450492092c1174a9989be1bf22f9d1010be62d045b88ddf1cb117ce2f98b3716a2377c0128a988be739045b28e73166217cc59e8b3b071607541228b350496071421945f383aa39ac7408b6916d605bc2f98d6c9d0309141248ddf04960a446ba81c5004a2a7a73fc45f223139ce7398e758a162cfa739c4911cc7142c7314e6b968a00946ef8a969cc70c4c5b784510d1a39760128aa09c83390472e8e5f8a1e2e1272ec5131c8339045a08b711f2a39660128aa29cab163c6b54e4196ca39045a9c50b16a5390672a8e411ca20e2c598850b038a2dbc122824b086539560ea8e469ca3142c5bd4e478a162d2a720c3131b491cae76b80c28de31cac75f46a786ba3902121c25b04861a9a103c207054a1bc225bc00b03223a741e984b69c7f1d9c71f8e589c831d9c72c8e351c7f08e413f81969c6b44440048e29809e1c6a321cf0f0c863ab2394c00f0e5138860bd8f670f62058270dc0550f59384e752830e9c1b0ecc1a04b6787660cfa5b2cb650a162d9a705c3b106c23ac26ffc1c31ae92cc6599850b166126ee46d8183001a001c1878287137537f6803804a83030c3c0c082709bf70d3c1a989368c1713343054dc78766103a5f5c03d018904fe1c781c7027e176c77a85a10c4601bc07183748f6b1fdc228473583a61ed2379cdc70de51266204873488830d641d584411bea2faa1d6c499075a0dfa1b8c3c5079e0dc217ec45909260bf489484c097d7111c19441e38596098418681e283e337ec0f881ef17d537ee4e681eb13b5194e26486529beb00041c1844b0681194e32981f1202937866f08f969be7142c5024def801a3ad26f5cdc102593786225910681d304240744163840a058a6ebcf4703763d6418381e29bab13cc4a24bc587b20004891490f921e25740e18bc4921f071c1c3890e8ce708cc3394dd19ba21a7a6e9c05705e60f441a04dd19b7e0a741528f431ef529e60068367011e012a066cb05114e033453c4dcd86b239ac7e28445078239a26e2ce8d21ca39fa6e1c49d088136c66aa8a689b4f0e543d483c3065136862f885a11aa906760f5819c9963118c26f4c6b88a6118c2828e5e8e3f015c38f4ba387360d9c006852295033ef40ea8a63859e1aa2275c48f0982075c17682f109d51fee31287fa887f016c212912682db05b421f49b3803e00644174963803e00944cf48898a1e289a359c01710b5084e1c98212880f0e4c1be43b78a1631aa1c3c1c9038a24aa1becf0d06390bae45a850d1161022604483b708ce12641a083cf05d502be289896281133a1424c8441015e022407bc3fd1e4102261db8467062a03dc0ab86b3015e0e1c044837d08ce0d041a384070a2626ca3d3ce730639101e44484070f921e9c4b1c50f15211e9e1f2850f170a1e9c640488998d6258c6548a8316e2222469449b3a1b226cc2858ca693670c74307859d0a1631a45408eef16dd22261f787a7838e42ba044c467062a03dc0ab83b7068202bc1c3874b07a204541b085330112436c272c513080d02261be8393011213942e1c50f111d13961c98513002e27d2044c889194e2d4465489ed1942298c084852f01121b0a1bec37d07cf42a468f437d8a1e144c69f42798b8609e465183e7196109e61f2905481ef03dc1db84670682405c359849908be09e41be83cf09ca13a47e582cb1c9d0fde61c8c6517462d148598a5884273c0480540af876e119c24c874b062a02bc1098f6b06fe0d041e7835906be13a436c85790a9611441fb848d04b6117a1fbd0e91ff90d362858a108657143c168c51319010b1e3d388d3069a26ca109c3b71fa102be6d38da106060c2c1fb80af01620b441638f0b08ce0edc24c874b068237841e7836109d21bfc109832b02cd0fde1db846706823f443d4835907ed368624c84411b4e36841db8fd10f520fda6d3c001202d36861db8387023202c23b5ceed0bd508de6e481df046e13a20bcc2ed05ca0c1c1818f89036d05de0bb8179061d1d5613290468dbb070c1c68035053504c61908df10c1e092c09840358be217ac2d086110ba601b418e8035027d10ce0a18df10bb60f843118e5507b90fe609a84331de50cae0ad824484370fe4195418d84fe3e7c11682ed0ed6065c10d805503191afe36e86bf00ca1d5236ec06100ce1b726cec4471d5d366e22382a90492) (ReplayFast.packedGroup 6 0xf741f0872f0a3a19e41d683890d0603844fc88d713d617747f24683884612741c28001088a369a070c1e9093a108c39783f70a3a0f7406e8f9d174e055423683ad07fa0e5c3988fbb0232138c0704653800228f41e483ac8b9b108c7b9451d88c219e21fbc42307be0f7424e838500021984397844509920fdc2c1855d054215bc1fe80dd1f3a1474122914b004202fc81c451d848214722b7c423093a0e140008da68a3b0ff413b840e81c3077407043f7893a108c0aa84c907be19846a7833d1b1e0dfc12682a1072e15ba0b6c49d062a11444d7875f120605b44a189030ebe11bc4d7816d199e11546448cd3133e0dee28e89fa82db121c34180dd0d56114c22a846f099205543298c392136085c4ee8c69125607741c983870ee20dec1fb911102da21f21fbc5cd07ed0dee1bd83411f520d1c7d9887c8d07114c22a81a1121e1dcc0108a11141a27b446c851d8a3a146c34149af893a26bc3af4aa18846283e24e8dc48ebf240c3af8a0f199a267c21a81c31285283e2438a0f00421aac4ee4a0f890e008450584f989f210d24fec95b13f7070c3b9ce6302851d7e264875f09733f9c211849d049a262425c83ab0f511d7e34e872f0ebe00844ec475f804227e446b873d838610d2070c65f0e7a1dcc070875e935f108c26f8e5b135e02246e249af9e420f8434e872f0cbe008446b89d913d627ec4d1c3930261240e4818089090e268c4d3c021141d268e24380891bbe008401289969207240c482499f8d563122482ccd50a16334a481c72f108b21140108a00908b142c371c02113fd19e601089fc8cb3142c628432386460eb231ad101041234b21f4c33906ba003436a8dfd0c6a36fc87d420984122e2410489a6841724145b18209920a08245b283e916621b8c105865908d219e459b465996ca082448283e916621b8c10586588fab0b3c130465983aa3f2413e82af0896111474882cf0cb236d40af830f0372073c7144659935e2cda105c7d508d21964157820b133d1f563ea846d08960abc0ea8fc91b6a057c132824b0b0606e46ca855d03820c3c20b8143039e176c6bb86230ff6449448147d588d61eba371c3e90f5a015437147cf8042268a371c021108919e6222857508963f247de8d95059e138c7b4465988d2119c59c43e987d22cc410484450cb22a8401486790f5e15d400e87d5004621143e781c3045e09b470c8a788cb30fa4598890504122d94551834b154219643d784690afe0e8437187ce8cb30d2c0b787cf03860e3432c458183860e3409843e987d2082423585810f5d2a8e5ba850b16e5160610489051662119c551850b15422e0c5ba858108692a8e10489051662119c5508b73170210d40e187ce933f008c4cf49af8aea241e5408fc8920b0824231846507d22d442328e7508c6218601483e8908b26bc28589ac8f9f241428589068aff1f3c5c142ab9eae15fa144c5371d0e0a241224209a202082442282aa90bf070c0a148458eba21140138aa2908b142c42242ab85560fa65b0850b16bd0aae10482ab0eba34b41f4804b10be142c430485f8032217a025c61d001a1bf41ae8e191e6e0f1c02543e987d22a8a550ce4716991f460fd8e7a8e8b07246f842aba2020aaa23dc7451c490aae69682ab08f62e223cacf3d040601547ec8239222a001a137c495040601541378f590f2911ee4d382ab84120aac5998b5516ca11ec5be8e410fda2d3223dcb5516ca068c5a68b85120e0e340e184330a3a04c2155c2ab08f639fc23d8b6504121d743e88b3116a62d0c5bc8e41153f009c54f47d196622d4c2858e4720ce2dea23dc2090fa2068e24887ad055e3f240ea8db508f6068c0b281f58b0a06e20d1c1f50346159c18747d196a608243e8875d0a162d7c422c02715411f461048b65062e12442288b31094a391c226838d10891f3e2858b8087d3142c55042ab85562e244d382ab9a5a2d2429d8b3104122d9426f8ddb0f9e1f445aa8b7d170a2d841f48b4d0556008c4d74ddb96622d4c26f820916ca1fb46ed4b79804e2a5a5a4cb3104122d946968f9520262d245518861803221825a4cb5309be2d243f6d119093e26243d681d51b6a38a43c681a30fda40625a4ce3d09be3a145bc8e41169138f65a984c909be376c714c49f13123f2435481d49bb7137c7284dcd86be38325bbc50f12092d8e5bb850d16e52d6e0e2843496872d6c7208b428b1b2d8c2868b5e886b05bc2c68d6a883f354c308822087d30e2c11086110c46354c796837507d20fb421a841e8f1b26243c64b718d360752104c2090f5f39d45a0420984121ebc5c44b35868e28f671f8e288f5f08244d346fd87ea37322f9c42d1b0d0e8e18883a2841308245b28b31147a1bf45ba8b850be6143c5b845f39b3e0c445be89890f5e2d342f98da88f5f05bc0e289070c2e0e3c3d78ef517060dd414884971c791bf62898b350dfa377c72c4a3d9662082472e8a3d1cbe2dc251ec4550622137c2ba8d8922322df451e8b83169a07ac0e290c50bd6174c6ed8b849cbb082472e8b349cc735cc6b54e5d89fa142c00d885e9b3f0c4422c8d9e9c6b38d471f9110970f0e3485b420984122e1c5c4cb890a1a2e125c3c209134d2a660e08142934f142c2888b868413082433ccb5316a908261048e5f0a2608265b2820916662d045b88679169a17cc88c46799682))) (q (ReplayFast.packedGroup 6 0xe2466281c31aaa38ec6b544f7806a18d451e84f70052106c5308a7307ca433428983ad066225c2539c41b11ce2986892861b0c4a174c52ac58f0ff913de01480350c6a13dc4ac4a53806a416a27bca53066241441f290b309ed294e53383e50bb2093c6634a3d832e386c1954a0b997e15d4533473399a21ccc53749fd99aa1ccc53949f999a61ccc538476b8ed60a6a4eec9d913ba3e544c549ad91564444666498194aa29647ca8a2c90bb1f5c42e46838d06282a47ac66f18c6198c12589fc883f0f8c20f461f8622187a0cbc021006a065c31a88cd058e217246bc7a91881233621386631bca0ac42b6855904fa23d4130484584d60bb41788fef1601147e66681751a2d0c1e53384fd14c10a3e6f98a06832f00a400d8196825f10245f580c901b60c14097419780421ecc0cb88cd00420374422803d1479065e28f800d0042233406e815514a62a047e481d5060e235c13e8261130227e44ff810906160b340b789ad032e0a3c81287389503233428f800d062e037401a8f1094a700d422a870b120e03744d2451f8042294c466430783aa3f2413e87ad00020abc7ce851f1b1e035c18389ac94a728ec51b8a3d804a266250bca190a16285a4ccc99b0a16266250fca1f0a16287251dc9ff1473142c5004a37881240824fac4590ae927ce6628f951605214e7ca8b3b10a62124720884693e322647ca885493df224c7ca884c851b0a341e28e669183006c46049038012240a4f6ca5509fa294a4d2c317134926864d08c6093d732d42858cb6936f0d9c4d7cc930a1632424d6c1971f4d147e7e4849f0d1a147c0ba8a80807b1024068803d0a3f102428f4907893e241a4d5cd9d048d26a602f9110934f432445849a580be187a4d0c50b18bd267e2bc8270930b143c462497d806a257a4b1c4590cfd257e289850f1a1d240e51e8e04920305bc68a48df892e3fc2192c4590649234e0ba8cfe919b0b1c465c02110bb0d3450947d78a26143c51247cf83f206e23d4c50b18851d2e01088d88ddb25644a8433186260cc227bc50f1a0d12ee84c86ed1a010c6e14d8942806b0c6c397803489732eb42858bae806b00a401a831b0853108c1ef8089075712e419e87a9072e2a8201ac035004226da18dc03506361f5c4148b2e806b0eac21483ab0e5e00d418d83ab0d562d14480849d0976070c3a588cb16da10d45b444bb80522d5a1d5c829097600d418d83ab005213dc01089a5119a02240e184b9135610d423189a889ef009454e43ab897600d40aa8963075512ee0148829006a0c6c27b84231a9e12ea3afc3970f510c6e414875f20ae0c6c214802906361f3c3af83571b8621723e7c31b0f9e10a618a84291bb91f3e3af8b7700520c6c3af88d303861f3c48188df038642947f284350bb618444af82f90e960e247218b4e92bf144c5c14903862a015c702801b2099237e51b8a390e9610d451d47cf893a232c85a431b805220a418d43ab8d562a5a18dc3ab0ebe127485a80890f9e008446689ab038610d418d89a88f9f1d7c3e748d58cde2b2a469c75f11bd217600d885c9053016c46943ab87561d7c46a805b105123563af88d31053008400d882891a70c5421480068f9f008446a43ab8ebe0eac287805b004226b21d5c75f062a1f3c003890308520c5470288d307ca12ec1d583890642183c3098d511aee00843fe88cc875712741d5838292071d7c21488df8a1e1aac5a547cf862a001c21487ce91ab1aac4d048d3804225f2465c46321e51f5e01a875f0ee71cf45e4475f806a097a39ec50b179519e64e2850b1385190e5e88ca8870b0aa4124416d88b2108c6cd8ba51e420c8c2c1405193e6142c4fa403580521aac0b68051090e00d4163c50f0042144c512405182da00d42318051058e02241c2801b0e22070c21a851311850e1600d851311750b1e00d872080a305b40448155093a0374163805700a23e5a163c16d088a022401a86430cfe3ec41c4875f02de00841638385086a446a1c2c8d313c60e144f0464382da118c04486430cf200844eb88d50e7a27c233cc02113dd190e0b68089006a190c33c83e50ee600843eb8d4d0386176421a90228faf279c28589e48ee700d40b684630ee3143c2898d348c87118c0aa911100121d7c0b7802500421dc43b981c311be237432188ca8ee705bc0048155086a28844cb8b3520c51dc600489e713162794321cb350c851d7e23180210d07143c50b467980422612329ca710a1629ca30ac01b10651776287801b11351006071806e875b143c4a5437f929a314c0e18d6a82db00d4070c50f0fad00d60b680e106fe119c231803500ae01741d68128806b119c24e86ab006a10047cb83ad875a269a200c16f062a0e24200895f18ce3f7c0e185db0b42355453f8e050a3b006c4574401875a100427c84350386006c40c44f9803621f2200c15501ba01421fbc025159d0eb601084f913b900d62318467062a256c68b8c63038635ac01a83891f2e04a60108a0a806b17c42d08d5514f6381418088ab006a3282028c3b906c20f3419f8fb505e6020405e8129080201421c2c1c90c290dfe48280e1884605b424e83df01c2119c19e837f049a0e5c4c440e182da0fdc21183dd07c212741c28ba70e5e11140aa80e1189e2764628870b0d06314c62583fd186a007c5eb8acb0ca621ea070c3f70846) (q (ReplayFast.packedGroup 6 0x31ba07fc0990396065c52980350056429c00d8959038610d4825835d0f721c0204cc7c502060f5c1d680990256139204cc3d7013200d44ac40e580ee05d204cc03500560f940498197038603fc04c86350cc60c6c1258b0314b6179204cc1c307ca01c408490b30bb2092c1278245048e098c148809902de3f9426385d50bb60d1c1a885e10b4217243dc81591fba35546b780e50ff2079c1c884190b55026684c8098875b0f5c529812b0759087620b841b0c6a0ac410e43d78396447c1f280930056065c01a838d06423574309841b1aee18d4331831b04961a3c56841cb806a2682081c1030f8904ae1c687fd14c218441bf4103803625f40e584e50056065c1c683d700a6198c081824b0dea44443b0812b11050f5e28780350c6a106c53082d0839725f44738197006a072c31a80530636040c51641cb883629846cc40ff886a429a04cc8d3198100ae04c866f0132233401540a79bba029c07f402d88c63732015c02b005a02640cb8053060100b601581cb00590cc6012884e8397065c04c80530c3e1154188866303960c6c125801b04420094405422193f6009442a402d832e0264029802b0c3e13e400d802b032e0264029861f0e4100ae016802b15023b42015c02d0132065c01a802b0036014c43e88a102062062015c01b07ae00a404c819707c6014c06e853b1bca040c19883f708c600ac3cc881d104242f411043f78f36226c3ce841f112d0cc6198881487c721ec198866311022044125838b0392220c1f18df087af00d4825437f87ae0c82183c2911bfd040e0e182b1071a040a016c029060e02640cb805306fe44440c9802d004a23b2016c05322220ac40168c8918920e34209402d8cc6064c0299111049600b42ee838d07ee070c53083d71be10fde0128aca86ff0c1c04c819706fe0fdc0cb80990636009447843f7832e026418d83f7004a23aa1fbc19701320c6c01a83f707ca00944768fa906620e7c34b8e5687ef065c04c831b004a23821bfc31b06fe0fdc0128ade87ef0c6c1588053071a0fdc209c1c3020729843fe84170b423a84081437f86fe0c6c331824b004a2b6c5648f6513f62b921bfc31b0cc6092c1c6837f07ca37c401281c303922b4c19888d486ff00945178a2d1eca27ec5184307806a065c04c8029060d0c6e158866300a6049c7d682cd1bc50c1e029830722221bea183c6630496379418386ed04960c6c7b2833106fe315c4fd8cf486ff0dfc20989fb1935104e0e183e51be227ec1c98d0486ff30dc62d83e507261d1218dc24b190e32fc62383e5038627ec6f885e5198a00941c48393068e330c42287f30b0a179a183ca5714ce238c7b289fb14ed02660cb8e1b00520c6c22a851d0e1615d401a828d060e18d404c841306fe07ac00d883f102a0a6c2f585d3210a226a209c01b10f5026614684550e16104c6dd83e10132214c399894921063392429cdf907120a340f58853112a252c1278ba312de251a44ac1c31b420a6a429c28d13f2142c4fe40999b760f8422a8575051a0c6449489ed18a2042412780990b6a16745d18d5713dd104e22a8319188e282c4b884128a3b00a428e4401838610040d4451d806a18d40cb83070636214c4a184550622072c28e801b112a21f440c8e67066207ac0e1839f115a0e3c736494388aa0c4427e8df918920e244a181c31286072c6688d6b004a17c457785a1032636c2429ccbf09fa104a3fec5f10bb61ff21bdc9730a1625d218dc029130227cc18d837b0036118c6588155004a214a4f9c31b060e269e00d89a693030c6c4c049ef8a1633824c0c01b0f8f226c3bdc50b11391c4662884f78a16314a18dc19708c226bc0cb8e1b032e0c6c230c3b31f510c6e01a863506f60c1c0cb80250636118448284df0cbe13dc38887fb0cae251a388cd770b1e43d218dc035032e0c1c1bd802506361c4432b81048e2318d427bc92909ee431c628431b832e00d431a83071892334457781eb032629a44a1831b071a070c6d046578b023b0c53044f79596064c4c0437b806a0c1c1bd84138036009420944b19c6e1a2467c441393de22821bdc1971c360c1c01a81970f8e1c441bd84611eca32fc26f8cc303ba195c1ce8cc7128226241c9877b0a3204c21bdc0350c6a0c1c51e837b19ea00944f9437b8626118c6d2853b03d629cc0e18d6b004a17c42f584f70b421844322837b0726084c84384b106423554209810b821618a2539c951004a3e544774a3d806a230666488998a16331a3e3cc57188e3e540128acc8e23325c6438f950f8d170e2b3826089ef33cc6618f9516010d6e0ff830e860f28f40cb830709ee00a400d80250b8641841ad904e8b87064c82e835b0b851776012888703262b6a27bc0350c6a065c27b841b14c20094840841b14c2064c00d871089ef006c01290592096064e00480d11c461f8c0c9808d00910c1e014830686ff006c44c4307860e13dc51e837f0bba125c7f88a808bbb28f427b830714e60dfc01a8635083617745408e67073e144c1bb88c1003618940e28e5511852a06289801b112129ce19885dd8bba0dfe0cb837f1eca125c7f88ea286ff00d431a841b03421f1427e8df907120dd431285130b1e0dfc67347c7804a2b7427e8aec860f13dc01a8635147a00a4183801b20950c1e183897109fa1f1a4b8cc87062211546fc81cb1282) (ReplayFast.packedGroup 6 0x11ac3ae85470c3a11f414b841d1dc205141cf8f1703ca107c2a38337073e0dbc146837b085a0f741f090c318d60d444df447d938e007c55a43e39636007c50d407780d60dbc10583e3034210b41ee846b0eba01dc02589a907f901de235875d00ed0f8e235861d1dc2151c1f182b785120adc19b841f09c23a2220fc33708d61da420f847f09b236da20fc5f509cd0ade2358341056e11f42408db709b6059215bc46b056e1b640ad844709090f8e2a3836f051a0f8c19b83c5085a0f74235861d04d209943ae828907fa3a9c245816b03020964123829108273bd40e281c30f2d0f8e235832f1f521d741f18413003e106600c883a88272cac2858b2c88032c9c00f8a2287c71d7414b841d07c61fac288899b07d3006441c43e387c6265c00c883487c7007c00b89f080d701ac3ee846b0eba404c1d683bd8a22142c5f143ad95660064435437b936a2eac5d781ef0a7d05162358e8280d711ac3ae837b00d605140258076828b06841b783b108d618741e083c504d211ac1d683bd048e3ce424690e90b0a1da2035c37b08d6187477081a106de0d041b083d7079e01ac0a2407780ee144458d8019117901de58c8019117501ae132846b065e13240358ee3056e3ebc0f28247049625bc03b8cad0dba22da1ebc46b1cd10516134846b075a0f241e783bd048e3ce47f090e9028a1da21dec265053e3ebc2b5848d046608ac0b243ad88be128c6db437b88d63a0c235861d04d209942a38f450eba0cdc743839f078a122c0b58181053e3f8c12582cd028204042ed84171ac90d461a890c317b21cfc5ea435197561cfc5d74345803e42c2164c859002e266a0c2c5371d0e06140b342639cf22122110c9d50a22274a10ed00b155d04e62858bac822b00ac3b940e5876639a2053d0c7165100ae012802a80e7029c38c4069962e142c58c402b8052087408a80730056065c034813904c60b2411080e511ee1efc47540e58442065c1318e4101c90bd61e882f281cb039447b422182de065c015826302aa195c7f281c30bae08bc77a801b1aa20a4414d824703ca092c13e834505ea08821a2c49708ce0ef44cf84ee85eb2b9437e83e885932c540ba87bf16322b84720850b0a99098e70d841882b3142c56a413980d2377c2338197033204e41bd865713d504e620483db03320f846ef84671a9e386c61f892f082e02ca034c06901972be404cc50b15ed01a604c80cb020a05bc01588cd006a18d418b819702aa195c7f281c3027e1ff42ea822f003616842e485e104c605640f287c700d226dc4814069838604e408483ad00d23f5405f80871e5201f41e187648273297c5d18a6c819700ac1c8409987ae065a039c1150132065c01a81390626032c31a8ddd0592198c029812700e6378a065c197043a045417a81390132032c164cb0f077a0d140ba40cb813200ac16490db02de00ac0cb809902aa3f940e187fd0baa175c77a85a10b72006c11785e11aa20a441318159048e079412583510c86032c86b83010d4e1ac445740cb821201a404a8087019617ec32888ae86a329841c684008593345c28f8d1b08ce256c3fe850b0c7642f484641398132241208ac035022a18d44668035022a18d404c802b05ea07ac3318de50496098c47a816f02b2177c2e98140822b04e40b782c9022906662048740822b0d4409c821d032e0f5c20983e3022a386c6bf41158036065c01584131c3603740aa8109022a211c0cc83e9159106668638ad4822b065c70d816f099200ac0aa84091a9e0f6c20b83e10a660454059841f03321cb444287390e6e0bdc295873a883f0ce446b44139c3635fc70d841308332b542858ad68827386c204868d1a9e0f6c2ba841707c202cc46b43e39c361f2a1ebce1b0e210d4609c816f05920bd60cb80991c36437209cc21d013200ac0cb8e1b05ea0d441c8802b02aa04e41eb801b10a223cc32b83e915c10f5e479865700362b8437e8850827300ac0e58d4f082e10240f5802b0cae070c09c839f067e0d641b0801b1115072e0e5896c872333642858cd686a3065c0158099043a386c17a81eb199a2c2c1a88a7b003622ac4ad889507120e341c78ca112c634521a8cccd03d605544ad829b0be2184400d89ad11561a9c71a8ca1068e3e0217acc6315a2312c2048d4f07b6105c1f0801b125a21fc19c80b31875087604c8197006a087417a8e1b06a20e4431a80530036233457e8cbf1142444418d43918132065c01a8391199212c4686439180360e44015803502aa0f5c1f1841312aa119c6ef88ee88273f942ed85c9075a10241fbc50b16090f8e1f18b031c1621321f1c3171bbe119c53b88a506c2240a1ebc03511310eb61ef83db082e0f846b786410bb10e4604c8197006a32fc67a90d309610d4662b8c47159a31742338dde85eb087401a81971c3626840b782c983d62a1413181590bbe178c2e98d511ada050210ec099006a00ac0cb8aff198233c470d8ddf081231642258d0307b60f8400d89531146070c19c8c9902620e4c28584ba8257144c4c24099804a026203bc94512ce01dc4b480ff86260b2204cc029032e386c04c80ff0656038409581e78a1e144c594412b832e00d410e812b09ca070c7f287fd086a175c289801b045e188c6a8837706ea0a6c1cf838903ca0bd435888c28397142c4b5412b80561dc2081cc710a16))))) (q (q (q (ReplayFast.packedGroup 6 0x65c2888a088e8b1ccc02587390e7f144439dc021182d1ce6025837b0df51cde5fd837b0a22327a399c04b065e151c3998a070d13007c3444733809637cc390c04b0703007c1fb41a3a232068c15789aa86f31a041c08db706f242b238cc53709090eae1d58f5a8e2f2aa41bd8abc8e03305437dc50b1825065e4e68197137103be235861d01de09a40bb40d381a638a2345c68b049119063948641035a1c5a37ac3fd085a0f72054c1ad01511a2e7a2810085db3a94394825b088a116c6cd82451f920bb47d187091b923c1a343c68505ca09c418482b48d0b09140f08261060a0ad22efcbdd0a222f7a128c0d50f4604be1228251048d028e34583f50d0a1a1c08c830901b101a620485470145012e37a85df025e012c03489988147102475c8beb07b61a347ca80a28cff11742ba404b804a012a176c25b001e3614122412f88121a3409780f387b61ca41fe40d39f920754157825304e20bb47f940a3801e00f406980a302a203cc0a946518cfe0f3432846418e52096c75f800f088e1a3412282e504e20c246e78fa3001e096c0de914a8bbb177432045c98a161722140c68d00260a0237ac5df00960dec03486788de72acc2858ab08bcf092c54c45df80d2179c03485de8ddb007c2ea46dd804a175236cc3bd17c214345f246b38a1a32f2320ccbd0b57143465c45699882143462244e185b2320c2858c8485b314442868c80856735042858d42818b14442b440698042012a028c51110b5012e062846b0c3a09941348ddf0c82012c752817702ca0acc02880a9001601a43aa404b8c820b64062846b1bbe187402584911b6e0144035817f180d01ae132826908fa298c187406988d618741348ddf0e62060c6034051818a11ac6ef806b0b55012e32080c508d60b646ef87ed00d21384359801f00d6012c02886d90a16279c72089c48db311ac4e1906713c91ace4cc86b30a162acc59285e315ad1ace5918ab115aa178e0e2865480d7007c2f14069818a11ac6ef806b142e007c03446b180322242353c50d15290ec60a387bd061d0d1615680591f861ef47d542d9818a11ac30e826504d201ac18986411b121efc347845f07620b642b38344876311ac30e826504d20c3c1d890268d1f392c7094641818a11ac6ef85e90c77007c2fdc5d50beb2cb42868b288bd3177c2f3ca290a1a28921a2cfe10689178e00c87b28593175416445e1803220e42efc50b0a22289a0fec30f03fa1fc2270c46b1bbe287c00f84e08bbb142c2888cba8bab142c2888b2a8b93144454945b99512142c54345ab93320b2400b83388ad3143469f43f998f2144463b40c5893203141fc812f0ab3300c2a6c50b180114fe2858c2c8a67142c601451d97ea13e62858bf2818b147424c831309f20fe4204844b0a563e7406283db06320dbc81080a101463f2402f452b884e0ac46f28e8f0ab9147e4e8850b13a5147623384f99bbe0fe63d083f9003e142c4e844ef89b6309a275c8cd02ae11ba272c50b10ed13662888c30898f14342858c3289330514619850d185d0516288814489033e8c1384179855a37a40bc8d8e868b0ec479b42818502126219cc50b10ad04be204868d06723ae42ba812e80d701ac0c2834488df109c15889890ab1061622b818509010d16035828d896e0a32110c22117ed0a367ca87cc84c70e34877406b88de01ac26390131f2a098c1468987002e210a146c26320260d12131d013051a3e5426c84e509d609fc13144eb89b232c48098f9508c60f5419787ed21d62772272ccb11f2a138658f850b16391366809828d09c21364658901308c61fb44d944e19962007c50f44d984fe006400f8830898f11bc0358cb1051a3e5423184c715722b045528b3b1c822ada263c4d908de01ac14684631f2a32c426383f909b6142c7208c0089b7142c61244c79676131a26cc01f1361131e00f89c887f3007c4e942c185820fe225dc45b09d509fe2359066830309fc0c043998342243a17ec39905f908b611687d2824710dc09144b5851612d205dc713017506160c28532896326242b444a38de6091a240c4631d4d06360ad818c840308045f641ad88b606b204dc46b013511f66da87e4889b299479f4441862e362220fc317000d1066252844c880312845d343e3872a11021bdc13b00550d7e2888c2680d701ac1af837a86c7098416585e8837b37a40de82ed1c650d7e235875d07c60d7c00f851114310d7e2888b1884170c5c15680592022379c07e82cd1c5d05162858c3080d701ac1058144844314445fa420b88c618747708221051a082a15bc47d056e0bee28889c4856f007c113c51115650886231861d056e151a105c36f1f2a0884105822708fe0bec809841885f7144480983e8844f118c1b78f95062e007c1b18f37073e10b41ee83e106be2b642008aeb044e2c841c58d531ab60bea1afce2b0c3618341af8d53083d0d8e231801f1f2a0c5c1a383630d6610741af8d63083f144458f822715ad0d7e2888ae88443118c30e826904420d7c20f81bd13d214444f34221803e118c30e82691f2a08841af841e88ff2674288899a883f3cdc1e285f4844336dc0de8ad90ffe144456b406b80d608841bdcc230a2230821a8cb9d0a222e6a110c06b028b3e543d2801f044101de6028511180501ae1b7846b0eba01ac1058077028a2ab400f89bc828b) (q (ReplayFast.packedGroup 6 0xb24601802b0d650cfe3588ae886772b1419cc01910f10cde0128ae885db0094559405185da014419b801b06710cde01282ec80a30bb402880cd0db90bd670d8498813700f4101809b028a0ecc8a08e2c85e710741f780b282f300f402b83b9221205e417983cd1be90bb619b82ed05e90cde176803d00a202c43d0801909c90bb602880a9019a1262147c425227d08861868214819b002c17680cd088a1bac12980d72042002c01e841f0676023c3b2414588d603c430e8e491f5e09a437b40e3883a0a5c71340b19d4a03c46da830f08d63922028c0b1051a01dc147805080ef00f470d80e280a302c40a28077007a386c028407781620a3401e8e1b028a0554105820900ee088428880251569088601e828d1c36088428883968443144401e831300aa381470d8025146a23f48638b2a82f30cdc1104145816200f470d807702f209440a24179851a00f470d8055059205e41048351007a0a3470d87990a2200f470d831300aa38145288927218e30c2146c03d00aa0ee42508f6b037a0f34179420b855a363c7df8dc1041501de0588077007a386c1464077807a02c470d80770e7e126203bc03d0162386c03b80e387be3f3c216844b037901de03b803d0162386c0718251807a0c4c235820301363f643ca90651faa08cc8974077807a02c470d82c900ed014600d802500a104c61bd801b004a210a058c0b102621b741bd825085eb1c3c00c85d4851f00b401e4131826202c4128c50b156200644344131807a04c43978139093105663438bd2826304c4058815904a223e432b83f684a302c409881590a16006445386571041088617a803c82b32b9c2858019111d04e601e83b908d60de46e9413182b202c42858019110502c6058813102720884285833e844308841bd82510a220a3c0e183970b020e341f0843307ba092c20b824705221e3a147c02511f909461bd83608443094401e41318162088409c835306c20ef401e81c307060e4c72081310a220f841ee839700ae0ee4212828e872f009458443838a22009459043618a22009456c43538a160dec19fc025156104e60588139051b14440128aea82730dec09c4221816232741bd8914816300f4230803d01620884128c05709260a32110c2c90df60b24110854d04a2195c171c50b1731094616484f884430b2465540b1807a02c416486fb020f1cbc24c40e38a223012058c31306de0b240588e0501c60cfc1c682510ff60d4c2d1858f00de041c1b08d55041223341718d8f052206a411043619482390451f40e386de0e0c10488cd00ed02c61b782c9007a0004029820901620d843dc834707060cfc1c6831d0c1e18442ce8d51072e0d4c0258d550f4e038c0d48a40872f2fbc3fe8b9687072f9c5ff8b8d1236290c1c0c7e70b421ff21b0c36f04120e740ee85090a9a0cfc1c682510ff6168c1a98d550ef229242798a4a86a7071c0e48b8a84a32fbc32b8b96816302c423380cc81630b242a6833f09b6126401e80530002262405880cd08961aa412482910552160c2aa84171c4e13e2058c731023202c4128914a867f246448f8e4112110b2623580cc851f023c179428d807a0ee40cb4281878e01f20f8c03d08c60392051c0110145065e1cb8382823b06246bd40f3892643ca066c03d06c23832025c38d1ac2449201ec04b07c600f4066840901a71a3407940cd81a617a400f80cd00421e82069c429009503360258089007a0eac05480cd0bc211fa066c03d0096022405483ab003e0b22034c3c9067d012e025828f007a012c0348281032e00f4034845d0502004c02586eb22461e8c32880cd003222a2066c04b0e6600f4034845d00260a0489186eb0f46194412b80ef0aea012c189817501a6085c0ab8b651f3a04742858d0b019a07c43824185830a144439b41858e66344a034c03d00d206141464069804201a20abc4eb089614aa034c15708ce01a40258ddf0ea9055e034815700961cea0abc069009630542358ddf02ad01a603484671bbe1c82115c0f10d1d01a63ce804b00d21bec0abc03d1d4a012c189846b01e218746da8157061e3a3c1d887090ed2079411583810016007c42688ef15ba2bfc5808acd06a6084a1c0c14f029609044d54069807a01a451b403d807a0f8c1c0804b140e0e040258df2870300f41f1838100962f040258bbf070300f41f1838100961a241bd873a8d13012c34483808e733ce4076468986f61cca1c0c03d00960f8c1c08bbf0f350e0601e83e300960cbc1c08c150d12151a1c0c38100961e6439c838180960e023cec04b0e650e06235875d07011e6e0258bc08f33144460b46ed852e42ea01ec6ed007a17a23a2c50b17b51bb601086ed007a1262376c03d08d61d74376801f0be91bb6235875d0dd91cfe235861d04ca1a7c1008f4e807b10a401e473b9a261cde2868d0e8e6714443a2419787ee2c1a01ec733007a012c2048547172200844dc403d8e6610242a3804b032e1ccc2048547009600f4466873b0a221cda01ec7330812151c025803d0e6f008460a403d8e6610242a3804b0e7e012c3998f950812151c39b83db07c20dec608803d06f6012c4398bd7182500f601e8a368ee32f0c2888bc08ec3144446687458a163442399c04b0e6626e400f8aa88e67012c39987450eaa065e0cb8a090a1a28123aac01f160d1d16399804b0e8a) (ReplayFast.packedGroup 6 0xa7a113c01500aa187c3ef801500aa081c113421d862e3802105c20b075e19b2105cdb9040609b489d85bb2261065e00a8197043a075410580271555082e136820a843b065c00a80271c3608742898b9b0042271210ec2af1b964122103c21d221e080c137820722620a14075421d84da080c7189131089603ac1428dd6841704545c9419386e20bf200ac2f3002a11ca03dc4650eb9005600a80230cf1016e23284de802b00540cc82ed00b607c4105822700f6009c553407b804e23a41c68ecd0c361894306858f1c4a2ab43db846509be079410e405b802a0e841b7819905da0cfc147805b067a2334104802912120e34766861b0c42166c30685c71c4a2e540c98a3f0fce2e5c89f84171ade0a44124824700f6099c2e1405b84da016c12481e111b60a440ed833b1b6a060c3f1913103ca35f41a9c417227d0cee13681e104921d74225880306de0cec15a8dc105ce388c89e87f501060f041e2842d09820f741f090c31cae0e34489433f85da12e200acd97067e0054146433f802a06643978227866e009c1134337804e2ad217dc4251ee5005600a8d9680b71eac093826d227240047074015802a066419f805b1f3a0d4c17d833686a70d4c1b0c26d1c1e44e40f0871b04c10cde01189c680b7016c21f8f2f0eba0cdc17dc02305f50cfe00a81990e5e0cf418b80571c0a0ce419f40a5848e029407e4015802a00744334353806a008c4d8401583320bb400a87df06a31d741368e0f087e3e7489c80c31fb6036c790833a867f1cbc1368178802b0c5c02b80070e5e0ce400a833b0fbd0cf60148350867709b4707824903c2095405d82b486730c5c212807307b90cde0148b9c860300046f5808485e71d145ee42ed85da00a407742ed851e066416482e3804e1bca164c3111c1e09b440181e10aea0984182830d1ebe26ec10c429fa2720982147c01d0e290446088826d024e44e4764428d8046009c4c34251804600a44d8421580460074415420b803a009c42141f1805241aa0ccc25f0ee5065e0cb85110a262f320cbcbe50a2a2f2a0b6c16d0add05e63428248828b365c0a280ee82b3142c5cd4145806a05140ac850b17c9056601a8be2828b14342888be08263124c02b83af032d03be1718b9a81cb25844b240d3893e3d42066c02b127209fc4ae40a9805622c201ec38d08d600f2051c1c3071a3faa050c3a51ef901de5cc845b184901a63118648807f13cc23b403d905a2012015c03d00561024034802b08120f6c01e8313007e0284015840907be01dc216403f805610241ef8077007e10b2034c3b900d2378201fc02b081200f41898ddd0a8200fc5b340a1824e014c050872c80ef00f470d842900ee02a41bd80a31b2d02a60158409085201dc2a3870080ef028c03b80a9019a00ac1bd840907b60f841ef84170166245a066c02b08120f6c2a383e107be105c06680b3157d03365cc80b18cae248a054c0a906f611ca054c02b0812151c28e4077807a00ac20481990a8e01dc051c03d005610240cc80d280ef15641bd84b8805b3aa487c402b805a00f470d8077005617d203bc03d005a386c2ea802b805600f40168055083e004c0f880a300ee386c054407784a2151a016c02b03e200b422e80130dd6095c07780a300ee00ac0f8802d016203342ea40b18056117400991230162119c22586eb007a0d643a08ed91c060e6c729824c819b00ac0f8802d08ba004c89180b108ce112c375825701de00f41ac87411db2380c1cd8dc50153009424c402d8262028c016803d005602a446687bf076603941eb8bd3053e0a9c2b584ed061a076c79a80cd158a2b5c5598b19164a2d6c58f40cd804a0ce2054c02d005602a40668159088a119c5e98d2f05520a84276830d03b608540bc803d07661d045e28084826300ac1f181310ec204c4051802b07c602a40ac90e70e2d04c60a28131119a1b72098c1450152028c098815882f3119c2258445007a0f7c19e81791b8905160548145119a12620a2c0a902b205143d04159805a05620a2c02d015200ac1f18209019a119c2258445014600f45e98d2f05520a84276830d028a076c10a8f350a9e0f7c19e81798e1a020a0a2c01910c620f44078875070221b2066c02b0163039401e40a9807a00ac053c46b01c9028e016803d0056026e36a8a78805b00f401583e306021bf46c38053014610b2015c03d005a00aa03bc0b10675014628688c88057014405380b1014e00ac146805100ee026c19d407780ee00f470d82510931029e054803d0056015420f828d1c36014400582c90416126419b80a7004a2c1a053c28d007a015420f800b04120bcc0128ab3014e28ca054c051007a00ac70d828d00aa0c4c6bc80771c0a09441b0849880570144054802b0163009400d8858805700ac32080b1051e05e481040b1816200ac3208051007a02a419d81450de902c601580a9007a0144058833a815300f40158051001602a475a9109019a19041b082ec85e7009447d42ed980624946178b41182a30cc1798a4e82731a9c548402b80a200ac1768360805700ac028835302720cfa1a9c353005601441c183ad189a195c1bc4383910a006456b437991520064583435380a200ac164833f06a60d8601285f486a70144176c37b05d90cfe01e8b9b17ea24946178657182a1cbc263402b80a20cfc0288cb9175e))) (q (ReplayFast.packedGroup 6 0x332464981e7050a00ac1a88af8850b00ac1428af886e30dc400f81e700560e640f3802b07660e5c0f3802b06a20e0a03ac02b15ea2bec2bd8f9d15360a5c3ed8075070d0d461648350876700ac14283838a222bea1b8c01f03ce23347ce802b07060dc46438aed075b0b2413688032272030c2ba80da86e300ac0b68c35126e2b6c0e18370875731541d1c50d18a10e662888cca872f144464a438783de15c43b6876f0a62364a1b1c02b06c50e0e6da858303aa068c157849f00d6057c74881b9039e12c21bcc5e703710b3e234875c85573324235875d160d0816102805d203636e42348265061e0aac167428589421dd4136869f1c1e0de41c1828502c10e0e103826d00ba36e41bc8f4702c10d8e2888c54869b37ec49d41e783ce0d8c0118a1300460d321c0c24904960a44834437984da0804143872a86c70d8c0f3437184da08ba1b1c0230fad07f66da87310c3a09940fe433f8a26145446441e783ce217219dc201049107d66da8497040a0abc87181f51f910ce63ae8d9f15da2bd457885e315e5079e19b846b0eba079c00f90de83cf007c0f3433781c22412191c38f1abd0bee4ef89e3066e27820dfc059037d0be634082ce85a31b1c80686ca859f0c542348dbc8547111c2ba428f803a209a0dfc49b040a438c81d82a31e9606fa13fc51119c1080e1c981ef007d06f6063842306463c820d2cded0ff5065e00f8019106503a620e80e8811f023c3b340f981f22ee207ecaed0032224a069c12701f9031e2348440814f0ce417d403d85e6031c235848701a6029c2528491034a367c6db90d5032e1cf48558797007a0eda0cbc0c705e611ac24380d3014e06942488db721aa367c2528bc918d2065c65341a585e6029c24880c7094a034c2358d9f1b6e06943e2825f0a1e0b440cbc03d0f2d03361c68796814f029c17980c708d6121c0698197037a080c6328cf3194600f40664203832e029c0de82f3018e3e4c069820318ce30e4069846b090e315c1c5838712562e1c2ed864b02863e0c1258c6305da11f2101c1bd032e029c17980c708d6121c86a827f0c8506f60cb80c71f2606f20cbc203018e0bcc06986e9018e06940cb80a7040632bc01e89ce8407065c06380a7034a0bcc235848701a6080c6da861d04ca0a3c03c8f9108fa0c3c1ce824b0e620b3c1fd85c50f860e2c3c984a71be10a3e10180c708d60bcc069875d0a260e0a101c0c7032e029c0d2851304fe1f220d2c2f3018e11ac243895e814f029c0634197818e3e4c07c87d8818f031c10180551b160bca063c0c7034a0cec48282f3067e11a41d18f6f1c7209a4107877302d61d74301819719522c4c68d8d290696006445981fd0e62393c541824b07de196a0cbc46906c5031e19d90dd06762414013833b21be0bcc6da833b032e372c70782910542092c0638dff003a20620d2c1a506760a3c234875d004e437a14ecd2309e634620d2c33b21ba0cec0d28904851f0cec48241a58676065c0d28d21038a08bc136802716250696013833b032e0dc40d2828f053a2c2c5868afd161e0cdc56f429d8676065c1798db51b96383c14882a10496031c6ba81c5003a22b2147c399051e2c3457e8b0f11e201a61d080690ff90a3e18882f31b6a372c1368e0f05220a8412589bb035217ac2e9829c834b0cec0cb837105e606945888db51b96383c15080c70a162f446918d1f11620be468c41a5a2120dc41798357073200441478dcb1c1e0a44150824b04c20a7414285d7226235440f281a4851f0a3c587437188ca0d8e3ae802716210cee19d80e0869f125c2738bb10cd10cfe234875d092e38e47b78db505da13fc229818108fa159c16584be818f09b446d830f050e102c063433b86760caa19ece0f206244c219dc25f0a260cec6e58e0f0522092c2878dff12ed0cee287802716510cde1c5847a85ff3e0c78a8ecc853b050c0e1895b05ba20620dec0f9178d06ee23483a2832f065c5d941b780aa080c0de82ff036e112c2328e1103763d641529133046a0c3c1328f5f0fde05820dbc2ff037a01541018e311fb240f4134822d061e0a7412382cb036d0bfe02a820304da44c471880eb08960a1446742fda282020a074c1c301d10be61a58478851f2c345858acf051e213a179c7071a550bb623287d084a3015c1dd820f04a20be215bc8db061d0a3e1a78478851b0a343c0878309961dfa146c1e50efe1344267879084a30f34040422788b6075c26042158056082e1058bbc81f3066401584c901f22ef4015820b8a162eea103c2ad1b9505fe20e91250b9635ba0a2c0f9002a051470d8023138105162ef80f9802a03e470d828d002a03e470d814503a903e607c828d01f200541038f9d04a209b489c824903c20a94147830f02fe0852103cde9028b09b412840f981f20dbc1138197002a051419b820704120bfc30d860d004e2a9c00e884311d20e3471281f122062ab2103c015037a07c20a2c015040e0cf2052c055062e001c1569011024e03f405285c081f305141058771002a10046e8869f01f20adc147d13122720802105c01504161dc2103c055040d06f610181bd1bd24044897844b04d216147ec4227802a089c70d8251002a0abc70d8dcb0519089e113828f04a10a7e02c82ad20223efc1b1428f844e065c00a828d04df200c2ba8e0f04da09246f481e11f36) (q (ReplayFast.packedGroup 6 0x452c14882a91f460c3c00d82c9019a0094003805f075a03440c48e1702960d1c0e0831d0c1e35442f781a906ea2b3c20d8a96875b1bfc1d6850f117e39c444d43ad915a21f440c83a5838e42442d685ea873300a408a8397005626ba164c2c919ee144c68742c982aa143c285825b0e623afc12286630552006c16488b2872f04545e887c9022a190a1c1c6110c460e0a04bc72904b619840d882451b9e025a0f4c1e9222d0e56805858f0ff50e1e2bc85b087070e34349912487033afc15482af04b6198c122873105910de61578ebe86e3074c35242c9801e0b248a540cd871603321b1c02113ed0d860eb814e85471214105c3cf09110456151837b022a15d422e802b01de023c38a801d0415023e1fa83db00560c447028367011e103a12fc1eb21f90456151837b0de2097c08a435188ba00440a98d8d1acd0ce600d889e85470c9c17982a3002217cc1888ddc864f00842f442a385e60a8c19c82f300560fd400882d306ce0e54193433b9b22253a19cc3950e3d0c1e01480252209068628a81a0809f013c71f871a85a7008416942fb8386039217cc39b06ca148a173c88914290b4e01486148593034424042c1893e1e32016c31900590afe2c382c08273172409c428581e20ec205dc3050175065e013819682af0c5c0ab42779e06028a137c145177107d601e8b9280eb04ec03a403d807a028a027c001009d079e18889ba837f071c15f41a18a1e34da077c0ef0cf104f6158847481f3402c6c186ca81df028c01080ee8197051407c40a380ea19e4051802300ea0852051c0750331027e501850d13fd01d60f3807505a601d42f481bf00ea027c234875d1331027e0f3831700ea06fc7ce80cb0342028c04f89988147079c7ce80a306f1032e0f38075037e028c7ce826f050a09dc0fa801d019604f44c58361105d032e0fa82c903aa032c1368d770ff6265209ec4911b6a160c09e42c9931601ec17d42859322068c4ed4277931a068c4eb426f88461aac13b898a83eb00ac4ec898f034709b40ea413d83aa0abc0d1806b02be201a051c07503ea11a43ae8999014601d42f440a384de079c0fa813d034201d446680a3134a0fa4285801d106d09be0f3807503790826186863e83eb01d42f4813d034201d40df81e7119a3e741d68998837f079c03a8027037b00ac51d413d80ea079c0de826f08d21d744c581f5037e04f4104426f837a01d40f3802b05ce0b2403a81e704de0a1423f42e7837a01d40f3802b05f20b264ec898b05920b9a17cc07503ce09bc714847e837b01d40f3802b037a0be401389d885f3079c03a85e9050b11642ba81bb120d06f603a81e705a606f41b7828500ea079c104802b13b22694173c01d105d06f6142807503ce06f417c81bf13b506f60f38075050a06f44ed820983ea08220dec28500ea079c0de85e885a723342f44285804e079c03a802b140227647148511140509360b58412841311a43ae8207885a08160158f7284030b9c10082b4813f09b4707913901860784130805f013d073e2a4829880eb008c03a40cb9b6a160c1b8407583ce01d4234875d0056007c06541638702091209ec4691ba208140b140a388d21d7404cc02b0b9901d604c81cf027a01d40f3802b19ce00ac62980a3129902660e7809900ea079c015801f040e08241d28ce6840f00ac1038af88413079c126836f00563e741048e2b0c36174c57c826d22720cec19e41cf8132079c0e7801f00560ce20e7c09903ce00ac0f1801f0132079c01581cf040e0e0a0e7c075003e026409e81e700563e741c1826d22720924100833d0bb6188c28886af129d026609e81e700ea23347ce8099003e00ac57c826d1c1e44e400b81e104c21c6c44e40998056073c00f8099189e195c4a44099863202646e58291050a1fac20b827784ee0f72142c1cf050902660158098839f36d42c1802b03aa0abc24f83710346450c03585db1aee057c20b86230ff606e47a981cf19b904f60f3801f027a0aac169835100562be41368e0f0492092c183894c85a700ac1378af8827b007c09e81e700560b4c19cc33904da383c124824b0522144462a8dff129d0ce6015838285a704f40f3802b072e079c09e801f005609bc1c142ab8056324a126c02b19dd078e2888ce8827b079c4668f9d003e04f40f1802b19260eb457c413d83ce00ac4668f9d003e078c09e8c8f075a2bd209ec07503ce00ac1b788cd1f3a0efc00f81e30556005c09e86f906c2221a09ec01703de0e941b7813d048a092430e824b0522112c3f590bb082e17b42f583dd049a193c31b83e10abe135c16985270a490b4e0158af70592226a09ec02b04ca09b442586e515e20ce429c8af702be04f2155c02b15960eb461a41e39b6a160c01581d51f92068c157849f04da01ac0af844515b606e42ba81cf03c50a16015865880eb079c01582ab003e01d41cc8cc880eb00ac03a8285087e1d7457c428580ea0a141a8802b19de2be45b08e0f052e25341258dfe80eb00ac03a843f0eba0e0a03ac02b07660d8c03a826d0492078414882b505ce44f419e816b0bae0b4c6a8894f12921bb447f436387660d8a1a8c02b18a50aae1a881e7119a3e7400f83b7070e0aaa1dbc02b11320e1e18c83798056108c7908f7304ef09b413b83fc86e307547e481a3055e127c0af837886a3079c015801f06e2) (ReplayFast.packedGroup 6 0x4372066c279019a0b1c25b80e081eb115c07a42c7825609e214ecea51bca198c1588fab04a60bbc1384279819a0cec25b83a4819b017417f805d019a0a7209ecde505623b02066c13d007e033413c82c70a26143c0578b851c8a34fa163c12b00163c4c1634279827a033422e87c4819b04f422e844500ba00fc19d80cd0c86435c1a2827907de2dbc1cb90db06a619921a2cd2d07ce354c307859d0fce436a066c00b007e017422e83fb01f6198c78981490c860e7406683450042260a1a2c77721b6071c0108a0c867701744d3433980520084012837485ff0cac86e429d92be435209ec13d053a0ce2095c01b02550a76005815302a219cc123421b8552067624b838682eb0e3c17f413d827a257c0ba813d06720174289800b007e038410d80af0a1e2e1469f8e45197105d609e8339001603841898ddd058d038601480e0827b05d409e83390016095c02e803f0226067452c8c5718ca318c4958b4518ce0e3c08484f30052312410d8509073a1d620cec03f027a095c089817500ba0ce4125819d001600fc19d8c97043600a465f419d80ba002c01f819d072e436c10d83450a120e741b18109071a3e2c3ac83ef053a09e20ceca7d14f629fc0ce88e482eb03ec0ba83a580ba0e5e0148904827b017486a805d21ba04f402e8339072e142c86d8d191a3e06746914397801603ec02e803f0052008401283750636284a1bacaef13260c4c6ee413d81f6379402e8253007e055424b813d0af209c418d88ca8673006c0958338868b2da45b5819d16d90ce619c80fb02ea017400d834486c732846518939194a067461c434590fa22b445088ab10320674457433b96ca33dc6798a750676254219cc05d03610ab63ff82ac83d3116c24a81d30016054c0f48f3a84370d7410d42ad8b7a0d143de82ad1bd23efc3b142d3a2120b4a198c01b0661090e18a8e0104850b062a29090836300a4769418f84a63dda0bfc45704a6063c0a8411b8a1e447207dc2f300bb00fc02e80b906b6032615884271d7203ec08d80c8823b116c08e40c980a61a2a021c3b5008502e612b8fe280bb0c5c01f815502fe117400991230dd6095c129805d019205fc009845d00ba369c01486eb0496448c1f0802b007e02e45af8c5114e2252c6638d69003616d444d859d17461f9c66f40b9805600a40bf801308ba01746d3803f0036107c02f850b072e227202ec02902fe004c22e86eb0496448c1f0802b007e0b0402e833903622d7c6768a711296331c66f8d69083a0e3c05c42c1805205fc009845d0dd6092c89183e1005600fc1ba8b5f18a233b4538894b052e35c4010841d13fe442466341f98a162d32064c2af03aa386c1b1818d1f3a12c41608fe905e20f640fc80c91b1d0e1625d83848733004c17c439780261174375825304ae29e406b82f706d30c3c1b38e1680bb01747fa8e068673004c22e86eb03a6125439a83cb1e75040622e810083f3002c2de86eb04a60c3a0bfc17f062e0ce4752849f0f5a0abc0ea8fc90002094c1b181f8867300ac014817f062e0ce400585af0dc60c5c00585af005600842868a02867300a419c404b883a012a0fcc18d05820bc418781cd037207e4714418d9df200e47f981f903190d361a6881286c70c5c22b83630f5a0abc0ea869b1c5200047f98fff00710d8e24d8ebc82ff05fc01580290e210aae286893482ff00ac4308363001600ac01f802905563244538894b02fe33b41b48cc70e5e1b8a1b4c02b001600fc538894b02fe33b4752802515ee0bdc1c0836919bd0e063fd83538b461f9a0bfc29702fe331c88486e2855700fc015802906ea194c155802b00420d4c3978a3886a700ac2858cc885570aac1f7803f07020d4c0594381805602aa1bac02903610da622d86eb04a6047618781d702390d8e01483630052006c015877a86730ce41b1c01b0056226a19cc02b0a1a0ce21adc029058906c601581b086770fbc84a432780523b3a0ffcce90a1a3392021c1ff0086020a17bc26b07090aae28582aa813b00ac04e42e58056103a16ac8c70a222312028c50b00a10b160158211836233b42888cea8363142c2868cee833b071c1c7819c82030d0c08040f58016064407a825d050e035a080c00b032201041b48f6d1c3e0132071c3891aa90356108835a81a3157417b8100813f00047974097824e1c943dc403f9d7e096c12282e5058a00fc7e1879f01aa2f3a01fc2c5012e1ca422d803f00560c5c014833b0756008404f82d51c0a1eac0d8858d01a2038c0128afa81c7143466380e319bd0b1604b802b062e003c16285af05a50b1601f80970e523afc12d824505ca055400784571f460b1415a83171bba0c9a162c30b058a41b212ec14f1eda387c024424380520d8a0e8c00f04b63f0c0e8825d04860b2606c914a84bb003c12e84b502a10356007830901aa452a0f4c3cb1e72131204bc2f3007f05543948447059200fc2118f5b012e3cba01fc2c90d56003c1649109001e1ca422d84570592096c1ba802100520e5c75f82910d0600fc28788d9141a0e4c1d2403f93fe237450e8089072607a401f8a2086eb0b2400d872305aa008425542c986f20b24014872908b6003c0aa825b0e623afc2b6824522960a4400d83810056224c40a889710f61bfc74c8e2685930e64014872908b61124222800f04b61cc475f82450cc6)))) (q (q (ReplayFast.packedGroup 6 0x433a002c92300aa2934156818f167e04240c6844f000a0c5c83f8a4707f61a620c6c2ad167e002c02a82ff184a07a40e982af1d4a0754020818c85ff300417487010b5e147c0118c0d0056306c52390cc80ab015417dcc0d039b00ac054405580260734011841f00aa147a0e6c1cd05cf008c28f41cd9836004c02a8371039a0b9a174cc2f09b20ba434e8c1a85e3303401582eb8a2a306a174c6ab05cf1454618416d82da126216bd075038a16ca16ac24f01c50b4e00680e2858f071c7c1422b862e0c44189822a84430c1411042c3874239ba154c5371e810a2e0d6828a851f03c41368e0f1c42092213bc40d1f9d089e04f885c837b3db47d1830e8347376412440d18dd603c40688d8102f644c43d884a281a303c40bd828b04b6089a063c09f0fae284204fc0070bd1017e15482a102ed00e6797842306321d7c1e183c70ece44fa003c00701460b0a003c2c3000e20240d18007058e00ac147817b0516027c7d387a31e41001e00381bd004e2662003c2c705a61eec225828b0072031c18b800b000e05ec13b8fa700be3b5475c84270cd602fc71080d085a700ac51d801d0f65068e7ce80ae80730b1c24f80390056068c14742c7805628ec013880313310a3e0cb828f131d051e7528729035a051a057cdb51d4a05dc07888031c1e372c389826d22623acc71080ae8587147c14ec02506f603ba145c17b22150a1e12880a283d7116c07881eb06c109e622d872883b3116c0a8815303b205da0d0c1a117d102be06180db050e02ba0a4c2f70292075a12fc1110145094e08d8d888367017439780a2835f1cbc37780a280bb027c02e414781e2003c12d82c880eb04ec03a872f007900d601280348073094c13b800b02f600e40a38d811ee206bc0d9830f02c20bc42d8425384ee1132121c02313962734468897f218e27420dac6bf036a1dda115c3fb0822291c17486a0844f035c7d341eb83ae05dc2b38f3483930bdc6e58e0f058605da0dccdb5045501e605184450fee01e403541b7836e028a040c0530101050e70e8e530cb9038e0e181430bb2176c1f085a101c60cb20d0c02517420dec62a4009804600744e88877001216ba0b7d0e10253143c01d411b88d204a4012811a825304a40d88198825311a408dc0a908d2143c08ac50b183903ce607850b181903962858a4e815330bc2898c1a812f008c00f8aba811307240ba403b8a2630ba00dc227033a06e40ce8227003607ac01d837b0a2a144c04b808907723ea405481c31a9210d469c40978a2614541bd80a90ffa18443118d13071a0dfc892403b833a089c00d81eb033a089c015809707723ea407281c3022a03cc1a0834700ae44243fe803b0c22020418e81e5072624043b540e586f600ac0724097833a089c04b81c3022a0dec01587fd170e33ea08ac37b0056118c2339041086a410a04bc19d0056089c1bd840480370674113801b03d6025c1bd8252812f025c0dc40a986f6046a04bc35d0f720dec08d81c309fa143c28a837b034210d46a3401b833a089c00d837b00561c0c04b802b09fa02a4094825f02de1dac3a540a98056045400684fd06f60c4c01283571bba18d413c80a90486347453d80e919e109e601582fa815305bc1bd84351dea0a5c693401b833a089c00d837b005622d428680a884a700ac3814097812e06e2121c02b127213f44ad41b986f600ac0dc41eb80360dec01581ea812f00ac1bd87b9012e0d74381409780560dec04b81150e05025e015808900362284015808906f6009440c8841116a03a431a8053012e0cc2113c19d004a00ac0cc41eb867e0baa0dcc1b900420b9a0dcc0210a1a145450841b186f60bca0cec19d004a0dec0d8850b00522eea0d8c02506f600a45de419d80520842028c05105a904ae00a8ba881f735542908d68815f0a2c0a6405d88ba369a01fc4911dfd009601f812b004a03ec057811d001644240d8402581f602bc095811d00ba009486f4155861e140c113411d88b6063c17b8ea5023900fe02e80af08b604ac0c780fb007e1244752811d0856198201fc0fb015e04ac0ce845b031e02e408e82f7007e055408981b1804200942c4419d80ba04ac00580fb015e116c0c780b9023a0bdc19c414984a61f82089c2b11d4a3eb4029829c81c3116c0c7811d03ae0a8412b856705ad03361298fa3048902be07d80cd0d5602bc1958279015f044c01f80af022604ac07084b70292002c28481b9007e01741fd80cd02aa144c28787c51a8a34d469f83e503d613cc88482170f11044e02e803f21ae052402e81b901c200fc1fd80fb019a12744148155036211148798ea5033a085c12f81131a5a436c010810913061d3a0d8c12b01c212dc0c7853502920174005803f03720fec0668155004234940f586432212085c3418a111426260c297878a81c3038402e80cd036204ae095833a8373052406680fb02aa11747f381b902020f8c23641b981f603346e180cd00260b4a0cec05d0c8505260dc800b033a052406641b982560676066808900ba06740d8c00b0485067602e80cd011206c20a4c021062a38043eb40cd81f6033424f87bd055e16c40dc8583093e1ef4157819d16e2091c12981490f9d073624f82af0f7a16c40dc831108ba36a40ce858283730bc40ea419d893e0abc3de85b109c63f240dc8253039a0674187427980ba) (q (ReplayFast.packedGroup 6 0x44fc2a781db1e6900ce0518491062e1ed401981fb041e01aa019c31709221ed413284510c321d746da800301461cbc31a807100b614ec252802b02ca0d3c03c806b06da087c1858233047608e420c812d040a07a40418119078202746e3848d01b2024c2a782df008a1aec03086d30066018c06f86c880671d1c38e87490dce1ad405b80330b51018603380650d461ae436086c30d6e04dc13d82b908e2182a022c2df0e86018439386bd0eb21d343ab8437099a0112030c10d00c21ab436f86cd02461b6a0f4c12d010604641e086c50efa1d6c03086e0807f36d42348e39041e3dbc1a78441007e0c5c7d281e9059e028c1028e39041e152c8329027046608ec1e0848c83d306dc0f4837b003611ca0f4c02b0076142c607801d10f107560db8499003613820e9cd310d8e22ea0e8c8171e5e20920e6c9ef19bd02161408084838b07ec106830e820f041c380402180420c1c28f41bd971a006c5cf41b98036195c720891e81e700ac07941b7831a00a40c681b506f60b120dac18d004a03bc70d86d8835f09fc671418f88d600ac13b418d831e06341428269054a09220cbc9471baa25220c7c1b7031905f622b817d08ca1c641e782a8831b04a4870802b01e6008c17a851e82df428c1b9416d804e28aa0afc00b01a1026e1fa809a827b000c09e4155891e05520abc303043501fe197807e812f12740d740218042025a08dc00308dd00be2d1802e82270c3418481df1ef103fe012837b0289005e0388023032e005c42540d383ea00ac5c740c98076142c064801d004e21e408e8ac48193142c4928b9b00461ff428f8e1b17e902c62858c0e8143142c43c40038006367c05884691b6a055c01e801303d5000e33782b100063afc2b680a1000615b41588ebf007a05ba050c01b06f612a202cc50b17e9000e3318de504fa000c22d826105960b3418180c9007a0fec15884a50f2e016425980a100a6034c13840a1853a0f4c52381b480b31244064800308b600f43318de504fa09843ea82cb060619bc24683c104e21aa418d86cf00b1000e24886631bca09f400187d5205e3cca001c4911d4a198c6f2827d014206e46da806b03ae05dc0a7800302be141c386823e814303fc01280c910521c0401d8a470456044c129851f0a1e2ff448e80a1183103fe06480251b4605ba064c427227d02c622c80b10aea233475280c88163367c22c831104a602c400880ff05f211b207fc0b108b20d641cd8f048163198c6f2827d0922116418882530d52159c1308013073610f2054c02502510296527850b0009021e2258e49093e11740098db50c3a1d747528709037901fe19380271cc101de00e880e80d30f3403f4059892e046c274404b8a1600ee054800580ee00ec6158005014a307a002c02b181a021c0158c0d00b230041a58077000a2fcc0588b3f00d22e64011801d0a3e21dc005892322121c040258f811862183c2ce8729023a29343f38c2480ef00ac6068059180201a45cc803b185600145f98445088e01dc22b8c1f0696008c00e851f10ee002c491821d038e084c1c9870106fa07943028e6e816300ac60680691732063c43b800b1d6a0b9a02cc0a900b2063c43b40a58e16126202cc0a90056303402c8b3f1bde0b9a02cc0590e0205b40544059815201a45cc867f149a11740528c25002600145f986eb2246092c1f08058814b0294606801d174621da052c03b185601a45cc845d01fd01a6027800517e604a424c8c1b0056303400e88770046147c5d1872f180202c4380404f800a2fcc61281c5039a30340948c1b093211bc4c48b3f009e1c040b68f211802248c1f089a2809f00145f9803b1856126424b81c51c82300446f80271586007443b800d00d2013c2ad82911dea0d9c117816b1ced01a601d8c2b000a2fcc7208c0111be0f7c027c4170276187c1b3804f149a3b2c4914041838608ba01dc0a9001300ac606801d124621dc24c803b180200145f98009173213240208ac30cae0bdc3808583084612742aa855d00723a2a020c02b004e303201dc02b181a00245cc800502da1c045f98923174601a4612400980821c040c68877001600ec60d8009043a147a043c0271585002624c80410e0200ec60d8423031a21dc0048c010992007c5618039141d01060e88009180201041c689228083073460683a10016002460083730c36166c3068e25183e064402081c1124601b4043836b0099002617d801d10ee0cbc009845d093213240028bf30de2293401d8c1b00ba1bac0ab91230e02092c59f83e10012309402cc92300ab071c1c780fa801300fc1a1846c800b002459f866f18620bc40048b3f0cde30c4175800500122cfc02c8317003a21dc0138ac3014a381414f4009839a30340048c1b0046147c28a8e1b1861002602a82e9039a30340028b99062e002417a824280ab01540e8c877031b063c054405581520034188802b181a16bc1734005800a3f0c12d8379186201541a882ea80ab0014491837918623f0c59f82e90e023004131838d0c36183402a887703a23dd422b8c1e80ab00147e18b3f12460de461882e90e023004131861b0c1a15940f48c1f184a41dc178400582760154491818d10ee0ab40058005167e112417f8076831b0ba4380818d167e19bc618818f05d50636600838d031a063e015801d181906366008c1b148e) (ReplayFast.packedGroup 6 0x1b1c18e83210d9612b4257843106920f842b0822907b60f741f883ff082e18b431586270b2e130c319857709f60e9c08f85730875000e0018033008a006c24c802100b6007402840338006011400d8499014604c40194061804e17ea019c061004206dc00a80650a22000c2858979008a006c24c81850cae17744fa80270bf609b4019406580c200840db80150006011400d8499014601942ee89f5032604e40c280670a1a25dc07486351bde097c83740678006011400d84990042352c4bd81f70522009c124826d0bf501960308021036e0054001804500361264051806700ca25ea033c061004206dc00a8003008a006c24c80a30a1a25dc032c65702620612030c003008a006c24c8317091e06ec030846902e611442ee82510832061432b86d8806f0c1418482b51f7d00ce00181b7048a078412481790c3a00cc1538209006d018e2858b4080c305cc051405b88b6057a029c1b718f901160018043836e138201bc0030ad63cd2019c033014600e40298037061e07140228043048d011601980a3000601140b284450896016c0408235047a3cea02dc003078a0f0439c40458066028c0228037036e36b433482390102000c1e08f390919011601c80530492010e042803f8c0e081201cc0371c1e09b40888127226e078415b4033806e000c22d80f10172075c0bb830f006644c43ae856b046218e201bc2a71b6500ce05c845b0e5203c40eb817707e60272017c1d702ee053a010c0030589003e0db802b07460682001c00f08b2367c2ba8021005e00dc019830d008611f41228267008a003c22c805b001a367c2ba8021005e00dc0198043048a099c186847d0ade000c31a837b007e00e40b6405b801e11642ba8021005e367c01b803300860914133830d08fa016c03f803e80b7003c22c8d9f0aea008401780370066010c1228267061a11f4022c1f100560f540ce80d28087010c00784591b3e15d4010802f006e00cc1868491036e11641cd81db0981010e00784591b3e15d4010802f006e00cc13e824b1f7e0a446df802b0a02032c022804300c2016c051816103ce07940d58dff0bd6142c2e9882305ba25b2030c501001e367c015850508d9010e00784590aea00ac0108501019601141bd8d9f005e00dc019827d1b7e06dc021816100b1010e0228043001e11642ba80210a02367c0178037006609f418681b7043208840f3850b003a2212022c043001e11642ba802b00421404065837b09e2367c0178037006609f41258fbf052236fc2b781b70076028c0b081e703ca011400e8882808b06ac2f6864f1bfe25cc6ac89568087003c22c85750056008428080cb1b3e00bc01b803304963efc148856f000618d40db83cb079e0c941f0804314e2252c2ec8c50808706dc01580ab1bfe13da01fc37b01e500e61bd803b036e009c56382d5156d00de2488e4f0542159c165855709ba12fa019c00f08b215d4010802f04c20c3c12380370066383c1724037801e367c1ef854f0736141c0764033801e11642ba802104c20914123802f061e1244144812f17460e6c28384c1097a08cc2a7803707be03040198365091500ce0078d9f005611b40218871000d00be18183051b6a0bdc130812e804300841cc800e8043003c01081b70026033475284591b3e00ac236839b0a020ca40aa83c30709008600780130072367a007c491004209e400780f11b6a44fc0eb802f0a9e372c04e402f88b63cca007c02104f2003c0198025000600fc01d80e5005e0e3407b8700805f00ec1f783210a161ebc309802f10f100fe0108025007600840128abe806700840018ea504f2045c0708db500560094007803b023a081420b84230e022afc05983ef02da2912007c00f004209e404e400f89220084019845b007e003c89f8dcb0292153c799403f8066124401083171dca00e66da81ea80670084012802b17f2009c55c811d003a21ba010c1b7006600840de8021007206dc015801b00522e8201cc03f004203bc019802b171e041c1c180c8804300fc01981b706f6011401c80210e0200ec285865717e90086015872f004100e6019803f008a0dec01d81b70056142c6078bf50cae0074380803910f10116019837b0ab100fe022803f036e006c485404d805602c2022c37b007f2b1c019c0a31b6a00cc2c182cf08d200fc0fe809c806736d4051872f00b61244001802b006611142348045061607ec030804d02d603ac0ae8585030608ec12582491b5e12fc1b6829107120f042a7808307ba34bc1f0806700c601941468071127d019e0db802b00ce01c4095833d0bb637fc3118c3f186e3b3461a4071836e00ac6fb8015177a2eec18f8bb480cf06dc01586d11bee0054432406187a608d41e68dae809b000c6da80a3008a07ec898812d02c20c341858033088a1cbc02d849122660004033804d010608141e283c11b8e105c26083db013a07041f082c90496018403886d1005602cc4268027112501c6015807100f202cc00e869480f300ac00e89ae80e301c45708027191501c6059801d19810186015807100f224ec48880610bc901e60158dfb00f2007449b40798bca007448640718056202c013881480cf0f0c17e40659036207c40b881508f6204a031c34d00c2206c40f881708f62052030cdfb1d75011601984691b6a12440db847d00d60784124830f04aa))) (q (ReplayFast.packedGroup 6 0x2c9200ac007000a00540a280030a16144400d8d470236013c4b98041004e2c8a00ac9eb0006004c22e867f22460f8400a850b0a2234ec5468d470dd6046c02e824b0afe342c02a8972802b004c22e912307c219fc0018d3d1a8a2a3c2868d4900ba1bac08d8d0d04962e0c02a8974800b06dc0168031002a00cc0028c7b0a1631f2002c025036e00dc02c8004806f11740098003036e138402e86eb04ae36d40bb83f3038200dc2858c7518be05d44984037800606dc63b8c6102ea24ca019c007036e31040db87a88063001c01681b7006200cc09d80a30006142c2708053126631dc397808918c100ce00181b718f631d462089310112317c0d984e0806300c4002837b036e00ca018c1b7006200dc01482e680632fc41bd8030806f000c0db803700522fbc0448106806f24641bd82aa805b06dc0814007805a001c0e5402d806e001c023801d0046009c04f806f005a0dbc3978057008a30f41b78093104614440e84045808e006c083402d80360d2c0018073008a1c0401682c280e70c644778697058501160498039008a2034036805080df006c490881f012623da033c11b00da0262023c1b71afd01161368162806f001c00185ce800f000c0db8007004200dc02280a3028a011c31a803900ce33f432b8c6c80cf008418c8003036e019c639857d08f6316a033c0210006195c0138b00808f000c015872f014e011c5bf4045806e00840038003008a019c5bf806d153d019e00180478a222df2022c11b0042000c0628003056500de0148021000e000c01b8045023630a2022c02100060d7a01bc003036e2d1c00d8b3c8043001c1c98021006e071c023850d008a0c8480e860f09ea16746a88e9f00de402c8488e65057607b414c801d05c21802023c0370036071c0108393000e143402283210c1e16746a88e9f00de402c848822305760b6c14c85ff0bf2008c0f94045838e0e4c28c83ed07de03e4365864b0c9a16842c7806f21220aec16d8595021d00de0108007036e07e400181b708de1382018c50d18fd008600381b700422d2c0188c5f101200ce6418511190100c6010839300620f84190860f0bde06dc0038b4b00660c5c1aa80c700e60112019c1b7082e10948928c5e8063008400381b705b206dc6418ed5169500861c98007038e0084018806f0b42192c365842f0be2402c84882db057a06fc1418562806300841f08393000e0f5409a843100620b4407c86cb0c8e192c326864f0b4218442c78e9f063a4244111834905760b6c01380230052022c19983350b4a164c2e885f70bfa04840f983dd082e00cc0e784d28067162c2668599088500c621881c7072600cc201819b07d619f400e859300620c74203860f004616742bb8e9e8063066c33e84c30b2619d431785d1072600740e3834b057e00c421c8e9f0b42166c2f8864b0c36008c0138333066a4244257864905b63fec2108121099a18c2018c1c7006217ac01186450aee12ba018c031201500ce0e38393006e3a7c01984af0c9a163c16040378b4217c416040338b0e10c409a8393045200cc363831d0692151484885ed0b1e193c013802306660cd404582750b4a164c2a1853d0ba2110c26b843b03da0482019c60f1aa20b02010c1c707260c8480e860f0b3a354431e8e9f00de424436582290a8a066c33e8593004600740454007804200cc0038037038e0e4c00e850b008e0c8480e860f0b3a18f474f806f0d9608a403340478066001c01b850b003a0e4c0e3802107aa0f841ee83db082e0ffc02382130f4e0c7420382250c1e167431e8e9f0d96019e011808b0b4e066a023c50b003a0e4c0e383490696011c32686670d9612bc256842f00ce167c2d085b70b8e17c48059091044a0a5414986290ac6042433a867b0cee039c0998023004e17442c885bf024a01e429680cf082a025203cc273016a0252033cd55021601ba023c1c70b46163c74f8d5500de402c111810d07e2008c304862c806f00cc003801b009600dc003850b0006009c58e4037800e00cc01080dd000606dc03d826d03c209240208d33006e0ad4100834b0a7202ec711913d20522a2c02381090ea214a43a9404184da1d74234806d00820512003c0670be2025c05580030046001c1c1872f1a11019e04b80ab00ce01e401980dd000602bc0e1806d17b102be70481a8812f019c03c8033012600cc00e83930156019c03c8003015e17c430883831c4a074c04b88a8815f382484840ab804202ac00e88c8815700cc010800300ce01e46a18093836e1d74136828f08d2058c00a4079804201e40138b2c80f3019c01980dd0006009c58f8023013e1cbc583865707022acc0a38a3280cf00cc001801b00ce1c0432b8c271736071c1c087fb149e163c7268ebe80cf00cc00d805b80e21262019c029036e14740218319000606dc02d803318da01c462d857d00ce05bc1d082cf18e500ce021803300e31cbc032c023000d00ce0db803300ca142c022403380b6010c01480dd036e383c125806d00661a440d2909680db372c15082f701e202bc0e4830f1f3a07ec898405b80f6016a033c003036e009c569405b80ca142c02d4065836e009c56b405b836e01160138ad4806705141678b8a804300840db82d88043008400180c480430a5c1ea81c7072642442f885eb0b1e168430886451fba01b40378d5520ee) (q (ReplayFast.packedGroup 6 0x11940b44007800e06dc0ea80ff0076016400381d501fe000c277800d000e075407f8701001e0e84004824905220c8c492800703aa03fc025400f800e075407f853f00750036006803506b5003624c8071000d00260078003002206dc004801b000e05141bd856914ba00841fc4009801a0dbc0048007020e008c04f400d800e00a400880070012003400480110ab200243808007001e051400181b88023001c0078145036e004400d837b09c10046003800f028a002401d800508aa15d40db84990ade046c31a80e50a3a093c00e850b10f20b4c492400f80120014001802508ae003c258801302fe1bac12b8011061e062c14482a308961aa424c4011801200140db800f0202001c135807e801f0024012800508ae1ca400181b70ab2003c0c8800b01ea097405f9020801f001c001801d00ee008443a400d800606dc5f78be700422462004c00500f6003c123803f04d2099400480a305da0c3c7f1847d002200342238005014601ec10280170859003e007801184ca0a240028009014601ec23284550dca0062007c26504d2001400480a305da0c3c12c800500f60272006c2650512001400480a305da09a403d8465001a061c00740078022001400384650c390046002800708ca00ac132800901460bb400a8187051200440064015800a001c1328009014601ec2328289002a115400cc00d032a001422a83650f82120c19483c507a60204180401780ae0ebc034871e802b00ac002800704ca002405182ed08ca01ec134800f0023111c0358210801f0a241878005001a06540078483013a0f141e988b92259003e1e183d1010244b2006c20b0e3100260be8004800f00b4007400580560014008801b002a0024003801308ba0014015800d013e084408d806d01a2005a006c009000e00dc0064009805600141c880190022006c00f80090022006c002804c803f00c400f816b0022001c0028003036e00ac32f82111b6a06cc2c18105007217ac3228f83071e230201cc1a9034e0a440f2847508960592018c003005600140e6401f800600ac00281cd0022006c0158005000e006400f80b10011007e01582110366007c2858bbb1296185c663401f977a253430b8cc8803300140158ce50a16339a003c03900220014001802b0032027c0518007191632346478c93126e071c2888655192a019c6434007805600e400880050032027c0518003003e25240cb8947129a07bc288894f00ce001c4a0401f805600e40028019013e028c01881ff0056046c036801f15e900c601580390032028c002809f0022000c0188041023601b400f8af28083000c01581ae806307bc0158203072a3364660851100ce336a00cc039002200140158019191e339c4a481e3000600ac66e872f023633145ae8657070209bc537806d028d0066002802b135e010401c8011000a00ac023801900621cbc1084031800a00ac4604019800600ac1c1838d0be2192c00c8cdb058e338a00cc657000600ac08d804f176e00c4036889700322bca027c11b071a195c01581c70ff642447c185a305222ed45ac87e71d7e29aa023c0030056251c4a7872f02362504720890d006201b440a801911d90106002853b058900e60088005005b00ac00d8015981601340044011836e00ac0028710800f0e2c26a4005800e00140324007805a00140518007002219fc2ee4011800e17740168005036e028c009800308ba044c06880db002209b406181a31c2900462fd801900a100160db802d002a00140068039062e00446ee91090be500e6030826d007205e2006c31701e2004c22e86f1006244246ee86eb01b6095c0e282072262388c0bb4005805a00540028003096236d42c18037028a003422284470fee26ac7b48265052207141268164801b00b400a811b006e000c0a280051b6a0104132826d025a011c000800d009e014c0fd809100f9014e23e806b0496112c0b281e512de173c42f8d730535013e116819e808f00b40028015006e05142ba804104da099418b9123008e0574228804f04c20c2c04d819e809f091c2a98204808f00542ba802d000a36d40d9811b006e0514001804104da09940968635036e077425880471c9e11f40e2809101060f1411f4047828a092c354844b02ca07944b785cf01c616e2020c00304920914148824b02c637fc2e740379b6a000c25880f10026117475280870dd60c3c0bb86a90dad005600380150b56144400ac02d002a00140038037028a011c00180411966009c0498aea808301d40208003009e009c571404f804e23ac56e808915c1011e838800304da383c124824b052241a4023404184da09241488e0f049600e400190691966010449e4037805a001c0188037009e00e40368cba809f001c8384047803a223201bc0310a160074448403181e2000c0db800b02f60a2c14781ad10020972016c047006e00b40038003006200142858499020e300c613867f0026117437580a50496448c1f0811b168201545634047806e00b40038031002a001428f81ef0752142c6018499036e085c001802b0026117402e83bf02861bac3c38fd30a2e1e1201bc02d006200dc022c0030a16309a01bc02d006e1c04018850b002a00b40a28c210112249201bc02d00b500ce012803a806300ec016c01b0009005600280151a8a14346a4801b185a046c4ba8041004e) (ReplayFast.packedGroup 5 0x480070002000c01e400182760004002800b001e09b40c7400b80020034007800b00060bcc02f82488017059c002c0050046089a000c00d001e03c4000800303c2092417981c500be0582000c003001603c4134824104da095c0e28177061e38e40b2844b05e63b0409e801100020244899400b84da002c00982ef002a05340bb80b90259005622280030029004e001800b0026111400ace4908fa0bca009c14d02a6056c0008084801703c4005826903ad002e6d580030016198c179400b801603c40e28e1f1d6e077c724844502a200048a0807c802303c40ec825708b600ba007c00d0152000c01281150065003600181988013006c004800b800606340d881b480130cac00190dc800f04a400190e0800b0cdc001c0070006001414e8042800f006c002c007000600ac01d850b05ce303a001c005000600940db847300060dec02180058036000e0038003008a00ea001c1b7000e1474003803b001605640038107000e1264005836f001a18d400380090076001428588df0006249443c8c2102e204fa001c009000e00ec005850b06de003431a81b700060b5c492808f071e003c52785190a3603ea006c0070019003e338864d1aee2952006c11b0931002e007800d0016000c0db801108ba044c12b8369000e001400180128023001c002800d0016003c00181b7019a096c12b80d500220c3c009c15709310046005808d0312385c024904520420f0c05e8082801f0014006800b000606dc00780cd0dd6055c7528497088a0c3c0c4814b076a08da006c00d0026117437581b700060034009845d000e00ec015824b001e15d40839123158e0f84052811b0142018c6b485b5003a16745f487e71811003e0038498801b001c001802b0012302400e88748013001c01d8533000e00ec003802b0162001c0108abe800f001c00284690eba046c030800702360b12003c00508d21d740048287040e001400480a3041e38e4003826908d21d74096826500060c5c6c4800d03fa1cc406c80850302046400087e9015900360028497062e11a46c480090146083c00382650eba035c00684551e6208142a8824704c20c2c53c9064801b001418b84691b1200240518e3902d60a1c3ae800308be081473e81871d2a105c23e839f04960034102841705c605042ed862306ee0074013884c801b00ac10a81410bb6188c1bb80fc80130014234875d0012091c006809f04a238e402f8206801b002400284690eba003423e863a801b392c0024009800e09a4002826504ae392c1874007800a11a430e4005800a00241248245000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24129 : (runProg 6 (evenMask 217) (s24129,get4 s24129 0) p24129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h70 h73 h89 h104 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s24129 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z6657,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1185,(R Z7143 u123 123),Z1185,Z1185⟩,⟨Z2203,(R Z7594 u122 122),Z2203,Z2203⟩,Z3595⟩,⟨⟨(R Z349 u67 67),Z6824,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1445 96),(R Z7275 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2673,(R (R Z7685 u122 122) u123 123),Z2673,Z2673⟩,Z3880⟩,⟨⟨(R Z667 u73 73),(R Z6939 u70 70),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),Z7372,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u104 Z2869 104),(R Z7805 u122 122),(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z4921⟩,⟨⟨Z1022,Z7044,Z1022,Z1022⟩,⟨Z1919,(R Z7483 u122 122),Z1919,Z1919⟩,(R (R Z3261 u111 111) u128 128),Z5547⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z6728 u70 70) u122 122),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1206 32),(R Z7167 u122 122),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2320,(R Z7621 u123 123),Z2320,Z2320⟩,Z3666⟩,⟨⟨Z500,Z6856,Z500,Z500⟩,⟨(R u89 Z1499 89),(R Z7304 u122 122),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u113 Z2726 113),Z7748,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4652⟩,⟨⟨Z745,(R Z6967 u70 70),Z745,Z745⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7391,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2959,(R Z7825 u123 123),Z2959,Z2959⟩,Z5060⟩,⟨⟨Z1042,Z7070,Z1042,Z1042⟩,⟨Z1989,Z7503,Z1989,Z1989⟩,Z3378,(R Z6037 u70 70)⟩⟩,⟨⟨⟨Z184,Z6757,Z184,Z184⟩,⟨(R u89 Z1281 89),Z7215,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2467 48),(R Z7649 u122 122),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3794⟩,⟨⟨Z557,(R Z6876 u123 123),Z557,Z557⟩,⟨(R u32 Z1535 32),Z7327,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2783,Z7770,Z2783,Z2783⟩,Z4764⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7001 u70 70),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1814 u67 67),(R Z7421 u123 123),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z3109,(R Z7847 u122 122),Z3109,Z3109⟩,Z5092⟩,⟨⟨Z1095,Z7091,Z1095,Z1095⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z7544 u123 123),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3441,Z6197⟩⟩,⟨⟨⟨Z261,(R Z6791 u123 123),Z261,Z261⟩,⟨(R Z1359 u122 122),Z7249,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u113 Z2602 113),(R Z7665 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3832⟩,⟨⟨Z622,(R Z6901 u70 70),Z622,Z622⟩,⟨(R u32 Z1581 32),Z7356,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2823,(R Z7789 u123 123),Z2823,Z2823⟩,Z4875⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z7019 u70 70) u122 122),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u104 Z1851 104),(R Z7459 u123 123),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3163,Z5209⟩,⟨⟨(R Z1146 u70 70),Z7113,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2136,(R (R Z7564 u122 122) u123 123),Z2136,Z2136⟩,Z3500,Z6465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z6705 u122 122),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1189,Z7151,Z1189,Z1189⟩,⟨Z2230,Z7600,Z2230,Z2230⟩,Z3616⟩,⟨⟨Z354,Z6841,Z354,Z354⟩,⟨(R u96 Z1452 96),(R Z7285 u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2678,Z7734,Z2678,Z2678⟩,Z3980⟩,⟨⟨Z676,(R Z6946 u70 70),Z676,Z676⟩,⟨(R u96 Z1648 96),Z7376,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2888 u128 128),(R Z7810 u123 123),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z4926⟩,⟨⟨Z1027,Z7055,Z1027,Z1027⟩,⟨Z1924,(R Z7488 u123 123),Z1924,Z1924⟩,(R u48 (R u32 Z3283 32) 48),Z5568⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z6733,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1221 32),(R Z7172 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2341,Z7626,Z2341,Z2341⟩,Z3710⟩,⟨⟨Z504,(R Z6861 u123 123),Z504,Z504⟩,⟨(R u89 Z1505 89),Z7312,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2750,(R Z7752 u123 123),Z2750,Z2750⟩,Z4737⟩,⟨⟨Z767,(R Z6973 u70 70),Z767,Z767⟩,⟨Z1761,(R (R Z7395 u122 122) u123 123),Z1761,Z1761⟩,⟨(R u57 Z3003 57),(R (R Z7830 u122 122) u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z5065⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7076,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1996,Z7522,Z1996,Z1996⟩,Z3394,(R Z6065 u70 70)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6769,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z7221,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u113 Z2509 113),Z7653,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3813⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6883 u123 123),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1549 96),Z7333,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2787,(R Z7774 u123 123),Z2787,Z2787⟩,Z4769⟩,⟨⟨Z927,(R Z7005 u70 70),Z927,Z927⟩,⟨Z1820,Z7430,Z1820,Z1820⟩,⟨(R u57 Z3118 57),(R Z7851 u123 123),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z5099⟩,⟨⟨Z1114,Z7095,Z1114,Z1114⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z7549 u122 122),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3447,Z6245⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z6803 u122 122),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1397 89),Z7258,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u113 Z2614 113),(R Z7670 u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3859⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6918 u70 70),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),(R Z7360 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2836,Z7793,Z2836,Z2836⟩,Z4907⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z7023 u70 70),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1860,Z7468,Z1860,Z1860⟩,(R (R (R Z3205 u110 110) u122 122) u128 128),Z5218⟩,⟨⟨Z1160,Z7117,Z1160,Z1160⟩,⟨Z2150,Z7569,Z2150,Z2150⟩,Z3515,Z6541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z6719 u70 70),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,(R Z7155 u122 122),Z1194,Z1194⟩,⟨(R (R Z2241 u111 111) u123 123),Z7606,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3639⟩,⟨⟨(R u104 Z389 104),(R Z6846 u123 123),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1466,(R (R Z7290 u122 122) u123 123),Z1466,Z1466⟩,⟨(R u113 Z2712 113),(R Z7738 u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4064⟩,⟨⟨Z703,(R Z6953 u70 70),Z703,Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7380 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7816 u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z4930⟩,⟨⟨Z1031,Z7060,Z1031,Z1031⟩,⟨Z1942,Z7493,Z1942,Z1942⟩,Z3333,Z5785⟩⟩,⟨⟨⟨(R u3 Z148 3),Z6738,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u96 Z1236 96),Z7184,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2361 48),(R Z7631 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3750⟩,⟨⟨(R Z510 u73 73),(R Z6866 u122 122),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1511 89),(R Z7317 u122 122),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7760 u122 122),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4749⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z6979 u70 70) u122 122),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1770,(R Z7408 u122 122),Z1770,Z1770⟩,⟨Z3078,(R Z7835 u123 123),Z3078,Z3078⟩,Z5070⟩,⟨⟨Z1072,Z7082,Z1072,Z1072⟩,⟨(R u104 Z2009 104),Z7531,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3412,(R (R Z6089 u70 70) u122 122)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6773,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1328 u25 25),Z7226,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7657 u122 122),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3823⟩,⟨⟨Z593,(R Z6888 u70 70),Z593,Z593⟩,⟨(R u96 Z1559 96),Z7337,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2807,Z7778,Z2807,Z2807⟩,Z4782⟩,⟨⟨(R Z933 u81 81),(R Z7009 u70 70),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1832,Z7446,Z1832,Z1832⟩,Z3147,Z5128⟩,⟨⟨Z1126,(R Z7104 u122 122),Z1126,Z1126⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z7555 u123 123),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3460,(R Z6343 u123 123)⟩⟩,⟨⟨⟨Z300,Z6809,Z300,Z300⟩,⟨(R Z1411 u123 123),(R Z7262 u122 122),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2645,(R Z7676 u123 123),Z2645,Z2645⟩,Z3866⟩,⟨⟨Z652,(R Z6925 u70 70),Z652,Z652⟩,⟨(R u96 Z1605 96),Z7364,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2840,Z7797,Z2840,Z2840⟩,Z4912⟩,⟨⟨Z1005,(R (R Z7029 u70 70) u123 123),Z1005,Z1005⟩,⟨Z1873,(R Z7472 u123 123),Z1873,Z1873⟩,Z3222,Z5422⟩,⟨⟨Z1167,Z7133,Z1167,Z1167⟩,⟨Z2159,Z7574,Z2159,Z2159⟩,Z3524,Z6581⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R Z6724 u70 70),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1198,(R Z7161 u123 123),Z1198,Z1198⟩,⟨Z2308,Z7614,Z2308,Z2308⟩,Z3658⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6852,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1489 u25 25),Z7297,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u113 Z2719 113),Z7742,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4164⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z6959 u70 70),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1712,(R Z7386 u123 123),Z1712,Z1712⟩,⟨(R u57 Z2952 57),(R Z7820 u122 122),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4936⟩,⟨⟨Z1038,(R Z7065 u122 122),Z1038,Z1038⟩,⟨Z1956,(R Z7498 u122 122),Z1956,Z1956⟩,Z3340,(R Z5955 u70 70)⟩⟩,⟨⟨⟨Z179,(R Z6746 u123 123),Z179,Z179⟩,⟨(R u96 Z1244 96),Z7196,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2411 48),Z7645,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3758⟩,⟨⟨(R Z535 u9 9),(R Z6871 u122 122),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1521 32),Z7322,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2777,(R (R Z7766 u122 122) u123 123),Z2777,Z2777⟩,Z4757⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6994 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,Z7414,Z1797,Z1797⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),(R Z7842 u123 123),(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,Z5085⟩,⟨⟨(R Z1090 u81 81),Z7087,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2016,Z7535,Z2016,Z2016⟩,Z3418,Z6149⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6777 u123 123),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u89 Z1339 89),Z7231,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u113 Z2554 113),Z7661,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3828⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6894 u70 70),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1573 32),Z7342,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2816,(R Z7785 u123 123),Z2816,Z2816⟩,Z4812⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7014 u70 70) u123 123),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u104 Z1845 104),Z7455,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z3154 u121 121),Z5161⟩,⟨⟨Z1139,Z7109,Z1139,Z1139⟩,⟨Z2110,(R Z7559 u123 123),Z2110,Z2110⟩,Z3493,Z6377⟩⟩,⟨⟨⟨Z334,(R Z6816 u123 123),Z334,Z334⟩,⟨(R u32 Z1426 32),(R Z7269 u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7681,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3875⟩,⟨⟨Z660,(R (R Z6929 u70 70) u122 122),Z660,Z660⟩,⟨(R u32 Z1630 32),(R Z7368 u123 123),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2864 u40 40),(R Z7801 u123 123),(R Z2864 u40 40),(R Z2864 u40 40)⟩,Z4917⟩,⟨⟨Z1017,(R (R Z7035 u70 70) u122 122),Z1017,Z1017⟩,⟨Z1900,Z7479,Z1900,Z1900⟩,Z3252,Z5477⟩,⟨⟨Z1178,Z7139,Z1178,Z1178⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7588,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3540,Z6615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6673,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,Z7144,Z1186,Z1186⟩,⟨Z2204,(R Z7595 u123 123),Z2204,Z2204⟩,Z3613⟩,⟨⟨(R Z351 u67 67),(R Z6826 u122 122),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1446 96),(R Z7276 u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2675,(R Z7686 u122 122),Z2675,Z2675⟩,Z3881⟩,⟨⟨(R Z669 u73 73),(R Z6941 u70 70),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1643 96),Z7373,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2870,(R Z7806 u123 123),Z2870,Z2870⟩,Z4922⟩,⟨⟨Z1023,Z7046,Z1023,Z1023⟩,⟨Z1920,(R Z7484 u123 123),Z1920,Z1920⟩,(R (R (R Z3262 u111 111) u123 123) u128 128),Z5550⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R Z6729 u70 70) u123 123),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1209 32),Z7169,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2338,Z7622,Z2338,Z2338⟩,Z3668⟩,⟨⟨Z501,Z6857,Z501,Z501⟩,⟨Z1500,(R Z7305 u123 123),Z1500,Z1500⟩,⟨Z2731,Z7749,Z2731,Z2731⟩,Z4733⟩,⟨⟨Z747,(R (R Z6968 u70 70) u122 122),Z747,Z747⟩,⟨Z1755,(R Z7392 u122 122),Z1755,Z1755⟩,⟨Z2965,(R Z7827 u122 122),Z2965,Z2965⟩,Z5062⟩,⟨⟨Z1044,Z7072,Z1044,Z1044⟩,⟨Z1990,Z7505,Z1990,Z1990⟩,Z3380,(R Z6045 u70 70)⟩⟩,⟨⟨⟨Z185,Z6765,Z185,Z185⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7217,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 (R Z2471 u40 40) 48),(R Z7650 u123 123),(R u48 (R Z2471 u40 40) 48),(R u48 (R Z2471 u40 40) 48)⟩,Z3799⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6879 u123 123),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),(R Z7329 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2784,Z7771,Z2784,Z2784⟩,Z4765⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7002 u70 70),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1815 u67 67),Z7425,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z3111 57),(R Z7848 u123 123),(R u57 Z3111 57),(R u57 Z3111 57)⟩,Z5093⟩,⟨⟨Z1101,(R Z7092 u122 122),Z1101,Z1101⟩,⟨(R u112 (R u104 Z2061 104) 112),Z7545,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3443,Z6205⟩⟩,⟨⟨⟨Z262,Z6793,Z262,Z262⟩,⟨Z1360,Z7250,Z1360,Z1360⟩,⟨(R u113 Z2604 113),Z7667,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3842⟩,⟨⟨Z628,(R Z6909 u70 70),Z628,Z628⟩,⟨(R u32 Z1582 32),Z7357,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2831,Z7790,Z2831,Z2831⟩,Z4904⟩,⟨⟨(R Z984 u81 81),(R (R Z7020 u70 70) u123 123),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1854,Z7460,Z1854,Z1854⟩,Z3181,Z5212⟩,⟨⟨(R Z1147 u70 70),Z7114,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2144,(R Z7565 u122 122),Z2144,Z2144⟩,Z3501,Z6473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6715 u70 70),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1190,Z7152,Z1190,Z1190⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z7601,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3617⟩,⟨⟨(R Z378 u40 40),Z6842,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u96 Z1456 96),Z7286,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2679,Z7735,Z2679,Z2679⟩,Z3984⟩,⟨⟨Z679,(R Z6947 u70 70),Z679,Z679⟩,⟨(R u96 Z1649 96),Z7377,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7812 u122 122),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z4927⟩,⟨⟨Z1028,Z7056,Z1028,Z1028⟩,⟨Z1930,Z7489,Z1930,Z1930⟩,(R u48 (R u32 Z3284 32) 48),Z5569⟩⟩,⟨⟨⟨(R u3 Z113 3),Z6734,(R u3 Z113 3),(R u3 Z113 3)⟩,⟨(R u96 Z1229 96),Z7175,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7627 u122 122),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3712⟩,⟨⟨(R Z506 u73 73),Z6863,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1507,Z7313,Z1507,Z1507⟩,⟨Z2754,Z7753,Z2754,Z2754⟩,Z4740⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6975 u70 70),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1762,(R Z7396 u122 122),Z1762,Z1762⟩,⟨Z3005,(R Z7831 u122 122),Z3005,Z3005⟩,Z5066⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7078,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u104 Z2004 104),Z7527,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3395,(R Z6077 u70 70)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6770,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1307,Z7223,Z1307,Z1307⟩,⟨(R u113 Z2511 113),Z7654,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3816⟩,⟨⟨Z565,(R Z6885 u70 70),Z565,Z565⟩,⟨(R u96 Z1556 96),Z7334,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2795,Z7775,Z2795,Z2795⟩,Z4771⟩,⟨⟨(R Z930 u81 81),(R (R Z7006 u70 70) u122 122),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1821,(R Z7431 u122 122),Z1821,Z1821⟩,⟨Z3134,(R (R Z7852 u122 122) u123 123),Z3134,Z3134⟩,Z5101⟩,⟨⟨Z1117,Z7097,Z1117,Z1117⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z7550 u123 123),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3449,Z6273⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z6804 u123 123),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 Z1398 89),Z7259,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u113 Z2617 113),(R Z7671 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3860⟩,⟨⟨Z646,(R Z6922 u70 70),Z646,Z646⟩,⟨(R u96 Z1602 96),Z7361,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2837,(R (R Z7794 u122 122) u123 123),Z2837,Z2837⟩,Z4908⟩,⟨⟨Z989,(R (R Z7024 u70 70) u122 122),Z989,Z989⟩,⟨(R u104 Z1863 104),Z7469,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R (R Z3207 u110 110) u122 122) u128 128),Z5224⟩,⟨⟨Z1161,Z7128,Z1161,Z1161⟩,⟨Z2151,Z7570,Z2151,Z2151⟩,Z3517,(R Z6557 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6721 u70 70),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,(R Z7156 u123 123),Z1195,Z1195⟩,⟨(R u48 Z2253 48),(R Z7609 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3641⟩,⟨⟨Z459,Z6848,Z459,Z459⟩,⟨Z1474,(R Z7291 u122 122),Z1474,Z1474⟩,⟨(R u113 Z2713 113),(R Z7739 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4068⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z6954 u70 70),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7381 u123 123),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7817 u123 123),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z4933⟩,⟨⟨Z1034,Z7061,Z1034,Z1034⟩,⟨Z1943,Z7494,Z1943,Z1943⟩,Z3335,Z5798⟩⟩,⟨⟨⟨Z159,Z6739,Z159,Z159⟩,⟨(R u96 Z1238 96),(R Z7186 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2364 48),(R Z7632 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3755⟩,⟨⟨Z512,(R Z6867 u123 123),Z512,Z512⟩,⟨Z1512,(R Z7318 u123 123),Z1512,Z1512⟩,⟨Z2772,Z7762,Z2772,Z2772⟩,Z4751⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6980 u70 70) u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1772 3),(R Z7409 u123 123),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z7836,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,Z5071⟩,⟨⟨Z1076,Z7083,Z1076,Z1076⟩,⟨(R u104 Z2010 104),Z7532,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3413,Z6113⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1335 89),Z7228,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u113 Z2549 113),(R Z7658 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3824⟩,⟨⟨Z594,(R Z6889 u70 70),Z594,Z594⟩,⟨(R u96 Z1560 96),Z7338,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7779 u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4802⟩,⟨⟨(R Z934 u81 81),(R Z7010 u70 70),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1834,(R Z7450 u122 122),Z1834,Z1834⟩,Z3151,Z5154⟩,⟨⟨Z1128,(R Z7105 u123 123),Z1128,Z1128⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7556,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3488,Z6349⟩⟩,⟨⟨⟨(R u3 Z306 3),Z6810,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u32 Z1414 32),(R Z7263 u123 123),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2646,Z7678,Z2646,Z2646⟩,Z3868⟩,⟨⟨Z653,(R Z6926 u70 70),Z653,Z653⟩,⟨(R u96 Z1606 96),Z7365,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2841,Z7798,Z2841,Z2841⟩,Z4913⟩,⟨⟨Z1014,(R (R Z7031 u70 70) u122 122),Z1014,Z1014⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7476 u122 122),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3225,Z5426⟩,⟨⟨Z1173,(R Z7134 u122 122),Z1173,Z1173⟩,⟨Z2162,(R Z7575 u122 122),Z2162,Z2162⟩,Z3525,Z6597⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z6725 u70 70),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1199,Z7162,Z1199,Z1199⟩,⟨Z2313,(R Z7615 u122 122),Z2313,Z2313⟩,Z3661⟩,⟨⟨Z497,(R Z6853 u122 122),Z497,Z497⟩,⟨Z1490,Z7298,Z1490,Z1490⟩,⟨(R u113 Z2720 113),Z7744,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4216⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R Z6961 u70 70),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1723,Z7387,Z1723,Z1723⟩,⟨(R u57 Z2953 57),(R Z7821 u123 123),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z5057⟩,⟨⟨Z1039,(R Z7066 u123 123),Z1039,Z1039⟩,⟨(R u104 Z1962 104),(R Z7499 u123 123),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3372,Z5993⟩⟩,⟨⟨⟨Z180,Z6747,Z180,Z180⟩,⟨(R u96 Z1245 96),Z7198,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2427,Z7646,Z2427,Z2427⟩,Z3759⟩,⟨⟨Z544,(R Z6872 u123 123),Z544,Z544⟩,⟨(R u32 Z1522 32),Z7323,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2778,(R Z7767 u122 122),Z2778,Z2778⟩,Z4758⟩,⟨⟨Z883,(R Z6995 u70 70),Z883,Z883⟩,⟨Z1799,Z7416,Z1799,Z1799⟩,⟨Z3105,(R Z7843 u122 122),Z3105,Z3105⟩,Z5087⟩,⟨⟨(R Z1091 u81 81),Z7088,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2019,(R Z7536 u122 122),Z2019,Z2019⟩,Z3420,Z6153⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6778,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1341 89),(R Z7235 u122 122),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u113 Z2555 113),Z7662,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3829⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z6896 u70 70),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u32 Z1574 32),Z7353,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2817,Z7786,Z2817,Z2817⟩,Z4850⟩,⟨⟨Z967,(R Z7016 u70 70),Z967,Z967⟩,⟨Z1847,Z7456,Z1847,Z1847⟩,(R Z3156 u121 121),Z5164⟩,⟨⟨(R Z1142 u70 70),Z7110,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7561 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3495,Z6381⟩⟩,⟨⟨⟨Z335,Z6820,Z335,Z335⟩,⟨(R u32 Z1432 32),Z7272,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7682 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3876⟩,⟨⟨Z664,(R (R Z6930 u70 70) u123 123),Z664,Z664⟩,⟨(R u32 Z1634 32),Z7369,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2865 u40 40),Z7802,(R Z2865 u40 40),(R Z2865 u40 40)⟩,Z4918⟩,⟨⟨Z1018,(R (R Z7036 u70 70) u123 123),Z1018,Z1018⟩,⟨Z1901,(R Z7480 u122 122),Z1901,Z1901⟩,(R (R (R Z3258 u111 111) u123 123) u128 128),Z5479⟩,⟨⟨Z1180,Z7140,Z1180,Z1180⟩,⟨(R (R Z2187 u110 110) u122 122),Z7589,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3568,(R Z6617 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6685,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,(R Z7149 u122 122),Z1187,Z1187⟩,⟨Z2205,Z7596,Z2205,Z2205⟩,Z3614⟩,⟨⟨(R Z352 u67 67),(R Z6827 u123 123),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1450 96),(R Z7280 u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2676,(R Z7687 u123 123),Z2676,Z2676⟩,Z3884⟩,⟨⟨(R Z670 u73 73),(R (R Z6943 u70 70) u122 122),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1644 96),(R Z7374 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u104 Z2878 104),Z7808,(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z4923⟩,⟨⟨Z1024,(R Z7050 u122 122),Z1024,Z1024⟩,⟨Z1922,(R (R Z7486 u122 122) u123 123),Z1922,Z1922⟩,(R u48 (R u32 Z3274 32) 48),Z5563⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z6730 u70 70),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1210 32),(R (R Z7170 u122 122) u123 123),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2339,(R Z7624 u122 122),Z2339,Z2339⟩,Z3670⟩,⟨⟨Z502,Z6859,Z502,Z502⟩,⟨(R u89 Z1503 89),Z7307,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2734,Z7750,Z2734,Z2734⟩,Z4734⟩,⟨⟨Z749,(R (R Z6969 u70 70) u123 123),Z749,Z749⟩,⟨Z1759,(R Z7393 u123 123),Z1759,Z1759⟩,⟨(R Z2972 u50 50),(R Z7828 u123 123),(R Z2972 u50 50),(R Z2972 u50 50)⟩,Z5063⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z7073,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1993,(R Z7509 u122 122),Z1993,Z1993⟩,Z3392,(R Z6053 u70 70)⟩⟩,⟨⟨⟨Z186,Z6766,Z186,Z186⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z7218,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u113 Z2506 113),Z7651,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3810⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z6881 u122 122) u123 123),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),(R Z7330 u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2785,Z7772,Z2785,Z2785⟩,Z4767⟩,⟨⟨Z920,(R Z7003 u70 70),Z920,Z920⟩,⟨(R Z1817 u67 67),Z7427,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z3112 57),(R (R Z7849 u122 122) u123 123),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z5095⟩,⟨⟨Z1102,(R Z7093 u123 123),Z1102,Z1102⟩,⟨(R u112 (R u104 Z2064 104) 112),Z7547,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3445,(R Z6221 u122 122)⟩⟩,⟨⟨⟨Z263,Z6797,Z263,Z263⟩,⟨(R u89 Z1388 89),Z7252,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u113 Z2605 113),Z7668,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3854⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6910 u70 70),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z7358,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2834,(R Z7791 u122 122),Z2834,Z2834⟩,Z4905⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7021 u70 70),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u104 Z1856 104),(R Z7465 u122 122),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3184,Z5213⟩,⟨⟨Z1148,(R Z7115 u122 122),Z1148,Z1148⟩,⟨Z2145,(R Z7566 u123 123),Z2145,Z2145⟩,Z3510,(R Z6481 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6717 u70 70),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1191,Z7153,Z1191,Z1191⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z7602 u122 122),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3632⟩,⟨⟨Z385,Z6843,Z385,Z385⟩,⟨(R u96 Z1457 96),(R Z7287 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2680,Z7736,Z2680,Z2680⟩,Z4052⟩,⟨⟨Z680,(R Z6950 u70 70),Z680,Z680⟩,⟨(R u96 Z1652 96),Z7378,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7813 u123 123),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z4928⟩,⟨⟨Z1029,Z7058,Z1029,Z1029⟩,⟨Z1931,Z7491,Z1931,Z1931⟩,Z3322,Z5764⟩⟩,⟨⟨⟨Z141,Z6735,Z141,Z141⟩,⟨(R u96 Z1232 96),Z7176,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7628 u123 123),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3715⟩,⟨⟨(R Z507 u73 73),Z6864,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1509 89),Z7314,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7754,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4742⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6976 u70 70),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1763,(R Z7397 u123 123),Z1763,Z1763⟩,⟨(R Z3024 u51 51),(R Z7832 u123 123),(R Z3024 u51 51),(R Z3024 u51 51)⟩,Z5067⟩,⟨⟨Z1070,(R Z7079 u122 122),Z1070,Z1070⟩,⟨(R u104 Z2006 104),(R Z7528 u122 122),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3397,(R Z6081 u70 70)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6771,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1325,(R Z7224 u122 122),Z1325,Z1325⟩,⟨(R u113 Z2513 113),Z7655,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3817⟩,⟨⟨Z567,(R Z6886 u70 70),Z567,Z567⟩,⟨(R u96 Z1557 96),Z7335,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2796,Z7776,Z2796,Z2796⟩,Z4775⟩,⟨⟨(R Z931 u81 81),(R (R Z7007 u70 70) u123 123),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1822,(R Z7432 u123 123),Z1822,Z1822⟩,Z3135,Z5106⟩,⟨⟨Z1122,Z7099,Z1122,Z1122⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7551,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3451,Z6301⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6806,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1400 89),Z7260,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2626 u123 123),Z7673,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3861⟩,⟨⟨Z647,(R Z6923 u70 70),Z647,Z647⟩,⟨(R u96 Z1603 96),Z7362,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2838,(R Z7795 u122 122),Z2838,Z2838⟩,Z4910⟩,⟨⟨Z992,(R (R Z7025 u70 70) u123 123),Z992,Z992⟩,⟨(R Z1868 u108 108),Z7470,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z3208 u110 110) u128 128),Z5234⟩,⟨⟨Z1163,Z7130,Z1163,Z1163⟩,⟨Z2153,Z7571,Z2153,Z2153⟩,Z3519,Z6569⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),(R Z6722 u70 70),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1196,Z7157,Z1196,Z1196⟩,⟨(R u48 Z2261 48),(R Z7610 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3653⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6849,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1480,(R Z7292 u123 123),Z1480,Z1480⟩,⟨(R u113 Z2714 113),Z7740,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4080⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R (R Z6956 u70 70) u122 122),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7384,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7818,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4934⟩,⟨⟨Z1036,Z7063,Z1036,Z1036⟩,⟨(R u104 Z1951 104),Z7495,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3337,Z5800⟩⟩,⟨⟨⟨Z160,Z6744,Z160,Z160⟩,⟨(R u96 Z1241 96),Z7187,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2403 48),Z7643,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3756⟩,⟨⟨Z518,Z6868,Z518,Z518⟩,⟨Z1516,Z7319,Z1516,Z1516⟩,⟨Z2775,(R Z7763 u122 122),Z2775,Z2775⟩,Z4753⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6981 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1774 3),Z7411,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R Z7840 u122 122) u123 123),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,Z5072⟩,⟨⟨Z1082,Z7085,Z1082,Z1082⟩,⟨(R u104 Z2013 104),Z7533,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3415,Z6121⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6775,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1336 89),Z7229,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u113 Z2551 113),Z7659,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3825⟩,⟨⟨Z605,(R Z6891 u70 70),Z605,Z605⟩,⟨(R u96 Z1561 96),(R Z7340 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7780 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4803⟩,⟨⟨Z936,(R Z7012 u70 70),Z936,Z936⟩,⟨(R Z1843 u40 40),(R Z7451 u123 123),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R Z3152 u121 121),Z5158⟩,⟨⟨Z1130,Z7106,Z1130,Z1130⟩,⟨Z2083,Z7557,Z2083,Z2083⟩,Z3489,Z6361⟩⟩,⟨⟨⟨(R u3 Z318 3),Z6813,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1419 32),Z7265,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2647,(R Z7679 u122 122),Z2647,Z2647⟩,Z3873⟩,⟨⟨Z658,(R Z6927 u70 70),Z658,Z658⟩,⟨(R u96 Z1607 96),Z7366,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2844,Z7799,Z2844,Z2844⟩,Z4915⟩,⟨⟨Z1015,(R (R Z7032 u70 70) u123 123),Z1015,Z1015⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7477 u123 123),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3235,Z5455⟩,⟨⟨Z1175,(R Z7135 u123 123),Z1175,Z1175⟩,⟨Z2171,(R Z7576 u123 123),Z2171,Z2171⟩,Z3530,Z6609⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z6726 u70 70),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1200,(R Z7164 u122 122),Z1200,Z1200⟩,⟨Z2315,(R Z7616 u123 123),Z2315,Z2315⟩,Z3663⟩,⟨⟨Z498,(R Z6854 u123 123),Z498,Z498⟩,⟨(R u89 Z1497 89),Z7300,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u113 Z2724 113),(R Z7745 u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4220⟩,⟨⟨Z735,(R Z6964 u70 70),Z735,Z735⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7389 u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u57 Z2956 57),Z7822,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z5058⟩,⟨⟨Z1040,Z7067,Z1040,Z1040⟩,⟨(R (R Z1975 u70 70) u110 110),Z7500,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,Z3375,Z5995⟩⟩,⟨⟨⟨Z181,Z6751,Z181,Z181⟩,⟨(R u96 Z1247 96),(R Z7200 u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2460 48),Z7647,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3761⟩,⟨⟨Z545,Z6873,Z545,Z545⟩,⟨(R u32 Z1523 32),Z7324,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2781,(R Z7768 u123 123),Z2781,Z2781⟩,Z4759⟩,⟨⟨Z894,(R Z6996 u70 70),Z894,Z894⟩,⟨Z1808,Z7418,Z1808,Z1808⟩,⟨(R u57 Z3106 57),(R Z7844 u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z5088⟩,⟨⟨(R Z1093 u81 81),Z7089,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2022,(R Z7537 u123 123),Z2022,Z2022⟩,Z3424,Z6185⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6784,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,(R Z7236 u123 123),Z1347,Z1347⟩,⟨(R u113 Z2558 113),Z7663,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩,⟨⟨Z618,(R (R Z6898 u70 70) u122 122),Z618,Z618⟩,⟨(R u32 Z1575 32),Z7354,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2818,Z7787,Z2818,Z2818⟩,Z4869⟩,⟨⟨Z971,(R Z7017 u70 70),Z971,Z971⟩,⟨Z1848,Z7457,Z1848,Z1848⟩,(R Z3157 u121 121),Z5193⟩,⟨⟨(R Z1144 u70 70),Z7111,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7562 u123 123),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3496,Z6453⟩⟩,⟨⟨⟨(R Z347 u67 67),Z6822,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1440 96),Z7273,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2666,(R Z7683 u123 123),Z2666,Z2666⟩,Z3877⟩,⟨⟨(R Z665 u73 73),(R Z6931 u70 70),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1637 32),Z7370,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2866 u40 40),Z7803,(R Z2866 u40 40),(R Z2866 u40 40)⟩,Z4919⟩,⟨⟨Z1019,Z7038,Z1019,Z1019⟩,⟨Z1906,(R Z7481 u123 123),Z1906,Z1906⟩,(R (R Z3259 u123 123) u128 128),Z5480⟩,⟨⟨Z1181,Z7141,Z1181,Z1181⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7590,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3589,(R Z6641 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z6697,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1188,(R Z7150 u123 123),Z1188,Z1188⟩,⟨Z2209,Z7598,Z2209,Z2209⟩,Z3615⟩,⟨⟨Z353,Z6839,Z353,Z353⟩,⟨(R u96 Z1451 96),(R Z7284 u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2677,Z7733,Z2677,Z2677⟩,Z3976⟩,⟨⟨Z671,(R (R Z6944 u70 70) u123 123),Z671,Z671⟩,⟨(R u96 Z1645 96),(R Z7375 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u104 Z2882 104),(R Z7809 u122 122),(R u104 Z2882 104),(R u104 Z2882 104)⟩,Z4924⟩,⟨⟨Z1025,Z7054,Z1025,Z1025⟩,⟨Z1923,(R Z7487 u122 122),Z1923,Z1923⟩,(R u48 (R u32 Z3280 32) 48),Z5564⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z6732,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1219 32),(R Z7171 u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2340,(R Z7625 u123 123),Z2340,Z2340⟩,Z3708⟩,⟨⟨Z503,(R Z6860 u122 122),Z503,Z503⟩,⟨(R u89 Z1504 89),Z7310,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2749,(R Z7751 u122 122),Z2749,Z2749⟩,Z4736⟩,⟨⟨Z761,(R Z6970 u70 70),Z761,Z761⟩,⟨Z1760,Z7394,Z1760,Z1760⟩,⟨(R u57 Z3000 57),Z7829,(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z5064⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7075,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1994,(R Z7510 u123 123),Z1994,Z1994⟩,Z3393,(R Z6061 u70 70)⟩⟩,⟨⟨⟨Z187,Z6767,Z187,Z187⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z7220,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u113 Z2507 113),Z7652,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3811⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6882 u122 122),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z7331,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2786,(R Z7773 u122 122),Z2786,Z2786⟩,Z4768⟩,⟨⟨Z923,(R Z7004 u70 70),Z923,Z923⟩,⟨Z1818,Z7429,Z1818,Z1818⟩,⟨Z3115,(R Z7850 u122 122),Z3115,Z3115⟩,Z5096⟩,⟨⟨Z1105,Z7094,Z1105,Z1105⟩,⟨(R u112 (R u104 Z2065 104) 112),Z7548,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3446,Z6237⟩⟩,⟨⟨⟨Z267,Z6798,Z267,Z267⟩,⟨(R u89 Z1389 89),Z7257,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u113 Z2613 113),Z7669,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3857⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z6914 u70 70) u122 122),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),(R Z7359 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2835,(R Z7792 u123 123),Z2835,Z2835⟩,Z4906⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z7022 u70 70),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u104 Z1857 104),(R Z7466 u123 123),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3193,Z5215⟩,⟨⟨Z1159,(R Z7116 u123 123),Z1159,Z1159⟩,⟨Z2146,Z7568,Z2146,Z2146⟩,Z3512,Z6489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z6718 u70 70),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z7154,Z1193,Z1193⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z7603 u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3635⟩,⟨⟨(R u104 Z386 104),(R Z6845 u122 122),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u96 Z1458 96),(R Z7288 u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2708 113),Z7737,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4056⟩,⟨⟨Z694,(R Z6952 u70 70),Z694,Z694⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7379,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z7815 u122 122) u123 123),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z4929⟩,⟨⟨Z1030,Z7059,Z1030,Z1030⟩,⟨Z1934,Z7492,Z1934,Z1934⟩,Z3328,Z5767⟩⟩,⟨⟨⟨(R u3 Z146 3),Z6736,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1235 96),Z7179,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2360 48),(R (R Z7630 u122 122) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3733⟩,⟨⟨(R Z509 u73 73),Z6865,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1510 89),Z7315,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7756 u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4746⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6978 u70 70),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1765,Z7404,Z1765,Z1765⟩,⟨Z3054,(R Z7834 u122 122),Z3054,Z3054⟩,Z5069⟩,⟨⟨Z1071,(R Z7080 u123 123),Z1071,Z1071⟩,⟨(R u104 Z2007 104),(R Z7529 u123 123),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3399,(R Z6085 u70 70)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6772,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1327,(R Z7225 u123 123),Z1327,Z1327⟩,⟨(R u113 Z2516 113),Z7656,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3820⟩,⟨⟨Z590,(R Z6887 u70 70),Z590,Z590⟩,⟨(R u96 Z1558 96),Z7336,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2797,Z7777,Z2797,Z2797⟩,Z4777⟩,⟨⟨(R Z932 u81 81),(R Z7008 u70 70),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1828,Z7444,Z1828,Z1828⟩,Z3141,Z5108⟩,⟨⟨Z1125,Z7100,Z1125,Z1125⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z7554 u122 122),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3456,(R Z6341 u123 123)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6808,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1403,Z7261,Z1403,Z1403⟩,⟨Z2628,(R Z7675 u122 122),Z2628,Z2628⟩,Z3863⟩,⟨⟨Z648,(R Z6924 u70 70),Z648,Z648⟩,⟨(R u96 Z1604 96),Z7363,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2839,(R Z7796 u123 123),Z2839,Z2839⟩,Z4911⟩,⟨⟨Z993,(R (R Z7028 u70 70) u122 122),Z993,Z993⟩,⟨Z1871,(R Z7471 u122 122),Z1871,Z1871⟩,(R (R (R Z3210 u110 110) u122 122) u128 128),Z5267⟩,⟨⟨Z1164,Z7131,Z1164,Z1164⟩,⟨Z2156,Z7573,Z2156,Z2156⟩,Z3521,Z6577⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z6723 u70 70),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1197,(R Z7160 u122 122),Z1197,Z1197⟩,⟨Z2295,Z7611,Z2295,Z2295⟩,Z3654⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6851,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1486,Z7295,Z1486,Z1486⟩,⟨(R u113 Z2718 113),Z7741,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4124⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z6957 u70 70) u123 123),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7385 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u57 Z2947 57),Z7819,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4935⟩,⟨⟨Z1037,Z7064,Z1037,Z1037⟩,⟨(R u104 Z1953 104),Z7496,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3339,(R Z5953 u70 70)⟩⟩,⟨⟨⟨Z178,(R Z6745 u122 122),Z178,Z178⟩,⟨(R u96 Z1242 96),Z7193,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2408 48),Z7644,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3757⟩,⟨⟨Z519,Z6869,Z519,Z519⟩,⟨(R u32 Z1520 32),Z7320,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2776,(R Z7764 u123 123),Z2776,Z2776⟩,Z4754⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6992 u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z7413,Z1796,Z1796⟩,⟨(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R Z7841 u122 122),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,Z5082⟩,⟨⟨(R Z1089 u81 81),Z7086,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2015,Z7534,Z2015,Z2015⟩,Z3417,Z6133⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6776 u122 122),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1338 89),Z7230,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u113 Z2552 113),Z7660,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3826⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z6892 u70 70),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1570,(R Z7341 u123 123),Z1570,Z1570⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7784 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4806⟩,⟨⟨(R u3 Z942 3),(R (R Z7013 u70 70) u122 122),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R Z1844 u40 40),Z7454,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R Z3153 u121 121),Z5159⟩,⟨⟨Z1134,Z7108,Z1134,Z1134⟩,⟨(R u57 Z2089 57),(R Z7558 u122 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3491,Z6365⟩⟩,⟨⟨⟨Z328,(R Z6815 u122 122),Z328,Z328⟩,⟨(R u32 Z1424 32),Z7268,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2648,(R Z7680 u123 123),Z2648,Z2648⟩,Z3874⟩,⟨⟨Z659,(R Z6928 u70 70),Z659,Z659⟩,⟨(R u96 Z1608 96),(R Z7367 u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2861 u40 40),(R Z7800 u122 122),(R Z2861 u40 40),(R Z2861 u40 40)⟩,Z4916⟩,⟨⟨Z1016,(R (R (R Z7034 u70 70) u122 122) u123 123),Z1016,Z1016⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7478,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3236,Z5474⟩,⟨⟨Z1177,Z7138,Z1177,Z1177⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7577,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3536,Z6613⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z6727 u70 70),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1201,(R Z7165 u123 123),Z1201,Z1201⟩,⟨Z2318,(R Z7620 u122 122),Z2318,Z2318⟩,Z3665⟩,⟨⟨Z499,Z6855,Z499,Z499⟩,⟨(R u89 Z1498 89),Z7302,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u113 Z2725 113),Z7747,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4228⟩,⟨⟨Z739,(R Z6966 u70 70),Z739,Z739⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7390 u123 123),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2958,(R Z7824 u122 122),Z2958,Z2958⟩,Z5059⟩,⟨⟨Z1041,Z7069,Z1041,Z1041⟩,⟨Z1977,Z7502,Z1977,Z1977⟩,Z3376,(R Z6029 u70 70)⟩⟩,⟨⟨⟨Z182,Z6755,Z182,Z182⟩,⟨Z1250,Z7202,Z1250,Z1250⟩,⟨(R u48 Z2464 48),Z7648,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3763⟩,⟨⟨Z548,(R Z6875 u122 122),Z548,Z548⟩,⟨(R u32 Z1532 32),Z7325,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2782,Z7769,Z2782,Z2782⟩,Z4761⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6997 u70 70),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1813 u67 67),(R Z7420 u122 122),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z3108,(R (R Z7846 u122 122) u123 123),Z3108,Z3108⟩,Z5091⟩,⟨⟨(R Z1094 u81 81),Z7090,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z2029 u111 111),(R Z7543 u122 122),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3434,Z6193⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z6790 u122 122),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1350,Z7248,Z1350,Z1350⟩,⟨(R Z2574 u122 122),(R Z7664 u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3831⟩,⟨⟨Z621,(R (R Z6899 u70 70) u123 123),Z621,Z621⟩,⟨(R u32 Z1576 32),Z7355,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2822,(R Z7788 u122 122),Z2822,Z2822⟩,Z4870⟩,⟨⟨Z980,(R Z7018 u70 70),Z980,Z980⟩,⟨(R u104 Z1850 104),(R Z7458 u122 122),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3158,Z5208⟩,⟨⟨(R Z1145 u70 70),Z7112,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7563,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3498,Z6461⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6823,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1444 96),Z7274,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2667,Z7684,Z2667,Z2667⟩,Z3878⟩,⟨⟨(R Z666 u73 73),(R Z6937 u70 70),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1639 32),Z7371,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2867,Z7804,Z2867,Z2867⟩,Z4920⟩,⟨⟨Z1021,Z7040,Z1021,Z1021⟩,⟨Z1918,Z7482,Z1918,Z1918⟩,(R (R (R Z3260 u111 111) u123 123) u128 128),Z5543⟩,⟨⟨Z1184,(R Z7142 u122 122),Z1184,Z1184⟩,⟨Z2189,Z7592,Z2189,Z2189⟩,Z3594,Z6653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24129 ok24129)
