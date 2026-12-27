import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s34428 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3359035) (lf 1071947978161602598) (lf 1138821)) (node (lf 8191210140627843104910) (lf 6862972508620426952734) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5839069255) (lf 725156514947497992) (lf 5839069255) (lf 5839069255)) (node (lf 1777825) (lf 1157562556744679498) (lf 1777825) (lf 1777825))) (node (node (lf 86321394720901) (lf 3441009) (lf 1126007667169984562) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 8855274917277769089064) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 1157515273717448718) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144046262788145326) (lf 891787500795248648) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1220629) (lf 9297996761853464100880) (lf 1220629) (lf 1220629)) (node (lf 103366442524836) (lf 9371846805035894243374) (lf 103366442524836) (lf 103366442524836)) (node (lf 14698602643) (lf 1157562553255018518) (lf 14698602643) (lf 14698602643)) (node (lf 8523833403) (lf 747675606824828942) (lf 8523833403) (lf 8523833403))) (node (node (lf 50029859676187) (lf 7895918118056491204636) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 8043735281518988918842) (lf 12685058221) (lf 12685058221)) (node (lf 16846119115) (lf 108862456250410) (lf 16846119115) (lf 16846119115)) (node (lf 3178765) (lf 82471157055510) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319497) (lf 3408201) (lf 891803993469665318) (lf 319497)) (node (lf 95119098552453) (lf 9371765731446508404766) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614661) (lf 1157532865501102088) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 1157562559026380908) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080514063) (lf 3219847) (lf 1071986461069115442) (lf 2080514063)) (node (lf 25841409253391) (lf 9372026945722454507560) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 1157554856136638478) (lf 43435743043599) (lf 43435743043599)) (node (lf 1007735) (lf 9076473701182937939980) (lf 1007735) (lf 1007735))) (node (node (lf 99516071190661) (lf 7526974227183351070744) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 9150666020136072118318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803989) (lf 1157554856941944858) (lf 14832803989) (lf 14832803989)) (node (lf 68727732019261) (lf 9076689875064563744782) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120407194820747) (lf 9297933718055750565916) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325087) (lf 9371864833728054919240) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 111061479538738) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 9224263832052555104278) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110510650499205) (lf 3391829) (lf 111055640870954) (lf 110510650499205)) (node (lf 22542605918217) (lf 9371864810638310735902) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 1157503178955145228) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 9076428662987640897544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 7600743184681767469072) (lf 9076861041537218084932) (lf 783713206245908618)) (node (lf 3288719377) (lf 9297996777246626889772) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 141297176690708) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826975031351) (lf 909804095509250060) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838725143) (lf 7600842268271616311320) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 8855274924974350483510) (lf 12416524441) (lf 12416524441)) (node (lf 16577650887) (lf 1157536165915082788) (lf 16577650887) (lf 16577650887)) (node (lf 69826975227967) (lf 882786895388885012) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85837127537679366701088780) (lf 7379535384781250838556) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 9298140910026889052236) (lf 1564861) (lf 1564861)) (node (lf 105785658223678075989245982) (lf 1157536168062566468) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408159) (lf 882790193923768346) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624270987) (lf 3473761) (lf 1126010965704917034) (lf 13624270987)) (node (lf 128104447385737) (lf 6862972514117985091624) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132458688581) (lf 1157552656979132428) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826572574799) (lf 9076545756577952743432) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072136) (lf 7527046280379342618640) (lf 9076843030437243453514) (lf 82209907429036952849072136)) (node (lf 16174686377) (lf 6863008546213539004462) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 882794047717539862) (lf 7583965257) (lf 7583965257)) (node (lf 66528306077753) (lf 1107962482066882572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 9371846792941266337816) (lf 1253401) (lf 1253401)) (node (lf 137451705696443) (lf 9372026953419035902006) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 909818394999078950) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 6125012669280108625942) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870927) (lf 8043744272225569259548) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 9372081013107238862932) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 1071965573770756166) (lf 729169) (lf 729169)) (node (lf 3522857) (lf 1044925280483164196) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 9463472261) (lf 3408193) (lf 891803990382493734) (lf 9463472261)) (node (lf 270365) (lf 7895990176750040891422) (lf 270365) (lf 270365)) (node (lf 14430052551) (lf 725160912994074632) (lf 14430052551) (lf 14430052551)) (node (lf 1958121) (lf 127554154299496) (lf 1958121) (lf 1958121))) (node (node (lf 112711552868493) (lf 3539313) (lf 1071965570347876402) (lf 112711552868493)) (node (lf 130304812884133) (lf 7600959370658021179432) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 141296773971982) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991999184944) (lf 909801899304763400) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 46732801187861) (lf 7896107262643771342864) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161715) (lf 7896134300734210031662) (lf 65425170161715) (lf 65425170161715)) (node (lf 14631485586) (lf 88521021145114) (lf 14631485586) (lf 14631485586)) (node (lf 140204578660539) (lf 891790796242894862) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1270064576834273307) (lf 9297870667660967264284) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091053) (lf 9298140900131284402234) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 127554154201130) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 909809593067388950) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581647) (lf 3539273) (lf 9076707902657212792870) (lf 581647)) (node (lf 98967322140804) (lf 7822257243650597011486) (lf 98967322140804) (lf 98967322140804)) (node (lf 114912455614601) (lf 1044923633363648520) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551554600) (lf 1157560360137310318) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863553039) (lf 3441021) (lf 130849669234738) (lf 43433863553039)) (node (lf 61026049777679) (lf 6862972516317008347180) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104501263) (lf 141296774578190) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121131061) (lf 747674506776330252) (lf 8121131061) (lf 8121131061))) (node (node (lf 6641530511650192507012) (lf 7379409281792660979736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 9372080992216517935150) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907527) (lf 141297579884570) (lf 65427317907527) (lf 65427317907527)) (node (lf 114852675792889672121417788) (lf 8781695092272004923406) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618172539944263826) (lf 7379481341585722294300) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325175) (lf 9371873840927309676616) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 129753177489458) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 9076843001849941131286) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3424599) (lf 137447141163050) (lf 110511187435657)) (node (lf 89464347790445215167578120) (lf 9150512888952648220702) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 181424653697099) (lf 1157507577001721868) (lf 181424653697099) (lf 181424653697099)) (node (lf 1639371844329504812) (lf 7305550239107557474312) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 927837191354310794) (lf 7600761199080276983824) (lf 9224480030123436720196) (lf 927837191354310794)) (node (lf 7583703085) (lf 7600977387255553949740) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 1157552657516003348) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672183) (lf 76973598982156) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118207768879251) (lf 7379517368183718068248) (lf 118207768879251) (lf 118207768879251)) (node (lf 67624059232283) (lf 8855337975369133785142) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061472918) (lf 1071946882073083940) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138711704186097745982) (lf 81371645493268) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86322065875085) (lf 7896044218846057807900) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105535) (lf 9372081008709192351820) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 1157555959272161348) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 84670180376602) (lf 3178789) (lf 3178789)))) (node (node (node (lf 24740957921293) (lf 3211625) (lf 1108016358136594474) (lf 24740957921293)) (node (lf 8560118009301034107016) (lf 9150368779262130241576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 88520082227212) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740367253582) (lf 74774575661064) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 114908697059465) (lf 6715398548333900709904) (lf 9076861061328427384936) (lf 114908697059465)) (node (lf 1378133375436881971) (lf 9150404811357684154414) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448521) (lf 1157536164975558678) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955257345633878072) (lf 5682272792713718054926) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210772) (lf 9372026936926361485336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 8043681238323460374586) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 1157554857747251238) (lf 67626206978075) (lf 67626206978075)) (node (lf 3187075) (lf 9076491721079005593622) (lf 3187075) (lf 3187075))) (node (node (lf 52228882882575) (lf 9371927859933582409756) (lf 52228882882575) (lf 52228882882575)) (node (lf 178125984563269) (lf 9372081016405773746266) (lf 178125984563269) (lf 178125984563269)) (node (lf 106390194915959185433296928) (lf 1107994370789785670) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260715) (lf 8707755005684329529380) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 10000375941) (lf 3522881) (lf 1071947978161668134) (lf 10000375941)) (node (lf 1319069) (lf 8043591150937750011934) (lf 1319069) (lf 1319069)) (node (lf 44535120453701) (lf 738678858701897736) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023663) (lf 1126027460996972648) (lf 2023663) (lf 2023663))) (node (node (lf 112711552966797) (lf 3375481) (lf 1044946171204288562) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 9298059825442386935848) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 1157532865903755278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107241) (lf 9076861008551869251592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657363) (lf 9371864802941729341456) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 9298086850338686091310) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 882794047985975322) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144052860663316666) (lf 909805195020877838) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 102815008792731) (lf 7379454319987958022172) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 9372026955618059157562) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 141303216980010) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 1107967979624480790) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9666409167489918418952) (lf 3260747) (lf 1062940779310055462) (lf 9666409167489918418952)) (node (lf 3691372583) (lf 9150422816960100646942) (lf 3691372583) (lf 3691372583)) (node (lf 128107668906181) (lf 1071945231127920648) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 141303753916532) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 87420906365067) (lf 3359103) (lf 137447141703730) (lf 87420906365067)) (node (lf 131403384938639) (lf 8855220876281263800364) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1157562552718147598) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 747674511742386188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7822230220957885309060) (lf 9371657641756916432920) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 94300641405253634983526424) (lf 8855364995867386429492) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103367511432038939215052822) (lf 1157562553523453978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606779068) (lf 675621311321653268) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1286173) (lf 9371729701549977747484) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 9298276015816687157320) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 10805477426) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 9224480004834669281302) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900803498022609028) (lf 3539291) (lf 1126007667169984554) (lf 900803498022609028)) (node (lf 101716168335525) (lf 8855401012569777553438) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813212455051) (lf 1157515273583230988) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057627309) (lf 6124994647185017716744) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898509) (lf 6420178585559972954128) (lf 8781695123058330501190) (lf 44531361898509)) (node (lf 11879702701) (lf 9371864818334892130348) (lf 11879702701) (lf 11879702701)) (node (lf 8781587041621250719886) (lf 738678859641421846) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114783927) (lf 7453376395475658784780) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985488019) (lf 9371765728147973521432) (lf 100615985488019) (lf 100615985488019)) (node (lf 32439015923739) (lf 7896134305132256542774) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 91270269976614) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099733975230) (lf 7453376399873705295892) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8117288054694580748428) (lf 9297996768450533867548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2105533) (lf 9298140911126400680014) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 1157560357318737988) (lf 17114587343) (lf 17114587343)) (node (lf 3309861) (lf 909811794909413402) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1207006484530069517) (lf 3244397) (lf 1126035154961088554) (lf 1207006484530069517)) (node (lf 163831125213227) (lf 6863008542915004121128) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912724082885) (lf 1157562552583929868) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194287) (lf 909801896485994504) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674638256168252850312) (lf 8855220860888101011472) (lf 9224480052113669275756) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 8043618181331607306286) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948557) (lf 1157554856673509398) (lf 16174948557) (lf 16174948557)) (node (lf 2056315) (lf 675618012786769934) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 6420178592157042720796) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 8043699252721969889338) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 141298385190950) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 738672810045767702) (lf 3350935) (lf 3350935))) (node (node (lf 86441664234464075638292494) (lf 7379454321087469649950) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 112713432342661) (lf 9372081032898448162936) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105567) (lf 1157552661139882058) (lf 2105567) (lf 2105567)) (node (lf 3457325) (lf 9076707901557701165092) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13221666949) (lf 3227973) (lf 8781532975879558823974) (lf 13221666949)) (node (lf 160531650773029) (lf 7896026205547059920926) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259986953) (lf 141296371318792) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023591) (lf 129753177555052) (lf 2023591) (lf 2023591))) (node (node (lf 7527046286980976582794) (lf 3473785) (lf 1107996566926999602) (lf 7527046286980976582794)) (node (lf 1433647) (lf 9150512894450206359592) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1157536164438687758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818463007429755056) (lf 7305577262904345001996) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117108525670547) (lf 5829873772398985314328) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 9371909855430677545006) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400518164) (lf 1157536165243994138) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084845) (lf 1125977980355887118) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 102814874558603) (lf 6862963500321660567580) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341871) (lf 7600977402648716738632) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 141304022384682) (lf 6241755165) (lf 6241755165)) (node (lf 3227925) (lf 9076680872263355498518) (lf 3227925) (lf 3227925)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 1107976775718043686) (lf 22541666230281)) (node (lf 12282306727) (lf 7822320294045380313118) (lf 12282306727) (lf 12282306727)) (node (lf 8560262142083443769540) (lf 1107974028146950152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 6124949611188743929864) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 96217938911371) (lf 3506559) (lf 891820486144081988) (lf 96217938911371)) (node (lf 1071961176731410574) (lf 7379535393577343860780) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300559) (lf 1157515274120101908) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523817079) (lf 1107962482066276364) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830836387863) (lf 6862963498122637312024) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 7379535399074901999670) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 90170758414372) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243729007) (lf 7305649324896429572116) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 33537051025421) (lf 6863008536317934354460) (lf 33537051025421) (lf 33537051025421)) (node (lf 499761) (lf 8855365009061525962828) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 137449758998578) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 9076545766473557393434) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597722763) (lf 3342687) (lf 1126008766681628714) (lf 9597722763)) (node (lf 101716168335497) (lf 9298140884738121613342) (lf 101716168335497) (lf 101716168335497)) (node (lf 113263389532298) (lf 141296639754252) (lf 113263389532298) (lf 113263389532298)) (node (lf 131957301805228) (lf 738665113464373256) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 44533509398537) (lf 7600770206279531741200) (lf 9224444002425929318470) (lf 44533509398537)) (node (lf 11879686313) (lf 9371927868729675431980) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 88520752709654) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393833) (lf 1044912087149379596) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963857191877664914) (lf 7822320290746845429784) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 94905178124558541550665754) (lf 8855401025763917086774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 882796797234806822) (lf 14564384981) (lf 14564384981)) (node (lf 1056895) (lf 9076843000750429503508) (lf 1056895) (lf 1056895))) (node (node (lf 1302559) (lf 8855355975473992138780) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 9372026966613175435342) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 1044943976006484038) (lf 778329) (lf 778329)) (node (lf 3309863) (lf 747687705881919524) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112709673787531) (lf 3285391) (lf 1062957271447273522) (lf 112709673787531)) (node (lf 59926403964965) (lf 9150404808059149271080) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 1157507577135939598) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718415) (lf 1107960283043086344) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220755) (lf 9371765723749927010320) (lf 1220755) (lf 1220755)) (node (lf 93091568025198314593222676) (lf 9371783754641110941742) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855378520966094717072) (lf 141297311449110) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389615707) (lf 675618017215954958) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969822190145161576584) (lf 7379409283991684235292) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 8043708259921224646714) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 1157562554328760358) (lf 138003542139083) (lf 138003542139083)) (node (lf 3514795) (lf 8560036930209727168534) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 7527046288075924013086) (lf 87421577519247) (lf 87421577519247)) (node (lf 116561655931012) (lf 88521021857818) (lf 116561655931012) (lf 116561655931012)) (node (lf 2105565) (lf 111061479882826) (lf 2105565) (lf 2105565)) (node (lf 3391797) (lf 882796790993469478) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1204357) (lf 3506491) (lf 91267250077734) (lf 1204357)) (node (lf 8191210140627843072142) (lf 7379481342685233922078) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468220762757857351) (lf 1157502079175065608) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105553) (lf 1157554862176436328) (lf 2105553) (lf 2105553))) (node (node (lf 112709673787525) (lf 3457393) (lf 909835981346619442) (lf 112709673787525)) (node (lf 90673421238059478307602444) (lf 9150422822457658785832) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323589) (lf 747686058359308302) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974385) (lf 9076689871766028861448) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 7527172381168909221904) (lf 29139004497941) (lf 29139004497941)) (node (lf 103366442524820) (lf 7600977388355065577518) (lf 103366442524820) (lf 103366442524820)) (node (lf 14631485652) (lf 738678859909857306) (lf 14631485652) (lf 14631485652)) (node (lf 69827243499579) (lf 7305658328797149446158) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50031738724379) (lf 8043492070646436053020) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 8043744288718243676218) (lf 12685058205) (lf 12685058205)) (node (lf 14698504347) (lf 141300532297770) (lf 14698504347) (lf 14698504347)) (node (lf 3244301) (lf 1107967979624415254) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581641) (lf 3424585) (lf 9076689888258703278118) (lf 581641)) (node (lf 99517145063557) (lf 7379535385880762466334) (lf 99517145063557) (lf 99517145063557)) (node (lf 119310502125765) (lf 891801246032773128) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 130852689182830) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154255887) (lf 3375485) (lf 129750157590578) (lf 3154255887)) (node (lf 61026049810471) (lf 9298275998224501112872) (lf 61026049810471) (lf 61026049810471)) (node (lf 61029271330891) (lf 1071945231530573838) (lf 61029271330891) (lf 61029271330891)) (node (lf 974899) (lf 7305649320498383061004) (lf 974899) (lf 974899))) (node (node (lf 117110136316053) (lf 8043483061248158040088) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655861) (lf 9298239972726016966702) (lf 3825655861) (lf 3825655861)) (node (lf 14295802005) (lf 1071945232335880218) (lf 14295802005) (lf 14295802005)) (node (lf 68727329366109) (lf 9224263827654508593166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120409073868939) (lf 9371720694350722990108) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 7896134315027861192776) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 141300800766002) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 909809595886157846) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001325701) (lf 3424597) (lf 127550328553514) (lf 92919001325701)) (node (lf 57727112241189) (lf 7896134291938117009438) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 725160913262510092) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 5534662808028219293704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764490) (lf 5829873768000938803216) (lf 9076870048736472842308) (lf 927828394321764490)) (node (lf 7583703087) (lf 9371783753541599313964) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 891801246838079508) (lf 131406606491851) (lf 131406606491851)) (node (lf 13798732086666477617206) (lf 1044912086343630860) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 47832447049751) (lf 7895990173451506008088) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 9150422830154240180278) (lf 16711622825) (lf 16711622825)) (node (lf 14430036119) (lf 1044925284308811812) (lf 14430036119) (lf 14430036119)) (node (lf 115457138711704186634747998) (lf 891794094777843732) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85837127663781805736280084) (lf 7527109337371195686940) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 9371927886321861476428) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 1044942876494856260) (lf 14967070935) (lf 14967070935)) (node (lf 3440927) (lf 891797393312727066) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13624369291) (lf 3490145) (lf 127551134302250) (lf 13624369291)) (node (lf 6789194545579406164104) (lf 7379481348182792060968) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 1157554856002420748) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574767) (lf 74770146476040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849055752) (lf 7600833256674315042832) (lf 9076861044835752968266) (lf 82209907429036952849055752)) (node (lf 16174686353) (lf 7600878309163263246382) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 891801246972297238) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950943320) (lf 5534689832924518449166) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13745439023113) (lf 9371864807339775852568) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004373065261210) (lf 9372062982216054931510) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 1157536166049300518) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 693636809342795798) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915343) (lf 8855419025868775440412) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 9372026971011221946454) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 1157555959406379078) (lf 1056857) (lf 1056857)) (node (lf 3162411) (lf 90167738515492) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 10000343173) (lf 3440961) (lf 909818389160411174) (lf 10000343173)) (node (lf 270361) (lf 8043564129339985739806) (lf 270361) (lf 270361)) (node (lf 14430101703) (lf 1157506477221642248) (lf 14430101703) (lf 14430101703)) (node (lf 2023657) (lf 141302814376040) (lf 2023657) (lf 2023657))) (node (node (lf 95118293049477) (lf 3211639) (lf 108859436351538) (lf 95118293049477)) (node (lf 130303739076749) (lf 8043681228427855724584) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 88520215904270) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991998988336) (lf 9076707886164538376200) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1243022086335823893) (lf 8043681215233716191248) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 30239992635415) (lf 8043708253324154880046) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 141297579278362) (lf 1744981) (lf 1744981)) (node (lf 139654890217690) (lf 1044913185855193102) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1270064576834289691) (lf 9371657643955939688476) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091037) (lf 9371927876426256826426) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 141302814277674) (lf 6241869909) (lf 6241869909)) (node (lf 3375377) (lf 1044917583901769750) (lf 3375377) (lf 3375377)))) (node (node (node (lf 319511) (lf 3162443) (lf 1044926380800540710) (lf 319511)) (node (lf 98967590576260) (lf 7896044219945569435678) (lf 98967590576260) (lf 98967590576260)) (node (lf 119310502125705) (lf 1157552656710696968) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361843598065704) (lf 1126030759531855982) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 3154370575) (lf 3473789) (lf 1108016358136594482) (lf 3154370575)) (node (lf 91277957943850287122137102) (lf 7527055302971760164908) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 1107974028549603342) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389566549) (lf 747674507313201164) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822122132367603810436) (lf 7600770210677578252312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825541145) (lf 9371765743541136310324) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907479) (lf 1107974029354909722) (lf 65427317907479) (lf 65427317907479)) (node (lf 114852675792886373586534460) (lf 1107963581578510350) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618172539944263818) (lf 7600842270470639566876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 9150566955237920948296) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 141303082745906) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 9076870023447705403414) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261177481) (lf 3539287) (lf 1062957271447273514) (lf 110512261177481)) (node (lf 89464347826477860678582280) (lf 9371873817837565493278) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 181425459003467) (lf 725164211797442572) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639378441399271468) (lf 9076437670186895654920) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1187857) (lf 8043483056850111528976) (lf 8560199086184591867974) (lf 1187857)) (node (lf 3288670225) (lf 8043699245025388494892) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 1157554856539291668) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130743) (lf 1107962482066341900) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985504407) (lf 7896026202248525037592) (lf 100615985504407) (lf 100615985504407)) (node (lf 67624193450035) (lf 9150485880549023481910) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901719) (lf 1157555957124677668) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889967) (lf 1107966880112853012) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 121506572230797) (lf 8043618171436002656284) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 8855401038958056620110) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 107762944999492) (lf 14967038159) (lf 14967038159)) (node (lf 3195173) (lf 1107970178647736346) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42333143965709) (lf 3309929) (lf 1126030756914511914) (lf 42333143965709)) (node (lf 32438747504683) (lf 9371729708147047514152) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344237589254090412032012) (lf 141296640360460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648379043718479918) (lf 1107960283043020808) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 6493974569610265067656) (lf 6862972500923845558288) (lf 9076870068527682142312) (lf 6493974569610265067656)) (node (lf 1482805) (lf 9371765740242601426990) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 1044923634303172630) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410315055288) (lf 6051207674188580175886) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107210760) (lf 9372080980121890029592) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 8855337977568157040698) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 1071947981584711718) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 9224065673668950442006) (lf 3219847) (lf 3219847))) (node (node (lf 52231030431767) (lf 9372026939125384740892) (lf 52231030431767) (lf 52231030431767)) (node (lf 178126521434181) (lf 9298276037806919712880) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827037) (lf 1157560357452955718) (lf 1827037) (lf 1827037)) (node (lf 3309867) (lf 8781541981979301953572) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 11074117765) (lf 3547567) (lf 91267250143270) (lf 11074117765)) (node (lf 1319065) (lf 6863008537417445982238) (lf 1319065) (lf 1319065)) (node (lf 48933166964805) (lf 747686057956655112) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958087) (lf 1157562558757945448) (lf 1958087) (lf 1958087))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 1062960569982206002) (lf 6346382602072256233604)) (node (lf 1062952877965025420) (lf 9371846801737359360040) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8117504253868195217548) (lf 891801246435426318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107210014896) (lf 1107960283043627016) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 99516071190675) (lf 8855364976076177129488) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 9371873826633658515502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045589) (lf 891801247240732698) (lf 64327672045589) (lf 64327672045589)) (node (lf 138555311210682) (lf 1062927584633176078) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 120407194837147) (lf 8043537106642709839900) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 9298276008120105762874) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 10805477418) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 1125982378402398230) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3293515) (lf 9076861025044543668262) (lf 1122313)) (node (lf 1324087980348211239) (lf 9297996769550045495326) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502109321) (lf 1157555955245629448) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803241) (lf 137449758998644) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96216999387275) (lf 3383707) (lf 1126035154961088562) (lf 96216999387275)) (node (lf 855780697969049742) (lf 9297942734051098345516) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929432590) (lf 725162013311025172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 9076545758776975998988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 6641584554839210524696) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 9150539922645040398388) (lf 12416639157) (lf 12416639157)) (node (lf 14564384967) (lf 747687708901818404) (lf 14564384967) (lf 14564384967)) (node (lf 9445872513899808129212) (lf 7305586274501646270484) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15944730714125) (lf 6862999529118679597084) (lf 15944730714125) (lf 15944730714125)) (node (lf 516145) (lf 9372062992111659581512) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 17247928370) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 747682203894595610) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294115631236) (lf 3162463) (lf 1062958370958917674) (lf 900812294115631236)) (node (lf 92919941079177) (lf 9371909846634584522782) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410282221707) (lf 747686058225090572) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127393965) (lf 675614714251886600) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 6862900443329807499280) (lf 1044943972986585158) (lf 26939175854089)) (node (lf 11879702697) (lf 8855364991469339918380) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297806) (lf 1157515274254319638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140204310192311) (lf 8707754992490189996044) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171532435) (lf 7379535382582227583000) (lf 118208171532435) (lf 118208171532435)) (node (lf 67623924949035) (lf 8855364996966898057270) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901705) (lf 141298384584742) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099197104318) (lf 891794097865015316) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8117414157133615939732) (lf 9371783744745506291740) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515697) (lf 9371927887421373104206) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 1157562556342026308) (lf 14966972575) (lf 14966972575)) (node (lf 3326245) (lf 9076843004048964386842) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1207006484530167821) (lf 3309933) (lf 891820483057057842) (lf 1207006484530167821)) (node (lf 163831125229611) (lf 7379517376979811090472) (lf 163831125229611) (lf 163831125229611)) (node (lf 130306155323595) (lf 725160913396727822) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735759) (lf 1044909887320375304) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252833928) (lf 7379508356586416799760) (lf 1108016358136643694) (lf 7674638256168252833928)) (node (lf 64324987297813) (lf 8855274920576303972398) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 1071945232067444758) (lf 16174948553) (lf 16174948553)) (node (lf 8523849851) (lf 7305586271203111387150) (lf 8523849851) (lf 8523849851))) (node (node (lf 119307280490633) (lf 6641539521041959993372) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 8855355991966666555450) (lf 4094009373) (lf 4094009373)) (node (lf 12765696388745191309338) (lf 1107976778603741222) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3416479) (lf 747680004871340054) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550798358) (lf 8043537107742221467678) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111478853765) (lf 88519813898248) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826977) (lf 1157554860163170378) (lf 1826977) (lf 1826977)) (node (lf 3506477) (lf 9076861023945032040484) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 13221798021) (lf 3293509) (lf 882796794214907942) (lf 13221798021)) (node (lf 160532187643941) (lf 8043600158137004769310) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 88519813251080) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630375) (lf 141303082811500) (lf 1630375) (lf 1630375))) (node (node (lf 7527046286980775231620) (lf 3506553) (lf 1062977062656868402) (lf 7527046286980775231620)) (node (lf 26941189349415) (lf 9150566937645734903848) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 1044923633766301710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 9076464693983683182604) (lf 974965) (lf 974965))) (node (node (lf 117110136283283) (lf 6346382606463792283672) (lf 117110136283283) (lf 117110136283283)) (node (lf 855785096552431766) (lf 8855419035764380090414) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564368581) (lf 1044923634571608090) (lf 14564368581) (lf 14564368581)) (node (lf 68727732084829) (lf 8560181040999756775438) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 120407060603019) (lf 7527046286976412385308) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341855) (lf 8043699260418551283784) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 107762944606258) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 7453376400973216923670) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 1125991174495961126) (lf 40133852274697)) (node (lf 12282355879) (lf 7896107270340352737310) (lf 12282355879) (lf 12282355879)) (node (lf 7969930299079227113608) (lf 1157560353292206088) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 630578717978099720) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 3539327) (lf 9076689904751377694788) (lf 113810124955787)) (node (lf 8781505959783715618958) (lf 7527109346167288709164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 747686058761961492) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511255) (lf 1125976880844193804) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3691192343) (lf 7527046284777389129752) (lf 3691192343) (lf 3691192343)) (node (lf 12416622761) (lf 7600896327959819272246) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 141298250432548) (lf 14967038151) (lf 14967038151)) (node (lf 69827243728991) (lf 747678905359712276) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 51129237069837) (lf 7379517370382741323804) (lf 51129237069837) (lf 51129237069837)) (node (lf 466993) (lf 9298086866831360507980) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 141304022384690) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 84665751126042) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403029131) (lf 3375457) (lf 1062960569982205994) (lf 10403029131)) (node (lf 128104447402121) (lf 9371927861033094037534) (lf 128104447402121) (lf 128104447402121)) (node (lf 119860459298954) (lf 88520081686540) (lf 119860459298954) (lf 119860459298954)) (node (lf 138554371571884) (lf 9076536749378697986056) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 82208726765350394861289480) (lf 8043492064049366286352) (lf 1107994367904088134) (lf 82208726765350394861289480)) (node (lf 11879686289) (lf 9372026947921477763116) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 141297310842902) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393817) (lf 9076842996352382992396) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 963870386017198226) (lf 7896107267041817853976) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001394393243) (lf 9150548930943806783542) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 1157532867514368038) (lf 14564384969) (lf 14564384969)) (node (lf 1056893) (lf 9076861015148939018260) (lf 1056893) (lf 1056893))) (node (node (lf 17044242358287) (lf 9371864809538799108124) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 9372062995410194464846) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 1157552660871446598) (lf 778321) (lf 778321)) (node (lf 3424553) (lf 9076545771971115532324) (lf 3424553) (lf 3424553)))) (node (node (node (lf 95118293049483) (lf 3309935) (lf 1071964470836232242) (lf 95118293049483)) (node (lf 59926403964941) (lf 9371765736944066543656) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 725164211931660302) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 9076680864566774104072) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 7379535378184181071888) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 7600959373956556062766) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602709) (lf 1107974029086474262) (lf 14698602709) (lf 14698602709)) (node (lf 8389615675) (lf 9076473702282449567758) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161560200) (lf 7526983236581629083676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107373) (lf 8855364999165921312826) (lf 12685107373) (lf 12685107373)) (node (lf 14967070923) (lf 10804936746) (lf 14967070923) (lf 14967070923)) (node (lf 3547567) (lf 747680009300525078) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 8043555122140730982430) (lf 105014031999119) (lf 105014031999119)) (node (lf 116561924366468) (lf 141302814277665) (lf 116561924366468) (lf 116561924366468)) (node (lf 1810593) (lf 141300801110090) (lf 1810593) (lf 1810593)) (node (lf 3424565) (lf 891803990382428198) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1204363) (lf 3350935) (lf 1107976775717437478) (lf 1204363)) (node (lf 1318945) (lf 7600842271570151194654) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 725157614459142152) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 1071984265468428392) (lf 1712289) (lf 1712289))) (node (node (lf 95118293082253) (lf 3482023) (lf 1044943972181000242) (lf 95118293082253)) (node (lf 130304007577765) (lf 9371783751342576058408) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1157516373229092878) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946281) (lf 8560199052099731406856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 7600959357463881646096) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163456660) (lf 8855355985369596788782) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14363033746) (lf 747686059164614682) (lf 14363033746) (lf 14363033746)) (node (lf 8255135803) (lf 8707610878401625505806) (lf 8255135803) (lf 8255135803))) (node (node (lf 50031738740763) (lf 8855148809891132719132) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091061) (lf 8855419042361449857082) (lf 16980091061) (lf 16980091061)) (node (lf 16846119067) (lf 111061479538730) (lf 16846119067) (lf 16846119067)) (node (lf 3260685) (lf 882787994900512790) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188431) (lf 3457353) (lf 8781559997477323096102) (lf 188431)) (node (lf 98967590600869) (lf 7527109338470707314718) (lf 98967590600869) (lf 98967590600869)) (node (lf 128106595147973) (lf 1157533965012746248) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 141303217029230) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 3391869) (lf 1108015258624950322) (lf 25840603766799)) (node (lf 61027123585067) (lf 9372062974519473537064) (lf 61027123585067) (lf 61027123585067)) (node (lf 52232104534031) (lf 1157555955648282638) (lf 52232104534031) (lf 52232104534031)) (node (lf 1007667) (lf 738667312487628812) (lf 1007667) (lf 1007667))) (node (node (lf 117108525670533) (lf 6420178589958019465240) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655833) (lf 9372026949020989390894) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573102740) (lf 1157555956453589018) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 68727329366077) (lf 8560199055398266290190) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6862900449933387776138) (lf 6715398554930970476572) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 8855365006862502707272) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 127554154201138) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 9076707893861119770646) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111941) (lf 3539285) (lf 7785037866) (lf 110512261111941)) (node (lf 57727112241161) (lf 8043708244528061857822) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1157506477490077708) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868428) (lf 6124958618387998687240) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 927837190414786698) (lf 6862891436130552741904) (lf 9224444001326417690692) (lf 927837190414786698)) (node (lf 3288703017) (lf 7527172396562072010796) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 1157536164841340948) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114800375) (lf 1062926485121548300) (lf 17114800375) (lf 17114800375))) (node (node (lf 87421443301523) (lf 7379508360984463310872) (lf 87421443301523) (lf 87421443301523)) (node (lf 1531963) (lf 9371783759039157452854) (lf 1531963) (lf 1531963)) (node (lf 16577650839) (lf 1157552658589745188) (lf 16577650839) (lf 16577650839)) (node (lf 115457138711704186634747966) (lf 1062930883168059412) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85837127663781805736280076) (lf 7600896313666168111132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 9372026965513663807564) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 1157552660737228868) (lf 14967070927) (lf 14967070927)) (node (lf 3473695) (lf 909811792090644506) (lf 3473695) (lf 3473695)))) (node (node (node (lf 909811796654784651) (lf 3514795) (lf 1108013059601661994) (lf 909811796654784651)) (node (lf 8560118009301034123428) (lf 7600842277067709333544) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 1071945231396356108) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856700463) (lf 891787497708011528) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 79724190736521) (lf 8043555114444149587984) (lf 9224434997425697816650) (lf 79724190736521)) (node (lf 32439284441139) (lf 7896026214343152943150) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 1157533965952270358) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 6124985643284297842702) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945329673) (lf 8855401009271242670104) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004373065261210) (lf 9372080996614564446262) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 1157552658723962918) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 7305604289999667413014) (lf 2105593) (lf 2105593))) (node (node (lf 52231030431771) (lf 9150566931048665137180) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 9372081014206750490710) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056849) (lf 108862456627270) (lf 1056849) (lf 1056849)) (node (lf 3195179) (lf 1107975676205875236) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 11074084997) (lf 3473729) (lf 1044926379994791974) (lf 11074084997)) (node (lf 270353) (lf 8855220868584682405918) (lf 270353) (lf 270353)) (node (lf 117661570236615) (lf 725162012505718792) (lf 117661570236615) (lf 117661570236615)) (node (lf 1908935) (lf 1108013062487457896) (lf 1908935) (lf 1908935))) (node (node (lf 112710479093893) (lf 3252619) (lf 1107994367903711282) (lf 112710479093893)) (node (lf 846773498580074636) (lf 8855337967672552390696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886822541) (lf 141296774037518) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279995991730552880) (lf 1044909888126124040) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1243039680132481045) (lf 9371846788543219826704) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 65424633258023) (lf 8855364992568851546158) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 88521021210650) (lf 48933972254741) (lf 48933972254741)) (node (lf 139654890217658) (lf 1107963581577904142) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 87421711769747) (lf 6641584557038233780252) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 9150666026733141884986) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 141303082745898) (lf 6241869901) (lf 6241869901)) (node (lf 3408145) (lf 1071939182068645910) (lf 3408145) (lf 3408145)))) (node (node (node (lf 581655) (lf 3195211) (lf 9076843010646034153510) (lf 581655)) (node (lf 1368103) (lf 8043618172535514284062) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1062938031873163272) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145129) (lf 1157562559160598638) (lf 16175145129) (lf 16175145129))) (node (node (lf 5301985295) (lf 3506557) (lf 1126030756914511922) (lf 5301985295)) (node (lf 97318524477583) (lf 7600842279266732589100) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330831) (lf 1157560353694859278) (lf 61029271330831) (lf 61029271330831)) (node (lf 7852433461) (lf 7305658327697637818380) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230218758660702340) (lf 8043492068447412797464) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 8043618184630142189620) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 1157560354500165658) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067180253) (lf 1125977980356427790) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 8043564128240474112028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325151) (lf 9298239987019668127816) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 130852689133618) (lf 16980353181) (lf 16980353181)) (node (lf 3162395) (lf 1107967979625021462) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261243017) (lf 3359067) (lf 107759924707370) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 8043735266125826129950) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181425459019851) (lf 1157509776025010188) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104396091597) (lf 7305577260705321746440) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9346855575561) (lf 9371648630159615164432) (lf 909835984165224518) (lf 9346855575561)) (node (lf 7583703081) (lf 8855355984270085161004) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 141297177231380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775308983) (lf 7305793435686459179020) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118208171548823) (lf 8855256894083166552088) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638576050203) (lf 9371846809433940754486) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401625) (lf 141298250973220) (lf 5973401625) (lf 5973401625)) (node (lf 140204578824415) (lf 7305793440084505690132) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 121506572181645) (lf 8855274910680699322396) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548465) (lf 9150548944137946316878) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 141300398456900) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 7305793443383040573466) (lf 3227941) (lf 3227941)))) (node (node (node (lf 42334217707533) (lf 3178861) (lf 135247850012714) (lf 42334217707533)) (node (lf 1342104577880981547) (lf 7379508369780556333096) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 100344827939109294114947084) (lf 1107974028415385612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648386740299874350) (lf 882780298319118344) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674566190327676371080) (lf 7379481334988652527632) (lf 1108013059601760360) (lf 7674566190327676371080)) (node (lf 29140480991253) (lf 7527109347266800336942) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 1157552657650221078) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302006923448) (lf 6124994650483552600078) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107194376) (lf 6198817663272125448220) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 9150485882748046737466) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 1157555957258895398) (lf 67626341195803) (lf 67626341195803)) (node (lf 3252619) (lf 738672805616582678) (lf 3252619) (lf 3252619))) (node (node (lf 52231030431759) (lf 9372080982320913285148) (lf 52231030431759) (lf 52231030431759)) (node (lf 178126521466949) (lf 9372063014101892137072) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827033) (lf 1157562556476244038) (lf 1827033) (lf 1827033)) (node (lf 3326251) (lf 891802893958037540) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 13221601413) (lf 3178821) (lf 1107976775717503014) (lf 13221601413)) (node (lf 1319057) (lf 7379517371482252951582) (lf 1319057) (lf 1319057)) (node (lf 57729259987013) (lf 1157516372826439688) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958055) (lf 1071986464491683948) (lf 1958055) (lf 1958055))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 1071967769371164722) (lf 7526974222789667537028)) (node (lf 1062952877763625100) (lf 9371864816135868874792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 1157533965415399438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107209818288) (lf 639588116256112652) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117108257235091) (lf 9372026932528314974224) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 8855401021365870575662) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1157533966220705818) (lf 64327135043605) (lf 64327135043605)) (node (lf 139654822838458) (lf 78073110609934) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 102814874558611) (lf 6420241642551826022428) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 9372062984415078187066) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 17247928362) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 7305793441184017317910) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1677860873) (lf 3342667) (lf 1071947978564812838) (lf 1677860873)) (node (lf 100617059377319) (lf 9371783745845017919518) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 88519813791752) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 141304022384756) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113809185431691) (lf 3441023) (lf 7453376426261984362564) (lf 113809185431691)) (node (lf 1071961176731410598) (lf 9371729710346070769708) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858300615) (lf 1157507577538592788) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 76969169731596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080579607) (lf 6715371531134182948888) (lf 2080579607) (lf 2080579607)) (node (lf 12416639145) (lf 9372026952319524274228) (lf 12416639145) (lf 12416639145)) (node (lf 16577667287) (lf 90170758348836) (lf 16577667287) (lf 16577667287)) (node (lf 1153060608667254972) (lf 675621315750838292) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 33537051025429) (lf 7379508363183486566428) (lf 33537051025429) (lf 33537051025429)) (node (lf 1056831) (lf 9372081006510169096264) (lf 1056831) (lf 1056831)) (node (lf 6376087583) (lf 135250735710258) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 7305658335394219212826) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294652502148) (lf 3293535) (lf 108859436351530) (lf 900812294652502148)) (node (lf 128104447402149) (lf 8855419026968287068190) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416439435) (lf 1157516373094875148) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168844) (lf 7305586267904576503816) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 44531361898505) (lf 7379409277394614468624) (lf 1062958371496099910) (lf 44531361898505)) (node (lf 11879702673) (lf 9371873825534146887724) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125265038) (lf 747686058896179222) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577650871) (lf 891789699818504204) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 8043618169236979400728) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949019) (lf 9371873831031705026614) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973286937) (lf 91270270042150) (lf 5973286937) (lf 5973286937)) (node (lf 9445881518900173848766) (lf 9076707892761608142868) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8117414157133615939724) (lf 8043681221830785957916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 9150666037728258162766) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 909835987185123398) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 1107970178648277018) (lf 3162407) (lf 3162407)))) (node (node (node (lf 86321394720907) (lf 3342701) (lf 909834881834975282) (lf 86321394720907)) (node (lf 1417261) (lf 7896026211044618059816) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1157506477624295438) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735727) (lf 1071931485487251464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659219) (lf 7600878292670588829712) (lf 1126030756914561134) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 9150422825756193669166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027399313) (lf 1157555956185153558) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979483) (lf 8559964868217642598414) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6789122479188201341064) (lf 6715326497336932417564) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107757) (lf 9298077849736501100602) (lf 8389107757) (lf 8389107757)) (node (lf 14832853195) (lf 1157560355305472038) (lf 14832853195) (lf 14832853195)) (node (lf 3449251) (lf 7231871356900223533078) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798350) (lf 6420241643651337650206) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747289221) (lf 88520082333708) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810649) (lf 1071967772794011722) (lf 1810649) (lf 1810649)) (node (lf 3359023) (lf 1107975676206415908) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 122889) (lf 3342661) (lf 8707755006783841157158) (lf 122889)) (node (lf 160532187676709) (lf 8855256897381701435422) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135754527527676485877768) (lf 141296371384328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1108016365787725990) (lf 1157560360003092588) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 7527046286980976582788) (lf 3539321) (lf 127551134302258) (lf 7527046286980976582788)) (node (lf 61026184060967) (lf 9150666016837537234984) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 1157552657113350158) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 675616913275142156) (lf 1007733) (lf 1007733))) (node (node (lf 86321931657349) (lf 6862891440528599253016) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974287311014) (lf 9298140893534214635566) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368533) (lf 1157552657918656538) (lf 14564368533) (lf 14564368533)) (node (lf 68727732084797) (lf 8781541969884674048014) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 120407194820755) (lf 7822194192156302082076) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325111) (lf 8855355999663247949896) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 108862456250418) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 891795197376643094) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 9224480013630762303526) (lf 40134926016521)) (node (lf 100067236446375) (lf 8043681222930297585694) (lf 100067236446375) (lf 100067236446375)) (node (lf 8560226109437932765320) (lf 1125988426656464904) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930637) (lf 7453115184498247565320) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697611) (lf 7379382255796850196496) (lf 9076707919149887209540) (lf 113811198697611)) (node (lf 1071961176664227982) (lf 7600896322462261133356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609439695047) (lf 1157516373631746068) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511223) (lf 882782497342373900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 8043555118842196099096) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 7896044233139708969014) (lf 12416622745) (lf 12416622745)) (node (lf 16577716439) (lf 891802896977936420) (lf 16577716439) (lf 16577716439)) (node (lf 69827243663423) (lf 7305658332095684329492) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 51131384569877) (lf 8043600157037493141532) (lf 51131384569877) (lf 51131384569877)) (node (lf 1056817) (lf 9371900864724097204300) (lf 1056817) (lf 1056817)) (node (lf 6375989279) (lf 891820489163980868) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 84670180311066) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624254603) (lf 3408225) (lf 111058459639850) (lf 13624254603)) (node (lf 97318121808009) (lf 9372026940224896368670) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860593516682) (lf 882794047046451212) (lf 119860593516682) (lf 119860593516682)) (node (lf 1135039063399170220) (lf 747672308289945608) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907356971112272592904) (lf 7379454313390888255504) (lf 1126008766682005574) (lf 82209907356971112272592904)) (node (lf 16174686381) (lf 9372080991117006307372) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 88520752775190) (lf 7583965261) (lf 7583965261)) (node (lf 66528440393785) (lf 9076861010750892507148) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 963870386419859607) (lf 8043681219631762702360) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001528610971) (lf 9371909859828724056118) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 891803996489564198) (lf 14564384921) (lf 14564384921)) (node (lf 1056889) (lf 1107966880113393684) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870935) (lf 8043708243428550230044) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 9372081009808703979598) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 1062958374515998790) (lf 761945) (lf 761945)) (node (lf 3457321) (lf 891802890870800420) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112710479093899) (lf 3375473) (lf 107759924707378) (lf 112710479093899)) (node (lf 59926403915789) (lf 7379535391378320605224) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629963) (lf 1157509776159227918) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040714415) (lf 7453376393276635529224) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237139) (lf 7527109330774125920272) (lf 1237139) (lf 1237139)) (node (lf 103915996881045) (lf 8855337970971087274030) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150803) (lf 1157560354231730198) (lf 14430150803) (lf 14430150803)) (node (lf 68727731871803) (lf 7305649321597894688782) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1269787) (lf 7600770212876601507868) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 9298086856935755857978) (lf 12685107357) (lf 12685107357)) (node (lf 16846151899) (lf 17247387690) (lf 16846151899) (lf 16846151899)) (node (lf 3358983) (lf 82466727870486) (lf 3358983) (lf 3358983))) (node (node (lf 8191075032088930599054) (lf 9371720695450234617886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 141303082745889) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 1107996569813041226) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 1044926379994726438) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 9799024772) (lf 3375425) (lf 882796790993535014) (lf 9799024772)) (node (lf 270367) (lf 7822203200455068467230) (lf 270367) (lf 270367)) (node (lf 13893181639) (lf 1157503178686709768) (lf 13893181639) (lf 13893181639)) (node (lf 9445732885817342951584) (lf 1157555961688080488) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479126669) (lf 3506545) (lf 1062958370958917682) (lf 112710479126669)) (node (lf 103915460010125) (lf 7527172394363048755240) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 88520215838734) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279995991999184976) (lf 8781559980984648679432) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46732801155093) (lf 7822320286348798918672) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 9298077843139431333934) (lf 1499191) (lf 1499191)) (node (lf 14631469202) (lf 1157516374034399258) (lf 14631469202) (lf 14631469202)) (node (lf 139105067032763) (lf 747675611254013966) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1270064574955225115) (lf 9150296715071022415900) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12684992669) (lf 9150566947541339553850) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 141300800765994) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293453) (lf 891795194289471510) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319503) (lf 3490121) (lf 909818391979180070) (lf 319503)) (node (lf 94569275629700) (lf 7600896314765679738910) (lf 94569275629700) (lf 94569275629700)) (node (lf 110514274869385) (lf 909815644542287880) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 1108016361022341230) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789811215) (lf 3416479) (lf 1126029657402867762) (lf 43432789811215)) (node (lf 61026049810447) (lf 9372080988917983051816) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556239) (lf 88520216444942) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389599349) (lf 9076536751577721241612) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136348821) (lf 6862900447727854010392) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639543) (lf 9372062977818008420398) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 88521021751322) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 909805197839646734) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043492070650799079562) (lf 6862972507520915324956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 9150512912042392404040) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 141302814277682) (lf 14832803997) (lf 14832803997)) (node (lf 3473689) (lf 1044917584707518486) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92919001391241) (lf 3359063) (lf 135247849472042) (lf 92919001391241)) (node (lf 57727112224777) (lf 8855364983772758523934) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 725162012774154252) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441600868396) (lf 639585917232857096) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 927837191354318991) (lf 7379400270195359711248) (lf 1107993268392460356) (lf 927837191354318991)) (node (lf 3288702993) (lf 8043681230626878980140) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 1044923634168954900) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204444672215) (lf 1071933684510507020) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100615582834835) (lf 7822230218754297856024) (lf 100615582834835) (lf 100615582834835)) (node (lf 33539064422427) (lf 7896107283534492270646) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804116066455) (lf 1157554857613033508) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186634616894) (lf 1071938082557018132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736230924) (lf 7822257242551085383708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 9372062994310682837068) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 1157554859760517188) (lf 17114587355) (lf 17114587355)) (node (lf 3490079) (lf 1062934181702942746) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155085) (lf 3539297) (lf 1108015258624950314) (lf 1155085)) (node (lf 8560118009301034123400) (lf 8855220874082240544808) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551710733) (lf 1157555955514064908) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 909801896485928968) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316511015049) (lf 9371720687753653223440) (lf 1107996566927343690) (lf 97316511015049)) (node (lf 3959873587) (lf 8855256906177794457646) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 909815645481811990) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445145505848) (lf 7305577264003856629774) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092846101) (lf 9371909843336049639448) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094124085) (lf 7527172404258653405242) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 1062940782329954342) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 693636813771980822) (lf 2105585) (lf 2105585))) (node (node (lf 34636696838159) (lf 9298140883638609985564) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857270853) (lf 9372026973210245202010) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 663585) (lf 141300532674630) (lf 663585) (lf 663585)) (node (lf 3244331) (lf 7453376408669798318116) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 13221568645) (lf 3506497) (lf 1062940778772709414) (lf 13221568645)) (node (lf 1319071) (lf 7379508364282998194206) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 725164211529007112) (lf 1646665) (lf 1646665)) (node (lf 1908903) (lf 1157560359734657128) (lf 1908903) (lf 1908903))) (node (node (lf 112711552835717) (lf 3342711) (lf 1126008766681628722) (lf 112711552835717)) (node (lf 1062952877965025444) (lf 9150485872852442087464) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306960629901) (lf 882794047180668942) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225898279994892218925104) (lf 9076842994153359736840) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1243039680132513813) (lf 8043699229632225706000) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 65424633258007) (lf 9150512897748741242926) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327672045637) (lf 141297579343898) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144052860663316666) (lf 891790796242960398) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 87421711769739) (lf 6862945485923151052828) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341807) (lf 9298239979323086733370) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 130852689133610) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 82471157121046) (lf 3440913) (lf 3440913)))) (node (node (node (lf 581671) (lf 3244363) (lf 9224416963235979001894) (lf 581671)) (node (lf 30239724216359) (lf 8855274911780210950174) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 1157554855733985288) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638012073) (lf 135250735710324) (lf 15638012073) (lf 15638012073))) (node (node (lf 43433863667727) (lf 3539325) (lf 135247850012722) (lf 43433863667727)) (node (lf 105015105872015) (lf 8043564137036567134252) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 1125988427059118094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867093) (lf 8707610877302113878028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7822230220957683957892) (lf 8855148807692109463576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639513) (lf 9371864822732938641460) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822102) (lf 1125988427864424474) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139105067180221) (lf 9224480000436622770190) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618172539877081226) (lf 8855220867485170778140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516157) (lf 9372026963314640552008) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 141303216980018) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 1125982378402938902) (lf 3277083) (lf 3277083)))) (node (node (node (lf 756688309946753156) (lf 3391835) (lf 1107993268392067114) (lf 756688309946753156)) (node (lf 97318121824421) (lf 8043744273325080887326) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 738678858970333196) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091565) (lf 9076464691784659927048) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854093) (lf 6346391609265000529936) (lf 9076707920249398837318) (lf 26939175854093)) (node (lf 7583703057) (lf 9298077842039919706156) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 1157560354097512468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783959) (lf 9076680866765797359628) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782161559) (lf 9150404799263056248856) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624193450011) (lf 9371864823832450269238) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 1157560355171254308) (lf 8120901717) (lf 8120901717)) (node (lf 140204578693311) (lf 9076680871163843870740) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 6936696433977169445004) (lf 9150422815860589019164) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548449) (lf 9371909873022863589454) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 1107993271278157892) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 891797396399898650) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42334217805837) (lf 3195245) (lf 137447141703722) (lf 42334217805837)) (node (lf 163830319906859) (lf 7822230227550390878248) (lf 163830319906859) (lf 163830319906859)) (node (lf 100344827939109294114897932) (lf 1125988426924900364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114734831) (lf 891787497708077064) (lf 17114734831) (lf 17114734831))) (node (node (lf 7674638256168252850316) (lf 7600842263873569800208) (lf 9224480049914646020200) (lf 7674638256168252850316)) (node (lf 64324987412517) (lf 7600896323561772761134) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 1062938032812687382) (lf 14027432137) (lf 14027432137)) (node (lf 1153058409375531192) (lf 675618012249899022) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 84122774184073) (lf 6346391615862070296604) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 9371846811632964010042) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 91270270582822) (lf 67626072629275) (lf 67626072629275)) (node (lf 3285391) (lf 7305649325995941199894) (lf 3285391) (lf 3285391))) (node (node (lf 86440483642843358226989070) (lf 6862945487022662680606) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 117111747322053) (lf 9372081028500401651824) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 1044946175029739594) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 909817292467552292) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 11074183301) (lf 3195205) (lf 1125991174495420454) (lf 11074183301)) (node (lf 1351717) (lf 7600878300367170224158) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 88519813185544) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023623) (lf 1157555961956515948) (lf 2023623) (lf 2023623))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 111058459639858) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 8855364989270316662824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 909815644944941070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464106941382832) (lf 9076437672385918910476) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 99516339626131) (lf 9372080975723843518480) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 9150548926545760272430) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262711230484) (lf 909815645750247450) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2072701) (lf 1107963581577969678) (lf 2072701) (lf 2072701))) (node (node (lf 120407060603027) (lf 6641602571436743295004) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 9372080998813587701818) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 141303753916458) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 882787998121885718) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4899086345) (lf 3391821) (lf 9076870032243798425638) (lf 4899086345)) (node (lf 11745435815) (lf 7600959365160463040542) (lf 11745435815) (lf 11745435815)) (node (lf 128107132035209) (lf 141296371925000) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 1157562559697469558) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124972175) (lf 3473791) (lf 8781541999571487998020) (lf 113810124972175)) (node (lf 1071953480082833550) (lf 9371765739143089799212) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405666967755) (lf 725164212334313492) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 891789696731267084) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 7379454317788934766616) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 9372080995515052818484) (lf 12416639129) (lf 12416639129)) (node (lf 14564384919) (lf 141298250367012) (lf 14564384919) (lf 14564384919)) (node (lf 2089087) (lf 9076473705580984451092) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069845) (lf 8043591149838238384156) (lf 51129237069845) (lf 51129237069845)) (node (lf 499769) (lf 8043708269816829296716) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 141303753916466) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 747682208323780634) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652559497) (lf 3318163) (lf 1107994367903711274) (lf 900812294652559497)) (node (lf 97318121824393) (lf 9150566932148176764958) (lf 97318121824393) (lf 97318121824393)) (node (lf 119860593524939) (lf 88520081621004) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554573168812) (lf 9076473698983914684424) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 26939175837705) (lf 7526983229984559317008) (lf 1071965570750857286) (lf 26939175837705)) (node (lf 16174686383) (lf 9298140892434703007788) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092016033906830) (lf 1157516373765963798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144050661371592886) (lf 9076707888363561631756) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 819742003801809042) (lf 7527172385566955733016) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 67623924883483) (lf 9371900852629469298742) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901657) (lf 141298384650278) (lf 8120901657) (lf 8120901657)) (node (lf 2105473) (lf 1044916485195890708) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615890572) (lf 8043699236229295472668) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105529) (lf 9298239990318203011150) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 1157536168196784198) (lf 778333) (lf 778333)) (node (lf 3211559) (lf 747687701452734500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 95117487743115) (lf 3211631) (lf 1044942872669356082) (lf 95117487743115)) (node (lf 24741897609229) (lf 8855256902879259574312) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 725162012908371982) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507191861423) (lf 74774575726600) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10403094675) (lf 7896026197850478526480) (lf 1126035154961088628) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 9297996778346138517550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948497) (lf 88520753315862) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979451) (lf 8781325797102559870990) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7969822190145161576596) (lf 6862900449926877265948) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107741) (lf 9371864826031473524794) (lf 8389107741) (lf 8389107741)) (node (lf 16846135515) (lf 1125991177113255974) (lf 16846135515) (lf 16846135515)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550765582) (lf 6862963501421172195358) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 112163609419908) (lf 88520216551438) (lf 112163609419908) (lf 112163609419908)) (node (lf 1810641) (lf 1157555959674814538) (lf 1810641) (lf 1810641)) (node (lf 3277107) (lf 91262820892710) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 188425) (lf 3211591) (lf 8781541983078813581350) (lf 188425)) (node (lf 99517413531813) (lf 9150404802561591132190) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 882794046778015752) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 1126029660020228204) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3187075) (lf 1108013059601662002) (lf 1171471)) (node (lf 34637770743847) (lf 9298239969427482083368) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556295) (lf 1062938032275816462) (lf 61028197556295) (lf 61028197556295)) (node (lf 958515) (lf 7305586270103599759372) (lf 958515) (lf 958515))) (node (node (lf 117108525703317) (lf 7379400274593406222360) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974287310998) (lf 9371927869829187059758) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14832804037) (lf 1062938033081122842) (lf 14832804037) (lf 14832804037)) (node (lf 68727732019293) (lf 891790799330131982) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 102815008776331) (lf 8043555121041219354652) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325103) (lf 9298077857433082495048) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 141300532297778) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 9076689879462610255894) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 108856349179946) (lf 40134926082057)) (node (lf 1384489) (lf 8043699237328807100446) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 725157614727577612) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930605) (lf 630578722407284744) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 7526956208386795044880) (lf 9076843027138708570180) (lf 113811198828687)) (node (lf 3288719405) (lf 8043618180232095678508) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717255) (lf 88520618557460) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440148023) (lf 891789696731332620) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3691241495) (lf 7379481339386699038744) (lf 3691241495) (lf 3691241495)) (node (lf 16711622837) (lf 8043618185729653817398) (lf 16711622837) (lf 16711622837)) (node (lf 14967038103) (lf 909817295487451172) (lf 14967038103) (lf 14967038103)) (node (lf 69826975227999) (lf 9076545763175022510100) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85835946946058649289785356) (lf 9371765730346996776988) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788214909369626001440) (lf 8855419052257054507084) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 1157533969039278148) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 1125984577425588250) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10403045515) (lf 3440993) (lf 1107996566926999594) (lf 10403045515)) (node (lf 101716168319113) (lf 9372080983420424912926) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 891801246301208588) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 747672312719130632) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 6862963493724590800912) (lf 8781695125257353756746) (lf 82209907429036952849072140)) (node (lf 11879653521) (lf 7379508373079091216430) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 141297310908438) (lf 5436448785) (lf 5436448785)) (node (lf 66528306077785) (lf 9076870017950147264524) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 963870386419851410) (lf 9298059816646293913624) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 104466222637210) (lf 9150666024534118629430) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368585) (lf 1157533967026012198) (lf 14564368585) (lf 14564368585)) (node (lf 1056881) (lf 1125981278891311124) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915351) (lf 8043735265026314502172) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 9372026969911710318676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 1157554859894734918) (lf 761937) (lf 761937)) (node (lf 3506473) (lf 891802890870865956) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112711552835723) (lf 3408241) (lf 1107993268392067122) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 8043618178033072422952) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849485) (lf 738678859104550926) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773255855) (lf 8560181037701221892104) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1269907) (lf 8043618164838932889616) (lf 1269907) (lf 1269907)) (node (lf 846777897163456660) (lf 9150485876150976970798) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698586259) (lf 1125988427595989014) (lf 14698586259) (lf 14698586259)) (node (lf 8523833435) (lf 747675606287958030) (lf 8523833435) (lf 8523833435))) (node (node (lf 32437673631771) (lf 7822131141761518780444) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 9371873833230728282170) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 141300398063658) (lf 138003676356811) (lf 138003676356811)) (node (lf 3383707) (lf 891795194289405974) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 6715398556030482104350) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 10805583988) (lf 5302198343) (lf 5302198343)) (node (lf 2105561) (lf 1157560357721391178) (lf 2105561) (lf 2105561)) (node (lf 3227961) (lf 1062940778772643878) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p34428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c1e486b10652382c374860f0c1222546b88e250eea2204347829d056a2baa8f6c62f0ec21d9c3b18657168a1d945b18b6507ae382c35891e3a2f22caa5a2c7610ece2d843b28b630c422d343118a7b0c3e180c2ff83db07ae2d148efc2670c3611025a2c7610eca2d8c3b18b650ece2d843118a7b07ae195c8bc8b2b0d6236cc3108b4d008a01348f1825323be47548f68b44a3c71d843b28b630ec62d9459586b11a9a0bb466680f90252001c03d91e2a3cb1d8c3b08b650eca2d8c5ab86af0ece2d843108b4d0c4629ec02691e5230204b489751fb8ef61eaa8fcc1d7137d47de66786d9199147d61e883d7060547ce1eb83d1060147c60c186fd1a6147be2cd81c6a3db38d46ca83531b6547a63588d4d23d233328f0c6a11c69351e6c68c6304ee351a897c76107a217e41ee81d7137e180c2f88c6b199a06cc69491e3225e47840038de700be018c65484cf1bf612845aa51e598d61d848f589bf23ca34a40d980f9199947ae2fc83dd07a2075c07b81d4a3cb1d842ff83dd07ae0f4407d80f7060605dc6668b2b020625428f0c7610bf20f741eb83d123ca33340eb89bf23c2001c8978d4d060a2cac8f4c2ed1b6544be3b085ff07ba0f5c897800d16ae05ec0828950a3c73654635876107b60f448f18d4ca3cf0a4c55b51e5a3ca001c8f0c61b23c14796635876107b60f4400b8d4d1b2a478e1468277156d477e8ef910b237247866b8876107b60f2402f8d9519520acc1508aeaa3bf1d842ff85f907ba0f5c1e891df001a005c897801302f633340eb8b5712a204144df51df9ae236cc3b083db07ae0f446a6830116560bb4666800b186e098c1208a7aa3bb363470b82a31ad1476e6f6849f1c59476602f81aea3af07e40d348e188ca09dc06688e0a3a71d9c3b1865523a647563b187610e16161489d51d39c421a946d551d1a39638b28e7c0ff00be001a8e6c2f30439472e3528daea3931d9c3b1865487431d842e88606833716840cd81d4833f0e840cf8200a38f18cc37749a1a38e0db41b489a0a38f26641ba89d0a38b1d742a585af0bd146d627791b4a32f465c0e351c3879217c410051c1824e0c0a8dfc5e90e8e22c442d51bd8706084408b819703a546ee02d91b981fe001a8c1c7f905f10e961d282d3046a0aca0ccc765230506560ca8199000d46de1688292a36b0fbc21d51ad80b6001a0d5c21f05fd06a60d580050351108e27485c5235a108c303844f0abe0fea8d9c613099d46c61f785a3092546be07b80068d331d9c34c51ad8b3a167c1fd51ab90120efa211c4e90846181a8d4c61309a528de51b80a9014e280a51bca37014a2bea8d3c55d0ac614128c5d18b077d469610f8268a3471eec1ac87791005108e21184cea3430c7c30c831aa33f1dec433519d846a0c6a8cdc2b30c2a0ae28ccc7751129465e2f487b5114e21728cac8a70fdd464e10885ab012207528c8c8a71081218e3bc88630bd1463e1f78524a31b165c321828308de1fcc41dc8651075462e40388b1916622c28c4c62f04d1461e3178442a2f745ec131518587820c0a8c1c6370ddd314616c8381043e313e6288c4f07bd460616c8381043e0a328bfc21322ce17fc1ef517d838e0be43db88970ff545e610f9178a2f7183c134517987020c028bbc303045505d61098174a2eb0fbc221517380fe001a65eccbb197a0f7a8b8c341045145be6be8d7b07bd45b67fb869f200545ae6a88d5307bd0e761ce835ea2b70bec12882289fe31c4c3b185a90e691dae3b5915a9fdf3fc434d8feea2d311248938270a2cf084c0bc4801916620028b2c8a70f69458e3af868d10630efc44188851019191e3ad875f0c8d1dbe0c587af0ede20c42265161914e21fa8afc8b3108d21f643e883d916620f244fc7e310db227c436515da24e112a8adc7e504dd1da613787e30ed221b432551598ece1d8c3b08bdd0cc62f5a8abc2a3055232220cec5f107ba0f240ce915581fa07fa8a9c6030bf2001c0078a838012126a540c3db07a2006c00a829694fb1d9c3b28a8314fa18845405151854209ca89ec6d91b291fb602c913c8ee31dc43f6514f889a45368938272a297150c0af5149801e001a5afc017000d20be3b387650c4a189c5af47e7911a20ba3b6c7e704321db43e647d38ee21f4a8a3c01508f60fea8a2c21d0f5b1f243f147978366062408787ad113e1e5a5a9c6670cc62d4a8a1c06d18c54506151826ea27f03d40034deb9c52127c6f5513d802a001a89dc7630ec2442c38651398366043a89bc107199944d600b812ea2671a6c65451318ece1d9430185ff0c1a10ec31c512f8bfe17e400b801b0a4944b61858cfca25703e400347c9913e1f2288cc011000d1e0644f87808fef21e43fb46c18d822c9a559c7670ec644645595129a23e0fa2893c7eb224b215c41951239a82090c6f8512188960fb488fc82b102b227c40a511d8d36389288dc69b062233e288cc7670ec619043218b2295672acc31e8ab0a22f37fc34d8dfaa22b441c7125109a2123652889c27d08ce44460d980729a9709e46a5510f80b2001a886cd2d0d3634a2885c3d107920d7a884c69b1b2d207e450881ea20f1a6c7145105911a1f9a881c27b08ce2b2a880c5430a113396015802f19c91f5e45087d6a1ff33d41518cdaa1fb0a8c13950fb89c20b34312868ca1f3180c2ff84050871) (ReplayFast.packedGroup 6 0x2caa344c29d0c0617fc2fc868907de124424d805d0a4a03e488c46898ec21d9c5b0876516c61a2453d8623065a128c019829d0ec62d943ab86030bfe17e41ee83d716ae1abc2a785930dd2224c3b9884123ca18fc55b91ff11f200e44a8817b22ce040407a851907c2124424d805d011e001a8f2c7630ec22d943b28b6316ae1abc14e8e1a8d130a7434491e51c35479e07d8006822b1d843b28b630ec62d943ab8011022a001c08d8119165626fc1948dd2a3cb0a743b0876516c61d8c5b286030bfe17e435786b116ae2cac1f785250922126c008811b226301740034689894600cc14e87610eca2d8c3b38b610ec62d9430185ff0bf218fc9008ab723fe23e434484910936110c02e8067011e024430f89bf1bbe2d5c08a8c2f0d62149459590f98236001a08ac4a300661d843b28b630bfe0f741eb855712a205ec08a8006985f1d8c3b08b6506ee166c3b38b6109ca0b3c106876516c61d5c1ee8c2e9bbf1d8c3b08b6506ee166c3b38b6109ca0b3c106876516c61d5c1ee86af0a9e30be3748893112a1dcc3ba87b50f1e217c0e280df0bd205f40f1809f23862882344c7610ece2d843b18b650c7e2adc90084a300661d945b187570bfe17e41ee83d707a20f841f78b570d5e153c2c986890c3e1ba4449877310821464080817b12a204148984689894600cc30185ff07b60f5c8ef452b8c36099a251c29d0ec21d945b1876716c21d8c5b283db07ae1a2430f862314f6128c61782690c7e2adc10f8b2b0d6230da251c7610ece2d843b28b630d12188c53d861f053a1d8c5b2875724164824026804b12a223e4105855709ca377c5a785970c7a46e403380e30f1a1e3c3c887930ee61dd43bb8779106e1e94430888708de11b40b585e90d160f842518b5521f22d7436b852b1c3946e63b0876716c21d8c5b2863d053a0f6c1e88c6300da479a6efc7610ece2d843b28b630d12188c53d804b11f201344a880452412482c14e86030bf20f741e88ddf0936125c1f791b923ca2adc03489bf23d60754902c063000d46e63b1876116ca1d945b18b570d5e31aa6efc7610ece2d84272876516c6155c10585f907ba0f4403380e30f1a1e3c3c887730eea1ddc3da87a5101a21840b6816b020207ac4df807d2372074a0f5c1330ec61d845b287570be20f741e4859b06ee17a40e283bf03d605f40ff8a208d130a743b0876716c21d8c5b286030bf21a2431f863d156e2d3c9008ddf240e126c0338089012223e44df820d059e166c1bb8bfd0f1a1dcc3da9205038d48063b0876716c21d8c5b2863d169e18fc55b829d0eca2d8c2ff83dd07b60f5c1e8832d065e0ca49048a7b12a22cac10f817b22ce048414b80f522e5377e3b0876516c62d5c3b18b650d5e30dc3b0876516c62d5c2a7876316ca1abc3ab86e9112a1dd43c7876716c21a2431e8b4f0c7e2adc14e86030bf2482c5fe849b086a382a5fec067011223e410692008d130a743b0876516c61d9c5b0876316ca1d5c6178e03085a10d4905868911021dd444a920917fa2d5c357854f0dd12ff63b0876516c60a7461792091c0610b421a876716c2482c34488810eea1f6c6ef8bfd0aae25440268a7b005e092a904c32d065e29ec026895097fb0a746178e03085a10d43b0876716c2482c34488810eea22543d28bfd0eca2d8c3b18b650eae17fc2fc86e90dce1ac49048525165605ac09189508d130a743b0876716c21d5c30185f90be21a3c34484dd09b2139432f8b4f16aa23e424d80e509a9482e16682cf14f6012c47c520982661adc14e87610bfe17c4701842d1bbe15242968b5ca40f0a743b0876716c21d8c5b283ef169e18f461784351c0548162ff85f924070404292520189ca038a8fcc2cf09ca1a3a8c8c3710e5544c64df809103ad374e1bb859b0dd21cac5a2c8930bcf229c452429d8ece1d8c32a8657168a18ec3b0876516c62d845b287570bf20f741e8829d14f60cb416685e70202374c89886e9112622543b98775114a220434785df09ca1cac47c8377011247e2898c5e702021d9c3b186550ec21d945b185ff0bf2153c2a98b57231e2d326e9c7630ec21d945b186a716c9179e3b0876516c60a7453d832d0ece1d8c32a8657168a2d943ab85ff07ba0f5c8c88b571ba6480490186e90d622cac2f3913123fe23e401c8951024605ea8ffc60307ba0f6c8ff5131981630ac29191308bcf1d843b38b61059a1d945b1832d168a18ec3ab8033049a1f6c3ee87750eee22043d3868f0bce1384272816d169a23e40248950a4071d5c3b1876116ca1d945b18b45053a29ec19691911ba62d5c3b38b61059a195431d86030bfe17842a585530d1e2d745a6888107de1dd43ed8409049a00cc21d52018ec21d9c5b082cd0eca2d8c19687630caa195c5a2863b0eae180c1ee83db112a22643ba877711021f74347824d09ca00cc47c91ff811203ca8c8c6af0a9e164c37485172322224a6e9c29d0ece1d8c32a845f0cae09d45a287610eca2d8c5b28b571ba633242918e0b1b8a1ac48f0d1ff07d9374e3b08b570eca2d8c22f876316ca1d9c3058639081e0fbc6e986b123c1374e90091d51b9a1a746e9520187ca47fe40e87d3043947f63e891ed90ae206a14ec76123da1d9c3b1865707ae0a748f151e19c6247548f0429d8ec21d945b18b4d0aa61d9c5b084e10ec62d1431d8b650eae)) (q (ReplayFast.packedGroup 6 0x180c1ee83db013a026c02c80f08393088c0098067042e1d943b08bc70ec62f2430185ff07ba0f6c1eb81c9122203c402c8a4113b6026c2cd8377043e2cbc1948b4d0202040c6654b4d841245f2520c22323921d843b18bc90ece2f140428cf0839347243b0876317921d9c5e281c9043e33c20e4c7670ec22f1427282cf041a088c03382170eca2f1c3b18bc90eae17fc1ee83d7165e0dc4194834b12c605ec08082f90ff21fec3b987750f1a20243db80df077e07248f789da8393027c3b083dd0392470c52081e11a510d2e3b28761178e0ca43b18bc906e21d9c5e282cf041a088c00982170eae17e41ee83d707a20f242ab8e030202040c4ed81d300b638c43b987f9114a0bd41a583bf10161dd444a86e50d6e06540038b7701f60b9418f809086971d843b18bc90eae2d34520819103262ddc5e1834b0b1e1c9a5a6c76107222d32718c7650ec22f1c194876317920dc43b38bc5059e08343ab8809077e06540038b77031a0e445204e038eca1d845e3855706521d8c5e483710ece2f1427282cf041a088c03382170eae17c41ee83c905f21fe43b9878d0f46202406f8169077e027c09981e704062902111d1c907b60f4414982229bbf155c0b6422384461d843b38bc523921d8c5e48cf195a218fc70d42238ec21d945e38767178a33c43108ba10c462a546ef891123921d8c5e485f907ba0f4435886af165e2ef410f822315a223e44ed812703ad377e30183dd07b6012c0794cf18ec21d945e3876317921a9c5aacb5517fa36ca665c17b12c530865b18d6897fb0f5c1e4860f0c1635c47188b63863a2d86186809096af1ac45974b558ec21d8c5e48765178e1a9c7054b4f87d247f410c4b4d832a2dda595c7b5114e1e8a55bc6231c152a063bb888294f7002414b49bf87b60f4414748f9836209d431f8069013a318a344c7670eca382c6a682610c710a766128c21082a30aa0f5c6e9083e22644428824822b0f6c1eb826504ce003400340918ece1d943b187610eae17fc2fc8b6516c22d8c08a8b4d09c2154c310868915022544105832f01222adc164863f0d1e22043ba87a5104607ac0b68a7b083d07ae0f580670ec22a044a88115169a180c1ee83db006600ec07988f883d71d843b38b61022a2d34270876516c618843b18b6501222adc31f875705921a3c441877710c2203444087750f4a21fc3b987ef0f6a0a7470d86b116560dd45408951065e082c344855307ae0f441418217060a0404093816903d626fa048c7610ece2d843b28b63022a2d34310829d0ec62d941ed83d116ae1ac45958091169e18f4701828f0ece1d9410f863894f70f8490140918ec21d945b18a8112a20cbc1058115169a154c3b38b6109c22d5453d8067012202244df88f9059e2ff43c6878f0f221dcc3ba87770f6a1e94406886103d605aa53dcb550ec21d945b1876316ca2d5c3588b2b15022544197876716c204545a686210aa6138414e86030bf20f6c1e8849b052e0f8410b821f083e29ec41482cd049a1dec3f04b578ec21d945b18a8112a20cbc3b38b61022a2d34310855309c20a743b18b650eae180c2fc8e1b0dd218f444c8b4f0eee20945aa841f16ae0f8424d4b558ec22a044a88115169a00cc01d91ff11f12a0634487610ece2d843b28b63022a2d343108553053a1d8c5b2875707b60f446658cf115020404091811f165626fc1b883290dd22d5444982970ee6085c8c14a818ec21d9c5b0876316ca0a746788e1b0c7a2d3c66586890bfe17e41ee83d70a4a05dc54080fd000e01fc8974cf18d121d843b28b630ec62d941eb83d10d622cac091830299971a243b0876716c21d945b18115169a188414e876316ca17fc2fc83dd07ae0f4455b863f1c06386c3588b2b02461494182817b001e30be130822696af019c3b0876716c21d945b18115169a18842a984e10eae0cbc37488950eea2d54105878f137e021447c82cf01c52d5603387610ece2d843b28b63022a2d3431085530ec62d943ab8dd3185e18f447c8089169d1a263b0876516c604543b18b6516ae1abc34483f90006005400c912e8d131d8c3b08b650eca2d8c5ab86af0ece2d8408a8b4d0c420a7430185f907ae1a245a7849b00ce386c31f8ab70112024447c89bf1bbe0cb419491e314f51a2631e83e31b8d045614e87610eca2d8c3b38b610ec62d943448b4f0c7a04545ab84a38d5e386a08ac603094600cc2ff8ccb0882187c08a83e10ec21d9c5b08689169e13743b18b650c7a165c3b28b630eae0f741ed83d707a22d54033846f106e20e43b9877710fe22ac34783b905920b34167872b156e29ec47c86b101e22cac3f6811b0355332e08a829d0ec21d9c5b0876316ca1a245a7863d094600cc3b28b6307b60f5c2128e030c4614ac53d4b558ec21a245a784a30066180c1ee83db16a904563b08689169e128c019860307ba0f6c08a8b5581e646e447c41159996128c01985ff0c0610ec5aa81149997128c01985ff0c0610ec3b0876716c21d8c5b28689169e18f414e83dd07ae332c0bd895102c633c407e854302b52d563b0876716c21d8c5b28689169e18f42518033053a180c1ee83db000a016c02c91c31a4203c46508a2111f2076c0538cf116aa10140af41158022128c01985ff0c06110c30f87610ece2d843b18b650d122d3c31e876516c6001c08a811b0d62) (ReplayFast.packedGroup 6 0x166c0818bfd165605a20c8c1330ec61d843b38bef07a2332c885800700220f5c00982ff166a0dc466780090eca2fb406e8969065e155c10587570c060f741ed81f901e224540c88169198231d460587a50612034c3ba82e590160efa0c8c7670ec2332c885800707a200441eb801305fe2cd406e89690ec62fbc08189eb011602340c88193039219745c88be70e1e2d5c37e82e5214d455667c8c3702c63332665c3dd00b2332a885c0ff0be20f741e49154831b17e41ee83d1031a074a667cdb70ece1d841eb83d10026004417f8d4f199e0bb459a50ff86c62e42672cce516aa43fc07e8006a1ff1d9c3b1876107ba0f6c1e4805900b6442c15991c3164a2974052891500f201dc0e4865d16ae36349008d6899cb2d543b0876701ba25a41eb83d119ca43fc885800723c60c0c3b38761166a1d8c3b0876717de1d945f686b112c5478e3b387610be20f741eb83c901ee478a903c13701212d563b0876701ba25a43b18bef0eca2fb42ff85f907ae0f440098011002a14941828bdf16aa2cd2885c7630ec21d9c5f785f90be20f441e4805900b6017489d83650b1232c45c886fd17cd43fe67287610ece03744b485f107ba0f5c1e4809f0406442a672cce519ae1d9c3b08cdb240231e49038b2521fe132c340520787b60f2430982b4a4031d9c3b083db0792027c15082b3164933966728cd6a3ff082c0b680e323df1e9444b878ea3c707fc885ca5d026e0c6c0484e1b97be049c59a41498ade2f9a08fc1010ec21d943b38bed01ba25a419785570416019c3b18bef19f205a435786b10f462f7c59a8773024e1ed45fe89ea81bb037408884a30ece1d840038e1b00b2016c08f89eb23c6051e3b187610ece2fbc3b28bed0d5e1ac45ef8123166904463b387610eca2fb40a281110292051c07d8a5d13d62f8c04886d70d7e34b40bf910b1721386e25187670ec2001c02c805b023e27ac70d91e2a3cb0a9c6b647fd91661ff28f1c7610ece0f748e18a5d07a20f24694817f06be2e4270dc7610ece1d8c5f7876517da0f5c1e888218d620c0c59a44a38bfe0f741eb8011001205ea06ec3db07ae0f441e480dd22fd04462fc83dd07a2044441080fb03a5047e3b187610ece2fbc3b28bed0bf20f741e8805b00fa01ec0e981c90cba2b6c08f864309462f7a06ec00901ba001c410c3dd07ae17fc07c817681bb0f741eb85ff02ee04043b187610ece2fbc3b28bed0be20f2402c820314ba03744f5811f00fa01ec5ef81c90cba2b6c357839d8c86386a06ec20700b6019c3b187610ece2fbc3b28bed0eae0f442cd837717fa1ed43b9880901ba2b6c4108aa1065a0b141df8395072202441ce8b9090431d843b2876717da01340238baf122a0b1c0f640dd8ec61d843b38bef0b36081c0338bfd0f761de445687b50ee620843c6837700ba016c02c80330eca2fb43ab86030be20f6c1e883c900ee01fc48a81c909be038c06e82c10596029c5928aa117b20acc02684cf04a62ebc1fe828f0aa6107431d91970e56078c36c86171a5907b63b387610ec62fbc2cd84e30eae154c104885d0bd216e45f188090f1a0ddc2ff83d701c6037c019803b03da25a41df9167064e053c04851c18ece1d8430185f907ba0f6c1e8849308a60184031845117ce03bc0ea91c317b224544f58a5d014e060463e51b990ca1ea26e4cd5f1b060a8c6f14d5b9afe37241518d5aa34b30dc20b8dcca3230184003403d8c4a00f28c1cddb1be2127c7034db38a460fe25fec377038d2ef63589190853b2ef414e8dbf083237124b1c3d7079233e46b88db30636258a549c7670ec22a4c3108bfc95271d9c3b08a93175d45f61ed83d723490d2e311834aa2c31d9c3b18656a26f446442d512f8bd244b63d2889710bd1dde3bb8790a23322cc3df4dc78342001a610c7630ec22f8430185ff1b8e0f8c5da84390c1e182c6104e3191521dd442185169c0705b459581c6911722844454cf1861e0242665c05b23852f0e0b780f502b52ef614e841b17792d5e3b387630ec22d5c5e18bee984336ac70e83d7079230825fec62715412a4e3118a92807b00f46154bc78ec61d843b28bf10ece2fbc30185ff08862ed4310803b18552f163b287630ec22fc435f8be49787190456e4b578ece1d845ab4bbd882e376a5d0c7670eca18e43b08bed12d22a845d78627007e30aa5bbcdb7225a35d25abc63d0c862b6a5aac6b1226d2b4618c86d683931d843b18bc9039247243b38bc516aa18fc4df8ad096ab07248e487650ec22f1c3b18bc907ae0f441808b571c352cbe21a83f6952b0fb4520d1fd0435258e18580908ef71dec3ca491187b607243b091c90ec62f243b38bc507a20a5c568863f1a8d0d2e01c8c2a8593076c64e41c98eca1d845e3876317921a9c0e4422382360c0a0e4c7650ec22f1c3b38bc503922a543118b548393088c03382170ec21d945e3876317921d9c5e2875703922e842a984e10c420b24568821f165e1ac41b883290dd2224c3b987f905ea2ff470542c9859218fc1ba82830d1e45843f741c98446019c10b87610ec62f243b38bc5039200cc0258911041a0b3c27280e30f1a1dcc3f7834b165e087c568863f06ea0a0a1a5c761039201344b1804b12221d945e3876317921ac41a541c98446004c3b08765178e1d8c5e483d707a2072435886af165e2ef410f91c113b7))) (q (q (ReplayFast.packedGroup 6 0x2ebc08f8217043e2b6c0348525058e0f841f781c909be463208fc3d707a20c1206ac5ff07ba0f5c06a8177028e33e206ac89301ba1d843b2876717da1d5c30183dd07b6047c5f1854b01aa2454079812f02de011c0248aa10c720cb46308cc90dce06cc0a840d58ec21d943b38bed023e2f8c2a58119166a224c42e87c10ec62fbc2cd820901ba1d5c0a781f107620cb41938aa1012205140a5816f14ba16e42f481f701aa034460141f191261d843b38119166a1d945f6811f17c6152c0a7885d10121f043b18bef06ee166c10480dd0eae0f441e483bf23ea051c0b786e50d7e02440a58a5d0b720e442f48b9106be05f40a881f101aa300a0a2c3dd07ae17fc0bd80330ec21d943b38bed0a9621743c6876317de166c1048757009a010c5d784e30bd2471407085b917ce027c52e81451b8e470a0a7c7670ec20f5c1e883bb05960b1c5508adb043e0bfc3b087650ece2fb43ab814702de0c24374411f8ec21d9c08c8b35112620243b18bef06ee082406e876517da1d5c30183dd07b605340a78a5d01220c9c1ca83bf023e051c0b7812301e62f7c48a854f05960b1c3748aa115b60c2630f917c823f1d843b38119166a1f0410480dd0eca2fb430185ff07ba0f6c1eb817b023e0c2448a804701de04bc31c809f199231840d981ee861303743b3876105960b1c550918115b5047e3b387610092013448a82cb1541046640487c10f461d8c3b0876717de0ddc10480dd0eca2fb43ab860307ba0f6c3588329023225a408f85d90a96154c5f18baf19f205340a78a5d01220e541df81f7013e03bc48a83090ece1d842ff83d707660b2c0678aa103ee013452e814d22cd0c263b087670eca2fb408f8553175e152c5f185d90f4604644b4832910121f043b18bef06ee082406e8757189205340a78a5d01220e541df81f70596034c550804d1805047e3b087670eca2fb43b18bef0d62037408f8c6a825f011c0248a92823f0f741eb87610ece1d945f687a3023225a42ff811f020205dc194876317de1ac43ab88930dca20243e083770412037430183db036605445f1814d029e2974048839503de0efc04f80cf025d054642e87c10ec61d843b38bef0b36082406e876517da1d5c30183dd07b61afc048814b14ba16e42f481f1013e0344097c0ef1229047e3b087650ece2fb4194876317de1ac43ab88930dd21e8c08c8969199a047c3b187610ece2fbc3b28bed0d6233e430f87610eca1d9c5f682eb0362037430183dd07b60f5c0b780f501e624540358911025e2a4c1348017226a001c29191c0825f180c2ff844300320fbc097411f8c3e1d843b2876717da0ca43b18bef0d620ddc2cd80dd07b60f5c6228c49169a05bc10b8c0304d2091c5504119865208242ab810302d103763b187610ece2fbc3b28bed00ce03744b4820b0aae0cbc08f8b3502320c2408c8b550ec21d9c0a88a5d01ba25a410585f907ba0f441ce81d302fa016c0ca89db000e2e44451819707221dfc5f387bf0b6a07ca1cec1190ec61d843b38bef0eca2fb408f8b350d622d541ce800701ea33e24edc7630ec21d9c5f7876517da047c59a86b106e22d543ab805b032a001c5c8819717ce163c37e872682331d8c3b0876717de1d945f6811f166a1ac45aa815114ba03744b4832f0aae019c3ab83d7079204cc09b8091063e1adc37288930ee61ed417b89eb2376046217bc20b0b36040c5fe41198ec21d943b38bed01ba25a419785570eae1d8c5f7811f166a1ac4099815114ba04dc04883d707920c7c35b86e511261dcc45287f906e22d542fc83dd07a2074c08082f7073a001c08c8d2917be164c39386f106aa43fa1cec7630ec21d9c5f7876517da047c59a86b100f601f456d865d073a0722405c17f17211f7668e86d91a590dd68fb8ccc823f3394307811e858b1e9c15fc8850fb907b61058e02823f1d843b3811f1542054452e876517da03744b483d707a20c0c0f6910b241107b60808b550ec21d9c0a88a5d0eca2fb406e8969065e155c105876317de1d5c1e883c9026603d40b480070f4a016c3ba835f10162e441b68391077e0b2c162891500ee2b6a08fc7610ece054452e8ce50eca2fb406e8969065e155c105876317de1d5c1eb91f5020245e456d8375023e04cc07a816902ae1e9411a8775164a202c1cb82bf077d047e3b0876707ae45e456d8ce507a20c04129860f042e47d40a88a5d01ba25a43b18bef0eca2fb48f181ed17be164c357811f235e481a0f6c7630ec21d9c5f78adb06ea04045aa815114ba03744b4820b00ce1d945f6811b024e001c4f589db00f2166c0e383ef122a1ed45d782c7114e07b2904c3d707920c7c048813719f233b436c8cfca3c71d843b38ce50c0617fc2218baf0c360a728d7c7630ec21d9c5f7837516aa054452e8ce50eca2fb406e8969065e155c10580670eae0f5c1e883c9046a2c941cb82bf077e202440587730eea1fbc44a827f0dca09ac35b8b91063e0d7c8d2c0fb235945561df816b1016064644b87a482a3332c3b387610ec62fbc3b28bed07ae0f441e4819122160c7c0a880070026004417f91e91669442e30c8ce49bcf46946f34ccf802246ba0c8cce50c32024466587610eca1d9c5f680dd12d20cbc2ab820b00ce1d8c5f785f907ba0f5c1e8910b000e004c008800905fe2cd43589155026606440e9830993d6) (ReplayFast.packedGroup 6 0x148c6358dcd1bf6124c23281c884ff02fc06a81330ec61d843b38bef06ee166c3b28bed0eae17fc2fc85f107ba0f5c1e486af0a9e0e740be81ff14ba06045f385890de21c9c45487751086145c080810504fd0e763b087650ece2fb42a7876317de1abc05f80d502660ddc2cd820901ba1d5c30185ff0bf20f741eb832712d205dc08081c30f6e1eec3ba8779108622b428c872b07c2124c0e4846918d50c9e2a78209065e041417cc16d1656070a0a4c00b000d02fe0a487670ec202fc2c18be685eb029c65040bf8ece1d8417a80d5026617c42d88bd907920f742da8a5d04061d8c5f7859b029205f422285db013e02dc48a80bf164a0b0417c877f109a15cc378856701fe018c0d881ad07a20d8217cc0d502661d8c3b0876717de0ddc2cd820907b60f5c1e883c90f161ecc07081c30066058c8bf896885eb1d8c3b0876717de0bd45c886fd05f10bd617a832686c70a3432b432787a20f241b0430987ae0f248d042f9829205f422287630ec21d9c5f783770b3608243b28bed0eae0f5c1e88571109a1dfc3d988a303861c9c080882085eb159c3b187610e1509fe0bb89688293035409987670ec61d842f883dd079207fc52e814917ce060413f870b1a6109fe3b187610ece2fbc1e883c90de21bf487f414981aa04cc3b087670bfe0f741eb814904fe25a40bb81471a5109fe3b087670eca2fb40a4876317de047c5ef86af1a51047e3b08767079217c406a813307ba07fc08f8a5c829f0ddc2cd8727168a1b920a4c7610ece0f242f880d502660f740ff8a5d02fe2e441e8858106c5047e09c84fb17c504663b387610032003c1f883f5175e2f7c08f814882230f441ed828d0ece1d8c0e4865d16ae351a06ac7630ec21d9c5f7859b01aa1dcc08887570eca2fb4452814f022203743b3876107b60f5c1e883c9052e2b6c08c827f189e09e462c427f82321d843b380dd07a20f6c088829715b609ec13e8d3682331d843b3811101aa1dcc452876317de166c3b28bed0eae04620f8c06f18c5053e31d8119977a47cc59a41118ec61d9c0a786550ece1d843b18bef0eca2fb41bb80d50ee622942cd8757029e18ec39586af17be2ef459a81110232003406e85ff0bf20fbc8e090f90a49053e0888119001a03543b988410ec61d843b38bef0b3603743b28bed0c0617e41ed83d1029e126c1f083ef17be1abc2a78519020a25a40268293044d053e0e481f1039203741ed83d1029e318a0f8c0dd0ece1d841ed83d100de0be20a7c29316ad044608c800d01aa1dcc45287630ec21d9c5f783770b3603743b28bed0eae180c2fc8baf02222f7c357872b0c760fe424d81c907c63732097c63b0c0617e41ed83d100c60a4c08dc49716ae0722088c119001a085c06a8773114a1fe43f787630ec21d9c5f783770b3603743b28bed0eae0f6c1e8811b03e2094c0a78b350d620ca45de81030e4e0bd431d89690222001c13f805f025e0be61498ada84ff1bc43b0876707a20f241b18b9106aa0d4c685411187ba0f5c08085ff022205da0f8c119001a03743b387610eca2fb430183dd07b62a4c31c8ced18c206cc0298d1d01de054602f91e6829f046c0a5c10123e904be3b187610ece2fbc1bb80dd0c060f741ed80ef122a01a41638c5504fe4804620411b8232003410b80d50ee61fe43da87630ec21d9c5f783770b36082406e876517da180c1ee83db07a20f245fe81c302fa051459a812f122a03bc0a5825304c247d408d811501620d7c4058a5c82971d9c3b28055152618e40918cc8825f1d9c3b080cb00d204bc56d41458d620ca417c412f801a087c029411981aa1dcc3da87630ec21d9c5f7859b041203743b28bed0c060f741ed80f3122a05145ef814b0d622cd40978bfd00d22b6c10f8119175e2e840918148823303743b087670c060f6c1ee80f3122a1d8c5f7859b041203543b987b502961d945f686b1166a04bc5fe806b122205145ef85ff023245d2097c7670ec205145ef860307b60f7406e80f3122a20dc3da876317de166c2ff85f907ae0404097817b0a4a25a41f083ef039201ac26f814f08dd052e3b3876101aa1dcc0a28bdf0c060f6c1ee80dd01e6245445287b50ec62fbc1bb859b0eae17fc1eb872b0c76052c080817b12d2040c59a812f0232110c1f781c900d6053e5ab8c03043e00e4550412f8ec21d9c1ee83d70bfe04040bd896902062cd430183db01ba03cc48a8baf174204bc10f806915b5052e3b087670c060f6c1ee80dd01e624543b18bef0b3608242fc8bfd00d6244424d83ef175e148c0a4c7610ece180c1ed83dd01ba03cc48a85ff07ae05ec605803b12d105163b087670c060f6c1ee80dd01e6245445288410f6a1d8c5f783770b3608243b28bed0eae17e4357854f0e5618ec08f8bfd0a3201ac1f0849b1221047e3b387610bfe0f741eb8101020a047a097c7610ece180c1ed83dd01ba03cc48a876317de0ddc2cd82090bfe0f5c0e38c03020200ec08fc17b12d104663b087670c060f6c1ee80dd01e6245406a8773106e1ed43b18bef06ee166c10485f90be204641f083ef039201ac26f81c508d605f489d844518e216240a441198c0617fc306843a81ab1d8c3b0876717de0ddc10480dd0eca2fb430185ff0bf20f741ed87a302322cd406a89690aae0cbc0b581690066040408280f317be245401c803b1542)) (q (ReplayFast.packedGroup 6 0x12a42948a5f17ba2f940a98201099e135403185830cbe116c343863b22a5144e64e87630ec2180c2f885bd0b6a078c5ee8be91a3a160c2674461817e1d8c3b08bb509c200cc3b28bf10aa604cc105832f02d61eac4098829083e0f843ab87a910ca226c374816107ba180c2ff85f907b6143c5f08525001603d4028800701de01e402e8bc908c237c20f5c7630ec22ed401983dd0be20f241018a5f112a25ac0f58e0b193a144c67641eb8ec21d8c44a896b176a00cc3b387650c72096c1308963150a07ac0058051137e001a0f5c7630ec21d945f8832f017e1d5c2ff85f907ae0f441828b3713b607ac66683e1020e27f2542c7610ec622544b585f107920f741018a5f176a00cc542868892c71d8c3b085f107920f741018a5f23e603e459b896313b62a1666985131901276e3b187610be20f241ee820314be0bcc65a8c750a2707a428949bf8c060f6c1ee80ef0ece1d8c3b085f1079201e403b805d1792458426782b316ae2ca434091dc912b1d8c3b085f107920f741018a5f040e02fc5da84e100661d9c3b287570bfe0f5c0bb800b104a18e412d8261008e245c167889501c21e4c4328887137e18ec8fc49bf99021d8c3b089bf15ba328413c8c88912b1d8c3b083db079202941598b28904b1d8c3b085f107920f741018a5f0c0632746ed8ced03b6347407b800700c6276a289c2070ec61d843b28bf10aa602fc31084e10eae17fc2fc85f1065e04e45f285490d6e1b9c44a88991136225c442886510be20943d485e9083e05b428983e114bb04044fec52517c127ae26a82bb13a527a615d8b2893b737c426784a117b9274e3b1876117ba02fc59486650ec61d845ee876716521a040548ca49363221c4d1c8650f25262e16784e501bd25a610181e914bd24562a48be4922303f42a1800719960562090c7630ec20f5c1e4812091cf0d2c55342c98ec61d84665805b00b2297c1648d1c919b11a424d8bc890430cb41978aa7009a25aa0f5c4e10c42154c0f54121863e20845b241138226048400341bf841a029c2de80df0f161e4445988850f7e1ee40fa83af037d00f601e8bb4914b150c0ac41198ece1d8c08c81c8912702fc3b187610c7e01a44f64841801e109c1fb48218ec61d845e2882117c920de07b8b5e906322b43ddc8650f75208609e8cfc90171d9c3b1861b0c1a184c32b8d6d1aca1a146b4480987c627a44e9818513150f8e1f18a3503022e2a3fdcd250d0a34723fcc0bf0ec61d844f689e913a61bf431e8e208fdf318468e81b319911ed602080f28eff0fbc24d477981fa44022a5c54b0ef20d541ab8d7c8ef336641a88dba8eeb061469847118ec61d8438847738ec61d842fc85f10e1a16222a5cd0b1a620d4c68745198bf20f441ee81d5017e1d8c3b0851913da18fc4d1451987ba470c30183db01de02fc3b187610a3218fc48b8b2917ba01a40548c408a3302fc3b08ad5156a27f456c86650302349208fc7670ec6072432e8b57023d11ae418868e87eb02fc3b28761172a188c54243e3830605fc52d41ab8ec206ac4d8439d9af2341c6a982f986ae09c20d5c7630ec22ca458f91f115f1064e0c18d30823f1d841ed83d118c60a4c08dc11b119a01bc473411b80d601b44d140dd9aca383c1868da681ab109c02840bf87a203742fc83dd0ec21d9c05f89eb03ae0354005811b03aa47ac3b18bef000e06540cd8b9117ce1bf43888e3481ab046c06e8c6b01aa1d843b3860307b60f7406e80f3122a046c2fc83d1017e27ac0ea81d70bfe30dc0668ca900be047c4b4803b175e06ac00c84930876130422e8193018506ae3b0876707ba03742fc83d1017e27ac0a2c1d500be47ac003411f81ba1d843b380bf13d647ac1e885f907ba047c0eb40d58ec21d9c30183db07ba03740798915023617e41e880bf13d607548f581d7186e31ac0668ca901aa017c550803912d2047e08e800682370f4406e85f907ba1d843b380bf13d6075c3b18bef0eca2fb435786b11c3503563b087670c060f6c1ee80dd01e6245406a83d10bf202fc4f581d703aa47ac3b18bef0eca2fb48c08b350d6230dc63580cd1952017c0038017051903560e480dd0ece1d8c3b08adb0cba2d5c8a140bf81ba1d8c3b0876717de1d945f6860307ba0f6c1eb83d107920354099811b01e645fc48a8969017e07240358c0300722a8463586b1166a460408cc65d16ae318a05fc7610eca1d9c5f683db07920f441eb80d50266046c8bf8969065e155c30183dd01ba03cc48a80bf0ec62fbc1bb859b02321abc3588bdf166a047c8d88baf174200ec601814500d204040d58ada8233180c06e80bf0bf2124c08c84970c761d843b2876717da0f6c1e483d107ae0354099811b22fe25a4197855707ba03cc48a81b10ec62fbc3ab8c371ba631ac0b1803b0072187c0348ccd175e2a8456d91b122fa04c213fc3090479046e3b08767006609fc5ef811b12d21d8c5f7859b06ee047c3b28bed0aae0cbc0a2810302962cd20a3cd1908ce31320a2c20905f1046e08f80bf01aa04cc3b187610ece2fbc1bb859b041203743b28bed0eae180c2ff85f907ba0f6c1eb83d102ee051c0918101166a070c3db87bb0eea1de43fd88ad028a1cac10b863b052e046a08fc0bf01aa04cc06e87670ec2180c2ff85f90be20f741eb83c902fa07fc52e818117ce047c4b48177028e) (ReplayFast.packedGroup 6 0x2f84292842503ce239a046c7610ec60f741eb85ff02f625ac3b28bf1017e00ec0f48c370f56302a01ec7610ec60f741eb85ff02f625ac10b8041017e17e41e881d7011a27b4082810317c22cdc29281bd00d201ac56e8bc9043e0fbc553860d007906f61f087630ec21d945f880bf07ae0f2460181e900722ed455383ef18a20462045c303166d01063b087630c060f6c1ee804101e2245c2ff808b037a1102045c08b0ec21d8c30183db07ba010407889170eca2fc405f8bb50c4206fc64e8c2b019a31820dfc7610ec6180c1ed83dd008203c448b81bd8c1e14a2046cc451816033463a408b80821d8c3b083dd0be20f240458a5f0406080466591a5199e0232045c1bd0022022c02e912a811706f408087630ec2022c4f68067017e180c1ed83dd008203c448b84e5059e17e42f884cf17ba06fc0be818117d244ec2c4424b88f6017404a41bd8ec61d8404589ed00ce180c1ed83dd008203c448b876517e202fc2ff83d702f625ac0de83e103d22ed4220824b007218bc553424b80821d843b1860307b60f740788917180e309405280a7112a2ca45ee867d186507a62ab84e5059e0834310803b01c6107c3ca8813105106f63b0876307ba0f5c2ff817b12d6180c2fc843b0a4a2ed45f0803b020a302a046c7630ec2180c2ff8015002610ec2548de71769022e3b187610bfe17e40f4808d14be06f400380150022022a046c7630ec20f742ff85f90be20f241018201199646946678015011702340458525137e2b720f4c0f907ba17e41e880ff03a506f63b087630c060f6c1ee804101e2245c05f87670be2017403d807d099e2b7432e8bc917ba190417a4085826e46745b2404587ba17e41e8810103d101063b187610eca2fc405f83dd0c0617fc2fc83d10066010430f86210c462ed4553815308720134025804512d6245c105832f0aae139404280e323fe1e4c3ca8791020221944098885101e219c3d3816b037a079c0f4d1bb03a5079e08087630ec20f5c1e889ed020a040c5f08b3707de0c1410f809c837b1d8c3b085f107920f74099820314be04043ab85f907a231040eb81e703d227b41df81bd0bd102163b08763017e1d945f880410c422ed43118aa70096245c026896b008a180c2ff861f0872054c01983dd0bf20f44033808504a6144c32f81310202075c4f6806902062b7410f8b368263019c05f84e50ec61d843b28bf112d6155c197820b0eae05b43d48865110e1a2c0f589ed112601ac56e8bc9043e0fbc59b813117c21acc66641eb87ba17e41e891eb03aa04bc003408580ce02fc3b087630eca2fc40208621176a188c553804b122e01344b580450c0617fc30f8439008e02140f591f3026304b48f5813083d7019c3b1876107b60f441f78bc900da0a3456e40858ec61d841eb83d1199a0c1465c8b3705de3302023c7630ec20f742fc83d707a204040eb830513da040c59b40418ec61d843b28bf1008e2084023815303d610d416687610ec6010448b820d00660214432879301c2038c466888910261f84441888511321ea43b28bf10eae092c553804d04c225ac2ab816d0dd2040425448cd80ce02fc3b187610eae180c2fc868d0d1e225431d88cd1b7d092e125822d0a5102163b087630082245c02381eb086a0b340a980330eca2fc405f87570fbe221c346865f0a2608b412d8aa7065a092a020c04703d610d40a980330ec61d843b28bf107ba180c1ed804101de012c0248067154e25ac196820b0aae24544b18be1137e2b7404289ed020a20940b6836f0f522cdc43291f30fbe085c12649bf8ec21d8c5e480bf0ece09d4320865d1841258e3b08763122a2f243b28bf10aae019c2ff85f90a4a040407c800700ea01dc4f68add0b320dcc0f649158ec61d843b28bf10aae019c2ff85f900f20224043800715ba27b41b9882517c203e42924825820a16540f642cd80661d8c3b0876517e202fc1ee86030bfe17e41ed85e10bbe139426e8917179203bc02580490112021c0338aa712d62b744f6832d06e607b40828a5c83d7011c0a980bf0ec61d843ab83dd0c0617fc2f883db193a10e46ed889503d61a3427284d909ba245c5ee8bc901de11ec26741eb8c0617fc0238439001e382c0a980330ec61d843b28bf107ae0f444418889110a204c3f081eb12d60134553832d049a085c166816f0d0f332418282f3166d0b361ee85ff07ae20940bb41eb8f4e22645fd8ddb0ec61d843b28bf10eae17fc2f8832f0aae1b9c0b586b70a5a04cc48a4153817e1d8c3b082cd059e2a9c0258916808f00cc3b187610eca2fc405f8757176a13842a981eb02a625ac0b786871c1632746ed8cc90f56107c4138865110e225434690fb059e2a9c0238916912b1d8c3b086030be2197c25584d517b91eae3b187610bfe17e41f0851513f91a1e3b0876302a625ac3b287670c72096c02389170a531824289c6030be20f6c1e489ea82a707ac09987630ec21d945f88bb50aa602fc27080330ece1d5c0b0820b065e05ac3d487ab10ca204c44d88290dd2107c1f081530c72096c13084a9001601444df913e89531d8c3b0876517e217fc2fc83d707a20c142928461966e1acc5f041538ec61d843b28bf10eae0cbc5da8553006607ac099820b02d61ea4432889b0dce02fc27087ab102620a420e8867110e0f7430185f10792327423085e90a26)))) (q (q (q (ReplayFast.packedGroup 6 0x83407087951026219c27e84ff17ca2fa42c691c4808f010401e809f0ec61d843b28bf1017e0f7430185ff0bf20f4402c805f03aa27b410481bf0c42188c5da8aa70882012c0198153009a245c4b584e5065e155c0708791110a1e9c0b681050206011c5f08b3707de087c08f4041817e1d8c3b0876517e201045da8621010a06fc00d800701fe02fc3b187610eca2fc45da86211a3a369c3b1876107a20f240b040418ec61d843b28bf1017e0f6c1eb84270082188c2958aa681131dcc3884041884e010400d87630ec2022455383d7044604045fd87630ec20f742ff85f1079206fc003883701ea07fc676813102f225aa098c7630ec2297c01e83fd07ae0f2409b813116ca10148ce80c8837f369c01e87630ec20f441e4805f037d05866c5835f02c1088e70587630ec20f5c1e88cc903d70c0c6d382f1166d0226020801b007a1d8c3b0876517e202fc1ee860307b60f5c1e8823f0452089c0f5896b0696245c07980890fda088c1fd41eb807a1d8c3b083dd0bfe0f5c1e883c902f6044c02f8da7037f0d7c68e8d8b02c30d445cb40418ec61d843b28bf1017e0f6c1eb8269154e188c042403d8082183401e408d8ec61d841ee85ff0bf20f5c1e8830502f612a42928b3712d633340838be0807b1d8c3b0876517e202fc0468623154e00f41ed83d7008204be30d8264811b00f4042ce0b1a8a1d8c3b083d707a20c046d382ef166d01267058d450ec61d841eb83d10d0d00f602087630ec21d945f880bf07ba180c1ed804901e2245c097803d176a18343108c9d019a0234630403d808218340df81610ec61d8401e8017010a03d4003812f0c060f6c1ee804901e2245c3b28bf1017e17fc1eb844304ce2a9c11482270c46048c64e83fb019a01fc63041bf8c3601020decca9193a1b6465641618ec61d84020896b0c361d843b1860307b60f7402480f1122e083401e8101010a04cc3b28bf10aae0cbc0b487a5112e1e3c3d48865110e04bc01c8aa700762ed400b80f5000e02fc27282cf00821d5c2f883d70792099c30f84250d1e1a340f5865f13160aec59489d30552134c02e8c54810b04bc3b087630c060f6c1ee804901e2245c106803d020201041fe85ff0be20f5c1e48179040625ac52f803b00722ed45538131080a2f744e980a7010a31e2098c7630ec21d945f88557065e0f5c1e48be5027216e467c81690f4222cc42385310d6e1b645e28ced16ca183c190412f809201043b187610eca2fc41ee85ff07ae04c40bc896b0aae0cbc0974131826230dc305869b187504c661b87630ec21d945f880bf07b60f5c61586230db22a9c61d82670a8e2b42097c0bf0ec21d8c30183db07ba0124078891709ca0b3c01e801702021d945f883c902c247fc097861f0c42188c5e38bb5154e04c432f82b9180e1d843b18b29054e3062097c049008218346154049807a040410b87630ec21d945f880bf006604bc0a981bd00960124553896b0c460cb40f3820b0aae0b140b641bd825e010421382cd02a600cc01e801702021d8c3b0876517e202fc3ab83db0792245c10681bd0c462a9c026825312d60b246b8832f0aae05b48ff8ca90f5207ac4328887037e1a2a164c7610ec604bc3b28bf1017e06f43118aa7009a25ac1298917041a010421382cd02a600cc01e801702021d5c1ed83c90dc21b7c0b691ff0f521e944328897110e1e3c07081eb0d16197c15d8b2905520a9c6a941eb80ce1d8c3b086030bf218ec0f5849b13da01ac5e441bd8ec21d8c48b820d025e010421382cd02a600cc01e8101042e1d945f880bf0eae06f432f868d1106222444288130f4e1f840f38aa7009a25ac1978dde83cf0cb412641bd808204bc216861b1c0e32743b1876107b60f240de8d64825f00cc01e801700820ff43b187610eca2fc405f875707b60f245da84e10c42154c20e882710ca221c3068c9d025e245c02982cf04a61a346b281bf8cbe06f615489e8825f0f7430183db01de023601e80170082180c2f880f9011a001c206805d23510236020860d017e1d8c3b0876517e22ed4310803d002e03e42a18007059233b201ec21700821d8c3b0876517e202fc1ee860307b60f5c1e8803d122e03c4077800d025e2ed43108689037a183404641bd87ee02248bb412f8ec61d843b28bf1017e109c216804b011a2adc553403d80821d8c3b0876517e202fc1ee85ff0bf20f4401e800d037a075c4f6812f084e10b4292808d17c2382c6668c6b0212188c0348b37154e087c56e412f8ec61d841e885f907ba00f400681bd03ae27b401980bf09ca032c02083fd0eca2fc43ab85ff07ae2ed402880530c42154c0bb82610fde107407d8827000e2194097888723f106f601980bf09ca0b3c106804107fa1d8c3b0876517e2019c07187950f22204c442886710521e9c0de8bb50c42154c20e41bd806601043b187610eca2fc405f875707ba17fc2fc85f10792109c216852517c2153c0df808d1952382c6e686230a222a9c2f4804d12d62444197896902d502363b187610eca2fc40df87ab1b8a1b6430b8dd0807b01043b187610eca2fc42ff85f907ae0f4401e8067002602345da81bd199a079c212852505eb2f840f4c6b30115079e3b187610eca2fc40dfc61706e906f63b1876100ce02345da83dd07ae17fc0bd896b019601043b28bf1017e17e402289ed020a) (ReplayFast.packedGroup 6 0x322402e8d87053e362c6bf87670ec2180c2ff85f107b60f246c884d30572129c1938d8308721054196cafb1752198c5d2432787b601641e482b907ae0f4430d8617058b45ac1628d9685b70a7c6c58d7f0ece1d8c30185f907b60f5c1e883c918b20b6c6c3849308ca19540e48d8d05260c9c309861b0c2e36448b582b51b2e1a14582873922ae366402f913a864f362c6bf87670ec6180c2ff8d83087210545cf8ac50c7e2e7217ac7670ec619546c681c907b60f246c88685093e199c6c1804716090b6e14f8d8b0eca1d841ee86030bf20f6c1eb83d10792018403180ef1912075417a820305b6364415c84ab1b06186c30b916b1b2e455c89d8d990e7244f459342f58bf20f441ee806303aa0f6c301806101de316414f8d8b1afe1d9c3b187610bfe0f2422884550caa1c2c6c682931b320d94234811f05ea12fc6c18439082a2e6c5cf86fd16cd0bd630185f11b22135439c86171b2d0b6e6858c8907ba470c6c58d7f0c0617fc1ed83c90406364415c82c91aa6186c6c18439082a0b3651b890485930f748e183d10792455c89d8a0513560d940bf8aee853f35fc3b086030be20f6c1eb83d107921824306860f0c160ad46c88d8322d6365c1628c590592361c0308063191213548ab913b09560a7a164c7670c0617e42f88445093e11942668493177207243318b02858b36443b086030be2017402c805b1b0e134c64491572276129c14fcb130e723662111c5f90bfe14941eb83d1060a1d946628df11bfe37046a08dfb05e6145436c8b3284071d9c3b083db07921a0430a82b283d700ec163806923fd07a616d80ee837f19ac224912510f5065e2e38754832b2ba43608b16831b10f42fe843e82f313bc2cf860682c31d7c346414d84260534101415389ea03ba0a2c21103ad04c616d829282430ddc3944119801e2cba088c55b0b9613a430340f78bd244dc0fb40f3841a01ac2cc81c681cf08241b98069038d023617782f31e85022e19785570bd244b40b4404581ce09740294041801644aa01ec0450082023401e805922550106046803d00b2027c3b18761017e0f742fc83d1008200cc0728007122e022c10682cf09ca03844f6878b03a606540c68197116605f45cb8a5f17d21efc1c885b503e901061eb83d10ec21d8c2ff80410bf214945f0876517e207a43b0876307ba0f5c2ff817b12d601042fc852517c202341e88c37199a04140b189ed19f246940e9408d8082002400980110119011602087630ec20f6c1e8804501e60034005828d09522b746a68c6b04ee3652079c5f90c0601040798493007a018402280330ec61d841e883c9000e47ac4f680f706be2e5c386854a811701043b187610bfe17e41eb83d10a4a2f840888109011504463b187610bfe01042fc852517c21d945f883d707a207a466640f780821d8c3b0876517e20f742ff85f907ae0f440be80fb01ee05dc292830312d62f8459b859506de0c9a079c03d008a1d8c3b083dd0bf20f6c1e88bc923920a4c56e8119022201bc006814513d9012670382a31ac901163b187610ece0f7430183db07a203cc48b80450092021632a829280931d843b18bc915ba01b408c40458c060f6c1ee80f3008200f42fc83c90926126c03080450982031430980478c360ad2022c63b017e1d843b1860307b60f74079891709ca0b3c1068041007a027c3b28bf10eae17fc1e4843b176a188414e91f90c1e182444382b510ca2ca43c98d5b1b92105c0704041807a027c3b18761017e1d9c3b2875707ba180c2ff85f907b60f5c1e880410c3e1834023804500b2017c03081d513da082404280f3122e0b3c272814b0c7647e444388650f2603844c5806b17920484024817b12d600ec0828bb5236a2f82090c1310241052e30185f907b60f441498497023d04c605f87610ec6180c1ed83dd007a011c022805907a217e43b287670082018404280f3122e1394167805f03aa27b4104860d0c3e2fc42f883c90c1e182431782b5099a2a9c5948bdd065a19946338d251ada36440dc829f22c504860238db2810b10d431c83f704c20d8c24b4049807a011c0228059188a33343b187610bf2017c1e883dd03aa27b4020860d0eca2fc430185ff07b60f5c079817b1816245c4b58039007601ac0348aa7176a2f2456e91b523021182023c7630ec21d945f883dd0c0617fc2fc83db07ae0f440078015003600640eb80f3060a05ec4f68917166e25ac0818ccd18161acc01d8be107e62ed2022c00701f2011402087630ec21d945f883dd0bfe0f5c1e88047199a10d40bd896b00920bd2022c0410ec61d841ee85ff0bf20f5c1e88101008e10d40bd896b00922f8408289ed008a075a024c4fd01fa182c090404780821d8c3b083dd0bfe0f5c1fc860b09fa03f4090817712d5010601e809f0ec61d843b28bf1017e180c2ff83d707a201040248be10a9e011c3108623176a2a9c220804b009a00cc0a9891712d6083427280e1065e1e4444287a702da0404083808a808f011c0428cc9003244aa042c7610ec601245f0876517e2382c359814b166d0126023808502620584024801b000d05860428131008e00640034131826203e466441319c161d8c3b083d707a204040f54085808e010401e809f0ec61d843b28bf1017e180c2ff86210c462ed4553844107de0fcc025803302a62f24003891709ba)) (q (ReplayFast.packedGroup 6 0x180c24b86870aa51b7e222814706ae1072360c61100ee11143b3876307b60f4413a82930caa117c224883310ae1fac1388345011210fe886835709510a7e30185f105b6134a03cc29f00f2018402f811b227601846fb805f1a3217e41e883dd00b2075403b87610be20f6c1e483650b12380426e82b5017210fa26ecd191c020d5c2fc85f10b121d8c26e87391bfe18646b182a30ccb2bc437a8af689bb1d8405f81ab0cca2dfa08dc6150c26358c0178dd680f30a7c03b87670ec61d841ee86030bf20f6c1e883c904060ae46528c9900ba018c0778c4103aa137432b8ca104f6046c360870b08a6047c03c8acc8d8331f43b083d1079232c41b2835715522b0c3338abc82371d9c3b0811b1566199c3318ad289bb018c63e83dd238617e41e8805d03aa01dc3b387630ec20f6c1e482750526195423c845f08a632443858cb106ca0d5c40482710e721fac65688570c16185c40d8c9d192a0bd620a83e8853f137417a805f22760a7a359cc6704f6385a344c253044d144663384671c2d0a7e34485f907a20f7402c805f03aa1d9c3b186570c06111424b8077000217c41ed83c906ca162435986c10a260a7c28c82b5016602e430c8510853f1d9c3b186570c0611142fc849703920a7c16446c183921d9c5df8b71176e198427e46b3888a17e42f8858907a20f740ea87670ec210740a383570ade2de45c289cb17162afc330806f18cd1a2602f80590ece1d8c32b807700021d843088681016602e489d8511888a17e41e883dd03aa052c30184970ec617c41e483650b1214442a986870d121bd43818b748d131d9c3b18bbf13ae2f0447c890e8d0f2aec3818aca8aa711142fc85f10b12180c24b8c711a623884881827b157606144fc4511888a17e42f8858907a20f740ea8603092e1d9c3b1841d0a22051c1ab856f0a9f2e144e58b8911f223fa0a3c1471a41144622285f90be216243b184e10ade4432270cabf0dee2b5a20ecc7108ce388217ac4dd088a01dc1ed83c905b60ae465282f500b644ec03b84dd07b6111416d83c90572329417a805b18fa17e42f883d108390bd63b387630cae328422286030bf20bd424b8c41054609ec2338aaa89bb138402d913b09c2016402d8c7d09ba111403b85f90be20f441e4841d86ca1624658841d06ae15bc5bc44e189ba09d403b87670ec61d841ed83d10526195422f84e10a221c3438583450ace14c68ae82708a23017c3b3876307b60f44149865508be137413a80770792144414c82b504de186c30c87eb10ae20cc2258449221a15bc8ed45118bf2017c1e883c906ca0f740ea87670ec60f6c149865508be137413a80770a5620cc42b87eb0a2114ae22285f90be2162422584490a26146628c85298cce199405f45198ece06ac3308af3135e1c0c0c945139a4a15bc71645118a9609c227fc39d054613f669283571c59138603b84450eca1d841ed83c900ca0ae4652834b19621384224849f192a183430d8617190a32b40de82a30e722c9a270c0771066215c3f5826f22ae321430c91331959137613a8077088a1d9c3b1876107b60f4430882db0d02016402f8299052609bc32a87eb08be215c419844b0ace1c2c886856f095338dc34d8e3485eb180c2fc87670ec6195c24b85f1188232646428ca10c2a186c23384d3194a325424f82f488c31a846ff443f9012186421ec7391bfd109605380a9141510763b083db0792329463e8cb1093e15bc64a861b0c2e0aec6568739017e199458f42c998e21d9c3b186030bf2195c24b8e2108ce0bd2162c7670ec2292c523866314090a7e37a8bba80ef1d9c3b1829f00ee0b146c6865508f20b24032834b07e7366434e8d9486971d8c3b0870d03461c2a164c7670ec60b146c68655053e11e46c382c91b220f4430185f10792017c1a58d530c3618646c184cd1b2e127c1f9835f01110fce6858d870ec217e42f88d990b1215bc39c8bd2869717e41e883dd00ee017c0ea8d0b0ece1d8c1628d8d0caa0a7c23c8d87059236442f883db079208b489d82b51b320d942c4856f06961ce46cb8617005e360a1a5c05f0ec202fc0d588090cca02ec5e942c98ece1d8c1628d8d0caa0a7c23c861105b6365c02f82c8858b01dc62c87670ec6180c2fc85f107b60f4431d8293058a0d2c6c3849705b6119c02f8d0b227636642c4856f17822efc31f8aca86970b143088d9700c60b2689d86a11b310b161ed807707a218ec149829f00021d8c3b083dd0bf20f5c1e48d91058a01840318c890572342c0ea83f30696114c38585191b321ce46cb86190c2e45ac6c184ab05910d2e64483db07ba180c07783d10c760a4c3b3811f083a360c25582f51566198c1a59158883b1d9c1ed83d707a20f24306861b1082362c8b58c1904ce1a148ab824514cd0fce03080010c0617c422884d506eb101c1fb42c59b220f6c1e8863b0526316430185f90be2361c24b846707ee0b1417a840709990bd60e487670ec601e45dc42c59b220bd424f8d8b0c1a360a03cc661159218fc5dd4077853e180c2f883db07ae0f441e4805d00b2361c64482db1b22134c15c84a7064e363403b86851b16183c30582c480ef332c3b38763161a291c5eb80a5122601e403b8bb90697190c56943278ece1d8c246865485b7180c2f88326853f180c2f882db00ba016414f8327a366080a14fc2db00b2) (ReplayFast.packedGroup 6 0x13f4135835705463484683860f0c3602ec3fd8d15093e2b4a042c079053217e42f8858907a20f241b2827500fa051c13887eb10ae20cc0a5852b232602120a5c14b089a144c2b782a31a0e1864886414b8ece1d8c3b0844717162e145c486670c7a385a0a3c7670eca1d8c27e8357054634846838d290c1e186438c87dd0ff62faa03ec07907a20f241b287671c5a38841518d790c1e186c05d8e1323b61a142a58b7a80f30a641e883c906ca1d9c3b187610c0617fc1ed83d70c12185430886130d02127403c807d0caa195c193828b08be09d421c8265028e380468c8df11ac6448c1ab8a7c828f10fc8b4407d8c2218241e883c906ca1d943b1807d1c0234646f88dff1be60d5c6fd87190db22e4a03ec5f907a20f241b286110ec217c42c48763095201f405e856f1716046e3798b88817b1a84696408986ae4432042c76303922dd437a8b7080f30a643b387610d02127416d876300f2195432b845f04ea01f48b4811a80fb184421f40798bf20f441ee81d50be216241e483650ece1d8c30183db0526125c03c807d04d6021405e86f501122e3c5ba86411be502f63b389cb170a2dc432081f081131d8c20e86f516e90216638827b1c4101f630185f9092e17c42c4876300fa2afc5608abb083a1bd4700407d8c0617e424b83d107ba07542f8858900fa051c36f83571c0101f63438acb0326266a03cc6030bf2125c1e883dd03aa17c42c483c906ca1d840a581c90ff202dc1f1814680ef01dc1a5913a80ef022403c807680f71d8401e8b1f0dfa2be203cc0631c021a746fd407787b601e404f83c903360ae403b80010ece1d8c1ee86030bf217c41e8836500f6195c03e805d01de07540d184d508a2115430d811f010a02f4153854b0591068e2fc83d107ba01740ea809f07b6180c07783c906ca470c15c80010ece1d8c162845309ba0a9c28c81ab034623bc4d58aef0eea01a463844dd8bf20f441ee81d51a4a13f4359899913ee060455f42c58bf20f441ee81d5013e0f6c30180ef07920d948e182b90ece1d8c08f8085054e068c1018b0d162223bc47c89aa8407198447880a71419068e5588661155902162fc83d107ba075427e8c670d662aec4cc806b11bd01f63b3876300f6195c1e883c906ca0f6c03c809f03360ae404480771a320a7c6fb8e0100ca37cc15384dd06ae2acc03e8aec80f701e404f87670ec60f6c1e8807b053e0174228808480f7068c1e883c906ca0f7403c809f23860f6c0cd82b900ee1d8c2fc807b00ba075410181ab0a9e14641628b1116161384577454f8ec638b427e86648a3306ac3b385190cc22c6a101c19b00f201dc15382a11c5a35b430c86a11c5101ee1e883c906ca0f6c03c809f03360ae404480771bee019403d84dc83471d9c3b185f90be20f6c1e8858908a60174042419b80f2027c03b80010ece1d8c3b083dd0c0617e41ed83d10792185416d82030cfa0174031845108aa03bc0ea86550e160a4c1b2811f017a066c15081a305932bcc4d38af711f223aa0d1c079013e0b6c3b1820300c611543b0870b0a95066e62a827b1ad102f61ee809f238602f41508aab155e27d45548ab3030a348205ec7631af202f4683408980f2027c03b87670ec61d841ed83c9088a022416d82b90aa6016c1a5819b0346195c2a786c10d660a9c1648b1316221bd458546c18ec21dcc56a41a38aa6016c03c809f088a0b6c03b87670ec60f6c1e882750526195422f81a30d8211220d1c079013e111416d84a70942378c30b9114833701e404f83db07ba180c2a9805b01de0d2c1e4844505b60ae404480770ece1d8c1e8819b03461c4432b814b0a9e1dcc35982c90eea0a9c577477584d61bdc58847738c0611142fc84970ece2b245698aad0cc614422a7c55300b6180c22285f90ece1d8c32b849707b601e404f83c905b60ae403b84a70a9e144435982a115551c4622285530ace016c03c809f05b601dc3b3876307b60f4413a82930caa117c22586c19066215c3f5826f054e0a846b68e250c32441a2a9c079013e111416d808900ee44ec27f454f894e12846b6861b1bc513fe1ed809f07920ae422285f90be20f441b2858909fe153c5778b79054e144a2a7c4450bf217c42c483dd013e470c2538513145a02bc57844ff888a17e42f8858907ba027c8e187630ec213f415384a7058a2c4c5888b0b09c31bdc3ba407989c2017c89d80788177180c2f886150c36133203cc4e100c2016430185f907a2017c03c80891a320f740ea80bb0ec217c41e483650b123804404811b1bee133439c86171bfd138603c808900ee1d9c3b1876107ba180c2fc83db07a20f2464c805d00c6114422a80ef1882075463e86550e160a4c6508cb106ca047c13d80bd86ae138437a8ac08113127403b80010ece1d8c30185f1088a0a7c02c805f016a02ec05e8553099a186c2a78077088a1d9c3b183db07a209d4149865508be112441988570fd609c41378345011213fa2a9c07700021d9c3b186c10a9f195c89d854e8a63119c13d85308a9f11142fc83d107ba07540a58603092e1d9c3b185f107920d942c487110aa6153c20e88fd13862dcc47c8b74883b11140a3856f0839153e3b387630a9d154e3888603088a17e424b876304d61b7c58386f70aa51c4622285f90be216243b18711028e10742b784e08e2311142fc85f10b12))) (q (q (ReplayFast.packedGroup 6 0x18845394079996218443508cac808f1d943b0804700f232246cc8d8700fa3644040860f0c36186405d8d8b1b06365c24f8739227a2f6a040cd911b0e01dc30185f107b60f5c1e883c922d60ad404086171b06133424f81f119b61d9c1ed83d707a20f248b78309061602445a98ae2810336446cb87391b2e0f6c1e483d707a245ac5b1916e80f3011c03c8c991c02020430c84608103064c6fb80770c0617c41ed83c9056a358c15180810c2e13340f88ce91c020f441e483611b460c241a9830b15c102060c98df71ac60a8c1ed83c9056a380403b8dff010218340a38df08103180c2ff85f107ae0f2426681f10a920c840ca4079808e064c30185f100f2185c2668081064d0f8e3b1876116262c4437b86f5229d0c9e1ed83c90326186415a86030be2185c266860b07a20d8407f814b087a472c19383e3093e1a946cf43278c0617c426691830593369c1a98aee858b2a5c54c86211511068e3b2876115262a92040c6190102182c02480770792185c3b383d106c203fc08a814b23960a8c2948d57064e0d4c3318b7a810338b41518d7880f3011c0c981a300f2183c30d80bb058a107421f823b046e1d842ff85f107a20f241b080810a9213741a5839d0e720fd41a98d9f19be127c16444dda3b613746dd408180ee07e406180fb00ee17e41e88007034a055c040811d028913766f685ff0be2152468084558a5a0c3c5a8443f8176186c03b85ff0be20f5c1e481f10a920c7c0ca443d9c26476c1f141958eca1d840ca441d811238da1f1c7670eca2c3c586862115f50e766f18cf51b5e14b41a9830f16790d2e7038ced1b4e1ce467842c58c3601dc14c81f101120b12193c7650ec22a4c5ed42c58be217fc2a487670ec238b471b8ded23b634042968bcf0cc62f2a03cc0470326068c03b87650ec2180c2ff85f107b60f5c1e482b5095201e430684cd03e2152419082c5064e06560ca834b0d7a1aec572434b8ec21d940ca80910d7e2c62193c3d7079201dc0f883211bd62ddc57142c587ae0f2403b83db056a07c419085f10bfe15240d582c51b910b262968bce858b1d841e883c906c20b1415185290e72355c1a98b7e858b35b46d78cf5061a0d4c2968b3c83e307e4064407989521a8403c414787b60f240c982b500ee1d943b083d707a20d8418e81470e7202fc593862314d603fc08a41479ada36bc186835315c101e60c983db07920ad425481f100f238a43b3876107ae0f441e48361063a36dc1a98af915e62b843308685028e02f214fc8a110ed09ae1eb83c9063a037404841f1832612a435081aa837b2d045a1862314e106ae71482a31ae9068e3b2876107b60f24658829f194a32b415c87390346455c2948c8517b6183c0de41a38eca1d845938b13093e325430681bc833701dc2ff85f101fe14240d781f90a91064e3088089095105565f58a9f0c4e2eb20a5c0770c0617fc21c91490881051e3b387630caa195c22f827522d102f66b48e1d061a36aa044c6a10d4a36da042c7030dfa00f203cc6a11c1d011e2fc85f107b60f441e483650b1201e40238d991b0e342c2b780851b22022430d8617056a02f46cb40899b22361c3b187610c0617c46c184cd093e052c5e986f717a102163088146808f17e42f8858907a20f241b28763010a011c7008d1906ae02246f881550cca01ea0aacdf707b60f2415a82370c3210f41fa40899bee0f6c1e4860f0c160ad405e8dfe808f02141e883c906ca1d9c3b183db008e022432a865708be464c13a826f0fd6215c4198449089614ac289856f056a127c30d8d148113011c04285f90be216241e883c906ca1d9c1ed80890c1a186c30b82b500f6153c39c8e1d1c1e34b434283570335022602380850bf217c42c483d107920d9430184cd0112052c3b083db07921a846f58619056a2bc437f8af881130f441e4836507b613f41ab8d211a2a127c04487fb0c1e182c15a8d2d017b1ce403d4047810a0f441e483650ece1d8c1ed80bd1c42195432b845f232609d413787eb10ae20cc224852b008e476a05ec0851c5a0f441e483650ece0f6c05e82730fd6215c41981550c1a186c70982b50d0a2bca0aac7670ec6180c2f884cd23b62df45bd863d089102f60428e2d1a6217e42f885890ece1d941ee83db079202f4306861b0c2e384c15a8e370d0a2c6c05f8b21030a1aec35e8a0d162a2b9c0aa81fe817b38b43b287610c0617fc2f883db079213348ed80890d0a384c307860b056a38dc5878b1316161aec35e818516122b8c50281550a9102263b387630cd606fc5eb88770c861daa042c611222e17e42f88589010a18441e883c906ca1d9c3b1808904e61fac42b8833017a15bc2258b851712117c31e91d2810b184c6f68615005e35e203cc5f90be216241e883c906ca01e46cc8d871a1615bc03e8d910a52064c0428b788327180c2f884cd0c2e051e3508d96810b14a43b091590dee2f4a03ec611221101e614c83d107920d943b3876300f2021403e86550cae117c8c982750a5620cc42b87eb04e213f4151839d0c3210fa042c5f90be216247008d191bee0d5c15185291ac602ec0a5407d80f217e42f8858907a20f241b287670c06021403e814703260a8c294814b099a02ec4058d07033715bc5c241938ece1d8c70b8513157e2e1431f8b8882971d8c3b08b7916fe1bd45be41478ece) (ReplayFast.packedGroup 6 0x1e45898b1115de032437b860b06c638da043c3d107920d8401e8147034617c4301809f09aa0f6c159854b010e2bba0a3c609028d03261ce8d64817b37fc71b83e31b2d021e01e8081804e032203dc3db079200f404f82b307ae0f4403d807d0346012c04084070c2e365c18e8db723aa0d841938e3681030f6c1e4803d013e0acc03d807d0346012c30f80770c0617c426a861d058a01e422e8193029501f61ed83c9007a027c15987670ec2184434082db1b2e35d46db819b061a0a8471b8353017901ee1ed83c9007a027c15983d70d6e0c7403d86130346012c204819480f706f435b83c907ae0c7430f83db007a027c15980770be2187416d819b061a02042a580470b06116c0d781ad02960534043807b009601f41178057087e1af46af8c1508321182040c03d013e187c35b861d05b60c340cd81bd07920f5c18e83db05661d941fa814b009601f453e843f0d7a02043128b6c837b1adc1e483d7063a1d9c3b287630ec20f4407e80ff01060d7c386854b037911863b2876317621bd45d5443f9b320a846bc443d87ba180c1ed80f1001203ba20ec47b08b109fe07e827e87e7186c307814a83931d9c0e483f30c4e188c5d243f38ece1d945ea8625174d0e76013803c86c70c741a5cae30eca1d8458986bd161d0c363b187610b021c2a117c7670eca1d8c03e822f061a1af45518a9d03561bd46dd432786a607c2162c7670eca2994587862316190a6e707831d032909ae1eb83d105fe1d9c3b2876317aa2f5c8f48b3083af376c2558e0680971d9402541c98ece1d94162419b8ec61d841e883c906c20d7c2c3870a822b01dc08a40c99abe12ac6b64079833603246f1404b809601e4534862114c506ae54d86211515068e0d182a1055236420d1d1e51aa5021e1ee860307b6021c077419b894e12ac6eb40c9894237da042c61707920f5c18e860d0c2610242a18083019201f404241938eca1d8419341558ece1d84196411d8ade1132044c4a307ba17e41e8808880971d9c3b2804a819335e4709807d017f36ec1858d0081770d7c386403da3aa00f2041c0bb19ae2ddc1878d5680f701ec135403d807a0fca040c07b0ece1d9404086f714fa2e343138b6a81031d9c3b2876302a901ee3b28761017e2a4c0d18625176501e6311862515fd012e5908a670c4e2bf2023c5830a1100f603c804b008e01dc01e861b0c2e020403d83c907ae0c746528c85195a323439c8b60810301dc658807b898201262c1845c807b011c025807907a20f241b0803d00921864040808301920f6c1e482b900f632b2041c047009601e41e883c906c200f402480810c32032404140858696383a041c6030be21354646835301b9020630c80c91949012630c80c9196100f6023804b00f20f441e4836107b60ad48e88083007a182c02487630ec2064c08e87670ec602141a980810dee2c8c58e86610d0a2c446d5844f0ca902063b387650ec61d8430185ff017e2c9c3428621010236aa0c9c03d008e012c03c83d107920d841ed82b523a2020c30580490ece1d8c1518d5706a607243318b8f0dea160c5c240498ec61d846d3804906a6047657c8af70dea160c578403d808e012c03c83d107920d841ed82b5010647441eb861d063a187c01e807b1b6e0d4c05e81f080f71ce42c1807a807b0f241eb831d07b6012c15a83d106c201e4023844500ee06ac1518739190a355c01e809106a60c3c0c98cd7089e03ec0fc81ae8103020458040c98b06066a044c11d03ad01e606480790c3202220cece290bfe17c42a4839c819301e430c84a88103067432a40798096020403c80c907b60f2415a861f07a20d9403b87670eca1d8c3b083d70a960a6c57b8af515e62be437a862315e229841328267001a001c193c50101fa0c2436b429b809601e406491cb05461a946ab41c98c3e1d943b086030bfe02fc5ca803d0d0a18848ee8b6f033b11e421c40dd8a521d9c3b08b7b0cc62dfa064c617010735e40178dec80f30f6c1e4804b056a020430f83d106ca011c3b0861d010632c4652807918f9020e03b83dd0c0617c41ed83c90982117422c80c5019207fc0ce8543000e103404187b48103037430786190101037606e860b0c2e051e0a38d6481bb0f6c1e4804b056a0f441b28047088a01dc3b3876307ae0c742a580dd0c1a12a40c980bd0356372414d8d6d1aae1ce4048830f19ae03f4003803d004630548a9800d00120d8a01ec0bf007a1d9c3b18655039218f48ee40bd87920f5c18e87670ec61d8457c8af715e62b8437a8af1089e1954576863d01790a6e0d582a32239064e1e483d7063a1d840f881ab032635b439c852916fd07c63b387650ec22bbc57c8af515e62b8435e86611c51064e1e483d7063a1d9c3ab81ab05460a6c6d7830d01222d0459d873b09b21a3443e84b081bb0f241eb831d00920374570407986ae321465691570e722be2025c047009601e203ec7670eca01f44178b490c462d2a0a3c02f1bb5012e03b84c708ba160c30a83c90c220f5c18e83d106c218242a580810096051c0448d788097185430480770ece1d941ed83d716822d0c311862114e22ce408a8267033a012c06141478c26184430a860900ee02ec07e8007022a052c53e8243048a051c1868d3b001a30720a3cd4f001a30ea05dd11b16ed02060448e1280fb1d9c3b28a7714f2)) (q (ReplayFast.packedGroup 6 0x21a3c4c6b909f91e1e35b84fc8f07003412980548d130034344477d843e0a3a3bad14d08911dce179821a8ed70fa440a87e28dbf1b7c22446e18dc211823b3c5e7056d1cf64a6813914391b8654088b681e30b3c27283770b3608244568887094612a423084d10dc21cf4125404385aa03bc02180f0835f07240d7838302591d962ce85888ec7006c1fb43ab87560452026c04d068205ea3b0cc8f1922181a3abc58501fe141a3aac49f08911d4e6768ceb07bd1d462f391aa8e93118c1f6844b0a16159c283474781fa3e323a2c58501fe1422343c2750d0d1d0e19e8333022a055a39dc6d90c551cde23384631d790b7616e819a8e6b1c942c780868e67462c270466588361992398c27b00e11b7e36f88348d7f10d435f409d87da142c2834099813a000404c43a98e261c341d4819686ff1c54385837f03251cae1c281928e530ce40a347278e2e1cdc385471181f2148428346ff81fa1422374c6e90a0d1bbe2bb857d0c0d1bb600a83f68dd71c4c0c983c102991ba600183fa8dcf1a1431441cb834e08440e586068dcb051c31c46e387e6207236fc77104dd1b5e19780868d83090410c46bf801e0fe2359c49f08051a5e21e824a8d2b1eb4137469382de002c02a468fa23e1122346c27904391a2e150826e8d0f08fc11345ad86b60d741ef42fd85fa08aa1c5c5ad07160512245c48b07f5199623183e88c870334038464184f2189e12382188c070f6c3f543898712064a1bdc37b052517fe43188b88bf309ec233864a8be3006c11545e988ce11222e0c4610adf2a0415e45538412465a0f5c4e303d5080e3338202829f1d6c0a7408b8416022a2a7c75b1ba5152e2a8882482431d6c090452b8eba2ef2294c20917f9146602d8cce8a271d948e345118eba1ba2280c75d0dcd13fe3ae86e2838b08240e241c38412070a0e0c2090381071e10481c689fb1d643a344e18eb21d2226ec7590e8513663ac874481b7083406d44d78eba1b92071c20d01c5037e10680de89a31d7c347416d841605b20b4c20b02d105ae105816a89631d6c39344a98eb61caa251c75b0e5111863af868a887f204c3de443d90ca1f1a1fac8050f3d0fce402878884d7215c13543e390ae1ec21eec8570f390f6e42b878687af221441f43d1910a20e21e4c8850fe10efe44b8848873b225c4214363912e208a1a5c8a7109d00c64598030866322cc426432790f21eba186c8790f350c26446887085b722343c142c9914221a2162c8670bd10af643085e88577217c2f442b790ba17a214ec85b0bd10a6e42c85c084ff214c2e0426b90aa1702125c80f077d08be40683be84471ffc19840318efa00c20f9c20703e507d610381f483df081c0f740e1841a03820fbc20703ed065e3b0819683d308540f44153842a054a100c015049507fe00d83f8808b003402241fd841a262a0f8c75f23f1075e2af91b4833f083c0cf41d589de46c20e9c33b22f1074600b915a81db085407640eb842a03aa078c21501e1073e10881d281df085407741c9842207420dec211039d06be10881d48347083c0ff419d8ece1a5a0cdc7670d2906563b3869282f7084c0bd4177842605da0c9c7630e6905563b286ee829b1d843aa414b8eca1bb20a3c7650dd5047e10781fc822b083c10041138ec21d4a06ec7610ea103263b18732817f1d8c39840bd8b4246f2048c8970fb5022638b8712810f0efc2f4919f1021021640383be81070efc409881081030164072809680fb03ec0fc91d880f30aa41538ffa80ef135c2f784d080970adc1e282bc8093076c502404791661fd2021c009234900f61ed83d707a20f2403b803d013e012c02186130c1a186c30b82bb04ca099c048831d001a020c00380ff23aa068c1af854b15c1010e025803d013e01dc3b387630c0617e42f880470c1e185411b84d5008603fc024800707e601e403e82530442006c0098657053a124c0aa8b990a2237da03ec5f10c0600f404f80470c2a13540258239046e01dc021804900f218648ea807d069603fc003843d0c1e1d9c3b185f907b60f5c1e88269001e002c0048493044609ac14681450caa047c3318e170d82352c6c8407d9b2e38a415380bc80870f441e491d506c217c4301803d013e011c30a84d5009608e411b861900ee0f742ff83db07ae470c2a581f101ba364471684ff033a37dc07e815f02ae117400384fb0112010c0bd917b022644d2023c03d013e180c2f883db07a20f2415991d506c2021c30f8091008e0c2426a81a301021d8c3b08aef16262c4457186f7017e35e2023d1d5010e187c04883d107920d8401e809f0bfe17c4308807d05b61524042854b01fe011a048c04b01fa0452042c3c907ae0c743b285ff0be2020c2a48091167a1aec5a1407b9432029c47b404b807a027c30185f107b60f441e4807b0c1e185430d84d5057247541b0808501920fcc0258d8b03ae0b2470940c987b60f2401e809f00f6185415c827e810b01ec30a860f007a021403d861b0be2180c01e809f0c2a135403b80c901fe01241f98079039103261e883c923aa0d8403d861b0be2180c01e809f0c2a135430c854b01ba4452042cd8b054e381a03dc03d013e0f6c1eb83c9056601ec8ea80870c26183430b808503460a6a043c03d028e068c2f88603013e13541ed83c9056601dc3b1876107ae0f441b080870092) (q (ReplayFast.packedGroup 6 0x1c24383896112be16fc1cd85290f661eec45888ad09fa1a6c18c41418426084448f813b002200c40018001041e32dc0d381410b2a07020a0c213041e24a44ac84fb02b2256c0a08cb28383083c1088003000204ec0088031196e069c2c2801307aa0f3c2fd821303820c1405f89450d6a257a0e0c0310426084448f81c10f721ddc3db839d0f66446410789290a2e17642f0854703ea0ecc06f4547841e084c050892886331bc4383895f060f0ddc25840318062221409d80130022084c108891f0c0217ec18381090a4a2562183c3d5079e084c1828944827f18042f986190c361522018c13b00122214001820f042600c460f816319c2056409f8c1f02c633846ac802f0a8636f209fc213041e055c18c8d9b0d46373a018c001000604ec0098011001204fc3ec87d5020a040c1f58817103a207c44587d3043a0dcc45080030426083c01c813b001230340ab830702b20044009800107aa0f3c01880a1112900c62938039181a2fcc165832b042a083c1028c0501b6030c3c5878f134612740c8824b02d6155c018802f1846151c2658c3918621d043614031880600c2450c13b00221f5408288850c02083c2fd81350a4a28e244ac2ff141d1f5600080030276004c00880090fb200e409f83d504220f3c3ea8c1a8fb304fc1ea820f04220f3c1ec8213112e25e44c882630fb208d40ab89bb026e0bfc10889b505da33723ecc211041e25e409f83d5042a0f3c06089a9014a322c3eac2ff05da26d209fc3d5042a083c10883d9042630440b1803919a2055c09f89791322098c11a80c10faa26a209fc213041e30440b18cd102ae00e41ea821507b2040c09f8a6d141e098c11a80c115be1f560528c7e827f0f541e782fe82770854107813f11aa08444bc87d90276285445088a713e208d450180010182028c61f413f8006228409a8c47042208543ea88c70fb2316c109820f02ae0c6409f47d58006084c10788a1026a311c0ab8307110a317400083d5042a0f3c1ec83c7112a229c0508035187e3004060800d00ae002c6278235188622cc62987d5046522ce40a87c907d6041c10d48a7842a084c11f803900ae3002450c215041e084410988bd123e24a43ec813b112a252411d893e827f1a8c636413b8006083c109830702ae311c1078213027e04ec4944897820a040c3ff47d9842a084c62987d900ae00846004895800208541078896911b149448347d998a6000c1078213111a310c3ec830702ae311c1858c5a8fb308fc0008215041e084c44a88bd12521f6444bc299014a030461f47d9910a31741ea83cf07b20f1c0108c01001a313c11987d90faa47b43e483eb0212086a44ac23f110a317400183d5041e0f3c1ec83c70426041408187ff189e00346008163188e05642a18893805e317a446c3d507b2005c0058262910b000c00083d5042a083c10883d90426006c00780150032310c6008885118e25e448f81630072311c4c8815704c608d406088931351221600780151802223411f8884911b003c00a8c010032310c00d800300020f5410a820f079e0f64109888d02c6040c623815705fe23cc5078a6d04c608d40608adf1127029461f488d802a006400d8892910b005400d8019110a2234449cc43078e0f641ea83cf189e084c17f8c5b05da2512446cc4307aa08541e7810300720bfc479488598860f541e78213126e040c17f8a6c9107106c20a8c2290fb004c145822a83d3013c02a84f503d10a566b0831119cd0a4614883cd052921ee199822890f30154027855b09ea181a43bc2cf09ca0582438c32f0aae05ac8f780e090d302941cb81f685a70cd4169823504cd219e144828507bd219603084c108b10fd61fa881c8b8f171c38480dc90c3006c1fd845b0ec6157c2e2859d09d2181a0bcc5c302f1217e34286488757173c1d5485d8ece12c242dc5a702892166115833b044d215e006825f045113ce279819c90ab0e1441b4853801a094c24cc227070208a224ac4990bee1252427c41707d121362c0850882f3156c0bc433986720552424c51507d5211e6688c0d108308541098840908734140d98cba90830034129804e907f0d840d24839842a083c06044eb803204aa16bc4eb0cee0b5c0ce48378cb6195c278c4f1033920ce2ac882f8b96181a414c58108b5209e2318448904b01640728009010202541c381ce9047018422d46cb8d961ca21a1c0fd0a8a14120ccc34303310c8e1c68323235520862cd85e722ca465425181c506ae0a0240dc3290d62135a409c00b00120512408cb2b02d1180e13d87310c0609ba407c93314de04144c6480d8b02116c00285068ddb123437641cb8b3e168c283403d807a072a377c03d0ddd16b601e85ac82f300f40bc4111807a0442211c03d0845181e01e860687bf00f41ef480b8f620712403c7a514b120160c089d08fff29041f546878c521a1c32447fb898211723fcc5bf073646fa3fac39b09c11fc630782b48fdf275c51f817f16e11f8607f8585034d1f7655d899b02fe27e23edc27b22d11f1e4b789fb030627da3dfc0a7014a1b7a3dec0e500a11ed60e281fd0f631ddc3dc47af893a1f9c22447ab8026443a3d4c54706391e965c4817f13cd1e8600991ba8f3f21b44154081801202023ced19905751e6e18486488f2b28ac509813d124d1e4e37a8a34883b017420e47918e4a) (ReplayFast.packedGroup 6 0x267c44e881b03a626da042c71711fa18041ea80850e1e055406c8e1f04220854465820f0692278c31e863f0fde267c1df8c3d007600e44ea863713250efe10a86050bf6084c1df8637086a2a0c02743bf842a0f3c1ec821300ae01441308a7a8693084410a88cb042623e431889930627015c01c8c3c810b1c5c2f983c7010a046e38980dc810b0db43ad820f0422260c1c88215119623f406c82050c0a0f6410986b70d921b1c4de815d026e0c9467f874b0336278c66c82cf06a202143fe831281b317cc1078211079e17ec1e382130de2032408d80dd06921b24363815d01b215a447e83bf02fe1e944f0852f13790efe107821302ba17ec1e786f10192296450d8a4f027a0efa2b4c20f042605742fd83cf0de203245168b8917062cfc297c143077f33bc38c8cf681b31bc42f983c701ba1adc08985fb079e03241078205042615a42b68355076a20143ad80d9030216e43ca8a2b0a9a0aec1df852e81b31d6c107821302ba0854102821112ee23144dc89c9026e0c941ca854d0a5e33bc425915f0e4247ec042829d01b205aa1aac20f04221c721a4c11b0bf60f3c37880c9041e08441a483550e3b06140c186fd13110d5637885f3078e037435b8113042a084448483550e3a16e40c088c509ca136c4e6867313891c761da8557065e17ec1e786f1019220143ad856d0ad2085410282110c0a0f643ce88630c3e226c34c84d70e3a021c4838181118a0b3c4e64907842a083c46982cf145d0d562fd83cf0de2032440283b50be60f1c089865f01ba1adc48383549213083c1088a310302273a402c20f04222012483c215042216e40c08397118a269c2728675139916e610a820f11a6139426d8a2f0ce6289a1dac20f0422084c48e8181124d0d561d983b1076a15b42b4820f040a084430283d90aae1e74431861f1136221c34c84d70e321184517818113990d2637885f3078e046c089865f01ba1adc2fd83cf0192085410782050c0a0f6410983550d3223ec1a48a2d11fe2e244aa8b87170a1d6c1bb832f0aae0b3c27285b90ef647ec04181e103ba1c7e0fe81b302d10d2610a820f040a0d241a788fd02fe295c52c88db0e3e295247dc215040a084410989cb13ce2794465892313c60d241a7871f8eb60cbc2ab82cf09ca020c2dcc89d1112135c38c846086ab1bc42f983c70236037435b81130bf60f3c064820f0422187c47d835506920d3c38f85b9113327940bf8a568b7323f435b8215040a08443ae832f0aae14044488899113a1ff45408083120e1e74484817f0b7a16e40ef88cb13ba278418982c10cfe1b4c4d249098cbe085410788db10ee0b0452a86751415241e32f8215041e241c0bf88db10ee136c52a86731489241e32f82150422232c43b84db13c619cc4ee471f8bf60f3c37880c9041e084448289e70e361c7c70c490582fe166c52c48fd841e0844109892d02fe248a3cec75d065e155c3ce850091f7197c10a820f040a08441098a2d11fe2e244e58955170e1d6c2cd832f0aae140444c889b150221dc5c2867316f216f426d886291f318141ec86330d31046e10782110236202247bc0e10eee08ba08dc5fb079e1bc406488f311e2046a34bc137064a1a5c0fb48f3841e084438186f7100d23c610782110dea20164028a3291d7345c62584671a3d239e351869f1fe9237e13b8218919b158c0bd48c7867e055245ec47908b522ce8a28270914f116c273845c8c53106c12386270c52229616487ca9143000c00091d689170054245483389ce072c28488330a0d225628d83f8911b0024887488b842a08441e786050bf60f64248809910220a3a442c0030129204610a8211002602523d4c3d5041e0f1c10981570f5205623ecc051001a09923b0c5fb0c0a17cc300876100ce00242218c05083600c23eac2150426002402847c3841e084c5ac8a51026e25923d9c20f04262d74529813712cd1d061078213125604f45214709842a083c06147078c0208543028213009e015c00784388d6b085410785e18982030a2a8c7191a4d151e61e869d186914a61208b4e83e708541078211000607cc04a439d8df6192a18ccd13082e303a0f9c44f018506961078211079e0f1c0d241c1882e00c20d2c0ff0fc220fa0a0c20f042603f4452413b9b02105c60b40318c02085410885fb0426221409d80110062231c45e8141020a22320a0c215041e00c446a8213117a0844463813b001200440018001078e30240a0831909f607044838cb30b2a15440ab839d0a8e17840f98cb70b7e0694294890c8bc3085410788d50422231c1e3817f11f614a448685bf003a07da2e3c19105c9151e3e087c322ca06440e383b702d114a636985c6873b0ebc1d88811038d0c6610a820f11aa084446381a71216060465b41c18062085410788d5042604d445e4141842a083c46a8213117a05644848139196500c609d8011001200c460480350276004401880091812000c10782110426247c49481410302257418c859503810c66107821312b213ec0ac801f1965070609d8011006205040be8213041e24a4108891f030205fc4a981c112ba004c1ce85470e0e0c644af88ad0f7614a22a3c2130422247c1078929028205f40bf8953079e0f1c1b2439d87aa0f3c2fd8213060a25142c086b5017e257a0e0c21312ba083c4948211123e17cc2fd85890de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60446285b501b218041ea820f040a18141ec80f7139a066c2ff86730e42269c4e280c70e3e201416080a509b6327c657875b0e9632ac0a38ca712121b6c36e879081ef08440428181076a036430083d5041e084c07b824d052e24240a7852f1372057409b8cff0e96051a14bc2150422060446289a709ca1d7c2da83b5040a155c38f829d223204d4434424d810a0604108811b0be60f3c2fd83c7049903de08d8085030217cc10883cf0bf60f1c07b824d829a1adc1268909052e02141da8557065e08541088181118a1394167875f023616d410283cf0bf60f643ce80870c46263c0c9880513420dc43be89b2849b08541088181118a1394167875f0b6a0ed41078205079e17ec109814f0a5e26e40ae89c9026e0c94677854d032633dc39a880481ef08541088181118a13943af85b5076a081432f867f138a029c38f824d1212053c29789b9139204dc2a680f6849b155c126471f84220f3c2fd82978b1e064c4e8424d842a084446284e5059e1d7c30082050c0a218c14e82c5110e20f43bd81610966038430f862107fa00cc22089c0823708541088085030223141da820f07660e6c0f081dd072e0e5440489a7137217fc0a789cd1212139401a8870810b083c1088085145a0a5c5c2811b07360e5c40485ff15e1046e10880851396083c516860507b20a5c5c2819b0e421e941bb859b0cbe084c4aa811b170e155c197824d042a23fc06c82050e3e20242df84e1117222ec431808309b60b045bc867715e11c7e30283d90336085447f820f145a08142ff867315e22de416085bd09b6021a172c5bf0fe90a5e109808512aa046c5c3824d0422272c10a88ff041e28b410283cf0bf6022c3fe41e583ca13941678087049606dc0dd89a3237207f40ed816883cb0b3c0f2408b859e155c1978377011607960f281e303be092c4d191b90e3d022e1bb859b09ca0b3c2ab832f010e0b140f081dd0ef607f40d9808a82370934042821312aa08444e5821511fe083c51680d90c020f5410283cf0bf6046c195832514fe2cfc47c814f170a20242728193028e06643d286b716d2166c2aa87f8849b02141078a2d04220f3c2fd875b0ff9046e042884b1036046c10989550422272c10a88ff041e28b406c860107aa08141e785fb07b2092c8d582e513461e542f3809116d21e9c53f8039032605543d2861f0c62166c090824d170a085c272863f01c62afc03382968f4f0214425881b02361e9a425c20f145a08441cd83951012053c59f481b842202144e5820f145a0f3c2fd83770ffb064c3d247a78426255410889cb042a23fc300820504961e540cc8b688f2b46e44d185550b8d046e10a88ff05960b3c53f88f91709021606c8215041e081410888fd010a05fc1b588db023617642f1854d0aaa155c5278a3d14ae0afc29788090d8e1b2404182cb059e27cc38e8a548d931804107832b033227ca363c60107aa22ec2b4c4fd0d6e051a297c60107aa1b1c0a342bf841e08441c683931436053c404411b841e02140bf821511b60dac47e80d907aa081410883cf023627cc01c82cb065614bc40486c914aa1d7c27284d9071a286c0a78a570c460afc8ff80e30202040c3c78a110122079c10b8304857f0cac1658039041e08441e783d900ce01a40d987c702da0a5c3d38217057e079a26cc32b059600e412584d9134615a2364c215041e236c102860507b2066c33985ff148a031c50584db084a0e3c5fb88f68a5f23f41958215041e05fc46d82cb00720dac102860507b21d641c984d90106092c0d988bb1346038c2ed84e509c2295432f819a8237083c042817f042a236c47e80d9040a08441e785fb0a5e046c1d88325065e286c52b88f914aa13940a788090b761adc3668a4f0b6e13f445c8863032624122ddc6010e51053e30086c90e51046e042817f041e036410885bb071a0e4c50d88090e4229640a785f3078e046a0a7c20f0d6e1b2452b86a7029d1c8e1ec83c705691c861e785fb032517fe30283d90cea066a2ddc08502fe14bc10a820f11b603641028211079e18142fd83d90e420b041678a0b14aa066c38e865f0cee19d451e8a4510121c5427185bb0192138448285fe8e4302140bf852f042a083c46d836b11fa180410282e5049606444d185c7147a1c840cc8a568e4302140bf820f11fa085446d82050a5e0dac17281910496268c2e38a3d0e3a295404188af079e17ec0c9808506d605fc06c820f0422241452c812109621ac431f8a1103a61f1a38ec60507b218d434c45c78076138c2b6c16d0ad306cc071452f841e1d7c3ae8a5511f2295a042c211079e17ec042819313cd136601c82cb0b8e05b21a4c03308810216107821113060e4447e836d010a2794197855701121d6c10882151196083c4c180d90be6081430283d9078e387c1a480dd101216fc26c861f0d32278c16786850e6513661078211130616fc3ad82151196081426c89e3059e13940418087113a1c8c28844d9841e08444c185bf0eb6085446582050c0a0f640cd865f09c222d445c88bb2332020c28882c10e4626b4431867709b627721a4c75b0422085446580d9041e081430286b70692187c2808891113a22c404182c705820b3c4cf89ad13c60b7433a865f09b220221a4c6b701b2387c3ad8211042a232c102860507b21a6470889e3059e188c31f80831326) (ReplayFast.packedGroup 6 0x24e400783f1181e00ec55c42b79a12084c49e816701e209bc3f1886d056e003c1f88c0f00762b1a15bc213127a07d60fa8035181d07d6030821504261c2402884c70c9210d469186851a35059610a820f0422019c100805d012600240b285e102cf028463d41659a2218043028319087600c2068c11b0b6a0e44222820f042206a40428d1f1a12034463d81f50f820d2c06c876901e3018410a820f01e103662c786fd0ae10346042820f042206a4684811b1a3e029413787e310da192c044c6fd041e08440d480891a5d033e042820f042206a4684811b1a3e2fe410283cf07b2084c1898c4b0526266c49d8acb157616442da839106d6036468b81650de2208c2b88c7b10a20d2c06780d1087e020c15b8167038505961e785fb019234bc37e8ace81b32fe410287bf03ea1f043e2911922ca1ddc0e1836309b6036414e826f02ca1f8c070886d059e19221b1c4490dbe20ac160886d0c9200d427280e08627342410a8211079e0f6404c828f1022016402e8c7b0f7e345a14bcd270d3e3432126c4a105421b7a0f3c0590e12127407886de8337129c15386de82370dc408d419383261bf437b8a5a83271e4c516411b841e08440d480851a5e347c2a8820f042206a40428d2f0bf60f3c0648a590e0a28ca06cc299042a083c24e80c701b103de02c870881e30a6406040d9815231ea042c60107aa0854107820504220f3c2fd821301b2021407881850306246446180f7130a1d7c16784e50236064c32f819b10121c541c980c909c2262445b88b10b1e2a0414e81610aae187c0aa89868337021407881850306064c1088215041e230c30986150cf619e44b880c712fa02a4649802f1905064e08d8211010a03c40c28215041e060c46180f7130a1394167875f0426246406c860107aa0f3c2fd81930c6e262438988090b1e0db470f8e2b07261a140cd8e110aae182c0a389868337083c109821112321804102829d010e22c4192832f09fa25d44c386b70e51046e0428211041e17cc1e785fb078e16cc40483bf01e202140c28183041e08442d988090b6219e44be40f7810a03c40c18185041e084430283d9033603dc2d985b1101219cc4be40f7810a03c40c28183023603dc10782110c0a0f640cd86990e4226241b6858f0eb6187c10a88c30426246406c860107aa081443182c5057622b43ef91fb06c612c40f389790076107c1f0824d130e23e40a38057187a1d2c387424d841e084c10889190c0217ec19786af02da480c4bf41e78236083c108860507b21a6439089890c3e0854461821312320f541e7824d0e3a261c4b6832f0d6200e416581e712e605b410b81010609046e1078213042224642aa855712f209344c340f781e2083c04281850306084430283d903361c844c4836d0eb6197c10a88c30426246406c82050bb6136c271897d12f20c4c33b824d101225c44c3839305820cbc39940f1810a036410a820f040a08441e786050bf60f641da80f712ee234c08d815d12120cbc07885db09ca136c5178a2703360c4c33b81930cbe2024500880507320b041bb873281e302141da815d1212155c197811b041e084407b89770b22085446980d9040a18141ec8297101216cc43182c511721dec8fd80f10336197c27083b30b8e15b451180390e3a27ba078c085076a05744848557040a083c10880f712ee164408d8297101216cc43188ad113622e419780d9079e17ec26b80f10cbe1c5427084dd01920ebc36c84b11009135e35c850081e3083c10a80f711a602141da821112ee05744848557023616441028297101216cc517886301b20f3c2fd8193041e084440488050e1e03c43428e2a852f02141da815d1212155c197811b041e084407b89770b2217cc10283cf0bf60f1c31e886311360a5c0a686b709ae064c3538804852f046c04283b502ba24242ab820f042203dc4bb8591040a18f416291fb0ef6218c44d832f042a234c30283d90cf2289c31f86990bfe187c3908a010a22201416080a90d5e171c06f8a29052e288a31fc20f01ee046c04283b502ba24242ab821112ee1644102863d058a47ec3bd832f042a234c3008605120e18242e3856d144600cc30984408adb47ec3bd856c8c7b021410780f70b62289c33c8636897f083c20284bf144618846f74371879e17ec1b846378be60f3c2fd83c7077f044c1b8c1930e250c4e30283d90ce6066a08dc20f01ee0f3c2fd875b02350a5e107821511a608444bb86050bf6019c035877f1449093630283d90c621a620aec60107aa055430581468237064c51940f7879e17ec0c9824d042a08440428181118a05744e684e5059e083c07b88090eb2046c2da83b501b20814402870f0b1e387c715863f0c7a1a144cc89c31c220a5c484832f0aae021c43187251136144214bc215042223141df8c3d007600e44e08637131d093610a8211010a0604462815d139a1394167820f01ee20243ac811b0b6a0ed406c860107aa08141e785fb0cbe138445b88b91502058430f8715019220142c788630aae0554484415d841e084407b88090eb2046c10a8085030223142da83b501b218141ec821303361a6432f861f0e421384402870f116a22e445d858f1c3e46640ae890911f218c4189898e82bb085410888c5040a0cbc2ab851110c61c9426d8083138a0b0433b89a681ef046c10a8211010a)) (q (ReplayFast.packedGroup 6 0x19cc33a84251489039e10a820f03ce022c0bf88db06d623f4042863b0422193c32687c7147e01a414180e7112e11ba0ccc09f041e079c045817f0be6181432f84ad148a101c26a4103840a022c1b591ab02d2020c457822f15021ddc10a820f03ce05fc46d80850c7617cc10883c70206037c2eb806900d61f1c3f786530ca20d2c1d784a301a21bc40c9865f022505a610a820f03ce022c0bf88db06d6021431d821109be13943f783af0c9a19441a587c700d22082081c22f010e1ddc0dd80de8117084c4aa81690626155c3ae8103036a085447f820f145a079c102808b170a0b3c27281e503c207741cb839510e22bc415b8033007200ec53f8b690c5e0b4a045c20f145a079c2f982110c0a0f641e3808b07360e5c4048af10cea0674079c60b0299022e109895502d20c4c2ab875d020603cc0da821511fe021431d8205042218141ec81990c3e06740e38083011622bc55f806918d20264326834b0b3612a20e3c21312aa05a418985570eba03cc0da821511fe083c51681e7010a18ec1028211058e0b0455f8af103fa194433a834b16e220242cd84a909be16fc3b341998eba18ec2a78511171222743278083058e2afa0b4c10301e606d410a88ff042625540f380850c7618041ea820510962ffc0aa861f07e22e14289863114fe015c01c8c348207084c4aa832f06260c9415b86010d9503ce10989550c0203cc192832f056e1b2c18940f3879e084c4aa83d501e60404081836281e7085447f80f3157e0b1c0da821312aa079c10281690bc617742ab80e706261eec425824a82d3085447f80f3157e01a4163821312aa079c300820f042218140f58b6902d2177c2cc859523fe1fbc5c0803300720fbc8c38a7e82d3085447f821312aa03cc55f81eb16d201a416381b5041e28b40f38601040a039c0f687b70f7600e40c88a7f02d206640ee83130eba092a079c1b5042a23fc1098955041e28b40f380850c020f541e781fd06961d6c2cd808b07760b2c1678a7f170a144c328831316e21ac42ab84df00d62cb410f83050202071c2a987b703be06440b4408b83fa0d2c2cd821511fe083c51680850c7617cc302808b170a19445b884df00d603cc3bb83d101be11b404f80a5014e11145788b790cee134a079c21511fe02140fe834b01162e143288b7100d606d4109895507aa0f3c3dc80f305ee04041b1c3031659022e2cd875b036a085447f821312aa083c51681e7010a18ec30083d5040a084404584e506260554425861f03e2221c4448a811346020c1b1832514fe0adc0cc814f16d220242aa85bf057907f60da821511fe084c4aa80850c9e194c5c28b7100d616640fe87b9038e04041b7810316590dbe1ea83cf060507f610a88ff09ca0b3c042863b0be618143bb83d1150207f42368461013e129c222865f09a62de20dac1e7010a0edc1dc837303720dbc0da8377157e2cb45c4864f170a107c10a88ff09ca084c4aa80850c76180407191ff1346155c443831309a2187c463441f957e2cb410a88ff042625541ea83d9006600e401d8a7f16d2087c8c443f1859e139423543bf8422085446589cb03ce021416382cf133e193c1d743b389ca15bc0f843af841e08444f1817f14a90dc6107821103ce17cc1e380dd101218041ea814b11fa021410a82130d2218cc318805706e20d4c01c803f12150dc61078211132605fc4f9436380720cac07181b901050d4e61e8c390e7230c2189c1e706262e1a1a5c1e7041e08444034319802e0c0a189c20f0422226215bc1e7041e084459f8a13030226e214bc05d08b509b638a81f58be60f1c30c86150299079e107821103520a5a0b3c5410a11059630481548237131c22e40f187b20f1c8cd40d98c0a0f641e386710fe20672068c2cf08c1033e16784e50b8103262ab86d681130174240845a810b0dc4042820f042206a469785fb079e03240448085041e08440d48d091a3e0854693871912020d4c6864089810a083c10881a9023602240678d1701a201840b340d188be116a067c45f1a3e0854108844508c623ac6888015019e0252044c20f042206a40428d1f1a12046c10a808904ea09e413d8d031896004c04980cf80b2059a044c085041e08440d48d090236085430285fb019e022468b84970f7e079c63d4089819e083c10881a9010a347c684811b042a0f3c1ec80d10526019c03f82011a22022460781650b6a059c222809f01e21ad4689884f10324414184826d0c96192406c81fd0ef621420b2c085041e08440d48089181e347c10a83d9079e034414982011a22033c03f80670236180430280a118f61ad468983190876213c4ea88190612192c324859b0f6a0dac5b44089841e08440d480851a3e0f641e780d10526033c03f8067011e0a3c684811b078e00cc4208d05038a31ec15980a50d161f8c436864b0c920b3c27280e3011226b4578836d0b36202a044c20f042206a40428d1f1a120f641e780d105260a3c4208d05019e023c03f81c518f61a2c3f1886d0c9600cc033811b011205920e2c211042a0804300860504261ad43de804f04c210e20b2cd051a1208441ec83c718f60acc0529151134e1f8c2c8886d0c9619241bb82cf09ca07143d880e281a3033c10782110352021468f8d09023618142fd816509360adc068831302ce09c43f1886d042607d449c43138426) (ReplayFast.packedGroup 6 0x28bc0ce80e70cbe16e433a8a27053a0b14500883d0ef647ec2b680a90966171c01983fd0882288a0aec63b0be60f5410283d9078e139406782c50cbe15b40a680330c32099a06dc20f03ce00d41da808b010a18ec2f983c70bb615ac2d885af144e28ac06d80e7145e05740b4c6cf02990576107821112ee0854469832f0aae1804302865f097e034444388890f2a15b41a48a2281cf18141ec86730339036e10785db0c76187c06d84d10c5a28ba06dc61f076a0cbc2ab85f3078e22048cc85010d6e034e304814c8117079c01a808b0306083c0c0815d1461022e01a81e702ba083c1088909030a261a01ac1e70c020f5410a82110116272c465803505960b3c4c983af01a6144c18940d3810a022c01a81e70422272c10a88cb059e0ebc06982cb13260b044d683bb041e260c109892307aa0f1c2ab80db02d604cc09b8139137a278411a86d50641036e0458035077e0d2c108821511960b1c4cf808503ce272c16783af0ca2275c2cb84df07720ef410789830c7608143d181910bce0aec25185bd01b6277206bc1db03c644bc0b540d38422085446582cb13260b044d682c7133e084c49183d50c0a0f64019803b01ae034c4ea863504d2099c0ce828b056230fa01ac211011600d4073809f041e260c10a88cb014a26b405389dd029e05a20b2c557065e45520a7c3d9078e19fc15c40e7806a0f3c2fd80e70de202fa073c2130422022c49182151196039c01c899300762754019860107aa18141ec862f23bd039e30083d5029e066410882150116232c073820f1306084c49183d5078e21c40998137063e26f20a7c211042a022c46580e701c21e2c45889cb041e260c1c882131246079c35b814f062621c409b813903be26f44f084fd0da620220a7c0350d8a05a201ac0e70422022c4e581e7041e260c1c88215119605942eb817f029e20240c9803501c21e2c0da88b10f0d00d610982111246085401a88ca836b084404589cb06960db43ad820f13060e4410989230c020f5410289a304960cbc0ccc1470625064e0a7870f041e08440f3816502fe022c4c18215119617cc302809f03b6029c67f89dd0326050426a4193811608441078983042a232c05389dd014a26b40f3814f101205940bf80e71396021431d865f0cee0b9437083ae829f0844107808b1306085446585f3078e064c4ee814f014a26b433f872304da044a0a7c08b0422064c4ee834b02ca164c4ef820f03ce165c3f785d713960db43ad80e713060e441098923042a232c1028697137a053c189832f045e092c3bb843d01c207dc019803b027227544f0840503ad064e108808b069605942c989df041e079c2cb87ef0bae272c1b6875b01ce260c1c88213124608544658205014e1a5c4de814f06260cbc117877707ae038406f80330076019c4ea81d503ae11141fe84ae82ff0d2c108808b1396079c1ab871b1b250596108808b13960d2c1b6875b01ce083c4c183910426248c10a88cb03ce08140bf86f71012036c4ee80a70b7a1a5c06489bd029e0c4a06dc6f10be60f1c107821103ce0d2c04589cb0dee202406e86b70226197c30083d501b6059447d417f8422022c4e5836d0eb6083c4c183910426248c0f380850c7618041ea82050946228c45788b101060c9419789bd0626053c40485bf0ad1039e108808b1396083c4c183910426248c10a88cb03ce021431d8601040a17942ef84df09ca136c3f783af13ba1944326834b1342036c25188af01060cac192832f132626f418986330671036e0f385f3041e08441e386f10dee036640486730225022e0f380850c760854107808b11fa05fc46d80d90326039c1d8834f057e0c4c2ab81990696241409088a9115606443bb81b502da05ac0d9802501b506d60f3808b02fe083c10a88db11fa03640c980e70762021431d834f033224141a58121115a1e5451e88ab15020e3c505838d143600cc01c89f305a6187c31a81f1075d06660f3808b11fa05fc06c819301ce0afc1898557041e08441c98809071e282c1c68a1b069a085446d836b010a18ec2f982050c0a06641d784e5036a1f1c3298a3f00d616640db8887134620ec43180df08da129404f8445148a19fc26941b7842a083c46d84e507b20f1c26880d10c46197c4f98235056906d6272806905021fcc8ca89a310fe038c26880330072187c16989f28333083c10a88db042219343278a3f013201ac62b4193842a083c0f3808b02fe236c04282110ebe1d6c1d78a590c9a193c51f809900d62fd206cc215041e079c045817f11b60b3c1d782c101b2282a073c20f03ce022c0bf836b11fa081410883cf0bf6039c2ec854d0aae15545278313147a14bc364880901061b1c37880bf11e5039e10781e7011605fc47e80850c7608440738325065e286c189814f101205a41a589050e1e23cc09088ad114622c40c985b7149e1b342dd4193842a083c0f3808b02fe236c102886309ca13f41d786b706e105a61e785fb02071c5405f40e7842a083c0f3808b02fe236c1b588fd010a18ec30082050422181411780832356092c1e483d1150222bc8b291b90f2a28f40b484d90206039c04389050b3206dc2ca87ef02da2934326803307de0ebc221861f07e1039e0f3808b02fe083c4f98a3d042a236c1b580850c7618141ec85d7033211841d78635033a039c1a584a30326))) (q (q (ReplayFast.packedGroup 6 0x11fc303416580ba1604414808908fe0dfa0aec3091031032610580c8829f082c0b24149841a0fc201ec05b0079048600681c4822700543b040f386ce0c8a073c86108b1022e167808a81c70cd443d40df800a07ca06dc0f50291036600487bc81af166c18340d388622252068c27b04dd033e03086b4809b159402640bf868205da054c4ed01dd022e27280df13620342043c2d105650216009828b044d020e161816080773c6c794849f1e4900d62f983c70c16034a019c20f0422079c0548809006a00cc0c28183010600ec2d8897d0b5e26042f983c70cf205a2041c3cf0bf61bc405f83548077079c01a8033030606141078211007602a4404838d12ea0e3c4b8867b0be60f1c368814c8077083c10881e70152202404580350066060c109818512320cbc2ab821511861d74042863b0c0217cc1028605078e020c44480870f8e0da4163803b0bbe163c2c6858b131225ec4bf864d130a0fc4230861f0c42197c4bc814d07de185c21c403b915e18ec107820504220b14251803b1311021e1088215041e230c1028087058a137c272897b0ca22612043c20f0422033a041c08b03ce00d40198183041e084c108818512320cbc10a88c30eba021410280830f8e021c067c58f0b1a2624329897a810f079c108820f006a00cc0c2820501161d740c182151186084c48c832f01061f1c05488090aae021431d85f307aa0f641e380d7131200ec15e8a810c9e261416780cf0766036c043865f0c3e25b41b3814d12e6087c30c826481070da4163808281af022c0f380350066060c10782130422061448c832f0aae0854461875d010a18ec102836d0946020c45682cf058e218c4c287c709be19444bd40a98116079c01a80330306083c1098211030a24641978557042a230c3ae80850c76081438185b3072602a44c4858f06da128c45688af10c6020c26f84e5058e25ec4c286510f8d02a60198393006a16cc381808b03ce060c10782130422061448c832f042a230c3ae80850c7618041028605015216342c5897b12fe193432989850f8e0b3c1b483f10106187c31088bb12f2138427e83ef0cc21aec21c897d080a2602054c08503ce00d40198183030a00ec1c985b30e06022c1078213042224642ab875d040a0a7445887888077084410a820f1186137c272897b0c9a2612019c215042200d40f380a9030223141da80d70b1a162c4e3803b007200cc4c7403b810a079c01a80d70b1e20140548181042216344e183cf0bf602fc2c589c7042a231406c89cd01160ed431d80e3013e029405389a7138a053c38a40338422270c10a88c5007600cc31789c081c7085410888c509ca0b3c19785570c0217ec070878f13460644443816d03e20404310852507de2702019c215042223143008605006600ec8ba89c081af0854108803503ce02a40c088c501b2273427282cf0b6a022c1da832f0aae1d74042863b0c020f54102860507b204841d982c5131e187c310877b1382035c01991de81af035c07040d9842a084401a81e70152060446285b501160ed419785570eba021431d85f3041e08141e3815d01b2263c07382c5057a218c3bd91fb07a222b40bf8999058e038c4e1864d01e620144d086f10dea021c4048397022619d44d3417f82ba085410888c5076a0cbc2ab863b07aa0f3c1ec864f100a14ac4d9821f060a04040b68033007609a431a89c081c7085410888c50c021814163806d01c611bc019803b07c2270431a844281e7057431d82110ca219344d084a31009039e01a81e70152060410880d9131e0854462808b076a0cbc3ae8085041e137c26d84e3138627144e086510c6a266407382c710120e6c0bf80f281b302140f380350302057410a8211118a16d404583b5065e155c3ae85f3041e08141e3812109be136c4e189c50c9a20140c986f10dea03620c9c181042208544628205076a16d40ae812109be270c32688050ca2268401c82cb0c7603cc25181dd115206440b5415d8422163c2c688050c9a270a090c0390596035c16281038ef60382079c2150422231431d82050bbe137c4e186510c9a26844028083115e128a054c08b03ce00d41da832f0aae02143008215041e08442fd88d312ee164405489ef007203cc404810302fe137c2728a25145e194432687c70e1e0dcc0348c6f0a9607b42469203145103ce10780a913de0854469808b006a079c04285f3078e03cc26f84e50b72289451781130c9a1c4a079c3b5041e08544698039059608444bb8591065e155c3ae863b0be608141e3856d11120b142d88a2701b628bc073867301e5036e31181f08153083c10a88d303ce0214108860507b202a448382c705821f1c5008651144a137c081862d0cea0672054c035041e08444bb8591042a234c04581e7076a0cbc2ab875d010a18ec10280a9101216cc06d8a2302ba05fc08184df09ca136c5128a2f144e194432682d70f8e2014500837309460e643a8410383ce00d41078211101205fc2d989770b22022c1da85570eba021431d8205079e17ec43188ad0242040c402417f879e17ec37880bf11e10576107821511a6081430f863502b9036e01d84e30ada0b12054c035041e08444bb8591042a234c04581e7076a0cbc2ab875d010a18ec10280db0152187c316815d876628ba054c20f042225dc10a88d30c02081430283d902ba) (ReplayFast.packedGroup 6 0x15ac2b6c029190d15ae2ab8ca3190615a6151849f0dbd155e250819b0dbe0a846b5455584ea34fc1058d3f0aaa186c6138dd5082e2d3c123860f1bdd082e10a8213041515566138d3f1ac214a420d84171bde18346ea455385b2099a2a8c4652241153e2d2870a82ef158c0bb454d8ab21694303411f874e056c08f418f831e04522a5c2db0f31131e1d384c68a5f017406d41cd870605120b4c05d03be181c0b481cc872b0e5413741e9801605bc0f44177824605da295c01b04510b7632882dc83470cf40ab40c58182068c06244f789ee06720b6c16d08b5022e24f808a87f70fec1fc451388ca112a280c8a70742117227ec6a3200905e60bc8477022211721fdc3fb02f2141a270c5c50c0d137e23d83f682931d7c0a4412180ba0482089c61f0225035600780d486e3018c1b8428180c60a0226ec26109b30034114409b8006001404d44d784c20212268c5f71049026e04484810516026c43e44c98a1644e2263c33506390eb61d6814c895f076c15489fe88eb0954113446b84ee237c3d6821e86e70a2c04041bd846209ca022c005008a06f4235802b0c1a185c30d8613202240341b984ae88d706f402280050d4a1a8c015860d0c2e186c309902d206e0dcc81e41bd81fa183430b8613008a00142358747069e3e4434286a1037a3e4a235c60d0c2e184c35286a31f623eac7d483738d0a06f2022c0fd008a0dcc30b846b00560d22235c6a308d50dce02280d98c36185c1b9900a808b03640228617005603f40d8cf910d360b4a022c0d9045a011435186170c1a06c401580fd1f0506c6351846301f211d411a81b105da3d6206cc463008a184c30d860d097e4044806868501b2192413c8ff681b303fc7d980f91e7621cc43a91ed01b112fe351861b0c2e12d634f903881b30fcc07e81010c760f848058f73201a118c88980250cca0fa47558f011cba103c06c44b381f203f479b44958d463d52022c0450c2e183424a84a5a13e1a6c84e44958c1a185c237c69f0d4643b21c3cf190d3a3c521aac4b31f210b260ed876e837f0e8c0a641958b52126a022c195008a184c30b84ad0c2e03f430d80050d0a06f425781bf0d4200ac7c941bd9052117c0de41e7837e1a6c35090b0837f42cc34e90ae832b011435286a30d3e184c30b90f30c2e03f430d80050d0a065422f81bd207a00ac7d841bd8b02117424e840b0a06142c0f34195905221947d880251e5d01160228195068203e430d802b1e75065602286a301f203f430d86171e7e00ac79b404588de12941aa861b0c260114808802b0e8d011630d861308c6187c34282c9081e106c07f8045069600ac7d9404581fa03fc23181010c760f841c38e531ee63df415181bf094e3bc402280d9032a0b1c24a8b0503660ad44ec83c103790e1e07f8463020218ec1f0802b1cba3fdc0128f01008a065406c84951d5606cc13d89d9159a0e1c0de40d981fa03fc06c44b38d423e4a257d0170d424052256d0ab09531a6c854435588de0d5430d802b1fad1296237861b069200ac80544a3a13211fe34d909688eb1a8c07f80fd1f7200ac7b4446f81fa185c236c61b0d461a7c7d6802b20710b2600182c888d700ac7d242c987d2205c40c82c906121a1a230c0fd01f23cca21fc69f1f8510f607e8f8685e30bc47f644318d3e4332212c4632241107e34f8f9c829f1d740a744058d463e0a1fad0550d3e40fa1f8c37906050fbe34f8fce87d71a7c7ec43d78d363f921e8c3c50793404c3519038878b1a7c1dfc69b20290ef634d8f1687771a7484743b98d3e3c1a1dbd0210d3e40221dac50b07d50ece7ef83b18d3e3fb21d7d00b0d3e409a1ccc69f20a90e5644f8648872709e41374391914a1b9a1c6c68f07d10dce351902886cf10fc42241e5899212ec30341b186ce09e40f287e2821f06c408743718b0e116a1b7c46903660b2c1f6420583d60fb20f2c81507d221b43e4820481b30d8c06c41e383c615fc2bc81e486d30d4487e41e388ba078c22d436784f2087a1b1c5f50bfa1244412435581fa3db21a7c0fd1f150d2e07f80fd1ec50d2607e8f88868303f407c8f30867303f47c0432b8d3e03fc07e8f6686471a7c83143138d3e3f42183c69f1f4d0bde07e869f1f010b9634f8f7085af09ec13842d381fa3e3a165c6e300e50b1e07e8e9c8347174c0d142c588be20a215fc24311bd0aee13b91cc8153014402a82df01510ade027815300a90a7623482f485071a7c80d42818b0e1172136c2ed043508d613c835111650836011820c845f0bb4346421f86a209c210ccfe1048a3f5a106c02d1ca5082e028804f081e08fc5a742058c92189410c41fd9e3e1a7c78741f3882e212206cc0e5000603620f8c3c1078a07b6147809681b3036405fc0bf00a504361798515021a0fd41f6417582ea013a0f5c79b1031079e1f6881710320a7c18486690e4e19120bac17502ee159402940978126025c2d581ce83cb01740b48607096a11620f1c4bd02d1078620d82470ffd077e1088215012507762ac8524817b087432583090f99026e05e809a839b073404d416988ea05a20ebc1c50079075622e88a7105d071e2f585ed0a4907162fb85fd0a4906de3a5870a833314140cc8508836b084c10881288333167429241938b3a168c22d418581fa03e477141838a6e14120bfc581105205b6419845c82d3)) (q (ReplayFast.packedGroup 6 0x74c13a83d501421824110860f006a159c13181130e1a19541a286830c1a18042f98605099e10ec01f855501be02b4226882d106a0a7c3b8866b0552065a056c49f094e324a050c21504260144317804e807f375464b85f30c0a133c300843b184e105c07880ae8063074c1ec83cf051a019c13a86010c0a00040048011007e02b4018860d087607046ea4031807e182c1ec83cf051a00440048001007e08842b38275015a18242f9820f04220f1c0a68031107e02ea018c3d9079e0a3c304828d001200040e980670c0217cc1ea8215041e18141e3860f0c1a098c15a843b099a028406085550062193c06f841702761c341518c93068a129c8a7422187b20f3c14783d506c2183c01a82630e16044e32780a0815b18246088c271812305c61880ad022608743e887cd224a4414294844c815b0854107849d094e030c602403f87b20f3c14680110012074c03382750c0218142218031044200fc20d8c11184e3024056811385e630d2056c001042a083c10e87d10f9a4494882827104de0d1414c80330182159c08980ad089900fe1ea83d904d230a46638d430c020f5410883cf0bf6084c29283051c120bcc28a8947007e203a110cd890836305a0facc350d3630e20e9cd9b0d3e372a05dc5f30bf616241b0408f80fe0f641e7828f051a12340478601042a181410980bb183e074c028804f04b6186c21c41d39ab20f5410a83d9042601440278265085a00bc6de40bb817601fc1e783d9051e0a34246801f19c102ee1e783d9051a03f405d41558c1e11020a4c69f194d02ee047917280ff0f841078211079e18142fd83c7008a124c03f844f08a215fa03fc07f042a083c05d8005018603f40a48c05003e31da0a4c01d004a3032090c025188d02ee10a820f0242000406183d9079e0114146822100fe0a4c328860507c2180405d80f10142186c30c8443065a02bc064cca70d3632aa05dc215041e048400080c3078e021c1e783d9008a0a4c2fd860507c2124c146822100fe1944329863b0c020f5405d80a108860554064832d0c2e151c20d8e0d0d423842050c60107aa181405040bb879e17ec30283e1008a124c1ec82930242000422e8587078e194c10a820f0186052405d41ab803a009c609419784e2321a0a4c3c7010e01fc1e783d9008a0a4c32886530c7617ec30283e1092618041ea803508860554064832d0c26185c0cb412180fe17ec30283e1008a124c1ec83cf05261944329863b0c0217cc1ea83c7000e4814229806100660d9438580f1006a110c0aa81f501920cb43098617029903261ea83d904ce03241e38087015e320c64d8245180902be10a820f015d032610a820f0422084c546893713e226445488a8f11ba298c3af82cf065e166c1bb84e5072e03240a485b50b7a06ac2278a8881bf357460982cd19050286306860b08761b9203fc0450bf618141f0849308be01fc30085fb07c214941ec83cf051a21040068275042a083c30283c70426037c090840f07d2206416d804f04c210e4067808703a614541268c53190601c405080a3140d093606780270056050463b41d39ade009c6534121801a0854109805081bf21041ea83cf07b20f1c65e8027005e31cc0678cc280ff03e41ec83cf051a003410a8213036a074c0274045811e01fc126828b01be15c41f0888b0242180410a86050426001c028804f04c210e40228c9f004e359a2b8c24d01be01fc047820f04220f3c1e385710aff00cc1b087e106bd0d8601983cf078e0d822b8c28b07c2222c2c08571000e03f43528c3d003e33fa2b8cc1b00423552265cdb10d3a36e216ecc130056303206fc07f07c20934145888b011e0b748c880df00660f3c1e391cf06bd0b76078861b05b90cb64418c29082e376216ec605049a0a2c196861505b90cb630283e10c02210421d85f3078e185426a85550c1e18640a684cb065a326c6148dd9059b12ac20b82cc865b18141f086010876220c342832d15fa199c5d745558c0a17cc26a83e10c0210ec10a820f1bc230c46518417015f28dc16688ed015e2352166c215041e0b32265c6050be613541f086010876327c6168ddd1c2a105c255832c849b023c126845f079e0f6414784810aa909361f086050bf6111424884930516023c03f84cb04990ac62f98215041e181406080c305621332294c2710ace0d1401944cb8c3611141f086010be60f5430283d90c1e186430a8439099a1f54384826901e2001c1ea83c7047a03f418f403d8c0217cc10783cf0c0a0f1c019803d06bd09362fd860507c21114249807f011e1244145827508be15fc26583e10c021814304861308721f5412685290b1609c41a280330ace112c890882b0f92205410e857107d1162e3f587e323da1f241f483ed043a15c635688831c1109366998d3518fe093469e44cb8bf618141f08445092601fc10a820f0186117c30285fb07c2111424884930516023c03f857f04ea1274265883905321b7c69a85710a5115fe10a820f07b20f1c15a80c104ea0f541ec858b0ae2098c2bf458b9a6a35240cd8c7e8aff17cc302844509a60f641e382b507aa0f3c2bf8d8f182e45ac64384a705520904532457f8af2066c6188d6b0d821eb434545799946301464182a30d2a1b02294c3d5079e0f641e38c1722d604ec294457184ea082a2b7c56f1bc2324c0cd8d808adf) (q (ReplayFast.packedGroup 6 0x89c18c822481e300fc2c08db9007e03f4107821302b215143508db4818700fc0a08d9d0186008c60d40df88760702061c03f0282367407e888d0052322a050c05f0349022e1e783c700c60d7a02dc2110426148c275403f8d3e1a8c71780fd041e084c2a281588073085410888e300de2322018c03f0c32016c01880bb00be030a018c03f00b600c442082170be6085410783cf0c0a0f641e3821301be001402f80590c360d7c1498615099a0534307808b0e1a031c329823b046e1d8c0ab813f014203c44238c4719c200e42328ce681e3083c10980f1129224a40a1895a81e303c45a38139142903c609e81371475037e01f805b0c360ac201cc21504262a1c4ab8039120502be02f81a6814304ec1968dbc80b700c401f88410c0217cc10786050426016c050814101fa133c0038157003610ec307823b01e204ec06f80af191503c6611801d1925028601f861b01e200c401f88410c1e0284056c0ad1b3902863008605088217cc2a483c707aa0c7c0508c77180a322c6558c9b061e14b420c8b46814302842508c27010e37ba050c5f30c0a133c300854901420f1c1ea831f010e369467584551c1902861e383d5063e306c60684551871016e018803f1082085c1ea83cf07b20f1c02d80f10c1e02844238c770ea6186c0438ce2814300fc01880f1014217cc3028141099e02b430088410c0a183c0a084410002037c1fc85230426083c002815707aa0f3c18182390a55037e3008605088204ec05786a3195502b634f8de4814336d434d8db0810f18042f9860507fa10642678441015d016e018803f108218042f983d50c0a0f1c099831f00b6368460d8c8b1b6a183c30d8da5099e15246ce8441083212842968ba280b700c401f884100b61a8c01f861b1bd101ee4a7894b0d76254202dc1330c0217cc10a820f0c0a0ff42678549010e016c2508dfd061e14b403d405b8c0204cc2f983fd0a92085410980a1025e115461c8d2b00b631b406688c1026e23d2043c01f180900fe0d5819b1aaa037c0d5819b19aa35546b08d51007e35740438005032e320c25080ad00b600f4682856706a20b22056c1970356066c01f82750c2202b20d5c087000a06761ea820f078e084c0ab81590a8a0c720cdc03f005600bc6714197807e17cc10a820f0c0a0f641e38611099a0ad4063415586160c446da413b865a370c20c8c1e82270a846c740ad8be618142668d611aa202b46b540df8d4635ca061c1a50175021e0438215041e0304089867d018503266d0869f1bf102ae07d81a6810f021c06f40a5827a050c4924087827600fc2f98605099e0f1c04381130062029430880c8814b029425080271ab9029613a80ab014a028c36f40a5814a117c4088154814b083c10889ab014a25f2055c215041e23bc05588d8827700fc09d4113807e17cc30284cd0e12044c09dc56d1b01044e0188113051617cc302803f099a1c241ec83c7056a09d410a821101be04ec0568de11ad6328c63284a10542066a056c13b07b20f1c15a8215042202b40cb8c83187e0a8c0cdc9ab00d623ba0cbc3d9078e0ad410a8211006a26ac477815580d6224c629413b8ad6324c0cd8de0822700c41e783d90526004c10a8211012a117c2f98605007e13343848275022615bc6c24113822637846fa85571945044e06f819b0ad6324a06fcd61004e325a01fc03f0c2e184c6d686a31c4d029e57188e9014e27fa01fc03f07b20f1c32f82b5042a083c0a080df0182023a06fc141078e197c30b803f07b20ad410a820f0426000404780c7080e014416e80211ae61a6c6b7408f990600ac63b403f8c2e181432f83d9028200fc024c60d033900fe1e385f30cbe053401a8605013e134c1ec82b50c020f5410782130642044c4a08a0516262b8c09b8cfb0d7a051c587403587aa0f3c1ec83c7032d00c613a821504220f3c1ec828f051a023c01a8031002a1bb404a805b00b2012404580df0c2606ac01f411387aa0f1c1908215041e129c1018dfd052a2baa06fc3d907aa022c13180f10c0217cc3028441099e182c304803f01be37d46c78c311bc235ac25082a102a9037e01f85f30c0a133c06f811307aa083c1e3821302760c740ab4197854e0aa48b54155842a084c4a088ef0072299209dc6010be60f541e38549064204bc67b869b19f504be0ed80a0822734ac34d8d268143083c3a08a1681171804302861b02a9012610a8211002a025402c805b006a03c437686010be60f54107860507b2084c2138435009e133c13286190c2a08e40a58157011636246f78d1b1936381467582a7015a0122045c6150c3217cc30284cf041e022c6fa8ca31bc2389c6798d231c46128436c81db1491022e09f86190be6181426780f10116028406fc4ab015a3752050c619005236046f28de9054e1b64587408b8be618142678c97192632ac63b8ca7015a1b642968bcc806b08541088005110900c60e9808f07b20f3c1468067051e09d430083d5042a084430282130062025402c803501160144027812f0871022e078863b0c0217cc1ea82150c0a0f64134844301420cb426780af18fe301464b8c9b192618a412388dd01162a22050c0f10be6181430d86170c26134c01f80af0142106c0fa40a19c1a1a6c704403f990e15e463f403587b20f3c146808f042a0844018809500b20a3c02d80bb01e2) (ReplayFast.packedGroup 6 0x10241fc404987b201141ea82130062085406a861b04ce012201ac03100b617cc1e3804501ba033c1088215040200e41ea831f0426035404383d90572186c037807f006a05544748aeb024203341a9404987aa0f1c01c83210be60f640a682b500921834047807b014e0294331806a80f718041ea814b078e17cc0a6808700f61ecc5728b5b14ea198c3118e0480f718041ea814b078e17cc0a6820f00f627fc5108a1f0cc61aec713407b8c020f540a58087042604e4055807b126a188c706408f810e083c10980950e7a1f0a024c60507b20122035c087041e084c047806a814b021c0528d6a814f021c10782130f66050c09e893080d331946918d6b00d2328a052c3111c4d0256043820f04261f0c0a1813d125d023e043820f0426029201ec215041e0f641e382b5018e00f4641408b893e047203fc3c7079e0d9404383d504220f641098c53197a304c421814902c62472037c039011d01a61ec83c7056a021c10a820f0422076c01a88d112e201a44fa406d87b20f1c15a803907aa0c6c0438c7b1a0a34340a0830b014d011630c8617032d00f604383d5041e0f3c1ec83c71ac234148b58d6b094e076c1538a04806300f406180450c1a00f402280cf011600c42078045042a084c02b861b012900fe8f6809c8063074c043807f007a00c401f8481008a033c22f80af00de0034005802507d201b461f8c73103206cc16d807304ee321a057c03d008a033c045406f810e00f401f80310902011406781d308be0f6410982b7047e02bc01283e9005631cc40e8c830fa62104037806c815f084c1ec803d006200fc2408045019e0adc11f81d308be021c015802507d2320c40e88410fa631fc057821a80ff00f40438045019e009463d403f807a0114067803103a618142fd849b00ba00fc0454045807a00c40e9807f010e18042f986050bf6037c24d806700ba011401f81df01e200b46618c23019234f206fc0df021a021c09d8087108200ac6ae40df821a037c69e8197010e00f40188481020e08fc09a813b803e308a09ac60f0e0d041e0e98c5f010e00c422f82150426360446f82770fa22d3c1ed801f081e01cc61180510016041a086c02d010d03de0068c2e81bf021c0168d128193074c018845f010e058c06f810d1bc901160088168807b074c064803d0bf61814018849308be021c022851507da007c0458819184e1ebc07b4045808a00f4043801f1811032601e8087003e30d2022c03d0bf61814018849303a6004402280590117066c043403d8062074c2fd86050926117c10a8211042600fc004800500a2103c01e8567011604ac28583e510321f9c064869f08963682064c44b1bf1022e1e785fb0c0a00c424981d3007e0854004821300a21244207804f00b20f54045830310f9022e11f81d30062117c043806d07d2207401287d318e601be3b98ca680db021c0128c7e80d7282409b89428063074c09d80310b0200cc045845a806304fc043803100d6032409a806e80d701b4035406f8422084c4908215042624ec03488be80db0854107821100da25ec03488d680db0854107821100de01b446140c988ca032209fc215042200c404c813f18b506ae1af8032815f0bac057419d810e00940158c83005a186c649419b803e0094602406b842a083c10889f912de01ac4674197810e00ac0168d5c8293354468283571aed050668482a31a45048601c8121187d04fe34f8c688277132c34f86a51c6504be3f58873073a09c2061c0ff018500fe004812f007d016e07c805a8187083c10880c2825f01fc0ef40f180260112061c58300c6069a057c0f9036902ae4a7813916b5021e01c808681430524645409587aa08541ec82130fb2099a043ccdd0d3e33da01fc2150422002404a4039807e028407e8039007a316a01cc0fd014200cc1e783c700720d7c1078211015d00e601f8c8b018604bc0558087006202840198345007e17cc10a86051af634e460d8277019a09c447287eb0fc60f6c3e486430c4e111c01c8da50c12134a061c0c3007e085410980d501e2322a097c0ab007e3682089c27722d1030e2fd86050156019c2498087006203f40508033007e08541078211079e0f1c6bd835f1b42366c69c8c8b034e238423282770002082c60d4087815600c407e80a1006600fc3008215041e08441e786050bf60f1c04380c310820d7c6d0803d1836366c62d81a700be124c2328001191611d406684431b4a106c48140c381fa0672043c0ab0062006c113808704aa30bc0614107998606cc62f40c3815603f40508033007e17cc10a83cf0c0a0f641e38d7b06be368401e8d550f52306c0a88c5b099e367464582b309420a8406688ee810f02ac018801b044e03f40508033007e083c1e783c70426055c1af8da502a20e94645819d1082306c04381411b3900d601a811281570284019820f04220f3c1e3835f011602aa053c215041e029a050c03f01860284645803f028203c60148d9c81bf180430283fd01bd011610a821103be011404a40c3879e0f1c1af803f1a1a35ec2b383d5041e084410980fd028236740618c5b01e200c4097805b197e06cc0ac81570a8a13ec18e80231836210469c82ff04ee265c48d8107133904be6d08c5b07aa083c10883cf0c0a17ec6cd849308ca1f74225827704f620ac69c8da9102a0bd432c8da50c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c06a816f01b62f0c1d3804f03360c74058812907a601d415b43ad8b920352095c0fd0a4604aa10dc73b114a086a189c3131f890e965e180d5074e186c18e82fb85f6215a1b2c43306c906be13b88b2819f1fb40d780cf001e001c035823d067a02ca0cac45b114e065205fc0bf00a10e862b1855f00a1031e24d84970a36031c1bf41e389ce078a16ac2d51d6500ee01d83a121be128486843a18956129c865439f8d3a41121cec11102b10e6e181838301310b7622b84b705b903be030807901dd0ac607e914a80db147c158806d08b60d840028508821f043c0d643979d0e0084812404581fa01121cac00f239d0e0607e815a85e31a1415182f0818303741c082928153130425e8451089e1204196842b0182140c001856301510e462f8885907e10dee27784388403156410042d985b20dea1bec0132261018e07f806281d3003c21780e900a10dd628f848a86cf0dfc0df86ea86cb10bc036420b80060fe209ec20b0a3e088409e83f6846f184c1b2420b88ee082a061c47d08e608dc06143658a8206fa1b0c5c30b96115a0fac06103e90d7e241842f001e0fda1a9c36703850cfe244851f0aee1ba219bc06d011e14fc284417b86861514285817b0a110c0641a830080c7018c2c180c0864b11a419241eb88d207ac1f4432f84f6087a158c57b05610cb623e847300d90ca60d982cb85960fa2192c76b01a10c86127825100d500fe3f58567007d0c7e104859b10b90c6e7cb869b1f310c66753869b1d490c46765869b1d910b5634d8eb084af1aa43154127824e216a0c7c16f0422015416f80b104ca0f0c19d818f0251054e3518edc8167000402a804f01660b540a941af84ae06ba187c06301fe02aa185c58502cd06260c18188840f081c1048186860b09dc1384301903a1d2217fc4a7054e453a178c27b07290bae3978656851f00148a3828f083a064c2af84c500d902ee05d850285c71a6c84642dd898601b2168c3bd1e29007600e802b05a1007600e8eed0042390a00ec027004a007472842d1804a007c72242cd8d3e435a164c69f0d46436a159c69f21710ac62ba806c85530b4416a80968543091c10d41df8666077a14ac55f231d04361bb810c83ff003c0ff41f7873607da01bc4e3006d05fe351817e830703e40c1428f802a137a146c5d50759052e376848d051602140a5865884d30d44174410786a2041c1394155882e10540aa42638d463aca126c4690c0507de2df81f681df3c0c1518f0881db01b42ae80ef01da0b7c052408d849a422c0468fde84b70b8c27b4259a1e61a7c855410d81ae166c08642558d363e3a126c24d05da0bbc7a9424d85e23ce2122c08f0a1106ae1cf81ab06bd08ee72586a31c8d06fe2e681be846f167c2e1806c83a7164c0e941ff886607fc2b18050844b002c8e742218b02115a10cced50d3e3afa0bbc33d02ed0856047850281370174009809b000d084e7bd869f1ee5031602c80e5018907ce0f991fd0ee5016e130843500b508460b7800100a1028e1138225002e037201bc0370582028c070420f89761084206420b88e201b2101c0610155080628f806c83eb12e422c41e581fa14dc0b8815a828b05bc0ab407d828601f41be8144812b017404a41e38b4601b20efd185063d076e03087fa83ab01ac05388550455074e71884b0815b017405641cb80ba02aa0e0c6a320cd06d6232838c835f0ab411e41ab87820f3415941a588d209ec32541838a3a060a0cec469109d066e199831d07820c020cbc6a30d3e3f520c4c00b02de04b602a804f09ea10e2095c16f0016141c282812d025614fc1c185a106020cec05240bd88d209f405e411b8d46046a0bfc6a50d3e43da0bdc567224102762b3809c82f3090c10d416d8d461a7c770416b8d4a1a8c8644169835e04aa0b1c5810a0d057e34f902082ab21dc4d880de82970b8431a84f282930ca4288414781ea0046008910e826f04dc192816a828722840a840df89ca037a0a0c1430282414c13e8eb682873fa4751827b1fb9050613c82771da504fe12383910c81025623d8094827b13a4036413b877e404a09cce770d3639e209ac2190482091c80641219e2e047e34f8f2a823b411c34f906c82371a7c7d641158bce1e32088c11f0229043641881c2820f1fac1f1818881e341e4232909281cf416c232904a81bf0b3c07040dd879a0f4c181401981f200642918030808b05640af85630089035607a816f02b1033e12b825900d503363b682708063141401883fa819300c42a640c780621402061c03103a90306018816c817700c40bc40af80620792056c03103c502ae018817e814f00c443340a5806221e2050c0311065025601880e6811f00c43774087806216b203fc031022101ee018842280df00c41d0406d8062181a035c03107bd01a6030811a80b7006c113852b0ec60fe432886390c16158419f8146809300248d64045866e05ea01ec03101fa003c2138543081a0dd41fc87790396139c28d84e0806300c401e805f033900f60d28030807300144264035909a1604002845c806712842244031810e00b4056860d006a0f3c1e3835f00660f64018805b002a006c14683d5000200e4022831f010e0854107861b0c26012415a840b01821604036803d014201a40aa84ae806b02ec309803480b70f3c1e381ab0c1a184c018804909f6) (ReplayFast.packedGroup 6 0x60674f888d1ca9054634d8ed882330464731408d811a39c201fce850302399a00fc02f007e054400f41958d3e00e20a8c69f0c1a03f401c403f803e00ac017860d0879007e01f8051003e0654017860d044a06fa0a1c151024a050a0cac60d005e422c30582e2803f00fc3ab858500a2017c0ca860d2292072400f802f037d007e017801e83af00bc21841c98fda01f20cac02f03ae072400e8051007e06540fc803f0e8a008401586a3048239541858e56848318342a28e8283f31d5c2858585111a183403e81f900563e520fcc1f905da0f1c13b846523c107e60158f3283af014401f8241005e014401f81d70c1a007e737801f1f0d075e3a287570ab216140fc853f03ae01f2120c7570b0a2234306807d047700bc0fec02b1f0d06560fe802f0329082e017908283fb1d5c2c2888d00fa07f4306802f041507f60158f88839300bc0e4407d8286169c03e41c98c1a0fd208cc88d1d6902364468ec0807f00bc30683f503fa066c01f80190c1a014408c86bf111a117c285808d0392086413b91390a9644420e4cf430d3e072211bc6a31dad08861d58336807f00bc306803f03fb05040dfc02103f905060108e6e807f183401f40ef8e1606fc389403f828200fc306869f0d46182c86d403f8c1a182402880ef111a40fc8448ebf0546119413b8185007e09ba077c0ef0441065601081948443183411041b98372074a110c01d2105082e351820a830b09dc289912722810146028819b01fe06120e4c0191ea5061601780510336061401381c90d3e1a8c1858f2a839300ac77981c90e89082e30590ce83eb008473341db9f2a151485d418580a2066c013874505a215040178f0e80a300bc028820b03ea03f40138221048600ac0c28ef304da1f3488282370c26076a11bc3691ddd08860158ef483eb014407e802703e9087684486112119086e0138f10841700bc0288027005603f43068ef283fb1a7c74041db80563bda028c02f00a105e6007835f067e00c4061c51b066d0146010802700a2392430b823a80a3009c0be805103b6030c0bc41db875605f4787802b1de605bc0c183370bde0e740e4c54503b50146013805103fa00f40bcc1f500561a7c77c4051804e07240be81790c2e01440fa86a300563bea0fac02b1de105e67878ee71e363c2417681790d461f3479091050c220da478e41c9804e07220f1c69f1e3d076e3518f208393183478786a30c163c82028c7790a8615dc2be850500a214920cac60d1cf9064e34d907c82cf1a7c86340ad801602b20b2c54520ad04ce34f8fa282231a8c7d240ef803a183421840eda08e034e34d9044818f42ec34d90b881871de42a1816f017615f408840bb8a860352058c2e3211502b605880da81531a8c050c69f21cd01fe351905e803b160403f820303b6007407e802f00563dba03fc02f003a160405040698b020014001882908ba01a423b850300fe0fe2050c02700563bf43bc8eea803b0c3c050801d0b02080c0ed80fd04c9028618780a1003a009c0158ee8814300bc054828106e2161c07d80a08153007405483ef0b021de2054c133003a0d2c7e18581220100d601a82210a6e14fc196408981fa02aa034c4710b4611e42c08069000a031a03dc6a3209d01a62c0884d040201562e6837e803b00bc00e40518a7205c41ce404b88f607d41474015802a11ec20e829700f60fda01cc02b1f390076025801d044220a42058038803b184c02880050039014642681670a7614cc196401d8c2e184c02885810ef208b40ed845d114e102c2818193018e02a400e40518b0202b40b28089052e17b4069404b8b0208b402580510396059402e8297000603e422e847b011a19e42e881410c3a015407740518b0206540028829114e014445e8477018e02ec1054051832a001441480f9011a1604453845d01fa000c025822d0282030c30e80690986015411b85030bea156c2ae80ed00a200720d5c58104420b7433c854e832b080c10e414d8e2a1c2c32681ab0d0103be36785028187160422e882901de050402a85030d9e14d438580c30329015622f850b03260a540f18563152a08fc121824100aa39fa0a0c2b320e503be29e81c70a05012e2c0860b0c12012c0b2805d01120a5c22e85d101a705341e083a31fe1012e304804b00df0b34844404b8c121604116821b0032012c00280031052117445388bd01a611dc037837e809716040be8203109a02ac0b1800101de156428f804b027a07241b085cf08f2050210dc581043a080c41180f901fa117c046821b05210f3e20f8f86852300ac7bf421b8522086c7668ed50a2a3a62148c291078f00ac74f429184ee00ac8f08f94846f078c2a48214843b009c0fe4141852205020b3c163109a16040b3853b046d086e13b821b0439060613b82b6828305044ca8aaf030227d211bc3670b4a1c4c11b870a83370f1c017815b0c32066a19bc0fd066d0f1e0ad8617031d0ef63518f688543118c3ba425785ea20643f38754848f091c3e8886b04ae0a821d5c5770e210e9e24283f685df1a941a542df9f7e1a747de42b784861db48a04265805600bc7b2418f887e3f3a0a2cfbd0d3e3eea058c0b1028a2f0c2e7818e84371eb48a0419785de086a0adc15b032e3f2a0cdcfb30d3e3eda0adc6a30d363f22094c1570756056a058c2110d260b7c19a826480eb)) (q (ReplayFast.packedGroup 6 0x20da022c005001a0394145887d0102024c2478383022e073a01ec23100c2185c022805700223fbc01e807500423a2a03ac061008a185c02b80111fde00f434d80211d11015e03080d9008b06f408c80fd00ea01143d5803d00ae046407e85430a0a142c28485670c2e154403d869b0042390203dc0211c7d015e08c80fd0a86141428585090ace186c30b855105a9011603a804500ae01ec0088617016e1a6c0108e5a816f008472c407b823200442a180fd0a0a142c2848567037a185c44685510631015e08c8543037a03f4282850b0a12159c30d860d0c2e015c2a8807b0d3640b47598fdb1cc2051c0f082f31e7d01ee30d901280eb01140de811901fa150c28280c30c2e0612022c1bd0232150c30980fd0c2e1d1430d85090ace141406180750f5600f402281d900f6046407e85430a0a142c28485670c2e15440b6407b832e01ec0ad835103160c9c3f486a321fa430a03ac4bf0c2e0a3a02bc1bd023203f42a185050186186c30b8075033207940b8842b02b210340fd80b7063a0cd402b4045823203f42a185050c36183402282b102b2005c0718122807b06f408c80fd0a8614140618617001a001c05d8199085600f208cc61702310a3e00888e68507404c7558f3b05763f5a08cc46d023200ac30d846d02750a063a285850eae077439680ee824b03fc3a285850eae04940d64061837a0184260858108b909ce35290f084db11948948512823b0474069c6a301a5059e0b3907e814309b4050426f8d4a4102136c6a308fd0286050909884d301a44264125824a169c0ee42658b4a03ba05dc543074901d607e854301762f0c263807484ab46ec0cd41bd8c2e06f416881bd023d048e09182438452154c11542418d4612a20dec027037908ce826869d20a108c630b81e6843342a434e90ac841f41140fcc69d209107d634d90a2823f1a8c08f41bd8c3606f20f3c17f03cd0726853869d214506fe1419006837b185c1e841ab8d4640ca0cbc6a3096902d635280b48327118c1c6418186ee0c7a09ec51b027901b628d806c82f306ac4064143879a0aa209cc0fd02f1049e2d1829482230e0c0934011842e0042087c6a32059040605a901681d30ee478040cd8c32033483886a32091033630c86a10d4a411a05ac69f207502be352869f1f5d02b6352869f1e59014635286a31f6100fe352902e807b0e8405a840c803f0dec2688438802300fc008803d003e0c8a01fc02f007e004401e801f00a21a7c010802b1f4e0eac0c1833721a6150c057840d08523a3201fc011003e014401f8021015a03ec2c287570ef201f40248e7e815b00fc008803d003e01440cd869f1eae03f434f835100420bb486987790a86185c2b385050a161e5c35181f4807f004401e801f00560c1a008c02f021e033405683ab03060cdc2a18051015e1034214803f00220722056c0110202050a01fc011020204e4015803d003e014400e822d0222050c1d58183028e0cdc01080ad0a8602bc309840d08520e5c01f8e3c815b051c1168ed11cfa0afc0b78225001602b43e880e902d2103c8f683b52169050e01e801d1ea2185c24a41119f36185c0884011805e0044121803d00a20334010810f0ef2150c30b85770286060c0578337081a103c2148e69032e39aa0a1c051019a043c3bc854302721414061850b0ace185c0108101007a1a8c0c085511e9d043e008839900790336008802b007a3dfc30b84048023040409c802b048600f4028802f00421a8c087814302ca1de42c2819b06a21a7c06682770302004477041819c9e223474d4165805e0b220a1c051007a090c0158139020200bc01086a3021e151430b874503360d4406682770286051c10c41439d322234726410f821e185c72b8f37111a0894750846b0335043e0c08f331caa09dc11280cd06a2066a080c03d0d4604e4015824300a2040401780210286066c2c28745021e1de40b2414384da1f441ee82ed021e050c2a185050c2e142c7359139111a3ae20a1ce6520ae22341a184c91d6d043e7c186171efd040601e824304da1f3c3fb87cd220a1f441ee82ed027201440808143033608c402f85850eae0ba42858345021d050e3e691050f961f5c11982e704e504e601e813900560bda09cc02b007a04e401786a308c2185c2594139848600f4176826d0f9a1f3c88287f701fe066c080c351037a09a204bc6111e8d00f6015802f007902362c2875700fb050c03e403d803e014401e834f087a03f404686130e8d02367be834102020d2c0be8003000a08b432f82b7004209d413b8e53058e039404b83c1079a0ad4062403d811a00f409c81930c263e320c9c0510a861de430987450a0a159c2bb850b018641ec2a89121037e3b1c22f8825004239d209cc03d21121844058411984aa3e4201ec051007a046415b82770042064c0fc86170271064e75f888d1cdd04660288193023107e630b888d062104660108118832702347be8051207e150c3bc86170a0a159c28580c3032506fe0a38ebf0c2e0c420c9c551030b064c83f40c38ef215dc2a1820f018500f6046801f00a2410c8428f8b0ef2159c01e8021037d00f60c29077004200f473941f59d1e223476d415182a23b6a046c01d011a420c3099094811b07d400e80510692410401082b704ee02320fac01d003e42420e4c01d03e906fe761888d1ce5) (ReplayFast.packedGroup 6 0xbc8394069807a01a4017908a80d3015c010800d00aa00f434e81e280af025c02b8069012e015c10d4097807a015c04b87ab01fa075c11d412781fa1eaa034c69f004e3c9a02bc021012e01a4009808510fa050412f8303237601141c2837902ca0214130828b00ad01a604b8021024e01a401e869f005e0b2485c90d508c60a5a034c03d02821a7c0fe802f059201a415441fd807a0ada093c021012e07f40934045808a22320fec87d0282021412f8303070a0de4130828b02d2015e38686570cde015a093c127007a00bc8459073210e1a6c231908d02f608ea093c169007a0504017908b0d3642341588069911a03f407f83750026039441281ff017e01a409383650a7a140a0f0c03d053103761e980dd0485068634f81e082d300bc0d04097812e00e401e820a812f00f40b48097004200e4107802f21161a6c846823b027207f4839420f8072083a04bc09700720afa04bc039007a082c01c803d043a083c0a082a31e863d047a48f4508ca1a6c13d8f4b0ad2025a151c039004200f410e820f0546003413d8027005e422c8398f0f0a2a0dbc8e78fc2843b00e4010803d0282016c105803d041e00f410e82a3805e421a10ec467005e422c842869b05e2087214cc141005e3d0a107c02f1d7d078e017908e82d300e40b441db88ce06b20c7c6fb05ad041e2f882d90a55023e34e8eba80d30dd42be808f06ca0e9a01cc03d00721a7c03440398d3e00e40178ed4807300840138039005e1a8c34f90db0d3e076c0a086110d3e3d4c0c790d703660a8c0158107041e3e720edc3951e3d00e601081db005e0034351802700723c84071802b1f3d00e634f81e302e600e20f1c6a51e46038c0158fa083b7008401781db004e078a0edc00d239e00bc34f8ed50d46050414c90bb1f9a3d3430881b3216e0a8c015810703b63e542b386fe85331a7c16482992199016e02d80f701821372098c05b001a098407b8435093204c4029402180420b3401e802f1cdd0b36010869f007a00bc74042bf807a01b6017903e80d300bc82a405580da01a402a81628577147c01840038e2a0a340d440018002000c05541a1807a06f20b9c5810125035629780d482830aec01e814102d300bc0de40db82e605a206ac0db0126151415f81a101a905a607c85f502d10afe04983430a8a0eb43b242bb807a050415bc02f02e901de03b84f88567182c0f34165804e02b20a0c03d01f205041018165005e0ac20b2c203007a1a7c01782a88283059407c803d003200bc839908b21061a6c84681fd1d7e050444682b1804e3c3a0a0c03d028107f601e846502f607f204ed1ed224a027214ac50b0eae05120b2c03d02ca006407c869f052a00f401790cd05323b540108e81111a0aa60138f1e85331a7c01e8465052f00ac0bd8f9c852b00f401790b885230dfc2e68366841f159c049409d88ca027428941e986a214c20f2c1e9044d03ee0f2820e816f03ec05b4125800204920edc03d03b506063ad8180851f006c1c840ad815a0e1a13cc07b1fd50206040813c80bf017c09e417b81fa05ea097c27b025d09a6068889f034905a628e816884bb01ec1d9425b807a3dba11fc69d20a9077623387da827b077412d40558a3e160413480550279077611f81dc82bb06740ae81a484b708fc78a869b0c323c5a122c0231cee1a6c30c8e78847f00a40d842258d4a43d20f2c69f0d4a41ba0f0c6a51ebd077630c811e837b423c34e908a836b00f40bac69f02e906c601e8159035f422c0c5c61905c5056601e8619059103b623c837081531a947d040818c32017e01e805f016200f4164805f80be020407e802d0361020602f80fd03b9017e040803d00be02c2040c05f01da18540ac805f03ce02a403d84ad111a0c4424f80810c1e062c34d907f036a427a0c5c0810c1e41f423282572139020644683110102062c85281390461062e34d90a3027200b47c740818102062c34d90aa8317127c13c80810bd21a6c415886d0315056602f812b82261a6c0ac4113804639da040c467010220ac41a87c910da1dc446f85f9060a0e4c11f8717068a0a641d4823c81031d54854405f807a0b2430a869f0d4601ec030906d0152017c446869f0d46183c23790f31dc20784863405f8152079c02f819b06a21a7c35183e121e606f424f802d035e044c08d82ed08ce04ac09c8f5a80c31a7c35180231d25017e446803d0e8a1d5c2c2805f239e089404680610ab21524040835b0bd6204a0f0c46504ad06d620a81b48153078425180a903c3079c10181e103ca00f417180fd0d3608c60168f9083cb03f401e8f8f005a422a0f0c0fd007a0b240eec02d0235076601e9055005a0ce20e7c07b1fcd06f686387ed1dc106b642f879f0ea9069e24f85e883173b2c233885f0c1e427a030c05f035a01848ec409984b602620bac6a521b905c6072800902e905b60728009009d056e35290d882b3008c73c413f883204fa049c0fd0125048e01e83b0823301ec01e83b28097080c0258068822f06cc23282ca81c703f48c840d988d20ca2061c5090a0e03bc2d281dc817718640f340b780fa141a03dc07b016e00bc7eb40b79fc618641eb40938a8a1422040c4fb0a92173c0d3407b80f600bc1f5407b8c32239a036c4791052203403680010bde04f203ac51b048901861c5828d0e1d015e145808504ba))) (q (q (ReplayFast.packedGroup 6 0x183c09d40178006183c0ca809e800700f40018195076e027c07f8585004639740168143009202dc7b9400381fe0c3c30c80810142005c0438002802f020402f8027007a1d1430a858501321d5c290801701de14dc072807d066e194c327818d01d601da001c619004e020402f8615024a000c1154087810e074404c40178b0a02643ab81d1002e147404385490e9e1c52050c285049e028a001c7570b0a000a02fc5190516004c042887d00be11d442c824f06060f04053861509e1000e08880028133009c30a86190501017e01385190142017c07f87570b0a1d1430785350192149432e81b70b4e0262050c01310fa196c42c872f0605009e0508081007a033c0768395004e00d434f80ca81db06540b640cf807a02b40ca815e814303b401080a100b7016c1d740a18e8a161400c801b0c2a18648e7814b01de1cbc1c58003051e0d74142817900d60c8415c83330479015634d90228097119c0b740158d3e3aaa000c04b0002005402a405b80b6008404f404f81ea010e050801b02fa0064429830302d21e0c219842f009e18640218230809f03f415d83368087094c0be885306060ccc11e801b02d21e0c217804f07861a6c01682d31f1e033c021812881eb00f4845802103164022050c021007a0284071c1af2011028607180950042028430c900a81c70084122805a81a7034c30c9046818300a40d040b580b60eba036c28f0fda0304083405b806a01b401a803d201202d4808805b0197008c72e405b8196006c07e80310a36147c19b80191fee00f48048139085e403c3b1845f090a3aac02d827b035a4032065c03d012e402205ac611077d02b601c9008813f1a7c01a40538d3a00d61e480250c2240d2012c03d2042008c01e90211cbe00940cf8eb0804b397c056809f2036400c01a80251fb209dc0298f7b01fa404c10f87eb032e02740b983ae813f00f481080251fb202d401a83af093e400c01680291ef603a407e87ed1d6209dc045903b027240c40ee83512025022e045912705f100d601a8f7b00a700b407a4035815a3edc80985850126065a012c03d2042014c1d781a91cbe003401280e901c6068a012c0ad00a60ebc1878fb70b0206a472f803d204204c480d865f013e00947bd8035012603f4426816304ca0a42029c0530352397a029c1b50262406c0de805308be11941b98eb080a706f401e9021093e0034098901b015a1124416882b103e1e0440a82f52056098407b84d704ea3ac403880cb009e014c2b2840f086e1acc1f385270a1608520dec03d2042127c0da800d200604c480d903108c6209c4158835102a1dc417a902b01ee09d4138901306a2473c7db41b582da03d20d4c03d00464082098c0f50046397c05681310272068a098d0310046397c098819f833e03f40d1c02d1ef5067e446816d805203a2098d003015a02541d780231cbe3ac4098827b08ce06b481540f5807a408205ac03d204200a4011802d01d2397c7bd800f01c502b605a901281570cf419d816c814f094419080a705d5005e00b81d1014e03d41134089834202b201ac0fd109a14fc04481730b020f840ca803d0c7600d405584d509d213b410880c282df09ec0d6404d81fa006c00c8031000e147c0b785ef033e1e84242876309ea068c14381a901fa006c018851f02de12143b18615029603543d080190a56013404d84fb01dd06a618183c30e85068e00d85f110b20e6a0cfc0fd003600c428f816f0bde006430a80650e8a16140cf85f1051e21640e681a906060a341c2870e833f006c077836707160a140a08003010e067c0b48156813703f404d85088343048430c81a08243048435182d0834303a40cac021002204620bec25309b105e6114822b05120c82062c0c51ff505be07e83370a6e01d20a0c3150281037612180dd0606099c24c4169867a45c20b2c333034502560008094829b008400e4143a01200a478040c98192071428340c98a0e14240e380c882830c5c05340f58642029c17e40e58d120a1412980850c1e003417d81d504a600340f2816f062e07ec0ab407580ea1412055c17d02c6080c055884d0ab205e422880e500523c12072c1790b020cb43a6814c81ab0e2439585f0818b00847ee801120b101e68f6829c80b300f47bb4041807a0026004869f20421a7c0118e5e8013002410b804100b201e47728f051dfe0bb411a825480f300a480f8ffb203a3cf403c822f0f5a0e4a02cc2170082016405fc0f502de002406a91bb0a8a024c04dc57d0739016610b80410d3e0164781802d1dd901660128f7a8083039402c8009239e010444680fd013607c4062409b82860ad41e081ec812f00b47b9406d8d3a405a034c27d03b501760088232807300f40178039005e00847ef405786a6145a022c021023100e600881bc804f0044010825c803f004c09391cf01ca01141b1801f017d008601e802100ae01a401c802700ba02ac34f81d880d30084036402781f6008601e805700d2026c01c8021001a009c0178f0f01c608ea034c057012e01a40a0869f0d4606847ae817300563cd204bc06903c1025604a805480d3015c0348039005e06d401e81cb01fa0652034c05700d200f40b481cb01fa08ea034c06900ae00f40178ebf210e422c13d851506de1a747e1830f211d01a60348165007a025a0b2c09500ad01a601e8069012f) (ReplayFast.packedGroup 6 0x1dc4398911100e6034416081bb0a2e00a40818844804f009c00f800103e9009e351801f804e1fac00f8053009a186400080290342027406790e2804f007c0268619003a0004013827504ee3fcc01186891d21009e10f90a4803f01340288619003a0f8413d846900b202043078253004e016c3f5832f213e3d2c20a801e80b70f6c8f6911105ea3d6202cc01d004611a40268619000201643f591ed05ea183c07c4059865e39e2029c01d00260004026861921e209ec859860f043e43bc03c87ea80a3013430c80770461013602680770072025a026c02f0026040402680ed0181013600e846502f60004819901501b21dc4197401d809a00bc00e8ff6809b034c00ec02f002600740668100803b00a40d080cf00ee0f84000801d20b6039c0bd81c0803b00a40d080cf005e004c234801d01da186403f401d80ee05ec27e860f0c2a1a8c832825720d1005603b8f7c8027004c1ab801504f611a416b87eb0fc60f6c8f6886d00e201cc888819d07d20fb40d286490b2a104c38c8517108a1dec01480de802b1bc400086a50391004e352839e801f1ddc07040078d4a02b2001c12301590006003800100a600bc001400b807a08fc06240078c3200040f34003800600f40008174800700f484583bb000300f4000825d000600040408011006a001c09c800f06be01dc0188075040214f41df4007802200d434f81128003000c00380210002016a003c003000e01dc02740078c1e000c30a8619003600040268007022201aa001c015000600f4009800d0162007430c825302fa02140288059001604b40bb80f680b30054009801d0c2a0144129808502fa214c30c800d01860c0c05985770afa0cf405280a680a3003400380610279007600a802107a20054010801d0b020ebc2b380b10026016401e80c700ee0d0c285855100a202ac04f8eac80a30054009800d000e1514001806500a202fc03640c7875e4034056841504da3aac05580c0803b00540108035003a024c1e240b1802a0084307860b07a10186006825300d5004e009803d00c204ac0584061802600f403082c88027016400a80210c32182c06380130516021442c826701ba0b8432c8487022601dc0c18220818f031c0678173034201dc01480ac818f00841d780c708ca05ec03b81139cba008c05640c7804200f475680231c71016602c81170c3200f406381670d461a6c089411780b204f400a8059001a001c129861900d601dc0c24059802a008401a802100b103be34f8038802b046400a80810039005608b8011002a02040778343012605cc28585670aa20eba08bc081002206fa00ac119002202040df8119002a03be008808107a100560088081006a005434f8011007a3aac00e8147028500560088081006a182c0778011002903be00e8011006a1514036805101561a7c72e80ad022e3cea00ec0ef003a00b4056411b9cba02ac7554117826a07ca071c03900a502e634e80ec80d7089c24c8229028208f403580b901c50446129824f04a2006c00c8031119a08e40ea81fb0135039604f802101ca01ea04fc02f0c32027a083c58320c103fe307809f01fe01ec00882b281ff008407ec60f013d03de05180a70afa152203bc07701ed03e6874819d1d1d01ae15682af00d503de01e80f7059102ce129800702fa077c0bb80b3047903de30c80ee81eb003405b40ef813e01dc352869f004200f407780111fd903be01e90dc80ef00b403b40ed875e033c08040eb8356403a056c03d01590396008817e815f1a8c13940a9805e00440ba406d815202ba002c00500d9038e0028164813b001404e4075800a01d2061c0050185036e002837c81b3001418040cf800a080a065c005039500c60028030819300143d540b7800a4642057c005033102ae002888c815300148d340a7800a1412051c0050a0d026e0028156813300143f64007800a001a043c69d0201014e029810080b31a7c80340518e8a026a005c00b01b5012601083ae805700e41414027807a0622002c02700560012013c005005a00f40718159013d007e13d80d8800b03f4002401787a60f2c1498858800b01640438021000a3dd4013801e800b007c19580590042084c02c809900a2183c002802300921a2430c827509663ea407c84150052045c77d80171d41028624f8192800b007c002813281331a8c00f40598132007c01e825b0142020402c40a1802202a204cc081003e017e017809e803f007400f86150e8d007e0438f8500be0074040860f1f1600147c4841500523bc407c803d093e008c1c68e5308ca007c74e408780ee007416980810d3a013c7c9407780ee1a7c01a8619023501de010822d003a0b9400880ae80a300f41e7401d80723dca002c005000202bc7c9869d05a50016002834b00a203fc7b5814d003a18641de4051800a0bba00ec0ff1ec10016002805100be016401e8021003a02a2028c00500a2017e01e8f8680a31a8c01e86191f3d001601782130c320c6c04080510c3200a407c8005002e0482028c20d0d46017a00bc17d04a602ac0b840058102183c002801706820d3c10682c7082a1a240d9861904ea0d5416282ca802f0204307802f000a1a8c00b841500be1a2430c827500a212cc75088290366117c165405f8046012630c8e56804f1a8c30c8f98802f3de430c8fa88007065400180170c16)) (q (ReplayFast.packedGroup 6 0x6c2006c3af009200440e74005803e04f400f80bb003e003404c80010102003c00d801900ee027c00b8031000a147c06a8015003a2334129868910a646dc11e401d81360e0414684fb0e1d0056006801f0102006c018851f001e000406a8019000a027c1d4400f809e0202006c01f003a0054007800101020324006802d20f241dc75e908104f6033c83a8737035900b60078015003e0204064801d0002027c0b586a3019e430485f8ecf009642f2006c00f000200343529078801b1a8400f80810192007400a800f005a003405b91cf0d4a3af483a8fc104f6022a016c00f004639b404f8e7a803f017c017801f001e00b4803869d0202025405a402f805a1a7c00f8001201e007400f802f075e00540b6807b201a04fc034811a805f00b400f816d088a02e200fc0ef00590076007801d003e186480c8021007201ec35280112189007e00e801f005e186401a402f807201140088224803f1a7c01380810086086200ec24104b1005600a807b004245b430c811c802b005400782170102007401a80e52089007600f801d005e05b200fd001002200da00ec01d00ba3fe200ec0010132007400f8fff00d202e200fc01101ca07e200ecea90022023a00ad0630d3e410a007c01d002a003c0178ffc801f007400a800f010203240148f0a802b003c00e8015007a010400f80810c32032406d87a10076022435190eb21c23f4c1538046803f007c03d8041001e0074026802f007d0136000803d00220024087401f803e003a023c3510541010600e8039201a007430c84a4801f00740078151001e007404f8ec2803b00740078041008e00e47554047805e027c1314041803a00540078081082a008c01486190082011c11b86a31d2e03d47204047882a118c1c686a3093e3b7a020c0290046020471d8ec71d2a003405b80a11d81009e01c9010803b00740138081005b00bc01a401d802a009c03d802d0102010400e83ae8083004434f80e2805b1054231802905ea095c34f91ed048e00b4019c22d0022038a016c02d015639d2016c13d01d1009e06480290111007e064802102d900760658086802b003c00a801d0002007c76280c900523c4a00fc015001e000430c801f0192054a00fc029023d00760108001201e3abc03b812702d90056007800100f6020400a900f1d5e0104075401581ca00e2007c0150026003c000909b1f8e428403183e101e2095c84940158d4a01dc009800f0002066c00a83430a8a024c28587450ace160c2a890e4802b01dc0338015011a030200ac013000202ba009c01504f60074234800f0d3a1a7c00f83ed040a206416d910506121cc403980d105ae069416084e506ee0e3c1ac88031346004a00fc69f04f611a4355850f0a2a09a40d2887310ea0f6c3b8807305ae0dac1c791a30385005600780150ace009c212829501f5005600a800f0289005605184690a160fb440c87e7003e00cc00e869b00ce011c0bd802d0029011e8238f0d00fa01da01bc69d20d5007e00e869b00ce007c03e809300523c3200fc07720820c3c07d401d88d2003c00e801f0a160fb440c87e71f7a011c026905d061e41bc350906d012600da026c01d08d2007c28583ed10321f9c0078fbd008e019c019808900fa00b47c04027809a009c2c1826e809b0c4c2c082de808f159c2c1851320b9007e00e800f003e1a848368343006f01dc82240278b0a041a00fd06f0eae3ef200ec469001e09ec00e801f059601cc208841507b61fac43980d105ae0694324836d0b260b0c013816110fe179c37d84b0804f164c3f580d105ae0e3c1b6850b04f6450409784b1114620041ac807701fa0d0c237401f803a142c234800f0412165400f815d04d20694437887310ea0c2414f83db23da1dc4398829d07d20b5c160841308220dac1c780270212041401680bd005200bc07083ff08021e2c3c789a30eee44640238801233202440f782ab0492028c2b380370cd21d64380824b057a0d6439f82e709fe088a01bc75f0cc609ac15e401f8b2a09ec234801f021a035c28688ab00461ddc01b83e903d6206401482db01be1cc201bc0d711562a043bb88a306624464234802304f6104420a8181006e093439883db0f021fac439882b005200b41ff840105ae19242f4838f010615cc0f7866304fd00de13d80370fc600a443680df0c9100de01b80d0803f09ec234804d0e62007c32488750ee2063a026c3db0fd6063a00fc75b0b2a082423482cf09ca007c0ce83e908261bec16b87e50ee20a7c016802907fe100407081550f161ddc37c86f322320af4336829b054a07ba013c59500ad007e40c9105031d007613d846907da081440c82db220a0c24398807305ae069416784e50df6035c4558777002700a401180e0801f004c00e801f004e09ec23480230d3601341f6820510320b6c184873100e6069416784e501ae00a400788aa809b007400f80270d36008c234827b0026142c05180a70ace149c026832505960fa40f582c3102e206440f82db0612100c39881a50052136c070811501ad013634d802308d209ec2098411082a013443a888f034a1924323859300a21e141ed830d064e1fac06882d705860d341a381d3096206cc45188a90bce061c1038029005a44648cc819103ee014c3618149029e042a029c0f3026e042a028d111037201ca026c27b07e6) (q (ReplayFast.packedGroup 3 0x5b2005c003000e001407f80010016403c0098eab005203a401180ab1cb9002e001800900f6001407f803280130014003800301fe00840138025078a182c00240038006001e30780048007002c01e8003203e008401c82790022056a001c003007a0b2401c80550049000e01e80ad02ea02b403b80930ace1514000803d0e8a160400680070006049c08c80110011000e01e80ad00ee024c2c0800d0a8a1d142b3800f00420044001400f800200f480e8fb503d23ab2003c03d0342065417f83511f69001601e800500de001400780ad000e008434f8024800f00f4002800f015a001c08c869f006a004486e400f800a) (ReplayFast.packedGroup 2 0x18001007a02a401c4003808a000600180350d3e1a6c80a86110001000e30a8001800a000c07f800900f600cc0018007006a05b405c8005000603fc003800d1d56002c803901100123fdc000900f034e20ac00c87c900550036001800b000e001407f90070132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34428 : (runProg 6 (evenMask 217) (s34428,get4 s34428 0) p34428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h67 h85 h89 h105 h115 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s34428 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7574 u85 85),(R u65 Z20 65)⟩,⟨Z774,Z5224,Z774,Z774⟩,⟨(R u3 Z1774 3),Z5954,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2483 112),Z6628,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z284,Z3828,(R Z7696 u89 89),Z284⟩,⟨Z1119,Z5369,Z1119,Z1119⟩,⟨Z1960,Z6116,Z1960,Z1960⟩,⟨(R Z2837 u117 117),(R Z6853 u122 122),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z459,Z4857,Z459,Z459⟩,⟨(R (R Z1355 u89 89) u122 122),Z5550,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u105 Z2122 105),Z6292,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u57 Z3118 57),(R Z7096 u89 89),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z622,Z5067,Z622,Z622⟩,⟨(R u96 Z1556 96),Z5733,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2338 105),(R Z6458 u85 85),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3372,(R (R Z7340 u85 85) u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3653,(R Z7602 u122 122),(R u3 (R u1 Z91 1) 3)⟩,⟨Z921,Z5257,Z921,Z921⟩,⟨Z1845,Z5992,Z1845,Z1845⟩,⟨Z2645,Z6688,Z2645,Z2645⟩⟩,⟨⟨(R u3 Z305 3),Z3868,(R Z7723 u89 89),(R u3 Z305 3)⟩,⟨Z1160,Z5414,Z1160,Z1160⟩,⟨Z1990,Z6152,Z1990,Z1990⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6930,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z499,Z4912,Z499,Z499⟩,⟨Z1411,Z5581,Z1411,Z1411⟩,⟨(R u105 Z2169 105),Z6332,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3167,Z7143,Z3167,Z3167⟩⟩,⟨⟨Z659,Z5100,Z659,Z659⟩,⟨(R u96 Z1601 96),Z5760,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),(R Z6502 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3432,Z7369,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z180,Z3708,(R (R Z7635 u85 85) u89 89),Z180⟩,⟨Z992,Z5284,Z992,Z992⟩,⟨Z1869,Z6032,Z1869,Z1869⟩,⟨Z2750,Z6729,Z2750,Z2750⟩⟩,⟨⟨(R Z347 u67 67),Z4743,Z7761,(R Z347 u67 67)⟩,⟨(R u32 Z1209 32),Z5462,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R Z6192 u89 89),Z2016,Z2016⟩,⟨Z3018,(R Z6984 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u3 Z530 3),Z4971,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1456 96),Z5659,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2229 105),Z6372,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3229,(R Z7238 u89 89),Z3229,Z3229⟩⟩,⟨⟨Z693,Z5138,Z693,Z693⟩,⟨(R u96 Z1643 96),Z5809,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2427,Z6540,Z2427,Z2427⟩,⟨Z3462,(R Z7434 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3761,(R Z7666 u85 85),(R u65 Z233 65)⟩,⟨Z1031,Z5329,Z1031,Z1031⟩,⟨Z1929,Z6080,Z1929,Z1929⟩,⟨Z2795,Z6816,Z2795,Z2795⟩⟩,⟨⟨Z378,Z4804,Z7806,Z378⟩,⟨(R u96 Z1245 96),Z5521,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6254,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3067,(R Z7034 u122 122),Z3067,Z3067⟩⟩,⟨⟨Z565,Z5020,Z565,Z565⟩,⟨(R (R Z1514 u85 85) u89 89),Z5704,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z6418,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7294,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z738,Z5178,Z738,Z738⟩,⟨Z1712,Z5852,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z6586,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3515,(R Z7516 u89 89),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3615,(R Z7579 u89 89),(R u65 Z62 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5229,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u115 Z1799 115),Z5962,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z6662 u122 122),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨Z289,Z3832,(R Z7701 u89 89),Z289⟩,⟨Z1139,Z5374,Z1139,Z1139⟩,⟨Z1967,(R Z6124 u85 85),Z1967,Z1967⟩,⟨Z2862,(R Z6860 u122 122),Z2862,Z2862⟩⟩,⟨⟨Z478,Z4862,Z478,Z478⟩,⟨Z1373,Z5560,Z1373,Z1373⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z6302 u85 85),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3147,(R Z7109 u85 85),Z3147,Z3147⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5071,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5745,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,(R Z6470 u85 85),Z2345,Z2345⟩,⟨Z3380,(R Z7345 u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3660,Z7610,(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z933 u81 81) u114 114),Z5261,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1851,Z6006,Z1851,Z1851⟩,⟨(R (R Z2651 u50 50) u51 51),Z6696,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z310,Z3876,(R (R Z7727 u89 89) u122 122),Z310⟩,⟨Z1167,Z5420,Z1167,Z1167⟩,⟨Z1995,(R Z6160 u122 122),Z1995,Z1995⟩,⟨(R u57 Z2950 57),(R Z6959 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z506,Z4927,Z506,Z506⟩,⟨(R u32 Z1426 32),Z5586,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2206,(R Z6340 u122 122),Z2206,Z2206⟩,⟨Z3182,Z7159,Z3182,Z3182⟩⟩,⟨⟨Z667,Z5105,Z667,Z667⟩,⟨(R u96 Z1605 96),Z5767,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),(R Z6514 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3437,Z7386,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3719,(R (R Z7642 u85 85) u89 89),Z185⟩,⟨Z1012,Z5289,Z1012,Z1012⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6040,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6739,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z352 u67 67),Z4760,Z7768,(R Z352 u67 67)⟩,⟨(R u32 Z1216 32),Z5473,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z6212,Z2021,Z2021⟩,⟨Z3032,(R (R Z6989 u89 89) u122 122),Z3032,Z3032⟩⟩,⟨⟨Z542,Z4992,Z542,Z542⟩,⟨Z1476,Z5668,Z1476,Z1476⟩,⟨Z2240,Z6386,Z2240,Z2240⟩,⟨Z3235,(R (R Z7245 u89 89) u122 122),Z3235,Z3235⟩⟩,⟨⟨Z702,Z5142,Z702,Z702⟩,⟨(R u96 Z1647 96),Z5816,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6556,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3488,(R (R Z7441 u89 89) u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z261,Z3794,(R Z7683 u85 85),Z261⟩,⟨Z1041,Z5337,Z1041,Z1041⟩,⟨Z1943,(R Z6090 u122 122),Z1943,Z1943⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z6826 u85 85) u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z386,Z4814,Z7835,Z386⟩,⟨(R (R Z1275 u9 9) u17 17),Z5529,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2061 112),Z6264,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3078,Z7053,Z3078,Z3078⟩⟩,⟨⟨Z588,Z5053,Z588,Z588⟩,⟨(R u32 Z1521 32),Z5712,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,Z6432,Z2305,Z2305⟩,⟨Z3318,Z7305,Z3318,Z3318⟩⟩,⟨⟨Z742,Z5186,Z742,Z742⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5868,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6594,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3522,Z7534,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7584 u89 89),(R u65 Z66 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5242,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1819,Z5974,Z1819,Z1819⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6670,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨Z293,Z3858,(R Z7706 u89 89),Z293⟩,⟨(R Z1144 u85 85),Z5380,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1971,Z6132,Z1971,Z1971⟩,⟨Z2867,Z6876,Z2867,Z2867⟩⟩,⟨⟨Z486,Z4875,Z486,Z486⟩,⟨Z1380,Z5564,Z1380,Z1380⟩,⟨Z2154,Z6310,Z2154,Z2154⟩,⟨(R Z3155 u117 117),(R Z7120 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z647,Z5078,Z647,Z647⟩,⟨(R u32 Z1575 32),Z5749,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R Z6480 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,(R Z7351 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3666,(R Z7624 u122 122),(R u3 Z113 3)⟩,⟨(R u3 Z953 3),Z5265,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1858,Z6014,Z1858,Z1858⟩,⟨Z2671,(R Z6704 u122 122),Z2671,Z2671⟩⟩,⟨⟨Z328,Z3880,(R (R Z7731 u89 89) u122 122),Z328⟩,⟨Z1193,Z5427,Z1193,Z1193⟩,⟨Z2001,Z6168,Z2001,Z2001⟩,⟨Z2959,(R Z6968 u122 122),Z2959,Z2959⟩⟩,⟨⟨Z511,Z4936,Z511,Z511⟩,⟨Z1437,Z5628,Z1437,Z1437⟩,⟨Z2214,Z6348,Z2214,Z2214⟩,⟨(R Z3207 u122 122),(R Z7177 u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z671,Z5114,Z671,Z671⟩,⟨(R u32 Z1628 32),Z5786,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R (R Z6522 u89 89) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3447,Z7397,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3741,(R Z7651 u85 85),(R Z189 u67 67)⟩,⟨Z1017,Z5299,Z1017,Z1017⟩,⟨Z1901,Z6048,Z1901,Z1901⟩,⟨Z2776,Z6766,Z2776,Z2776⟩⟩,⟨⟨Z357,Z4770,Z7783,Z357⟩,⟨(R u96 Z1229 96),Z5480,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2026,Z6238,Z2026,Z2026⟩,⟨(R u115 Z3043 115),Z7001,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z550,Z5001,Z550,Z550⟩,⟨Z1483,Z5681,Z1483,Z1483⟩,⟨(R u48 Z2255 48),(R Z6402 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3260,Z7257,Z3260,Z3260⟩⟩,⟨⟨Z719,Z5146,Z719,Z719⟩,⟨(R u96 Z1651 96),Z5830,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z6564,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3495,(R Z7465 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3813,(R Z7687 u85 85),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5352,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1951,Z6100,Z1951,Z1951⟩,⟨(R u115 Z2820 115),(R Z6831 u89 89),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨Z404,Z4822,Z7848,Z404⟩,⟨Z1317,Z5537,Z1317,Z1317⟩,⟨(R u112 Z2070 112),Z6276,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3105,(R Z7057 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z600,Z5059,Z600,Z600⟩,⟨(R u32 Z1532 32),Z5720,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,(R Z6440 u122 122),Z2319,Z2319⟩,⟨Z3328,(R Z7317 u122 122),Z3328,Z3328⟩⟩,⟨⟨Z746,Z5198,Z746,Z746⟩,⟨Z1751,Z5872,Z1751,Z1751⟩,⟨(R u112 Z2475 112),Z6608,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3531,Z7544,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3635,Z7593,(R u65 Z70 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5252,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R Z5984 u85 85),Z1828,Z1828⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z6678 u122 122),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z297,Z3862,(R Z7710 u89 89),Z297⟩,⟨Z1148,Z5394,Z1148,Z1148⟩,⟨Z1975,Z6140,Z1975,Z1975⟩,⟨Z2892,Z6908,Z2892,Z2892⟩⟩,⟨⟨Z492,Z4904,Z492,Z492⟩,⟨Z1406,Z5576,Z1406,Z1406⟩,⟨Z2162,Z6320,Z2162,Z2162⟩,⟨Z3163,(R Z7127 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z652,Z5091,Z652,Z652⟩,⟨(R u32 Z1581 32),Z5753,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),(R Z6492 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3415,Z7360,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z158,Z3675,(R Z7630 u122 122),Z158⟩,⟨(R u115 Z971 115),Z5270,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1865,Z6022,Z1865,Z1865⟩,⟨(R Z2680 u114 114),Z6718,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z340,Z3885,(R Z7738 u122 122),Z340⟩,⟨(R Z1198 u85 85),Z5454,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2007,Z6180,Z2007,Z2007⟩,⟨(R u57 Z3000 57),(R Z6980 u85 85),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z519,Z4955,Z519,Z519⟩,⟨(R u96 Z1446 96),Z5653,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,(R Z6358 u89 89),Z2224,Z2224⟩,⟨Z3222,Z7206,Z3222,Z3222⟩⟩,⟨⟨Z679,Z5127,Z679,Z679⟩,⟨(R u32 Z1633 32),Z5792,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),(R Z6530 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,Z7421,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3757,(R Z7659 u85 85),(R u65 Z221 65)⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6056 u85 85),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6803 u122 122),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z372,Z4776,Z7793,Z372⟩,⟨(R u96 Z1238 96),Z5502,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R Z6246 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3054,(R Z7024 u122 122),Z3054,Z3054⟩⟩,⟨⟨(R Z560 u67 67),Z5014,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1489,Z5694,Z1489,Z1489⟩,⟨(R u112 Z2269 112),Z6410,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7281,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z724,Z5161,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5834,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z6578,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3505,(R Z7498 u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z277,Z3823,(R Z7692 u89 89),Z277⟩,⟨Z1102,Z5360,Z1102,Z1102⟩,⟨Z1956,Z6108,Z1956,Z1956⟩,⟨(R u115 Z2830 115),(R Z6837 u89 89),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4848,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨Z1333,Z5541,Z1333,Z1333⟩,⟨Z2079,(R Z6284 u122 122),Z2079,Z2079⟩,⟨(R u57 Z3111 57),(R Z7065 u122 122),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z616,Z5063,Z616,Z616⟩,⟨(R u96 Z1546 96),Z5727,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,Z6448,Z2329,Z2329⟩,⟨Z3337,Z7326,Z3337,Z3337⟩⟩,⟨⟨Z761,Z5213,Z761,Z761⟩,⟨(R (R Z1762 u97 97) u114 114),Z5895,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R Z6618 u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3564,(R Z7568 u85 85),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R (R Z7575 u85 85) u122 122),(R u65 Z21 65)⟩,⟨Z775,Z5225,Z775,Z775⟩,⟨(R (R Z1786 u33 33) u51 51),Z5956,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6656,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z286,Z3829,(R Z7697 u89 89),Z286⟩,⟨Z1121,Z5370,Z1121,Z1121⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨Z2840,Z6854,Z2840,Z2840⟩⟩,⟨⟨Z471,Z4859,Z471,Z471⟩,⟨(R (R Z1356 u89 89) u122 122),Z5551,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6294,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3121,Z7098,Z3121,Z3121⟩⟩,⟨⟨Z628,Z5068,Z628,Z628⟩,⟨(R u96 Z1557 96),Z5738,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2339 105),(R Z6460 u85 85),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3375,(R Z7341 u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3654,Z7603,(R u3 (R u1 Z92 1) 3)⟩,⟨Z923,Z5258,Z923,Z923⟩,⟨Z1846,Z5994,Z1846,Z1846⟩,⟨Z2646,(R Z6690 u122 122),Z2646,Z2646⟩⟩,⟨⟨(R u3 Z306 3),Z3873,(R (R Z7724 u89 89) u122 122),(R u3 Z306 3)⟩,⟨Z1161,Z5415,Z1161,Z1161⟩,⟨Z1991,Z6154,Z1991,Z1991⟩,⟨(R u57 (R u49 Z2908 49) 57),Z6950,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z501,Z4916,Z501,Z501⟩,⟨(R u32 Z1414 32),Z5582,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2171 105),Z6334,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3175,Z7144,Z3175,Z3175⟩⟩,⟨⟨Z664,Z5101,Z664,Z664⟩,⟨(R u96 Z1602 96),Z5762,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),(R Z6504 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3433,(R Z7374 u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z181,Z3710,(R (R Z7637 u85 85) u89 89),Z181⟩,⟨Z993,Z5286,Z993,Z993⟩,⟨Z1870,Z6034,Z1870,Z1870⟩,⟨Z2754,Z6732,Z2754,Z2754⟩⟩,⟨⟨(R Z348 u67 67),Z4751,Z7764,(R Z348 u67 67)⟩,⟨(R u32 Z1210 32),Z5463,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,Z6198,Z2017,Z2017⟩,⟨(R Z3024 u51 51),(R Z6986 u89 89),(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z531,Z4973,Z531,Z531⟩,⟨(R u96 Z1457 96),Z5660,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2230 105),Z6378,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3232,(R Z7239 u89 89),Z3232,Z3232⟩⟩,⟨⟨Z694,Z5139,Z694,Z694⟩,⟨(R u96 Z1644 96),Z5810,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6546,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3463,(R Z7435 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3762,(R (R Z7675 u85 85) u122 122),(R u65 Z238 65)⟩,⟨Z1036,Z5330,Z1036,Z1036⟩,⟨Z1930,Z6084,Z1930,Z1930⟩,⟨Z2796,(R (R Z6818 u85 85) u89 89),Z2796,Z2796⟩⟩,⟨⟨Z379,Z4805,Z7810,Z379⟩,⟨(R u96 Z1247 96),Z5524,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6258,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3073,Z7037,Z3073,Z3073⟩⟩,⟨⟨Z567,Z5028,Z567,Z567⟩,⟨(R Z1515 u89 89),Z5706,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2281 112),Z6420,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7296 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z739,Z5183,Z739,Z739⟩,⟨Z1723,Z5859,Z1723,Z1723⟩,⟨(R u48 Z2466 48),Z6588,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3517,(R (R Z7519 u89 89) u122 122),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3616,(R Z7580 u89 89),(R u65 Z63 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5230,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u115 Z1808 115),Z5964,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6664 u122 122),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨Z290,Z3852,(R (R Z7702 u89 89) u122 122),Z290⟩,⟨Z1140,Z5377,Z1140,Z1140⟩,⟨Z1968,(R Z6126 u89 89),Z1968,Z1968⟩,⟨Z2864,Z6861,Z2864,Z2864⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4863,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1374,Z5561,Z1374,Z1374⟩,⟨Z2136,(R Z6304 u85 85),Z2136,Z2136⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7112 u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5072,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5746,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R Z6472 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3392,(R Z7347 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3661,(R Z7620 u122 122),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z934 u81 81) u114 114),Z5262,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1853,Z6008,Z1853,Z1853⟩,⟨(R (R Z2652 u50 50) u51 51),Z6698,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u3 Z317 3),Z3877,(R Z7728 u89 89),(R u3 Z317 3)⟩,⟨Z1173,Z5422,Z1173,Z1173⟩,⟨Z1996,Z6162,Z1996,Z1996⟩,⟨(R u57 Z2952 57),(R Z6960 u89 89),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z507,Z4929,Z507,Z507⟩,⟨(R u32 Z1430 32),Z5597,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2208,Z6342,Z2208,Z2208⟩,⟨Z3184,(R Z7170 u122 122),Z3184,Z3184⟩⟩,⟨⟨Z668,Z5107,Z668,Z668⟩,⟨(R u96 Z1606 96),Z5780,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),(R Z6516 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3439,Z7393,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z186,Z3724,(R Z7647 u85 85),Z186⟩,⟨Z1014,Z5291,Z1014,Z1014⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6042,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6746,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z353,Z4763,Z7770,Z353⟩,⟨(R u32 Z1218 32),Z5476,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,Z6216,Z2022,Z2022⟩,⟨(R u115 Z3034 115),(R Z6990 u89 89),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z544,Z4996,Z544,Z544⟩,⟨Z1479,Z5669,Z1479,Z1479⟩,⟨(R u48 Z2248 48),Z6388,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3248,(R Z7246 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z706,Z5143,Z706,Z706⟩,⟨(R u96 Z1648 96),Z5824,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z6558 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3489,(R Z7442 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z262,Z3799,(R Z7684 u85 85),Z262⟩,⟨Z1044,Z5339,Z1044,Z1044⟩,⟨Z1946,(R Z6092 u122 122),Z1946,Z1946⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6827 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z400,Z4815,Z7838,Z400⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z6270,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3101 u122 122),Z7054,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z590,Z5056,Z590,Z590⟩,⟨(R u32 Z1522 32),Z5713,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2310,Z6434,Z2310,Z2310⟩,⟨Z3320,Z7306,Z3320,Z3320⟩⟩,⟨⟨Z743,Z5189,Z743,Z743⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5869,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6596,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3524,Z7535,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3620,(R (R Z7585 u89 89) u122 122),(R u65 Z67 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5247,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1820,Z5978,Z1820,Z1820⟩,⟨(R u115 (R u113 Z2613 113) 115),Z6672,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨Z294,Z3859,(R Z7707 u89 89),Z294⟩,⟨(R Z1145 u85 85),Z5381,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1972,Z6134,Z1972,Z1972⟩,⟨Z2888,(R Z6881 u122 122),Z2888,Z2888⟩⟩,⟨⟨Z488,Z4879,Z488,Z488⟩,⟨Z1383,Z5565,Z1383,Z1383⟩,⟨Z2155,Z6314,Z2155,Z2155⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7123 u89 89),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z648,Z5083,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5750,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R (R Z6482 u85 85) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,(R Z7352 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3668,Z7625,Z141⟩,⟨(R (R Z958 u17 17) u51 51),Z5266,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1859,Z6016,Z1859,Z1859⟩,⟨Z2672,(R Z6706 u122 122),Z2672,Z2672⟩⟩,⟨⟨Z329,Z3881,(R Z7732 u89 89),Z329⟩,⟨(R Z1195 u85 85),Z5429,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2002,Z6170,Z2002,Z2002⟩,⟨Z2962,Z6969,Z2962,Z2962⟩⟩,⟨⟨Z512,Z4939,Z512,Z512⟩,⟨(R u96 Z1440 96),Z5635,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2217 105),Z6350,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3208,Z7179,Z3208,Z3208⟩⟩,⟨⟨Z676,Z5116,Z676,Z676⟩,⟨(R u32 Z1629 32),Z5787,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R (R Z6524 u89 89) u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3451,(R Z7412 u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3750,(R Z7655 u85 85),(R Z190 u67 67)⟩,⟨Z1018,Z5302,Z1018,Z1018⟩,⟨Z1906,Z6050,Z1906,Z1906⟩,⟨Z2780,(R Z6768 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z359,Z4773,(R Z7784 u122 122),Z359⟩,⟨(R u96 Z1232 96),Z5484,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2027,Z6240,Z2027,Z2027⟩,⟨Z3044,Z7004,Z3044,Z3044⟩⟩,⟨⟨Z551,Z5002,Z551,Z551⟩,⟨Z1484,Z5683,Z1484,Z1484⟩,⟨(R u48 Z2259 48),(R Z6404 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3261,(R Z7262 u122 122),Z3261,Z3261⟩⟩,⟨⟨Z720,Z5147,Z720,Z720⟩,⟨(R u96 Z1652 96),Z5831,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z6568,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3496,Z7477,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3816,(R Z7688 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5353,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1953,Z6102,Z1953,Z1953⟩,⟨Z2821,(R Z6833 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z405,Z4828,(R Z7849 u122 122),Z405⟩,⟨Z1327,Z5538,Z1327,Z1327⟩,⟨(R u112 Z2073 112),Z6278,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3106 57),Z7059,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z606,Z5060,Z606,Z606⟩,⟨(R u32 Z1533 32),Z5721,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2320 u41 41),Z6442,(R Z2320 u41 41),(R Z2320 u41 41)⟩,⟨Z3331,(R Z7321 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z747,Z5203,Z747,Z747⟩,⟨Z1753,Z5875,Z1753,Z1753⟩,⟨(R u112 Z2476 112),Z6612,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3533,Z7559,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7594 u122 122),(R u65 Z71 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5253,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,(R Z5986 u89 89),Z1834,Z1834⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z6680 u122 122),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨Z298,Z3863,(R Z7718 u89 89),Z298⟩,⟨Z1149,Z5409,Z1149,Z1149⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6915,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z495,Z4906,Z495,Z495⟩,⟨(R Z1407 u89 89),Z5577,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2164 105),Z6326,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3164,Z7139,Z3164,Z3164⟩⟩,⟨⟨Z653,Z5093,Z653,Z653⟩,⟨(R u32 Z1582 32),Z5756,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),(R Z6494 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3417,Z7362,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3677,(R Z7631 u122 122),Z159⟩,⟨(R u115 Z980 115),Z5271,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1866,Z6024,Z1866,Z1866⟩,⟨Z2734,(R Z6720 u89 89),Z2734,Z2734⟩⟩,⟨⟨Z341,Z3886,Z7739,Z341⟩,⟨Z1199,Z5455,Z1199,Z1199⟩,⟨Z2010,Z6182,Z2010,Z2010⟩,⟨Z3005,(R Z6981 u85 85),Z3005,Z3005⟩⟩,⟨⟨(R u3 Z520 3),Z4957,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1450 96),Z5655,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2226 105),(R Z6360 u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3223,(R Z7216 u89 89),Z3223,Z3223⟩⟩,⟨⟨Z680,Z5128,Z680,Z680⟩,⟨(R u32 Z1636 32),Z5794,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),(R Z6532 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R (R Z7423 u85 85) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3758,(R Z7662 u85 85),(R u65 Z225 65)⟩,⟨Z1025,Z5306,Z1025,Z1025⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6058 u89 89),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6804,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z374,Z4779,(R Z7794 u122 122),Z374⟩,⟨(R u96 Z1241 96),Z5505,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R Z6248 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3055,Z7025,Z3055,Z3055⟩⟩,⟨⟨(R Z562 u67 67),Z5015,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1502,Z5695,Z1502,Z1502⟩,⟨(R u112 Z2273 112),Z6412,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7285,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z735,Z5164,Z735,Z735⟩,⟨(R u96 Z1656 96),Z5836,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),Z6580,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3510,Z7499,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z281,Z3824,(R Z7693 u89 89),Z281⟩,⟨Z1105,Z5362,Z1105,Z1105⟩,⟨Z1957,Z6110,Z1957,Z1957⟩,⟨(R u115 Z2831 115),Z6846,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R u65 Z443 65),Z4849,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1347,Z5543,Z1347,Z1347⟩,⟨(R u105 Z2110 105),Z6286,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u57 Z3112 57),Z7066,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z617,Z5064,Z617,Z617⟩,⟨(R u96 Z1547 96),Z5728,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2332 105),(R (R Z6450 u85 85) u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3339,(R Z7329 u122 122),Z3339,Z3339⟩⟩,⟨⟨Z767,Z5217,Z767,Z767⟩,⟨(R (R Z1763 u97 97) u114 114),Z5930,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2480 112),(R Z6620 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3566,(R Z7569 u85 85),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7576 u85 85),(R u65 Z28 65)⟩,⟨Z777,Z5227,Z777,Z777⟩,⟨Z1796,Z5958,Z1796,Z1796⟩,⟨(R u112 Z2485 112),Z6658,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z287,Z3830,(R Z7699 u89 89),Z287⟩,⟨Z1134,Z5372,Z1134,Z1134⟩,⟨Z1963,Z6120,Z1963,Z1963⟩,⟨Z2841,Z6857,Z2841,Z2841⟩⟩,⟨⟨Z472,Z4860,Z472,Z472⟩,⟨(R Z1359 u122 122),Z5555,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6298,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u57 Z3124 57),Z7102,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z634,Z5069,Z634,Z634⟩,⟨(R u96 Z1558 96),Z5743,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u105 Z2340 105),(R Z6462 u85 85),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3376,(R Z7343 u89 89),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3656,Z7608,(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R Z931 u81 81) u114 114),Z5259,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1847,Z5996,Z1847,Z1847⟩,⟨Z2647,(R Z6692 u122 122),Z2647,Z2647⟩⟩,⟨⟨Z308,Z3874,(R Z7725 u89 89),Z308⟩,⟨Z1163,Z5416,Z1163,Z1163⟩,⟨Z1992,Z6156,Z1992,Z1992⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z6956 u122 122),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z503,Z4923,Z503,Z503⟩,⟨(R u32 Z1419 32),Z5583,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u122 122),Z6336,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3176,Z7146,Z3176,Z3176⟩⟩,⟨⟨Z665,Z5103,Z665,Z665⟩,⟨(R u96 Z1603 96),Z5764,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),(R Z6510 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3434,Z7375,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z183,Z3715,(R (R (R Z7640 u85 85) u89 89) u122 122),Z183⟩,⟨Z999,Z5287,Z999,Z999⟩,⟨Z1871,Z6036,Z1871,Z1871⟩,⟨(R (R Z2755 u50 50) u53 53),Z6735,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z349 u67 67),Z4757,Z7765,(R Z349 u67 67)⟩,⟨(R u32 Z1212 32),Z5464,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,Z6204,Z2018,Z2018⟩,⟨(R u115 Z3030 115),(R Z6987 u89 89),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z539,Z4981,Z539,Z539⟩,⟨Z1466,Z5662,Z1466,Z1466⟩,⟨(R u105 Z2231 105),Z6380,(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3233,(R Z7243 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z695,Z5140,Z695,Z695⟩,⟨(R u96 Z1645 96),Z5813,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6548,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3464,(R Z7436 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3763,(R Z7676 u85 85),(R Z244 u85 85)⟩,⟨Z1037,Z5332,Z1037,Z1037⟩,⟨Z1931,Z6086,Z1931,Z1931⟩,⟨Z2797,(R Z6820 u85 85),Z2797,Z2797⟩⟩,⟨⟨Z380,Z4808,Z7811,Z380⟩,⟨Z1255,Z5526,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z6260,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,Z7040,Z3075,Z3075⟩⟩,⟨⟨Z580,Z5043,Z580,Z580⟩,⟨(R Z1516 u85 85),Z5707,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),Z6428,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7298,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z740,Z5184,Z740,Z740⟩,⟨(R (R Z1733 u33 33) u50 50),Z5862,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2468 48),(R Z6590 u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3519,(R Z7520 u89 89),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3617,(R Z7582 u89 89),(R u65 Z64 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5231,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5966,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6666,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨Z291,Z3854,(R Z7703 u89 89),Z291⟩,⟨(R Z1142 u85 85),Z5378,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1969,(R Z6128 u89 89),Z1969,Z1969⟩,⟨Z2865,(R Z6871 u122 122),Z2865,Z2865⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4867,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1375,Z5562,Z1375,Z1375⟩,⟨Z2151,(R Z6306 u89 89),Z2151,Z2151⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7116 u85 85),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z645,Z5075,Z645,Z645⟩,⟨(R u32 Z1573 32),Z5747,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),(R Z6476 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3393,(R Z7349 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3663,Z7621,(R u3 (R u1 Z103 1) 3)⟩,⟨Z936,Z5263,Z936,Z936⟩,⟨Z1854,Z6010,Z1854,Z1854⟩,⟨(R u115 Z2661 115),Z6700,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u3 Z319 3),Z3878,(R Z7729 u89 89),(R u3 Z319 3)⟩,⟨Z1180,Z5423,Z1180,Z1180⟩,⟨Z1997,Z6164,Z1997,Z1997⟩,⟨(R u57 Z2956 57),Z6962,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z509,Z4932,Z509,Z509⟩,⟨(R u32 Z1431 32),Z5603,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,Z6344,Z2209,Z2209⟩,⟨Z3192,(R Z7171 u122 122),Z3192,Z3192⟩⟩,⟨⟨Z669,Z5110,Z669,Z669⟩,⟨(R u96 Z1608 96),Z5784,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),(R Z6518 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3441,(R Z7395 u122 122),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z187,Z3733,(R (R Z7649 u85 85) u122 122),Z187⟩,⟨Z1015,Z5293,Z1015,Z1015⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6044,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2774,Z6755,Z2774,Z2774⟩⟩,⟨⟨Z354,Z4767,(R Z7773 u122 122),Z354⟩,⟨(R u32 Z1219 32),Z5477,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2024,(R Z6224 u122 122),Z2024,Z2024⟩,⟨Z3035,Z6992,Z3035,Z3035⟩⟩,⟨⟨Z545,Z4998,Z545,Z545⟩,⟨Z1480,Z5671,Z1480,Z1480⟩,⟨(R u48 Z2249 48),(R Z6392 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3251,Z7248,Z3251,Z3251⟩⟩,⟨⟨Z715,Z5144,Z715,Z715⟩,⟨(R u96 Z1649 96),Z5825,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R Z6560 u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3491,Z7444,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z263,Z3810,(R (R Z7685 u85 85) u122 122),Z263⟩,⟨(R (R Z1064 u17 17) u53 53),Z5342,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1948,Z6094,Z1948,Z1948⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6829 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z401,Z4816,(R Z7840 u122 122),Z401⟩,⟨Z1315,Z5533,Z1315,Z1315⟩,⟨(R u112 Z2065 112),Z6272,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3103,Z7055,Z3103,Z3103⟩⟩,⟨⟨Z591,Z5057,Z591,Z591⟩,⟨(R u32 Z1523 32),Z5714,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,Z6436,Z2311,Z2311⟩,⟨Z3322,(R Z7309 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z744,Z5192,Z744,Z744⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5870,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6600,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3525,(R Z7536 u122 122),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7586 u89 89),(R u65 Z68 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5248,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1821,Z5980,Z1821,Z1821⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6674,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨Z295,Z3860,(R Z7708 u89 89),Z295⟩,⟨(R Z1146 u85 85),Z5389,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1973,Z6136,Z1973,Z1973⟩,⟨Z2890,(R Z6890 u89 89),Z2890,Z2890⟩⟩,⟨⟨Z489,Z4900,Z489,Z489⟩,⟨Z1394,Z5573,Z1394,Z1394⟩,⟨Z2156,Z6316,Z2156,Z2156⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7125 u89 89) u122 122),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z650,Z5088,Z650,Z650⟩,⟨(R u32 Z1578 32),Z5751,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R (R Z6484 u85 85) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,Z7353,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3670,(R Z7627 u122 122),(R u3 Z146 3)⟩,⟨Z967,Z5267,Z967,Z967⟩,⟨Z1860,(R Z6018 u122 122),Z1860,Z1860⟩,⟨Z2673,(R Z6708 u122 122),Z2673,Z2673⟩⟩,⟨⟨Z330,Z3883,Z7733,Z330⟩,⟨(R Z1196 u85 85),Z5430,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2004,Z6172,Z2004,Z2004⟩,⟨Z2965,(R (R Z6971 u85 85) u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u3 Z517 3),Z4940,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1444 96),Z5649,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2218 105),(R Z6354 u85 85),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3210 u122 122),(R Z7185 u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z677,Z5117,Z677,Z677⟩,⟨(R u32 Z1631 32),Z5788,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2405 48),(R Z6526 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,Z7414,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3755,(R (R Z7657 u85 85) u122 122),(R Z191 u67 67)⟩,⟨Z1019,Z5303,Z1019,Z1019⟩,⟨Z1912,Z6052,Z1912,Z1912⟩,⟨(R (R Z2781 u114 114) u117 117),Z6770,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z360,Z4774,(R Z7788 u122 122),Z360⟩,⟨(R u96 Z1235 96),Z5487,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2028,Z6242,Z2028,Z2028⟩,⟨(R u115 Z3045 115),(R Z7006 u122 122),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z557,Z5007,Z557,Z557⟩,⟨Z1485,Z5686,Z1485,Z1485⟩,⟨(R u48 Z2260 48),(R Z6406 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3262,Z7270,Z3262,Z3262⟩⟩,⟨⟨Z721,Z5152,Z721,Z721⟩,⟨(R u96 Z1653 96),Z5832,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z6570,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3498,(R Z7486 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z275,Z3817,(R Z7689 u89 89),Z275⟩,⟨Z1095,Z5357,Z1095,Z1095⟩,⟨Z1954,Z6104,Z1954,Z1954⟩,⟨Z2822,(R Z6835 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z434 65),Z4841,(R Z7850 u122 122),(R u65 Z434 65)⟩,⟨Z1329,Z5539,Z1329,Z1329⟩,⟨(R u112 Z2074 112),Z6280,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3108,Z7062,Z3108,Z3108⟩⟩,⟨⟨Z612,Z5061,Z612,Z612⟩,⟨(R u32 Z1534 32),Z5723,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u105 Z2326 105),Z6444,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3333,Z7322,Z3333,Z3333⟩⟩,⟨⟨Z748,Z5208,Z748,Z748⟩,⟨Z1756,Z5879,Z1756,Z1756⟩,⟨(R u112 Z2477 112),Z6614,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3536,(R Z7564 u122 122),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3641,Z7600,(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5254,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1843,(R Z5988 u89 89),Z1843,Z1843⟩,⟨(R u115 Z2626 115),Z6684,(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨Z299,Z3864,(R (R Z7720 u89 89) u122 122),Z299⟩,⟨Z1155,Z5412,Z1155,Z1155⟩,⟨Z1977,Z6148,Z1977,Z1977⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z6921 u89 89),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z496,Z4910,Z496,Z496⟩,⟨(R Z1408 u89 89),Z5579,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2166 105),Z6328,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3165,Z7141,Z3165,Z3165⟩⟩,⟨⟨Z657,Z5095,Z657,Z657⟩,⟨(R u96 Z1599 96),Z5757,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R Z6498 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3418,(R Z7367 u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3680,Z7632,Z160⟩,⟨(R (R Z983 u67 67) u81 81),Z5272,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1867,Z6026,Z1867,Z1867⟩,⟨Z2748,Z6723,Z2748,Z2748⟩⟩,⟨⟨Z342,Z4741,Z7746,Z342⟩,⟨(R Z1200 u85 85),Z5456,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2014,Z6184,Z2014,Z2014⟩,⟨Z3006,(R Z6982 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z522,Z4961,Z522,Z522⟩,⟨(R u96 Z1451 96),Z5657,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2227 105),Z6366,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3226,Z7218,Z3226,Z3226⟩⟩,⟨⟨Z690,Z5133,Z690,Z690⟩,⟨(R u32 Z1640 32),Z5801,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2410 48),Z6534,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3458,(R (R Z7431 u85 85) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3759,(R (R Z7664 u85 85) u122 122),(R u65 Z227 65)⟩,⟨Z1027,Z5309,Z1027,Z1027⟩,⟨(R (R Z1923 u97 97) u117 117),Z6062,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2786 u114 114),(R Z6807 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z375,Z4789,(R Z7795 u122 122),Z375⟩,⟨(R u96 Z1242 96),Z5508,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R Z6250 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3056,Z7029,Z3056,Z3056⟩⟩,⟨⟨(R Z563 u67 67),Z5016,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1508,Z5697,Z1508,Z1508⟩,⟨(R u112 Z2275 112),Z6414,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7290 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z736,Z5167,Z736,Z736⟩,⟨(R u96 Z1657 96),Z5837,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z6582,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3512,(R Z7503 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z282,Z3826,(R (R Z7694 u89 89) u122 122),Z282⟩,⟨Z1114,Z5363,Z1114,Z1114⟩,⟨Z1958,Z6112,Z1958,Z1958⟩,⟨(R u115 Z2832 115),Z6848,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4850,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1350,Z5547,Z1350,Z1350⟩,⟨(R u105 Z2113 105),Z6288,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3115,Z7086,Z3115,Z3115⟩⟩,⟨⟨Z618,Z5065,Z618,Z618⟩,⟨(R u96 Z1548 96),Z5730,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2333 105),(R (R Z6452 u85 85) u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3340,(R (R Z7332 u85 85) u89 89),Z3340,Z3340⟩⟩,⟨⟨Z772,Z5221,Z772,Z772⟩,⟨Z1765,Z5934,Z1765,Z1765⟩,⟨(R u112 Z2481 112),Z6622,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3572,(R Z7572 u85 85),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3614,(R Z7578 u89 89),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5228,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u115 Z1797 115),Z5960,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2487 112),Z6660,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z288,Z3831,(R Z7700 u89 89),Z288⟩,⟨Z1138,Z5373,Z1138,Z1138⟩,⟨Z1966,(R Z6122 u85 85),Z1966,Z1966⟩,⟨Z2861,Z6859,Z2861,Z2861⟩⟩,⟨⟨Z475,Z4861,Z475,Z475⟩,⟨Z1360,Z5557,Z1360,Z1360⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6300,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z3141,(R Z7104 u122 122),Z3141,Z3141⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5070,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5744,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,(R Z6464 u85 85),Z2341,Z2341⟩,⟨Z3378,(R Z7344 u89 89),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3658,(R Z7609 u122 122),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z932 u81 81) u114 114),Z5260,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨Z2648,Z6694,Z2648,Z2648⟩⟩,⟨⟨Z309,Z3875,(R Z7726 u89 89),Z309⟩,⟨Z1164,Z5417,Z1164,Z1164⟩,⟨Z1993,(R Z6158 u122 122),Z1993,Z1993⟩,⟨(R u57 Z2947 57),Z6957,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z504,Z4926,Z504,Z504⟩,⟨(R u32 Z1420 32),Z5585,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z6338 u122 122),Z2189,Z2189⟩,⟨Z3181,(R Z7149 u122 122),Z3181,Z3181⟩⟩,⟨⟨Z666,Z5104,Z666,Z666⟩,⟨(R u96 Z1604 96),Z5765,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),(R Z6512 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3436,(R Z7385 u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z184,Z3716,(R (R Z7641 u85 85) u89 89),Z184⟩,⟨Z1005,Z5288,Z1005,Z1005⟩,⟨Z1873,Z6038,Z1873,Z1873⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6737 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z4758,(R Z7766 u122 122),(R Z351 u67 67)⟩,⟨(R u32 Z1215 32),Z5468,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2019,Z6210,Z2019,Z2019⟩,⟨Z3031,(R Z6988 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z541,Z4984,Z541,Z541⟩,⟨Z1474,Z5666,Z1474,Z1474⟩,⟨Z2235,Z6384,Z2235,Z2235⟩,⟨Z3234,(R Z7244 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z697,Z5141,Z697,Z697⟩,⟨(R u96 Z1646 96),Z5815,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6552,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3465,(R Z7439 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z247,Z3764,(R Z7680 u85 85),Z247⟩,⟨Z1040,Z5336,Z1040,Z1040⟩,⟨Z1934,Z6088,Z1934,Z1934⟩,⟨Z2807,(R Z6821 u85 85),Z2807,Z2807⟩⟩,⟨⟨Z385,Z4812,(R Z7815 u122 122),Z385⟩,⟨(R u57 Z1267 57),Z5528,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2058 112),Z6262,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3077,Z7044,Z3077,Z3077⟩⟩,⟨⟨Z581,Z5046,Z581,Z581⟩,⟨(R u32 Z1520 32),Z5708,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7304 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z741,Z5185,Z741,Z741⟩,⟨(R (R Z1734 u2 2) u33 33),Z5865,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2469 48),(R Z6592 u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3521,Z7531,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3618,(R Z7583 u89 89),(R u65 Z65 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5237,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,Z5970,Z1818,Z1818⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6668,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨Z292,Z3857,(R Z7704 u89 89),Z292⟩,⟨(R Z1143 u85 85),Z5379,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1970,Z6130,Z1970,Z1970⟩,⟨Z2866,Z6872,Z2866,Z2866⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4871,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1376,Z5563,Z1376,Z1376⟩,⟨Z2153,(R Z6308 u89 89),Z2153,Z2153⟩,⟨(R Z3154 u121 121),(R Z7119 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z646,Z5077,Z646,Z646⟩,⟨(R u32 Z1574 32),Z5748,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R Z6478 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,(R (R Z7350 u89 89) u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3665,Z7622,(R u3 (R u1 Z104 1) 3)⟩,⟨Z941,Z5264,Z941,Z941⟩,⟨Z1857,Z6012,Z1857,Z1857⟩,⟨(R u115 Z2664 115),(R Z6702 u122 122),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z320,Z3879,(R (R Z7730 u89 89) u122 122),Z320⟩,⟨Z1191,Z5426,Z1191,Z1191⟩,⟨Z1999,Z6166,Z1999,Z1999⟩,⟨Z2958,Z6966,Z2958,Z2958⟩⟩,⟨⟨Z510,Z4933,Z510,Z510⟩,⟨(R u32 Z1432 32),Z5624,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u41 41),Z6346,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3193,Z7172,Z3193,Z3193⟩⟩,⟨⟨Z670,Z5111,Z670,Z670⟩,⟨(R u32 Z1627 32),Z5785,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),(R Z6520 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3446,(R Z7396 u122 122),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3735,(R Z7650 u85 85),(R Z188 u67 67)⟩,⟨Z1016,Z5298,Z1016,Z1016⟩,⟨Z1899,Z6046,Z1899,Z1899⟩,⟨Z2775,Z6762,Z2775,Z2775⟩⟩,⟨⟨Z356,Z4769,Z7774,Z356⟩,⟨(R u32 Z1221 32),Z5479,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,Z6228,Z2025,Z2025⟩,⟨(R u115 Z3042 115),Z6999,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z548,Z4999,Z548,Z548⟩,⟨Z1482,Z5679,Z1482,Z1482⟩,⟨(R u48 Z2254 48),Z6396,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3253,Z7255,Z3253,Z3253⟩⟩,⟨⟨Z718,Z5145,Z718,Z718⟩,⟨(R u96 Z1650 96),Z5827,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z6562,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3493,(R Z7458 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z267,Z3811,(R (R Z7686 u85 85) u122 122),Z267⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5345,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1950,Z6098,Z1950,Z1950⟩,⟨(R u115 Z2818 115),(R Z6830 u89 89),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z403,Z4818,Z7842,Z403⟩,⟨Z1316,Z5534,Z1316,Z1316⟩,⟨(R u112 Z2067 112),Z6274,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3104 u122 122),(R Z7056 u85 85),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z593,Z5058,Z593,Z593⟩,⟨(R u32 Z1531 32),Z5716,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,(R Z6438 u122 122),Z2315,Z2315⟩,⟨Z3324,Z7311,Z3324,Z3324⟩⟩,⟨⟨Z745,Z5197,Z745,Z745⟩,⟨Z1749,Z5871,Z1749,Z1749⟩,⟨(R u112 Z2474 112),Z6606,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,(R Z7543 u122 122),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3633,(R Z7587 u89 89),(R u65 Z69 65)⟩,⟨Z883,Z5250,Z883,Z883⟩,⟨Z1822,(R Z5982 u85 85),Z1822,Z1822⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6676,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨Z296,Z3861,(R (R Z7709 u89 89) u122 122),Z296⟩,⟨Z1147,Z5393,Z1147,Z1147⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨Z2891,Z6899,Z2891,Z2891⟩⟩,⟨⟨Z491,Z4903,Z491,Z491⟩,⟨Z1403,Z5574,Z1403,Z1403⟩,⟨(R Z2159 u41 41),Z6318,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3158,(R Z7126 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z651,Z5089,Z651,Z651⟩,⟨(R u32 Z1580 32),Z5752,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),(R Z6488 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,(R Z7359 u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3672,Z7628,(R u3 Z148 3)⟩,⟨(R u115 Z969 115),Z5269,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1863,(R Z6020 u122 122),Z1863,Z1863⟩,⟨Z2674,Z6712,Z2674,Z2674⟩⟩,⟨⟨Z335,Z3884,Z7737,Z335⟩,⟨(R Z1197 u85 85),Z5453,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2006,Z6174,Z2006,Z2006⟩,⟨Z2999,(R Z6973 u85 85),Z2999,Z2999⟩⟩,⟨⟨Z518,Z4942,Z518,Z518⟩,⟨(R u96 Z1445 96),Z5652,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2219 105),(R Z6356 u85 85),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3211,Z7186,Z3211,Z3211⟩⟩,⟨⟨Z678,Z5122,Z678,Z678⟩,⟨(R u32 Z1632 32),Z5791,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),(R Z6528 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,(R Z7420 u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3756,(R Z7658 u85 85),(R Z192 u67 67)⟩,⟨Z1021,Z5304,Z1021,Z1021⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6054 u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6777,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z365,Z4775,(R Z7791 u122 122),Z365⟩,⟨(R u96 Z1236 96),Z5501,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨(R Z3048 u121 121),Z7014,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z559 u67 67),Z5012,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1486,Z5692,Z1486,Z1486⟩,⟨(R u48 Z2261 48),(R Z6408 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3264,(R Z7280 u122 122),Z3264,Z3264⟩⟩,⟨⟨Z723,Z5160,Z723,Z723⟩,⟨(R u96 Z1654 96),Z5833,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),Z6572,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3500,(R Z7490 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z276,Z3820,(R Z7691 u89 89),Z276⟩,⟨Z1101,Z5359,Z1101,Z1101⟩,⟨Z1955,Z6106,Z1955,Z1955⟩,⟨Z2823,(R (R Z6836 u89 89) u122 122),Z2823,Z2823⟩⟩,⟨⟨(R u65 Z437 65),Z4843,(R Z7852 u122 122),(R u65 Z437 65)⟩,⟨Z1330,Z5540,Z1330,Z1330⟩,⟨(R u112 Z2076 112),(R Z6282 u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3109,Z7064,Z3109,Z3109⟩⟩,⟨⟨Z614,Z5062,Z614,Z614⟩,⟨(R u32 Z1535 32),Z5724,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2327 105),Z6446,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3335,Z7323,Z3335,Z3335⟩⟩,⟨⟨Z749,Z5211,Z749,Z749⟩,⟨(R (R Z1761 u97 97) u114 114),Z5883,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2478 112),Z6616,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3559,(R (R Z7567 u85 85) u89 89),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3644,Z7601,(R u3 (R u1 Z90 1) 3)⟩,⟨Z920,Z5255,Z920,Z920⟩,⟨Z1844,Z5990,Z1844,Z1844⟩,⟨Z2628,Z6686,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3866,(R Z7721 u89 89),Z300⟩,⟨Z1159,Z5413,Z1159,Z1159⟩,⟨Z1989,Z6150,Z1989,Z1989⟩,⟨(R u57 (R u49 Z2902 49) 57),Z6923,(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨Z498,Z4911,Z498,Z498⟩,⟨(R Z1409 u89 89),Z5580,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u105 Z2167 105),Z6330,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3166,(R Z7142 u122 122),Z3166,Z3166⟩⟩,⟨⟨Z658,Z5097,Z658,Z658⟩,⟨(R u96 Z1600 96),Z5759,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),(R Z6500 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3420,Z7368,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z161,Z3684,(R (R Z7634 u85 85) u89 89),Z161⟩,⟨Z989,Z5280,Z989,Z989⟩,⟨Z1868,Z6030,Z1868,Z1868⟩,⟨Z2749,(R Z6728 u122 122),Z2749,Z2749⟩⟩,⟨⟨Z346,Z4742,Z7757,Z346⟩,⟨(R u32 Z1203 32),Z5459,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2015,(R Z6190 u89 89),Z2015,Z2015⟩,⟨Z3009,(R Z6983 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u3 Z529 3),Z4969,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1452 96),Z5658,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2228 105),Z6370,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3228,Z7225,Z3228,Z3228⟩⟩,⟨⟨Z692,Z5137,Z692,Z692⟩,⟨(R u32 Z1642 32),Z5807,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z6536,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,(R Z7433 u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3760,(R Z7665 u85 85),(R u65 Z231 65)⟩,⟨Z1029,Z5312,Z1029,Z1029⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨Z2787,(R Z6815 u122 122),Z2787,Z2787⟩⟩,⟨⟨Z377,Z4802,Z7804,Z377⟩,⟨(R u96 Z1244 96),Z5511,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R Z6252 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3066,Z7032,Z3066,Z3066⟩⟩,⟨⟨(R Z564 u67 67),Z5019,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5702,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),Z6416,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7291 u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z737,Z5173,Z737,Z737⟩,⟨(R u96 Z1658 96),Z5849,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z6584,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3514,(R Z7513 u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z283,Z3827,(R Z7695 u89 89),Z283⟩,⟨Z1116,Z5368,Z1116,Z1116⟩,⟨Z1959,Z6114,Z1959,Z1959⟩,⟨Z2833,Z6850,Z2833,Z2833⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4854,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R Z1354 u89 89),Z5548,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u105 Z2116 105),Z6290,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u57 Z3117 57),(R Z7095 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z621,Z5066,Z621,Z621⟩,⟨(R u96 Z1549 96),Z5731,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R Z6456 u85 85),Z2335,Z2335⟩,⟨Z3341,(R Z7334 u85 85),Z3341,Z3341⟩⟩,⟨⟨Z773,Z5223,Z773,Z773⟩,⟨(R u3 Z1772 3),(R Z5943 u122 122),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2482 112),Z6624,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3583,(R Z7573 u85 85),Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34428 ok34428)
