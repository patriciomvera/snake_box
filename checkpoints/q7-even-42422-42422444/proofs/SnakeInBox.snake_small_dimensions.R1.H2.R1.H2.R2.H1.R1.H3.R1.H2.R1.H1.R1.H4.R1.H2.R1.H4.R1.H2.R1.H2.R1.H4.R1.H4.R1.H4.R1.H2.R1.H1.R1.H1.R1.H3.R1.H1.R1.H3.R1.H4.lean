import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s28945 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8043699245025388494892) (lf 1138821) (lf 1138821)) (node (lf 11142112670088899641358) (lf 141300532723782) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448841) (lf 1107963581578166286) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950943288) (lf 1107975676474867748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 113811198713999) (lf 9371873840927309676616) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 81371242594312) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 7748515297854340235284) (lf 65426781003799) (lf 65426781003799)) (node (lf 3440913) (lf 945853785665323058) (lf 3440913) (lf 3440913))) (node (node (lf 118757994471572) (lf 141300398063624) (lf 118757994471572) (lf 118757994471572)) (node (lf 12685107381) (lf 1098987168514752520) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 1107983372787269654) (lf 14832804045) (lf 14832804045)) (lf 3506559)) (node (node (lf 1319071) (lf 17247584278) (lf 1319071) (lf 1319071)) (node (lf 5839069255) (lf 666610811652964366) (lf 5839069255) (lf 5839069255)) (node (lf 8389533773) (lf 882790194326568986) (lf 8389533773) (lf 8389533773)) (lf 8855401011470265925660))) (node (node (node (lf 319503) (lf 9371909855430677545006) (lf 319503) (lf 319503)) (node (lf 7583703057) (lf 1157560359734657128) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 693635708220522516) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 9076680881059448520742) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10403094675) (lf 9298239989218691383372) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322675) (lf 8187461640) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973401685) (lf 1107966880113049620) (lf 5973401685) (lf 5973401685)) (node (lf 3457321) (lf 945863682075279428) (lf 3457321) (lf 3457321))) (node (node (lf 120409073885339) (lf 1157515273583230988) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 135247849963528) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 115454224449558) (lf 14967070935) (lf 14967070935)) (lf 5829873772398985314328)) (node (node (lf 98967590576260) (lf 1157552657918656538) (lf 98967590576260) (lf 98967590576260)) (node (lf 128107132035271) (lf 882783596853772302) (lf 128107132035271) (lf 128107132035271)) (node (lf 1974385) (lf 8560235090792355086362) (lf 1974385) (lf 1974385)) (lf 6863008537417445982238))) (node (node (node (lf 1269899) (lf 7896134305132256542774) (lf 1269899) (lf 1269899)) (node (lf 102816619602099) (lf 801717702841434120) (lf 102816619602099) (lf 102816619602099)) (node (lf 1744981) (lf 7305604288900155785236) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 945847188595556390) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235091) (lf 9298239993616737894484) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639513) (lf 891802890870751240) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 945840589646282774) (lf 16711885001) (lf 16711885001)) (node (lf 3539273) (lf 135247849963594) (lf 3539273) (lf 3539273))) (node (node (lf 86322065875085) (lf 1157532865903755278) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564861) (lf 801717702841516044) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 8188182550) (lf 1827033) (lf 1827033)) (lf 6346391615862070296604)) (node (node (lf 101716168335525) (lf 141298384846886) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448843) (lf 693632416128122894) (lf 5436448843) (lf 5436448843)) (node (lf 65978550091828) (lf 7305658340891777351716) (lf 65978550091828) (lf 65978550091828)) (lf 9371864810638310735902))) (node (node (node (lf 95118293082253) (lf 8855364999165921312826) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025331) (lf 78070291742728) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330785941) (lf 747678906970325012) (lf 121510330785941) (lf 121510330785941)) (node (lf 1056893) (lf 9076680887656518287410) (lf 1056893) (lf 1056893))) (node (node (lf 7822230220957885309074) (lf 9298276037806919712880) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685107379) (lf 891810587452260360) (lf 12685107379) (lf 12685107379)) (node (lf 999920078253867162) (lf 882796790993436694) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375481)) (node (node (lf 52228882915343) (lf 1157540562887917588) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 747674511339733004) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 747682205505208346) (lf 66528037642281) (lf 66528037642281)) (lf 9371720694350722990108)) (node (node (lf 1532079) (lf 1157560356110778418) (lf 1532079) (lf 1532079)) (node (lf 43435743043599) (lf 8560090969007209201678) (lf 43435743043599) (lf 43435743043599)) (node (lf 69277286588502) (lf 882795694300626980) (lf 69277286588502) (lf 69277286588502)) (lf 8043681228427855724584)))) (node (node (node (node (lf 10000375941) (lf 9150566939844758159404) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 17247879242) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 9002956941965119864846) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554793) (lf 7748434242956652068902) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 927837190414786698) (lf 9372026963314640552008) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 34638307680279) (lf 84664140349448) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415315) (lf 882786899012911124) (lf 135804250415315) (lf 135804250415315)) (node (lf 3375385) (lf 891820483325509700) (lf 3375385) (lf 3375385))) (node (node (lf 1269787) (lf 141301337702408) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 127550328750088) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 945863679390810134) (lf 14832738461) (lf 14832738461)) (lf 8043483056850111528976)) (node (node (lf 1351717) (lf 141303753916438) (lf 1351717) (lf 1351717)) (node (lf 14362935495) (lf 7231790287708884205582) (lf 14362935495) (lf 14362935495)) (node (lf 8322416716) (lf 7748524308352129875994) (lf 8322416716) (lf 8322416716)) (lf 9371927859933582409756))) (node (node (node (lf 581671) (lf 8043618184630142189620) (lf 581671) (lf 581671)) (node (lf 16174686383) (lf 141303753916526) (lf 16174686383) (lf 16174686383)) (node (lf 49483795300435) (lf 882786895388655636) (lf 49483795300435) (lf 49483795300435)) (node (lf 69277487677498) (lf 8560181054193896308774) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 14161240211) (lf 9372081008709192351820) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 882790193923571720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 945837293796212756) (lf 8120901717) (lf 8120901717)) (node (lf 3391797) (lf 108859839037510) (lf 3391797) (lf 3391797))) (node (node (lf 8043492070650799079562) (lf 945844441829752844) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 7748272099076415275020) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 135247849668630) (lf 14967038159) (lf 14967038159)) (lf 7600770210677578252312)) (node (node (lf 100617059377319) (lf 1157559254988521498) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769540) (lf 1044913185855029262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 111225898279995991730552880) (lf 945840592331096090) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7527109338470707314718))) (node (node (node (lf 42334217707533) (lf 9371900852629469298742) (lf 42334217707533) (lf 42334217707533)) (node (lf 102266796671155) (lf 945832893064773640) (lf 102266796671155) (lf 102266796671155)) (node (lf 46734814781461) (lf 693635713857699860) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243663423) (lf 9003056034351061729318) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86321931657349) (lf 9298140915524447191126) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622839) (lf 90168141053960) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 1107970178647539734) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359063) (lf 135248118464586) (lf 3359063) (lf 3359063))) (node (node (lf 121508719730843) (lf 1157552657113350158) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105535) (lf 1044912086343401484) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 7231862351899992031258) (lf 1810649) (lf 1810649)) (lf 7379409283991684235292)) (node (node (lf 128104984289445) (lf 141298385141798) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167947789) (lf 7748371179367729233934) (lf 5167947789) (lf 5167947789)) (node (lf 136905641074869) (lf 9002758795676143108132) (lf 136905641074869) (lf 136905641074869)) (lf 9150566932148176764958))) (node (node (node (lf 112711552966797) (lf 8855401027962940342330) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 1098956382188716040) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 9002758786880050085908) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105597) (lf 8560181060790966075442) (lf 2105597) (lf 2105597))) (node (node (lf 30238650343447) (lf 141300398063649) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276699) (lf 97863917256712) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 1044926379994693654) (lf 1810525) (lf 1810525)) (lf 3473785)) (node (node (lf 86441664369572614550798350) (lf 1157560354097512468) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5637734469) (lf 7231925394598193938444) (lf 5637734469) (lf 5637734469)) (node (lf 65978214719528) (lf 9076545766473557393434) (lf 65978214719528) (lf 65978214719528)) (lf 8043600157037493141532)) (node (node (lf 4094009381) (lf 1157552660737228868) (lf 4094009381) (lf 4094009381)) (node (lf 114912858267791) (lf 882783597256802318) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672215) (lf 9002902910864219226148) (lf 140204444672215) (lf 140204444672215)) (lf 7896134297435675148328)))) (node (node (node (node (lf 13221666949) (lf 9298239971626505338924) (lf 13221666949) (lf 13221666949)) (node (lf 855780697969049742) (lf 17247977546) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448521) (lf 9003056021156922195982) (lf 14027448521) (lf 14027448521)) (node (lf 136905641238745) (lf 9076599816266155704358) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82209907429036952849072140) (lf 9371900864724097204300) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 107756703105032) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 891794097462362132) (lf 135804116164807) (lf 135804116164807)) (node (lf 3490073) (lf 945863679390859332) (lf 3490073) (lf 3490073))) (node (node (lf 50031738740763) (lf 10805526536) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 1044950569250865160) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 1107993268392067094) (lf 8523604059) (lf 8523604059)) (lf 8043618164838932889616)) (node (node (lf 3490021413) (lf 1157516374034399258) (lf 3490021413) (lf 3490021413)) (node (lf 40136939708425) (lf 666610817558544398) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574799) (lf 9076689881661633511450) (lf 69826572574799) (lf 69826572574799)) (lf 9372080982320913285148))) (node (node (node (lf 40133852274697) (lf 9150566944242804670516) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 135250735743094) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 1044916484389912596) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615677) (lf 891803993872318502) (lf 8389615677) (lf 8389615677))) (node (node (lf 29139004497941) (lf 9298122896727891165262) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 1044919782924828680) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 1098959681127088148) (lf 8120901657) (lf 8120901657)) (node (lf 3408193) (lf 1098987168917782598) (lf 3408193) (lf 3408193))) (node (node (lf 8043618172539877081226) (lf 1157559254048997388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 6124985642184786214924) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 1098993765584617494) (lf 14966972575) (lf 14966972575)) (lf 8043618169236979400728)) (node (node (lf 12215238823) (lf 1157532867380150308) (lf 12215238823) (lf 12215238823)) (node (lf 1044953874766045382) (lf 78073513033742) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1153054011328954544) (lf 1044919784133427226) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 8043618172535514284062))) (node (node (node (lf 86321394720907) (lf 9372062982216054931510) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 666610811518697480) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 6125057704176870785044) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711704186097745982) (lf 91267653287974) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 117108257235077) (lf 9372062999808240975958) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416524441) (lf 91264431472648) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 882795691481792534) (lf 67626072694859) (lf 67626072694859)) (lf 3473761)) (node (node (lf 8117414157133615939732) (lf 141296774627342) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105533) (lf 693631313395269644) (lf 2105533) (lf 2105533)) (node (lf 1777873) (lf 8560027925209495666714) (lf 1777873) (lf 1777873)) (lf 8043492070646436053020)) (node (node (lf 1044936279962468516) (lf 1157532868319674418) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120960239378628) (lf 8560036925811680657422) (lf 120960239378628) (lf 120960239378628)) (node (lf 136355885252788) (lf 7305712384087305895972) (lf 136355885252788) (lf 136355885252788)) (lf 9372026940224896368670))) (node (node (node (lf 7527046286980976582794) (lf 9150566947541339553850) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702591025317) (lf 693635708220506120) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 801722102498869268) (lf 134704470204565) (lf 134704470204565)) (node (lf 3449251) (lf 891810590942085170) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 141296639508488) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 1044942872669356040) (lf 4094124077) (lf 4094124077)) (node (lf 8389369941) (lf 91267652698134) (lf 8389369941) (lf 8389369941)) (lf 3391869)) (node (node (lf 999903581619609754) (lf 91268122460182) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111747289221) (lf 8560090967907697573900) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803241) (lf 801725401033752602) (lf 136905372803241) (lf 136905372803241)) (lf 8855274910680699322396)) (node (node (lf 12684992677) (lf 141300398506052) (lf 12684992677) (lf 12684992677)) (node (lf 114363102445710) (lf 9076680867865308987406) (lf 114363102445710) (lf 114363102445710)) (node (lf 139654621749462) (lf 90167336058916) (lf 139654621749462) (lf 139654621749462)) (lf 9298239969427482083368)))) (node (node (node (node (lf 188425) (lf 9298077843139431333934) (lf 188425) (lf 188425)) (node (lf 3288703017) (lf 1157560358258262098) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 1107963581578461198) (lf 16174948557) (lf 16174948557)) (node (lf 9445854497302006923448) (lf 7748515307749944885286) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 114908697059469) (lf 8855419052257054507084) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957927) (lf 127550328324104) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568621101266) (lf 945837291111792660) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3473693) (lf 107760327409732) (lf 3473693) (lf 3473693))) (node (node (lf 120407194837147) (lf 141296639590412) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 115456908869640) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 1044943972181000214) (lf 6376054815) (lf 6376054815)) (lf 9298239956233342550032)) (node (node (lf 99517413499013) (lf 88521021407258) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485861384) (lf 693632409685639182) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69276749652046) (lf 84669777920026) (lf 69276749652046) (lf 69276749652046)) (lf 8043555122140730982430))) (node (node (node (lf 10403029131) (lf 9372080995515052818484) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 76967290437640) (lf 32439284441139) (lf 32439284441139)) (node (lf 981902380739747986) (lf 6051225691885624573972) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104664395965) (lf 1098969576328740902) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 46182978224149) (lf 9298239990318203011150) (lf 46182978224149) (lf 46182978224149)) (node (lf 3825639449) (lf 84670582833160) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 801725399422943254) (lf 14564384921) (lf 14564384921)) (node (lf 3522881) (lf 1108000964973576266) (lf 3522881) (lf 3522881))) (node (node (lf 85835946946058649289785356) (lf 88520215674894) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516157) (lf 666609715630997516) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 1108013059601661974) (lf 1056857) (lf 1056857)) (lf 9298239960631389061144)) (node (node (lf 57727112241161) (lf 141298250924068) (lf 57727112241161) (lf 57727112241161)) (node (lf 5235114059) (lf 7748326143371455447054) (lf 5235114059) (lf 5235114059)) (node (lf 66528305913909) (lf 9076897047244492931098) (lf 66528305913909) (lf 66528305913909)) (lf 9371783745845017919518))) (node (node (node (lf 112711552835723) (lf 9298077849736501100602) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 747675606019325960) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 738671710936793108) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153061708849987774) (lf 882803388466102322) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 117110136348821) (lf 9372026973210245202010) (lf 117110136348821) (lf 117110136348821)) (node (lf 67624059232307) (lf 1098969576328445960) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733439131) (lf 90167335747606) (lf 121510733439131) (lf 121510733439131)) (lf 3457393)) (node (node (lf 17044242358287) (lf 1157509776561881108) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 7305658327697637818380) (lf 1450145) (lf 1450145)) (node (lf 1712289) (lf 738675009471676442) (lf 1712289) (lf 1712289)) (lf 9371657643955939688476)) (node (node (lf 1433773) (lf 1157540564901183538) (lf 1433773) (lf 1433773)) (node (lf 990906280989720716) (lf 747675611656667150) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69827109511255) (lf 7305793448880598712356) (lf 69827109511255) (lf 69827109511255)) (lf 7379535391378320605224))) (node (node (node (lf 25840603766799) (lf 9298239979323086733370) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936804533563976614036) (lf 891794094777597960) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 9076599806370551054356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3358983) (lf 1098976173398507570) (lf 3358983) (lf 3358983))) (node (node (lf 31337759301641) (lf 10804707336) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107765) (lf 107760327360520) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 945853783786012694) (lf 14832853205) (lf 14832853205)) (lf 3539325)) (node (node (lf 270367) (lf 108856349040662) (lf 270367) (lf 270367)) (node (lf 116561924366468) (lf 8560181039900245147660) (lf 116561924366468) (lf 116561924366468)) (node (lf 136355549880488) (lf 9002812833374113513498) (lf 136355549880488) (lf 136355549880488)) (lf 8043681221830785957916)) (node (node (lf 103915460010125) (lf 141300532625478) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 945833992576909326) (lf 5436465229) (lf 5436465229)) (node (lf 139654554370230) (lf 945846089083928612) (lf 139654554370230) (lf 139654554370230)) (lf 9372080988917983051816))))) (node (node (node (node (node (lf 1204357) (lf 9371864818334892130348) (lf 1204357) (lf 1204357)) (node (lf 11879702695) (lf 115459526115402) (lf 11879702695) (lf 11879702695)) (node (lf 7583965261) (lf 78073513459726) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445950812216) (lf 7231925408891845099558) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113811198828687) (lf 8855419050058031251528) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772796967) (lf 1098959680723648520) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 8560172037099036901396) (lf 65426780905495) (lf 65426780905495)) (node (lf 3457297) (lf 9002956961756329164850) (lf 3457297) (lf 3457297))) (node (node (lf 972878685320454292) (lf 141300532297736) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685107373) (lf 1107994367903711240) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 97864722563094) (lf 16980353237) (lf 16980353237)) (lf 3539327)) (node (node (lf 1319069) (lf 141301337702422) (lf 1319069) (lf 1319069)) (node (lf 47284235075655) (lf 5682263785514463297550) (lf 47284235075655) (lf 47284235075655)) (node (lf 8389533741) (lf 7748515301152875118618) (lf 8389533741) (lf 8389533741)) (lf 8855419025868775440412))) (node (node (node (lf 581647) (lf 9372026949020989390894) (lf 581647) (lf 581647)) (node (lf 11879702701) (lf 127554154348648) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 738671705165316116) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827243499579) (lf 882796794617561126) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12013707411) (lf 9372026965513663807564) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 738675003700232200) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 81372048343060) (lf 5973401673) (lf 5973401673)) (node (lf 3506473) (lf 1107993268660912196) (lf 3506473) (lf 3506473))) (node (node (lf 102815008776339) (lf 882794047046451212) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 8188182536) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 127550328750102) (lf 14967070927) (lf 14967070927)) (lf 6862891440528599253016)) (node (node (lf 1368103) (lf 88521021702170) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 891790796242731022) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584211049) (lf 945840591525789722) (lf 7584211049) (lf 7584211049)) (lf 8043600158137004769310))) (node (node (node (lf 1155085) (lf 8043708257722201391158) (lf 1155085) (lf 1155085)) (node (lf 100617462112403) (lf 882782497342062600) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369429) (lf 693635711441780756) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827243729007) (lf 9002956955159259398182) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99516339626131) (lf 9372026969911710318676) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 90164919828488) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 1044919782924828694) (lf 14564270233) (lf 14564270233)) (node (lf 3391821) (lf 8188182602) (lf 3391821) (lf 3391821))) (node (node (lf 121506572230805) (lf 1157533965415399438) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564857) (lf 882782497342144524) (lf 1564857) (lf 1564857)) (node (lf 1827025) (lf 134148606820374) (lf 1827025) (lf 1827025)) (lf 6641539521041959993372)) (node (node (lf 128104447402149) (lf 945847189870624806) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996997) (lf 6125057700878335901710) (lf 5167996997) (lf 5167996997)) (node (lf 68177573347380) (lf 747687703063347236) (lf 68177573347380) (lf 68177573347380)) (lf 8043735266125826129950))) (node (node (node (lf 112711552868493) (lf 8043735281518988918842) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996995749) (lf 945833992576417800) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704470319301) (lf 7748380189865518874644) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056889) (lf 882803391687327794) (lf 1056889) (lf 1056889))) (node (node (lf 7822230218758660702340) (lf 9372063014101892137072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399648923) (lf 97861501337608) (lf 103916399648923) (lf 103916399648923)) (node (lf 122060556427418) (lf 891803990382395414) (lf 122060556427418) (lf 122060556427418)) (lf 3408249)) (node (node (lf 52231030431771) (lf 1157552657516003348) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734412161093) (lf 9002758782482003574796) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 7748380193164053757978) (lf 62129453998121) (lf 62129453998121)) (lf 6862999529118679597084)) (node (node (lf 102266259734666) (lf 1157533969039278148) (lf 102266259734666) (lf 102266259734666)) (node (lf 61029271330891) (lf 801718806379905038) (lf 61029271330891) (lf 61029271330891)) (node (lf 69277286588470) (lf 882795695105933348) (lf 69277286588470) (lf 69277286588470)) (lf 9371846801737359360040)))) (node (node (node (node (lf 11074117765) (lf 9298140892434703007788) (lf 11074117765) (lf 11074117765)) (node (lf 11745419407) (lf 141303619682378) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 9076743918260092289038) (lf 7583965201) (lf 7583965201)) (node (lf 136905775554745) (lf 8560090982201348735014) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 927837191354310794) (lf 9372062992111659581512) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 65425170161715) (lf 90162369576968) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804250415303) (lf 891794095046443028) (lf 135804250415303) (lf 135804250415303)) (node (lf 3408153) (lf 891820485741428804) (lf 3408153) (lf 3408153))) (node (node (lf 32437673631771) (lf 141302814277640) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 7382581256) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 1044942872669356054) (lf 16980353181) (lf 16980353181)) (lf 6862900443329807499280)) (node (node (lf 29140078370853) (lf 10805526550) (lf 29140078370853) (lf 29140078370853)) (node (lf 14362984647) (lf 666610815142625294) (lf 14362984647) (lf 14362984647)) (node (lf 8322416684) (lf 8560181047596826542106) (lf 8322416684) (lf 8322416684)) (lf 9298239962830412316700))) (node (node (node (lf 9666409167489918418952) (lf 9371864822732938641460) (lf 9666409167489918418952) (lf 9666409167489918418952)) (node (lf 11879686313) (lf 10805526638) (lf 11879686313) (lf 11879686313)) (node (lf 5772050515) (lf 891794094777614356) (lf 5772050515) (lf 5772050515)) (node (lf 2072701) (lf 891803993067012134) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 8043744299713359953998) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974287311026) (lf 891797393312530440) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 5973385241) (lf 9003056024455457079316) (lf 5973385241) (lf 5973385241)) (node (lf 3359031) (lf 945864781586907206) (lf 3359031) (lf 3359031))) (node (node (lf 8043618172539944263826) (lf 1157540562351046668) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 639588120282644492) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 8187887638) (lf 17114587351) (lf 17114587351)) (lf 8043492068447412797464)) (node (node (lf 100067236446375) (lf 1157560354500165658) (lf 100067236446375) (lf 100067236446375)) (node (lf 972891882211819716) (lf 78072707727374) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140753663492304) (lf 1044919783328120858) (lf 140753663492304) (lf 140753663492304)) (lf 7600896314765679738910))) (node (node (node (lf 42334217805837) (lf 9298122883533751631926) (lf 42334217805837) (lf 42334217805837)) (node (lf 100067639189650) (lf 1098955282677071880) (lf 100067639189650) (lf 100067639189650)) (node (lf 64327135158293) (lf 9002704743684521541652) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975227999) (lf 9076843010646034153510) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 99516339658901) (lf 9371927891819419615318) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 801731996492808200) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978123) (lf 84670582833174) (lf 67626206978123) (lf 67626206978123)) (lf 3375457)) (node (node (lf 103914386137229) (lf 141296774529038) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548473) (lf 1098955282677153804) (lf 1548473) (lf 1548473)) (node (lf 1810641) (lf 7305649328194964455450) (lf 1810641) (lf 1810641)) (lf 7526983236581629083676)) (node (node (lf 128105521160357) (lf 1157559255793827878) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 8560027918612425900046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664330421) (lf 9076545771971115532324) (lf 139104664330421) (lf 139104664330421)) (lf 9298140884738121613342))) (node (node (node (lf 6346382602072256233604) (lf 9298122885732774887482) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702322573477) (lf 1107963581577674760) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 9076545763175022510100) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105593) (lf 891810590136778802) (lf 2105593) (lf 2105593))) (node (node (lf 47830836387863) (lf 17247584289) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325083) (lf 97864722563080) (lf 12819325083) (lf 12819325083)) (node (lf 6241869901) (lf 91266847391766) (lf 6241869901) (lf 6241869901)) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 141298250317846) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5637767237) (lf 7305712370893166362636) (lf 5637767237) (lf 5637767237)) (node (lf 61579698176040) (lf 747682208726433818) (lf 61579698176040) (lf 61579698176040)) (lf 9371765730346996776988)) (node (node (lf 3020201997) (lf 141300398407748) (lf 3020201997) (lf 3020201997)) (node (lf 122609439662223) (lf 7748515294555805351950) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672183) (lf 9076689887159191650340) (lf 140204444672183) (lf 140204444672183)) (lf 9371909852132142661672)))) (node (node (node (node (lf 13221798021) (lf 9372026947921477763116) (lf 13221798021) (lf 13221798021)) (node (lf 3288719405) (lf 1157552661676752978) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 9076842997451894620174) (lf 16174948559) (lf 16174948559)) (node (lf 136905641238713) (lf 801732001324744742) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 82209907429036952849072136) (lf 8855401037858544992332) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 108856348950536) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 9002902902068126203924) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522841) (lf 107759522103364) (lf 3522841) (lf 3522841))) (node (node (lf 49481915809819) (lf 17247977480) (lf 49481915809819) (lf 49481915809819)) (node (lf 9298010295745849426076) (lf 115456103563272) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087583) (lf 107760327360534) (lf 6376087583) (lf 6376087583)) (lf 9371864802941729341456)) (node (node (lf 99517413531813) (lf 801729254693158938) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 9002677718788222386190) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574767) (lf 891797396802551834) (lf 69826572574767) (lf 69826572574767)) (lf 6862945487022662680606))) (node (node (node (lf 40134926016521) (lf 9298140896832749518900) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686377) (lf 141303753949302) (lf 16174686377) (lf 16174686377)) (node (lf 118211795902611) (lf 81371242610708) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389566557) (lf 945847186716442662) (lf 8389566557) (lf 8389566557))) (node (node (lf 46731190542357) (lf 9371909873022863589454) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655849) (lf 84669777526792) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 1107966880381845524) (lf 14564384981) (lf 14564384981)) (node (lf 3440961) (lf 1044950569250865226) (lf 3440961) (lf 3440961))) (node (node (lf 1286173) (lf 1157560353560641548) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 6567707499954620760076) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1108000964973576214) (lf 17114587295) (lf 17114587295)) (lf 9371864807339775852568)) (node (node (lf 1384489) (lf 1157533966891794468) (lf 1384489) (lf 1384489)) (node (lf 1044953874766045380) (lf 6051225688587089690638) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2007157) (lf 1098962979259269146) (lf 2007157) (lf 2007157)) (lf 8855274911780210950174))) (node (node (node (lf 112709673787531) (lf 9372080996614564446262) (lf 112709673787531) (lf 112709673787531)) (node (lf 29140480991253) (lf 78066802081800) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 7305649324896429572116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 115457138711701987074490430) (lf 9076897053841562697766) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 117110136316053) (lf 9372081014206750490710) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622825) (lf 945847186716147720) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 891802890870751254) (lf 50033349713947) (lf 50033349713947)) (lf 3490145)) (node (node (lf 8117414157133615939724) (lf 88520618328084) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 6125057699778824273932) (lf 1515697) (lf 1515697)) (node (lf 2105561) (lf 738675008666370074) (lf 2105561) (lf 2105561)) (lf 8855148809891132719132)) (node (node (lf 1044936280432255142) (lf 1157533967831318578) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114362968211596) (lf 747675610851360782) (lf 114362968211596) (lf 114362968211596)) (node (lf 138554908508340) (lf 801730898591891492) (lf 138554908508340) (lf 138554908508340)) (lf 9372080983420424912926))) (node (node (node (lf 7527046286980775231620) (lf 9298140900131284402234) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 738671705165299720) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 7748434233061047418900) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3482023) (lf 945853783786209330) (lf 3482023) (lf 3482023))) (node (node (lf 5838921751) (lf 88520215609352) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 107759522054152) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 882803388063301654) (lf 6241820701) (lf 6241820701)) (lf 3416479)) (node (node (lf 8191210140627843104910) (lf 141298384551958) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 116561924391109) (lf 801717706868277260) (lf 116561924391109) (lf 116561924391109)) (node (lf 132506789159081) (lf 7748434236359582302234) (lf 132506789159081) (lf 132506789159081)) (lf 9150422815860589019164)) (node (node (lf 11611185293) (lf 141300532330566) (lf 11611185293) (lf 11611185293)) (node (lf 122059751022734) (lf 882783600478027790) (lf 122059751022734) (lf 122059751022734)) (node (lf 139654621749430) (lf 1098968476817113124) (lf 139654621749430) (lf 139654621749430)) (lf 9372026945722454507560)))) (node (node (node (node (lf 319497) (lf 9371864819434403758126) (lf 319497) (lf 319497)) (node (lf 3288702993) (lf 141301338030162) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 9076897040647423164430) (lf 14027432081) (lf 14027432081)) (node (lf 9445854496202495295672) (lf 8560172046994641551398) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 792721505079378060) (lf 9298140910026889052236) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 135802102669491) (lf 7382155272) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108004270019068102) (lf 1044916484390338580) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3359007) (lf 945863681269973060) (lf 3359007) (lf 3359007))) (node (node (lf 102814874558611) (lf 725164211797442572) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341883) (lf 127550731649032) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 108859033698326) (lf 8523604047) (lf 8523604047)) (lf 9372026932528314974224)) (node (node (lf 98967590600869) (lf 141297579540506) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912455614661) (lf 738668406630432782) (lf 114912455614661) (lf 114912455614661)) (node (lf 69276749652014) (lf 1098962979258974234) (lf 69276749652014) (lf 69276749652014)) (lf 9371720695450234617886))) (node (node (node (lf 1155211) (lf 8043618185729653817398) (lf 1155211) (lf 1155211)) (node (lf 3624304691) (lf 693631310173929480) (lf 3624304691) (lf 3624304691)) (node (lf 117661972979858) (lf 6125012668180596998164) (lf 117661972979858) (lf 117661972979858)) (node (lf 140754468896956) (lf 1107976775717699622) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 46182978256917) (lf 9372026966613175435342) (lf 46182978256917) (lf 46182978256917)) (node (lf 8120639541) (lf 747687700647411720) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 882790193923571734) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 115456908869706) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280084) (lf 141296773808142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516153) (lf 8559955859918876213260) (lf 516153) (lf 516153)) (node (lf 729121) (lf 127551536955414) (lf 729121) (lf 729121)) (lf 9372026936926361485336)) (node (node (lf 57727112224777) (lf 1157559255659610148) (lf 57727112224777) (lf 57727112224777)) (node (lf 6040420427) (lf 8559982882616152113166) (lf 6040420427) (lf 6040420427)) (node (lf 68727329169461) (lf 1098962979661971482) (lf 68727329169461) (lf 68727329169461)) (lf 8043681222930297585694))) (node (node (node (lf 86321394720901) (lf 9371864826031473524794) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 801718802353078280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 6567788569145960087572) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754602934462) (lf 7748515314347014651954) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 117110136283269) (lf 9298276025712291807322) (lf 117110136283269) (lf 117110136283269)) (node (lf 67623924949019) (lf 1107976775717404680) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066907) (lf 1107975676205760534) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 34636696870935) (lf 1157532866306408468) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 747674508923813900) (lf 2105521) (lf 2105521)) (node (lf 9445732885817342951584) (lf 6567788572444494970906) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6862945485923151052828)) (node (node (lf 12550774923) (lf 1157552659529269298) (lf 12550774923) (lf 12550774923)) (node (lf 1695823) (lf 7231925395697705566222) (lf 1695823) (lf 1695823)) (node (lf 69827109511223) (lf 882795691884707876) (lf 69827109511223) (lf 69827109511223)) (lf 8043618178033072422952))) (node (node (node (lf 43432789811215) (lf 9372026955618059157562) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424759972) (lf 81368826675208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 801722105720094740) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 1107983372787466290) (lf 3383707) (lf 3383707))) (node (node (lf 84628054252200188107210772) (lf 17247158280) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 108856617779208) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 1044932977064558614) (lf 14832853197) (lf 14832853197)) (lf 3359103)) (node (node (lf 270365) (lf 108860308766742) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 891789699415851020) (lf 1630279) (lf 1630279)) (node (lf 131957033337000) (lf 9076599809669085937690) (lf 131957033337000) (lf 131957033337000)) (lf 8043699236229295472668)) (node (node (lf 846773498580074636) (lf 1098987171535028294) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 1044913185855455246) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 9076743930354720194596) (lf 2039929) (lf 2039929)) (lf 9371765739143089799212))))) (node (node (node (node (node (lf 1204363) (lf 8043744281021662281772) (lf 1204363) (lf 1204363)) (node (lf 11879702671) (lf 141301337702474) (lf 11879702671) (lf 11879702671)) (node (lf 5436448785) (lf 8560235084195285319694) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445145505848) (lf 7305712385186817523750) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 783713206245908618) (lf 9150566955237920948296) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508531) (lf 1107966880112607240) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215052822) (lf 882786898207604756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3490065) (lf 9076743938051301589042) (lf 3490065) (lf 3490065))) (node (node (lf 118759605141657) (lf 17247584264) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091067) (lf 108859839004680) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 891820483057057814) (lf 14832803997) (lf 14832803997)) (lf 5829873768000938803216)) (node (node (lf 1319065) (lf 141302814277654) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 6051198666989325418510) (lf 118211393167559) (lf 118211393167559)) (node (lf 7583932461) (lf 882790197547794458) (lf 7583932461) (lf 7583932461)) (lf 9150566931048665137180))) (node (node (node (lf 319511) (lf 9372080992216517935150) (lf 319511) (lf 319511)) (node (lf 11879702697) (lf 141302814425192) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 747678904554274836) (lf 1728595) (lf 1728595)) (node (lf 69277555056730) (lf 891803990651093030) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 14161191059) (lf 9298276018015710412876) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 747682203089190920) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 945837292990906388) (lf 8120901719) (lf 8120901719)) (node (lf 3522857) (lf 945864778902487110) (lf 3522857) (lf 3522857))) (node (node (lf 120409073901723) (lf 1157532865769537548) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 135248118464520) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 7382581270) (lf 17114587355) (lf 17114587355)) (lf 8043483061248158040088)) (node (node (lf 3691323431) (lf 141297579835418) (lf 3691323431) (lf 3691323431)) (node (lf 128107132035269) (lf 78070291808270) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584211025) (lf 9002956948562189631514) (lf 7584211025) (lf 7584211025)) (lf 9371765731446508404766))) (node (node (node (lf 24740957921293) (lf 9150512902146787754038) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619585683) (lf 891789696731021320) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 7748326146669990330388) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827243728991) (lf 9076743931454231822374) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 117108525670547) (lf 9372081013107238862932) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639145) (lf 945846087204503560) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 84669777526806) (lf 16711884953) (lf 16711884953)) (node (lf 3391829) (lf 1108019656671526986) (lf 3391829) (lf 3391829))) (node (node (lf 103914386186381) (lf 141296774234126) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564849) (lf 76970780180492) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 135248118464534) (lf 2105567) (lf 2105567)) (lf 6715326497336932417564)) (node (node (lf 128104984289447) (lf 1157540564095877158) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 7231862345302922264590) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028053) (lf 7748380198661611896868) (lf 139104933028053) (lf 139104933028053)) (lf 8043744273325080887326))) (node (node (node (lf 95118293049477) (lf 8855392020763685584954) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915996995733) (lf 1044913185854963720) (lf 103915996995733) (lf 103915996995733)) (node (lf 117112149942421) (lf 8560036929110215540756) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056881) (lf 891810587720859698) (lf 1056881) (lf 1056881))) (node (node (lf 7822230220957683957892) (lf 9372081028500401651824) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107355) (lf 945853783786012680) (lf 12685107355) (lf 12685107355)) (node (lf 120960977617050) (lf 91264431472662) (lf 120960977617050) (lf 120960977617050)) (lf 3424633)) (node (node (lf 52231030431767) (lf 141297177182228) (lf 52231030431767) (lf 52231030431767)) (node (lf 46184589230149) (lf 9076545758776975998988) (lf 46184589230149) (lf 46184589230149)) (node (lf 66527500509225) (lf 8560036932408750424090) (lf 66527500509225) (lf 66527500509225)) (lf 8043591149838238384156)) (node (node (lf 1417261) (lf 141300398112836) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 801718807185211406) (lf 61028197556239) (lf 61028197556239)) (node (lf 65978684325942) (lf 7748524313849688014884) (lf 65978684325942) (lf 65978684325942)) (lf 9298077839840896450600)))) (node (node (node (node (lf 13221601413) (lf 9371927868729675431980) (lf 13221601413) (lf 13221601413)) (node (lf 12819226767) (lf 141303753916490) (lf 12819226767) (lf 12819226767)) (node (lf 4132435506966810918928) (lf 945833995261329422) (lf 4132435506966810918928) (lf 4132435506966810918928)) (node (lf 136905775456473) (lf 801732000519438374) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 9372081006510169096264) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 91262015422472) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 7748524305053594992660) (lf 122609976631495) (lf 122609976631495)) (node (lf 3424537) (lf 9076689904751377694788) (lf 3424537) (lf 3424537))) (node (node (lf 50029859676187) (lf 141303619682312) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 134148203823112) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 107759522054166) (lf 6376087639) (lf 6376087639)) (lf 8043492064049366286352)) (node (node (lf 2953117733) (lf 17247977494) (lf 2953117733) (lf 2953117733)) (node (lf 1646665) (lf 7748299121773691174926) (lf 1646665) (lf 1646665)) (node (lf 7516815404) (lf 891797395997245466) (lf 7516815404) (lf 7516815404)) (lf 9372026939125384740892))) (node (node (node (lf 1677860873) (lf 9298086853637220974644) (lf 1677860873) (lf 1677860873)) (node (lf 11879686289) (lf 17247977582) (lf 11879686289) (lf 11879686289)) (node (lf 6040485971) (lf 81368826691604) (lf 6040485971) (lf 6040485971)) (node (lf 8389615733) (lf 9002902911963730853926) (lf 8389615733) (lf 8389615733))) (node (node (lf 945853788618653843) (lf 8855401038958056620110) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1107986675685277862) (lf 84667361607688) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8120901705) (lf 1044916485598543892) (lf 8120901705) (lf 8120901705)) (node (lf 3359035) (lf 1107994367904038982) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539944263818) (lf 1157552656979132428) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 9002650696090946486284) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1044950569250865174) (lf 14967038111) (lf 14967038111)) (lf 7527091320773662916632)) (node (node (lf 11678318759) (lf 88521021800474) (lf 11678318759) (lf 11678318759)) (node (lf 1044949476249747652) (lf 1098956382188781582) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140753663492272) (lf 9003056027753991962650) (lf 140753663492272) (lf 140753663492272)) (lf 7822257243650597011486))) (node (node (node (lf 41784394776589) (lf 8855419040162426601526) (lf 41784394776589) (lf 41784394776589)) (node (lf 102266662445202) (lf 1107962482066030600) (lf 102266662445202) (lf 102266662445202)) (node (lf 48933972254741) (lf 9076491719979493965844) (lf 48933972254741) (lf 48933972254741)) (node (lf 115457138711704186634747966) (lf 1044926381203193894) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 117108525703317) (lf 9298239994716249522262) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 882796790993436680) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905995) (lf 747687700647411734) (lf 52232909905995) (lf 52232909905995)) (lf 3408225)) (node (node (lf 6936696433977169445004) (lf 1157559254183215118) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548465) (lf 76974001405964) (lf 1548465) (lf 1548465)) (node (lf 2105565) (lf 738675006250450970) (lf 2105565) (lf 2105565)) (lf 7822131141761518780444)) (node (node (lf 828759099802173604) (lf 1157560355305472038) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912724033677) (lf 738668412401909774) (lf 114912724033677) (lf 114912724033677)) (node (lf 138555110105300) (lf 747687706284572708) (lf 138555110105300) (lf 138555110105300)) (lf 9371927861033094037534))) (node (node (node (lf 7526974222789667537028) (lf 9371909862027747311674) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702322573461) (lf 78073512968200) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 747678910191550484) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105585) (lf 9002902918560800620594) (lf 2105585) (lf 2105585))) (node (node (lf 47832447000599) (lf 141302814277665) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824091) (lf 107757106135048) (lf 12550824091) (lf 12550824091)) (node (lf 8389369947) (lf 1098969576328445974) (lf 8389369947) (lf 8389369947)) (lf 3539321)) (node (node (lf 105014032031887) (lf 91262015512598) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747322053) (lf 801717704452358156) (lf 117111747322053) (lf 117111747322053)) (node (lf 65977744687144) (lf 7231925402294775332890) (lf 65977744687144) (lf 65977744687144)) (lf 7379535384781250838556)) (node (node (lf 11879686309) (lf 1157559257807093828) (lf 11879686309) (lf 11879686309)) (node (lf 122059751022790) (lf 8560172033800502018062) (lf 122059751022790) (lf 122059751022790)) (node (lf 136905775308983) (lf 891802894360690724) (lf 136905775308983) (lf 136905775308983)) (lf 8855419032465845207080)))) (node (node (node (node (lf 882795696851353733) (lf 9372080991117006307372) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288719377) (lf 141301337931858) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 1044913187063660558) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812360920) (lf 7305793449980110340134) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907429036952849055752) (lf 9298122895628379537484) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93694038668630720082395158) (lf 4966236168) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 9076689878363098628116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375389) (lf 1098986069003157572) (lf 3375389) (lf 3375389))) (node (node (lf 87421711769747) (lf 1157503178955145228) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 1098993765584617480) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 108856617779222) (lf 6376054863) (lf 6376054863)) (lf 9371909838938003128336)) (node (node (lf 95119098552453) (lf 882794047985975322) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 9076464695083194810382) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856700463) (lf 945840589646675994) (lf 62129856700463) (lf 62129856700463)) (lf 8043537107742221467678))) (node (node (node (lf 40134926082057) (lf 9371927873127721943092) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686353) (lf 639588113840177160) (lf 16174686353) (lf 16174686353)) (node (lf 120410819158163) (lf 1107966880112623636) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389566525) (lf 1044926379994988582) (lf 8389566525) (lf 8389566525))) (node (node (lf 46732801155093) (lf 8855419053356566134862) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 1098962979258581000) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 738675003700232214) (lf 14564384969) (lf 14564384969)) (node (lf 3473729) (lf 115456103563338) (lf 3473729) (lf 3473729))) (node (node (lf 15944730714125) (lf 141296640409612) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 7231790286609372577804) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 115456908869654) (lf 778329) (lf 778329)) (lf 9371909843336049639448)) (node (node (lf 22542605918217) (lf 141298250629156) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 6567734522651896659982) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867093) (lf 1107970178648227866) (lf 68727597867093) (lf 68727597867093)) (lf 9150422816960100646942))) (node (node (node (lf 95118293049483) (lf 8043681238323460374586) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 693632409685573640) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 738671707715567636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754603131102) (lf 1107976775986495526) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 99516339626117) (lf 9150666044325327929434) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622809) (lf 1044926379994693640) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 90164919828502) (lf 67626072694811) (lf 67626072694811)) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 141297176461332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515681) (lf 6567788564747913576460) (lf 1515681) (lf 1515681)) (node (lf 1777825) (lf 9002749782979330211866) (lf 1777825) (lf 1777825)) (lf 9150296715071022415900)) (node (node (lf 1044936280432255140) (lf 141299190153266) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 120960239378572) (lf 9002758783581515202574) (lf 120960239378572) (lf 120960239378572)) (node (lf 1135043461982617780) (lf 7748434241857140441124) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 8855211866882985787432))) (node (node (node (lf 7527046286980976582788) (lf 9371927876426256826426) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702859460773) (lf 747678904554258440) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 8560090972305744085012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3514795) (lf 1044932977064755250) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 141296773742600) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 1098986069003108360) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 891810587452260374) (lf 8389369933) (lf 8389369933)) (lf 3473789)) (node (node (lf 999903581619609742) (lf 141299189956630) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 112163609419908) (lf 7748515293456293724172) (lf 112163609419908) (lf 112163609419908)) (node (lf 136904835670185) (lf 8560090975604278968346) (lf 136904835670185) (lf 136904835670185)) (lf 9297996768450533867548)) (node (node (lf 12684992653) (lf 1157540566243360838) (lf 12684992653) (lf 12684992653)) (node (lf 999913480378695822) (lf 7748524301755060109326) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136356019486902) (lf 1107975676206071844) (lf 136356019486902) (lf 136356019486902)) (lf 9298275998224501112872)))) (node (node (node (node (lf 581641) (lf 7896134300734210031662) (lf 581641) (lf 581641)) (node (lf 3288670225) (lf 141302814326888) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 1098956382592204814) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 882796793812254758) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 936845490254913678) (lf 9371927886321861476428) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 135802102669479) (lf 134148203397128) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101254) (lf 81371243036692) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3522847) (lf 9002956971651933814852) (lf 3522847) (lf 3522847))) (node (node (lf 120407060603027) (lf 1157509776025010188) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 1108013059601661960) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 1098987168514752534) (lf 6375989279) (lf 6375989279)) (lf 9372062961325334003728)) (node (node (lf 94569275629700) (lf 945844442769276954) (lf 94569275629700) (lf 94569275629700)) (node (lf 119310502125765) (lf 747675606019391502) (lf 119310502125765) (lf 119310502125765)) (node (lf 61580100878382) (lf 1107970178647932954) (lf 61580100878382) (lf 61580100878382)) (lf 6862999530218191224862))) (node (node (node (lf 10403045515) (lf 9371846809433940754486) (lf 10403045515) (lf 10403045515)) (node (lf 3892740147) (lf 738667307118723080) (lf 3892740147) (lf 3892740147)) (node (lf 119860996235410) (lf 6567734525950431543316) (lf 119860996235410) (lf 119860996235410)) (node (lf 140754468700348) (lf 91267652993062) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 86321931657363) (lf 9372062995410194464846) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825541145) (lf 801730896981164040) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 891797393312530454) (lf 16711885013) (lf 16711885013)) (node (lf 3424585) (lf 127551536955466) (lf 3424585) (lf 3424585))) (node (node (lf 85837127663781805736280076) (lf 1157515273717448718) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 693631310174011404) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 134148204118038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9372062965723380514840)) (node (node (lf 89464347826477860678565896) (lf 1157522971909570598) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6040436811) (lf 693632415322816526) (lf 6040436811) (lf 6040436811)) (node (lf 68177774944340) (lf 1107970178916728858) (lf 68177774944340) (lf 68177774944340)) (lf 8043699237328807100446))) (node (node (node (lf 95117487743109) (lf 7896134307331279798330) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 882783596853706760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785989) (lf 7231871355800711905300) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105473) (lf 8560172053591711318066) (lf 2105473) (lf 2105473))) (node (node (lf 6641530511650192507012) (lf 9372063002007264231514) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11585104751533025091634) (lf 91267652698120) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122060556427474) (lf 90168141053974) (lf 122060556427474) (lf 122060556427474)) (lf 3506545)) (node (node (lf 52228882915351) (lf 1157533965818052628) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105505) (lf 7748380185467472363532) (lf 2105505) (lf 2105505)) (node (lf 1908841) (lf 7231871359099246788634) (lf 1908841) (lf 1908841)) (lf 8043537106642709839900)) (node (node (lf 1532077) (lf 141299190448178) (lf 1532077) (lf 1532077)) (node (lf 61028331806795) (lf 801718803963985934) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528440148023) (lf 7748515306650433257508) (lf 66528440148023) (lf 66528440148023)) (lf 8855274917277769089064))) (node (node (node (lf 43433863553039) (lf 9372080998813587701818) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424759956) (lf 945837291111350280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003847) (lf 7305793440084505690132) (lf 65426781003847) (lf 65426781003847)) (node (lf 3375377) (lf 97864722759730) (lf 3375377) (lf 3375377))) (node (node (lf 84628054252200188107210760) (lf 91270269943816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 945864778902454280) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 97863917256726) (lf 16980353243) (lf 16980353243)) (lf 3383707)) (node (node (lf 270361) (lf 141300532297750) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 945832893065281548) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355079848104) (lf 801725404254978074) (lf 136355079848104) (lf 136355079848104)) (lf 9371864809538799108124)) (node (node (lf 1433647) (lf 1157559257941311558) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 78072708153358) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393833) (lf 945846089889234980) (lf 66528440393833) (lf 66528440393833)) (lf 8043618180232095678508))))) (node (node (node (node (node (lf 9799024772) (lf 8855419034664868462636) (lf 9799024772) (lf 9799024772)) (node (lf 97318524477583) (lf 141302814277706) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 945833994456023054) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955257345633878072) (lf 801731998103519270) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 927828394321764490) (lf 9298239987019668127816) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34638307680295) (lf 81372047900680) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 9076680871163843870740) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522833) (lf 945853786470629426) (lf 3522833) (lf 3522833))) (node (node (lf 972878685320454292) (lf 115459526115336) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685058221) (lf 115454224449544) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 107757106135062) (lf 16980353229) (lf 16980353229)) (lf 6862891436130552741904)) (node (node (lf 1319057) (lf 141303619682326) (lf 1319057) (lf 1319057)) (node (lf 13826064583) (lf 6124985643284297842702) (lf 13826064583) (lf 13826064583)) (node (lf 8389238829) (lf 891797393581326362) (lf 8389238829) (lf 8389238829)) (lf 9298140883638609985564))) (node (node (node (lf 581655) (lf 9371765743541136310324) (lf 581655) (lf 581655)) (node (lf 11879702673) (lf 141303619682414) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 801722100888027156) (lf 50033618231379) (lf 50033618231379)) (node (lf 68177976049722) (lf 7748524314949199642662) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 12013756563) (lf 9372062994310682837068) (lf 12013756563) (lf 12013756563)) (node (lf 855785096552530086) (lf 801725399422943240) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5973401625) (lf 9076743921558627172372) (lf 5973401625) (lf 5973401625)) (node (lf 3359023) (lf 1107994367903744070) (lf 3359023) (lf 3359023))) (node (node (lf 6862900449933387776138) (lf 141296640016396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 7231763265011608305676) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 134148203823126) (lf 14967070879) (lf 14967070879)) (lf 6862900447727854010392)) (node (node (lf 29689901285415) (lf 1098966830100152346) (lf 29689901285415) (lf 29689901285415)) (node (lf 128107668906181) (lf 945833992576483342) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161873) (lf 9076743924857162055706) (lf 7584161873) (lf 7584161873)) (lf 7379535385880762466334))) (node (node (node (lf 42333143965709) (lf 9298086854736732602422) (lf 42333143965709) (lf 42333143965709)) (node (lf 837769598330101906) (lf 76970780098568) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 64327135158341) (lf 8559982885914686996500) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243663455) (lf 945847189400862758) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 117110136283283) (lf 8855419057754612645974) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 90167335747592) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 1098962979258581014) (lf 1794139) (lf 1794139)) (node (lf 3473749) (lf 134148606820426) (lf 3473749) (lf 3473749))) (node (node (lf 121506572230797) (lf 1157540562485264398) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564833) (lf 945832893064855564) (lf 1564833) (lf 1564833)) (node (lf 1826977) (lf 6567779565245240213530) (lf 1826977) (lf 1826977)) (lf 6862900449926877265948)) (node (node (lf 128105521160359) (lf 1157552658723962918) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996941) (lf 738668409180684302) (lf 5167996941) (lf 5167996941)) (node (lf 139104933028021) (lf 747687705479266340) (lf 139104933028021) (lf 139104933028021)) (lf 8855419026968287068190))) (node (node (node (lf 112710479093893) (lf 8043744288718243676218) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460787) (lf 78072707661832) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704470319253) (lf 747678909386244116) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105599) (lf 7748524321546269409330) (lf 2105599) (lf 2105599))) (node (node (lf 7822230220957885309060) (lf 9372081032898448162936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819325107) (lf 1044932977064558600) (lf 12819325107) (lf 12819325107)) (node (lf 122060489244826) (lf 945847186716147734) (lf 122060489244826) (lf 122060489244826)) (lf 3449251)) (node (node (lf 86441664369572614550798358) (lf 1157559254585868308) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5100863557) (lf 747674512145039372) (lf 5100863557) (lf 5100863557)) (node (lf 65978214719560) (lf 747682207921127450) (lf 65978214719560) (lf 65978214719560)) (lf 6863008536317934354460)) (node (node (lf 3288703013) (lf 1157540566109143108) (lf 3288703013) (lf 3288703013)) (node (lf 61028197523471) (lf 7305793436785970806798) (lf 61028197523471) (lf 61028197523471)) (node (lf 69277219209270) (lf 891802893555384356) (lf 69277219209270) (lf 69277219209270)) (lf 9371864816135868874792)))) (node (node (node (node (lf 11074183301) (lf 9150666019036560490540) (lf 11074183301) (lf 11074183301)) (node (lf 105015105872015) (lf 10805526602) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 1044913186258354190) (lf 14027448525) (lf 14027448525)) (node (lf 136905775456441) (lf 9002812839971183280166) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9346855575561) (lf 9298086866831360507980) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 97859890495496) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068499) (lf 8560181044298291658772) (lf 135804653068499) (lf 135804653068499)) (node (lf 3473689) (lf 891820486546735172) (lf 3473689) (lf 3473689))) (node (node (lf 50031738724379) (lf 141303753916424) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 8187887624) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 1098986069003108374) (lf 6376087631) (lf 6376087631)) (lf 9371765723749927010320)) (node (node (lf 3489988645) (lf 738678859909857306) (lf 3489988645) (lf 3489988645)) (node (lf 57729259987013) (lf 8559955861018387841038) (lf 57729259987013) (lf 57729259987013)) (node (lf 8322121772) (lf 9002902905366661087258) (lf 8322121772) (lf 8322121772)) (lf 9298275991627431346204))) (node (node (node (lf 22541666230281) (lf 8855419039062914973748) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 1157560360539963508) (lf 16174686381) (lf 16174686381)) (node (lf 6040502355) (lf 945837291111366676) (lf 6040502355) (lf 6040502355)) (node (lf 8389615709) (lf 9076689888258703278118) (lf 8389615709) (lf 8389615709))) (node (node (lf 1220629) (lf 9150548944137946316878) (lf 1220629) (lf 1220629)) (node (lf 1107989974287311014) (lf 945840589646282760) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973286937) (lf 81372048637972) (lf 5973286937) (lf 5973286937)) (node (lf 3375425) (lf 9076897071433748742214) (lf 3375425) (lf 3375425))) (node (node (lf 8043618171440365453450) (lf 141296640311308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 666609712141336588) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 115456103563286) (lf 17114587343) (lf 17114587343)) (lf 9371765728147973521432)) (node (node (lf 12215189671) (lf 141297579933722) (lf 12215189671) (lf 12215189671)) (node (lf 1044953874296258756) (lf 1107963581577740302) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140753663295664) (lf 9076843004048964386842) (lf 140753663295664) (lf 140753663295664)) (lf 7896044219945569435678))) (node (node (node (lf 41784394874893) (lf 9372026953419035902006) (lf 41784394874893) (lf 41784394874893)) (node (lf 102266796662930) (lf 76974001324040) (lf 102266796662930) (lf 102266796662930)) (node (lf 51132995510293) (lf 693635714663006228) (lf 51132995510293) (lf 51132995510293)) (node (lf 115457138711704186634616894) (lf 1098969576329035814) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99516071190661) (lf 9372026971011221946454) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622837) (lf 891803990382395400) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 801730896981164054) (lf 52232909840411) (lf 52232909840411)) (lf 3440993)) (node (node (lf 8117288054694580748428) (lf 1157560353694859278) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548449) (lf 6567734521552385032204) (lf 1548449) (lf 1548449)) (node (lf 1810593) (lf 7748371185964799000602) (lf 1810593) (lf 1810593)) (lf 7895918118056491204636)) (node (node (lf 1044931881915957412) (lf 141298385240102) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 121509793800333) (lf 6567788565847425204238) (lf 121509793800333) (lf 121509793800333)) (node (lf 138555110105268) (lf 7231925407792333471780) (lf 138555110105268) (lf 138555110105268)) (lf 9298239963929923944478))) (node (node (node (lf 7527046280383705464964) (lf 8855419042361449857082) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 81365337014280) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 7305712375291212873748) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 9076689894855773044786) (lf 3416479) (lf 3416479))) (node (node (lf 3691241495) (lf 10805583994) (lf 3691241495) (lf 3691241495)) (node (lf 855787295844221082) (lf 945863679390810120) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869853) (lf 1107976775717404694) (lf 6241869853) (lf 6241869853)) (lf 3375485)) (node (node (lf 122606218076303) (lf 91270269943830) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111478853765) (lf 7748434228663000907788) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803273) (lf 7305712378589747757082) (lf 136905372803273) (lf 136905372803273)) (lf 8043618171436002656284)) (node (node (lf 11879686285) (lf 1157560357318737988) (lf 11879686285) (lf 11879686285)) (node (lf 999913480378695822) (lf 9002893891570336563214) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204310192311) (lf 945846087204814884) (lf 140204310192311) (lf 140204310192311)) (lf 9150566937645734903848)))) (node (node (node (node (lf 122889) (lf 8043699246124900122670) (lf 122889) (lf 122889)) (node (lf 7583703087) (lf 1157559258746617938) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 1098956382189502478) (lf 14027432137) (lf 14027432137)) (node (lf 9445854497302812229816) (lf 882796791396335654) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97316511015053) (lf 9371909871923351961676) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 115454224023560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917878962176198) (lf 891794098267668500) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3391773) (lf 1107993268392116292) (lf 3391773) (lf 3391773))) (node (node (lf 102815008792731) (lf 1157506477490077708) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 1108000964973576200) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 945864778902454294) (lf 8523604055) (lf 8523604055)) (lf 9371927853336512643088)) (node (node (lf 99517145063557) (lf 1157532866709061658) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877828) (lf 666610818363850766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826438094895) (lf 1044919782925221914) (lf 69826438094895) (lf 69826438094895)) (lf 6862963501421172195358))) (node (node (node (lf 9597722763) (lf 9372026952319524274228) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 666609712007053320) (lf 1466419) (lf 1466419)) (node (lf 119861130461395) (lf 81372047917076) (lf 119861130461395) (lf 119861130461395)) (node (lf 114852675792889672658288700) (lf 91266847686694) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 28589181566997) (lf 9371927887421373104206) (lf 28589181566997) (lf 28589181566997)) (node (lf 8120639543) (lf 1107970178647539720) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 747682203089190934) (lf 16711885015) (lf 16711885015)) (node (lf 3506497) (lf 1098993765584617546) (lf 3506497) (lf 3506497))) (node (node (lf 51129237069837) (lf 1157506477624295438) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 7305577262904345001996) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 127550731649046) (lf 761945) (lf 761945)) (lf 8855419023669752184856)) (node (node (lf 57727112241189) (lf 1157552658589745188) (lf 57727112241189) (lf 57727112241189)) (node (lf 49483258363979) (lf 7305604285601620901902) (lf 49483258363979) (lf 49483258363979)) (node (lf 68727597867061) (lf 84670583521306) (lf 68727597867061) (lf 68727597867061)) (lf 9297996769550045495326))) (node (node (node (lf 112710479093899) (lf 8043699252721969889338) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 738668406630367240) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 7748371182666264117268) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754603131070) (lf 7305793456577180106802) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 117108525670533) (lf 9298239996915272777818) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 91266847391752) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 945846087204503574) (lf 67626072629275) (lf 67626072629275)) (lf 3539297)) (node (node (lf 1302559) (lf 725164212334313492) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 7231871351402665394188) (lf 2105529) (lf 2105529)) (node (lf 2105553) (lf 9076536759274302636058) (lf 2105553) (lf 2105553)) (lf 9297870667660967264284)) (node (node (lf 12550791341) (lf 945853789087875122) (lf 12550791341) (lf 12550791341)) (node (lf 120960037978252) (lf 9076545759876487626766) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023543) (lf 801730901007810596) (lf 2023543) (lf 2023543)) (lf 9371765736944066543656))) (node (node (node (lf 1171471) (lf 9150666026733141884986) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 882786895388639240) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 9002812830075578630164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 97863917453362) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 141297176444936) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 1107993268392067080) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 97861501337622) (lf 8389369885) (lf 8389369885)) (lf 3506557)) (node (node (lf 1318945) (lf 141300398063638) (lf 1318945) (lf 1318945)) (node (lf 116561655931012) (lf 7748524300655548481548) (lf 116561655931012) (lf 116561655931012)) (node (lf 136355549880520) (lf 801725403449671706) (lf 136355549880520) (lf 136355549880520)) (lf 9371783744745506291740)) (node (node (lf 97318390243469) (lf 1157552660871446598) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059683840142) (lf 9002902898769591320590) (lf 122059683840142) (lf 122059683840142)) (node (lf 1144050661371592886) (lf 90168141365284) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9372062974519473537064)))) (node (node (node (node (lf 188431) (lf 9371873826633658515502) (lf 188431) (lf 188431)) (node (lf 7583703081) (lf 1157559260223012968) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 1107963581846962190) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 9002893904764476096550) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 936845490254913676) (lf 9150666036628746534988) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015642841255) (lf 135247849242632) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568553951430) (lf 1098959680724090900) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3424553) (lf 9076743947946906239044) (lf 3424553) (lf 3424553))) (node (node (lf 102814874558603) (lf 738678858970333196) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 127551536955400) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 108859839004694) (lf 8523603999) (lf 8523603999)) (lf 9372080975723843518480)) (node (node (lf 98967322140804) (lf 1157540563290570778) (lf 98967322140804) (lf 98967322140804)) (node (lf 128106595147973) (lf 801718802353143822) (lf 128106595147973) (lf 128106595147973)) (node (lf 69276682272814) (lf 84670583226394) (lf 69276682272814) (lf 69276682272814)) (lf 8043591150937750011934))) (node (node (node (lf 1171595) (lf 9371864823832450269238) (lf 1171595) (lf 1171595)) (node (lf 3892756531) (lf 747674506507681800) (lf 3892756531) (lf 3892756531)) (node (lf 119861130453138) (lf 7231817312605183361044) (lf 119861130453138) (lf 119861130453138)) (node (lf 1153060609204125884) (lf 8560235097389424853030) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 99516071190675) (lf 9372081009808703979598) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639529) (lf 882795691481792520) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 84667361607702) (lf 14564368537) (lf 14564368537)) (node (lf 3457353) (lf 134148204118090) (lf 3457353) (lf 3457353))) (node (node (lf 85837127663781805736230924) (lf 1157516373229092878) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 747674506507763724) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 135247849963542) (lf 1827037) (lf 1827037)) (lf 9372080980121890029592)) (node (node (lf 97318121824421) (lf 1157533967026012198) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 9076491716680959082510) (lf 1679437) (lf 1679437)) (node (lf 68177774944308) (lf 7231871364596804927524) (lf 68177774944308) (lf 68177774944308)) (lf 9298077834343338311710))) (node (node (node (lf 112709673787525) (lf 8043708259921224646714) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740197) (lf 891790796242665480) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206611) (lf 7305658332095684329492) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056895) (lf 882803390882021426) (lf 1056895) (lf 1056895))) (node (node (lf 7822122132367603810436) (lf 9372081016405773746266) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11585104751533025091610) (lf 882803388063301640) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 999920078253867162) (lf 801731996492808214) (lf 999920078253867162) (lf 999920078253867162)) (lf 3539313)) (node (node (lf 34636696870927) (lf 88520618754068) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 8560036924712169029644) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 7305658335394219212826) (lf 66528037642313) (lf 66528037642313)) (lf 8043555121041219354652)) (node (node (lf 12550791307) (lf 1157559256599134258) (lf 12550791307) (lf 12550791307)) (node (lf 61028197556295) (lf 7748434229762512535566) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826975031351) (lf 8560172045895129923620) (lf 69826975031351) (lf 69826975031351)) (lf 9150422822457658785832))) (node (node (node (lf 96217938927759) (lf 9371864833728054919240) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 1044916484389896200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 882786895791685652) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408145) (lf 8560235103986494619698) (lf 3408145) (lf 3408145))) (node (node (lf 84628054252200188107194376) (lf 91268122460168) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 1044943972181000200) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 1098976173398310934) (lf 14832853149) (lf 14832853149)) (lf 3408255)) (node (node (lf 270353) (lf 10805133334) (lf 270353) (lf 270353)) (node (lf 5302198343) (lf 76974001831948) (lf 5302198343) (lf 5302198343)) (node (lf 1117024664621220008) (lf 7305793443383040573466) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 8043735265026314502172)) (node (node (lf 61026049777679) (lf 1157560357452955718) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 1098956382189207566) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950943320) (lf 90168141660196) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 9371783753541599313964))))))
set_option maxRecDepth 524288 in
private def p28945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2874503859507711cbe05484768e1f1a5c379868a8db319cc36c46e990b6188444e46b586b60d4401d81fa8d4b19ac33385f284bb240c480838f1215059600981d4818319b4334866710a6213c78086670cda213c334885301823dda066c03b000d0306333866b10a2033439782c102fa030441e84ad0cda213c203825d0d4a010c03480630ed61c3c1108f730cfe1a04341866f0ce219cc34b868d0d6a1b440b280fc8d4b0974333866b10a219a442986e90b6e209c066872f058219b442780c1107a157c25684070aae15341ad835107b207ec1b0818903260e643eb86c1043e06f433b86a48dd3199c3358851019a1cbc160866d109e030441e855f095a101c33488530cba155c2a686070b021ba441f86730d7e09741cc8f7b06c20f6212ec667019a1cbc060883d00623dac38740cd9ede199c336884f0cd62144060883d0abe12b433488530cba0d6c1a88f7d1efe3de405780d3019a209c3b582f90576181c3d286e303f619bc0c4825c9eff3dbc333866b10a219a442985b7104e034c7bc4f7d8cce19b442786691e02214a7bdc0430cce19b4427866b10a2030441e855f095a101c32e82c10c0e1b9433887a502fa1a043b580610e1e088404a47a58086199c336884f0cd62144060883d0abe12b433488530f4a16043878063107d3de62a9835d06ae040a7b7c6670cda213c060866910a63dbc1bb87df1e013dbe2a685570cce19a4429866d109e16041e8883e909319b433585768183199c336884f0cd2214c0608f768ff719ac33485cc8183199c336884f10921f5c060866910a6154c1ab85830ff63dac387802f1ef921262ab854d10920f423d2c6690cce214c17f84f70cda213c205822102fe19ac428865d06ba181c37186e50cde19c434b86810d9e04f4048853d0212058403b8f4d0f492126333866d109e19a442985830ff63dfc33588510cba154c2a6835d06ae0d441b0836d109216d425484f11ef2157430386e30cde1b1422b80af020e1cbc0598f6e9ef319a4333885306da212433588510b6a19b442785830ff60d6c1ab81d50326175450f8f758b46289a060c6670cd62144336884f0cd2214c2ab855306b60d5c060855d0ac21f5c1d981d50b0616043fd883f03260db441385d50b6e2432781c19303f50596334866710a619742a2835d069213dc17f853d027a0cfc0b281091e050306333866b10a219b4427866910a6155c2a685830b021fec41f8f7f1ef63de41ec804300c601a4387876b02fe088427b82ff1ee619fc3378697027a04fc7ba84b101821cba7bfc6670cd621442a9835705823df678e872e9ef7199c3358851109212a433488530b6a19b44278581107e160c3fd865d06b60d4430386e50ce21a044858f6b121a1c3c11085d51ee607ec0c985789ee7010c031870f02fe3dca060c6670cda213c33488530aae154c2a6835d06ae041c06880c10b06160400387fb107e01641ec4f798cce19b4427866910a60db47bbc581107d3dd608486670cd62144336884f0cd2214c32e85570aa615341ae8351015e11e40a885b30ed6181c09a86e50b06160433887fb107e1a041ec80630e1e08847b9c40b01293dc626b8a049edf1dac03481549edb1bcc3784f6b8aae0d741ad8063013d3da62da84a909e2181c22a86d30dc53d9e335866d0af11a4e33b86929ecb13dc17f813c92d325a42fe89629ec718844d74f6182a23d7e05380069ebb3c5c3714f5b8a9a0d741a881550142054a7acca0107be28b27abc3c507753d562ab8553001a0eca7a9c0a91ea300f40034f4f8cce14bc2ad4f418456064c7a04f4d869215140b94f4b823e046c0034f49807201ba7a3c53d0c9e1bec365425d8d520972492c32d049a3cea096c4bb08ed04ae0968005025516c6336841d0b61248e491892506bd3d1633685b09e8713e427d83788d631ac419f459d8b4616727a0c1b103993cce799833e9e7f064c0ea4f3d8cee1b5a79dc1a9054d3ce633886e49e6f14f434b86f30d993cd60c1850900d2054a369c6f30d8919d633a86d30a793cce35786fb8dfa1bea798cdfd09a637da797c4c10c313cb6238827a924315d430d491f84560c1c0c98921123e0d7a795c1851e3a154c1af4f298aea1732793c193060e09ea792c30704560d7a791c4bb082e0db41d94f2184de3c7e0e0819e9de3037477884bf897e3c72261c1850986041278ec18502093c6e17f8f188d5b1bf435643b5876a0f2a329c65f0ca53c6633084f7067e04fc3588f178de61a5a78ac46508793c4e01d81f300d53c4605180069e1f1bf43644f0d84ee0682785c66d0cd2199c41288230b02206a3efc35b06a2004c3eec00d03f51f66336866b0fbe1f642af87dc9e130f6c1de4f0787c20ef2782c00f000d25d614989749e0705c43d24f018b061fea77fc44708593bf600880069df711ec2174ef98b6e08f277bc39f0aed3bd6335866706ae0d2415385f29de702d44b34ef1801e0392777c3c707753bb62a9854d001e004c23c4eeb851a2622774c28f047d3b96335866906ae0d442e78ee504f13b9e12a823c9dcb19ac33484670b993b8e12b823c9dc30efc1dd4edf8bba22f276ec66b0cd209ac2e74edb87be0ef276cc00d1da13b5e1e183ba9dab19ac33384910be13b4e33586670be212447654ed1806e001a767c4970be13b362c2858711ad3b2e012802912f9) (ReplayFast.packedGroup 6 0x3dac4bb86670cda1cec01d8fad000e3ecc7db86690cce19b4472866b11c620dc2db835b06ae07343f985cf13753ee607688ce9f6f19b4333854506ba0d5c1a8834904f23ed612180a7018205c407487d09f6719b4333854506ba0d5c1a480a1014605c415387d11f6303a40604faf86ae0d4413d80a304fd26ee4e589bb036a24327d6c66d1ed619ac1ad8357001607347d4c57f0af23d527d3c47904fe3bce4618ef3106d25de7d48fa7001607cc336866b06b60d5c0ce89771dee074a4bbc9810aae15344bb83d10786087a7d5c0ab04f93ea676589729f4f23ec4b9866d0cce0d6c1ab81cd12d606d43f944f589ea14f27d2c17d01fe02547d1c68d0dce1a027d0c8c301b220da7cfc4d711b13e7605786670cd619b44718f6b0e760b04258817d008619a4472898701f616d42db868b118620dc3378f9b81b21a5c4ef878c9f33199c336855706b60d7404e871b0a8a0ffc1f788ba9f2f1bf43554f958f1a180602b80550c02087a33fc66d0cce10240bd867f0aa60d5c04a80311e3a1cea7c9c17b021a144c79bcf3702793e462ab854d0d2e277c02183d89f1f1bac7a8c6d50d213bae486839113d900ce2b1803293c702847a849df85fe04fa3b5c0a5087509763b5825d13c60e4c4f4483d93be272c1ab8349130e0a9c41e473d8cda199c39e855f1dd51cf633686670e7a22227c6c35b06ae3cfa7b9c5611ee53e2e34686e70d9d19ce33986829f131bf434d4f878aa6151405284969f0b00441bc4f838cda19a433387d30b021f427c0c66b0cce17c47bfc47b08551df62a9854509321df27bec0391e993dee7858712913b0d5c1a482a68efb1ccc336866b0cce22721c0c38106d11dae12e83950ed51c4e33686690cce1c4c3be88e48d6b087c33586690b9e1734401827701b6031c00386b510a23dde1ad835103f61c4c3e04f758cd619a413685ce9edf1fec22083689ed70d6c1a4835106ae3caa7a0c66d0cd2199c4728f0b0e253bae2b287f28fc70e543f149e193de0f0c506473d8ac21f8a019c03312151cd639e85dd0e69229e33486670cd6239c33688e50aae154c1d9888d0abe00c4485489d90fe160447188978bba233a43fc66b0cd2199c47385dd11a5200e33586690b9e03642e647c18cd2199c33688e506b60d440fd877d8b0a2052389c66d0cce1c4a3b5c39113ed15fe336866b0afe199c471873b0fe622242b2803512151cce4f08eeb13991c4e2c086018b0e204a10fc66d0cd2199c45188a90ed61c4c2c188030d6a001c44e80af0e6621fc2d987e70086087c2ae866b0cce229c33488a90cba154c2a2835d0692028405281710f8205e4796877d09ee0bfc09f86970cde1b8c3038601094a175c24c88969e5b19ac33480c50186175278dc66d0cd6155c2a983ab0aed227610f866d0cd622742bc4f1181d217744c4489d8e261dac333866d114619a4454858310061ad4003887f06a20d6c3f3866b0aae15341ae8357113a029c2e78151048601b404e81cd04163d0244ec87f0ed619a41a8866b06ae09e42e747338ed6199c33688a30cd222a42c188030d6a1c4c33588a706ae0d4416082bb056e1ccc41580c1000e02fc448c24304f121fe3b586670cda228c33488a90b06200c35a871310fe3c4444e876b0cce19a4454866b114e154c2a6835706a209fc7bc847710561ccc4488ef38b6e3bca44ec87f0ed6199c33688a30cd222a42c188030d6a1c4c481487f8cd6199c453866911521dac1ab835104f620ac2db887f036626ec33688a30b06063243fc66b0cda15e410f485b86ae0d447968278907b0a34060481b8cee1a1a389c6670cd222a433688a30fce1c4c3358667114e0d741ab85530fce00240838733058212c40be8669115219b445182210b06200c032877d05fe206c4158f010b6e02c44b3481b86a21dac10f855d0cce19ac453865d06ae09fc2d986070dca07640ee86711036216c3598317067d1f9e1ad876b0cce19a4454866d11460d440fd883c8e271c4c02e883c843f1dac3358667114e19b4451835b06a222740fd8f6b0fce158410f8f5500ba21fc48580330e25087e10f876b113a3c2e35a8006843f19ac33388a70cda228c7b587e70ac223b410f82bf06a20d6c3b5889d03f6010c33488a90a8a0d741a48f6f1e1602bc05089a1130a05c43e0815b1e361df403080bd0e261ccc7b9c02f12153c2e3358667114e19b44518f6b0fce15844ed876b136e0d5c1a8896304f23c2a7b7c66b0cce229c33688a31ed61f9c2b080a31ef2258c4c2873301ee242a7b5c76b06b60d5c0ea4f0b84a620aa3b5c6670cd222a433688a3107a07cc3b54f018cd619a42e749038156001a428c55706ba0d6c03a8073006e02723b5c66b0cce229c33688a30aa615341ae835706a21dac2b087e710a222740ca81931056240c0aa877d020e1ccc05885a312c9240e3358667114e19b4451855f10fe15742ab855307660de42388f74913b199c33688a30cd220f445448518cce19ac453866d11461dac2b087e70cd222a42db885110551e962ab835d06b6027a3b5c76b0cd619b42bc86670f4a20ac33488a90cda228c428c193107b160c40148278cda19ac0e185788f4b19ac33482510b9e1e923ebc28f01811e963358667114e19a445485b70ed619b42bc81c3121a006c4e5476b8cce19b445186691152160c40181d91e16)) (q (ReplayFast.packedGroup 6 0x84c0288295042a199c33689bb0fa23dac39d866911ca19ac47185530a9a0d741a885b5118611dc0558007007205443c683f90216043443d88d9048210c40608f11119d0fe64d085fd13550bf64b48966842719ac33382a30be5014614a8053042a199c335866d11c63dac39d82c1096205f4021866911ca02bc05182690426001c01b82fd01fe1a2c346866f0ce21a5c34089df0f1a0154028805710261c6c10f821b080a025217ec66d0cce155c1ae835b06ae075404e87f3005e1c6a14ac215107a199c335866d11c63dac39d82c106ae0d442ae8827052a09fc7d780af000e00e41fc82fd11850fe633486670cda239433588e30cba15342a285b51ed226a4505842509a6137c46c42fd8cd619b441e857705fa0e7c333855706b60d7410a8827052a3ebc0038037013a1c6c1ab835104fe084c05789bb0fa2238c7b5873b058212c40be80430cd2239432e85530a9a0364239878d05fe277c34b866f0d1603ec07588cf070a10c445d88d907fe3e4a17ec6670cda155c1ad835d042a20f441382951f5e001c01b809d0e360d5c1a8827f042602bc4dd87d10cd6238c7b5873b096205f4021866911ca19742a28f9907de22ec28e807b0a7a253436685b50cde3e6c4614295907a209c02986670cd619b47b5873b0cd209b42e682951eba0bf41218fb71eca030217ec21501990a5641e8827042a155c2a9854d08ea02ac7a083d1043d014e336866b00a615e4029821506ae0d4414a827b03e6067214ac83d0cda199c0298557052a154c1d881af05fa26ec3e8866b11c63dac39d82c1096205f433488e50cba0d5c1a485b30556175c2f886030b9a0e14372836d117619c410f851d07f21b3c27a467f8db61a8217ec053052a155c2a983b2852b3dac2bf42138cd2199c33688e509ee13c43c680d91185014e333866d06ae200c7938813107a0d4413d88271efa26ec3e88f6b0e7619a4472866b11c60a5402988c309e216d47ce82131f61014e33486670cda239440982fd015e08547b5873b02fa010c06380d9000e1e34428805309ee04fc1b6871b0d2e222410d86f30cfd0a56333866d102619a4472866b11c6155c2a9854d06ae0d241d98823111216d412e88c307120e1c239829509220aaa401cf7d015e06cc12886670cda26ec3e8866b11c63dac39d82c1096205f433488e50cba0d5c1a485b304ee1ad442d8fa701d2030415585d70c061b8c33788030f1a13dc7c84fa7831e25aa42dc66b0cd2216c2e64f7d8cce19b44dd87d1107a3dac39d835706a209e413e8827032616cc4098823042603040748f5d1ecb1a9444bc6670cd619b447185530a8a262424c88969ebb19ac33484630b99084e33486670cda239417e89bb0fa220f433588e31ed61cec16084b102fa19741ab83490425208e33486670cda239440982fd13761f4441e866b11c63dac39d82c1096205f432e85570aa60d5c1a483b3111209741c38295042706a4411832104260cfc35986710dca180c2eb82aa852b19a4333866d11ca0bf44dd87d1107a19ac4718f6b0e760b04258817d0cba03040d880e9063a0a5438d821b00620cfc07e86b30d571b9c34642958aae0d741ad808101390856333866d1ed61cec1ab8351001600240068f651e0209e4333866b0cda238c7b5873b001600240068f650b660b04258865d06b60d5c7ae81d50aba181c37286710d661b8433d86ab1e0226ec3e8883d034608dc10a80c101d20c7414a4f658cd2199c33688e50cd6238c2a9854d06ae0d447d349bb9efa26ec7d4800700123df4333866d13763ea4003800d00163dac39d866911ca19ac47185530a9a0d5c1a88f651f4d3ea62a2835d0692029c0b84f659e0226ec76e85b30cce19ac33688e31ed61cec16084b10cba15141ae835b06ae0d240018f5d03aa157430386e30dca19bc33886970d66085412781710cce19b47b5873b02fa010c33488e50212045c7b2878c842b20f4333866b0cda238c7b5873b058205f433488e50cba09040d4887b10460bd418b833f042a084c38d805d10253d767b5866d0cd63ea24ddc357069226ec1558f7d0cce19b47b5873b0aae154c2a2835d06ae0d441a4817502e23ecc7ae80071db2002c13c8fb91daa0eac4448f1b04b93bae77589fc9f7319ac33485530a9a3bcc23a85d49ebb199c3368f7d069215141ae81711f6604242eb866b11c63dac39d82c1096205f4021866911ca197408a80a90f1a3bcc27b82ff0b6604f47ae86029f67002405080069377199c33585f313753bce33486670cda239433588e30aa615341ab835104fa11dc77949bb81823df4333866b0cda238c7b5873b0cd223941ab83511376001c005800904f220dc2db8fb28e1f1e3427b80b113be1c3c07d4fb58d660cfa7d9cf011f5b261c48680f712cd26ee333866b0cda238c2a9854506ba0d244dd85dd119e126405481709efb0d7401b8f7c9377199c3368f6b0e76154c2a289bb0152262424c8fb8937715141ae834902e104562a6835d06a204540a8497785de21ea41ecfad0cce19b47b5873b0a8a0d741ab8351069225dc01d80071f6626ec41e8fbb1f6a09f27ddc66d0cd619a433385530a8a0d5c1a48edd054e173406080ed119e10cc3528498907b3ecc336866b0cd2199c41b85cf0cd2199c33688e50cd6238c2db854d06ba0d444b3883d0162029c0a8878c9377) (ReplayFast.packedGroup 6 0x324021854d0be211ec2ff899f021a137c46f46018416022a2ffc5d705f605ec2d9865d0cee04e434b866f0dc618042ae85ff09523e0233bc10d085d04ee01c8fb2819315342ab80c90275101602886690cce160c0228790879719a4333887f080a234a0edcf8108821732099c0a11e0903261e581db06b60d4406480a1026503261e581db0cda19ac2ab85530a9a15141ae835701923b7433b889d01821a943468007015219ec081873309321f9c1ec869d03261aa42bc86670aae0d741ad809f0d8a1a8438a46c58cd6199c2ee80ed0fee1c7401788fa8d5319ac33387348d430144335866711a23dcc3f5469d8cd619a42ea836d07111a360cc8f008cf702a43be4677819219ac33485cf0ce3064c0ec81ac880b03b44c443cb8796077420243ff87fe1e243bb81110eb10ffe1ff87b9021a21d2300c9a50b4626821e5c54506ba0d240b883ca8aff24b44d0813512c513d61b683d883b700fc0ed44578cee1a72029c6690cce20543cd880d00a61ffa0edc1db080b155c2a6813a83b701041ae8f4d03b60f2a1ffc10f02161f321e5c5570a9a0f5410f854d06a20d740a980510cd2199c2c083cb1f061e44085887c87f3168c02840c986b60d440fd40c58082001a028c0510a9a0fe4333866d0aae0d6c1ae8051013e1c6c202854d06a203143c681531eb6055435a890d1262023c4a683ff007a1fcc017873b0192001a202c35100a215341ae86670cda03143c681550cd2239433588e30b6a16dc7d043ff8cce19b42ab835b06ba014404f871b01a60d442a680c50f1a055435a866911ca19ac4718405106e16dc4868931011e25342a6805106a20d74333866d018a1e340a9803d02aa3d6c1ad8132818b014433486670cda239433588e30aae0d741ad835706a20d24062809f1e561c6c39d83ff043e011c47880f7005e245c3f986b5126216dc41b8713080b0d6c1a88f0287ff153402883f98aae0f521e5c99b078e247214ac5530a8a0e1c24b40db8cd619a42a9854d06de11d423980db0b9d04ce003800f03f5031609986670cda01441a8835b018a07ec40981eb12d5085601f800682770f54069c713043d0316062866f0d2e19a4333866d11ca13dc0bd80510cd6238c2ab835d06b6027c38d8215118604ec2d985b7106e0fe44ef80451026064c14a88890afe034c1e542958cce19b4062866f042a0a5446143f98cda199c10a88c30aae0d6c1ae8051013e1c6c34b85530a9a0d5c05783f9020e11e41ff873a827719b433380c50cde085446186f10d2e19a447282ff09ee197431b813b052a0fe21ffc36d043e011c38988f1032600bc3f943f98cce19b41ae83570aa602bc083873b016220dc2ab835b00a2027c38d88890afe0fe40c98045102504ee333866d0aae0d6c1ae8051013e1c6c33488e505fe13dc0bd854d0a8a277c09d804702121f9c1ec836d11120f2c238846509c2285c26a88d88797199c336855706b60d74028809f0e36154c1ab810711ee00c439d42158cce19b42ab835b06ba014404f871b0d8a1a5c33488e509ee05ec33588e30a9a16d425483cb13be115c023836104290f2e33686670aa60d741ab80af01660f2a1fcc6670cda155c1ad835d00a2027c38d866911ca0bfc27b817b0aa60d5c09f88f1015e00c41e5c1070e750a56333866d0aae0d6c1ae8051013e1c6c062866f0d861a5c33488e505fe13dc0bd854d0a8a0a541b0836d043e011c202813d0796042449a84e31f3d0a56333866d0aae0d6c1ae8051013e1c6c2a68919008e08561ec87e6818b19a4333866d11ca05ec028866b11c619742ab85530a9a0d741ad868b0dc6031441b8f6b0e7612c416080fd01f602bc059809f11861c6c01780310fe622241fc819310260a541d9821508f10a561b6829487f319741ad835706a209fc0ea82158b66157430340c58cce19ac33688e30d1603147b5873a82cf155c2a983b300220db4072413380a22462062c2bb02f612c405880fa80a319a4333866d11ca19ac47180431ed61cec0be84b10582014441b80c50e1e031410a86670cda26ec3e88f6b0e7605f42a6835d06a20fe40a8810900723d2c099800710f61bbc08e83190cf6236434d851302cd0fe606286690cce19b4472866b11c6014441b85b7042a0fe40038f2d130d04ce33486670cda239433588e300a220dc2db82f9042a197401c8f4b000e21ec08e88d909da188431b40c58cd2199c33688e50cd6238c02888370b6e08544dd87d11ed61cec16084b1008619741ab834901d2030409982ab0bae180c371866f0d2e096c3c680c50072050400380a90b9e3bca12dc17d09ee02c44ef40c58cce19ac33688e31ed61cec16084b10cba19a44728051106e16dc4dd87d101d203041ab834902660aac2eb86030dc619bc37886a905f208542a6835d06a20544057825b07f2001c79680c51352230c278863705b625da1fcc6690cce19b430088e4826719b43338f6b0e7626ec3e880eb119e19a44728051106e085441e85530a8a084c24c80ab000e00dc01c81331f290a562c3821e826704cc05880dd12b2056449b4053821a3d8a028c6670cda014410a8f6b0e76014c41e8213052a3b7406680ab04863edc44b80c0852b014c10a86670cda26ec3e88f6b0e760a541fc800704863ec44c343f98cce19b44dd87d1006e00e44a689a902b2261a14ac83d00a6))) (q (q (ReplayFast.packedGroup 6 0x19ac4738051111a157c42489491216023c496406780aa019c008800f0aae19a4333854d07b21f04454406780aa199c334855706b60d7404e871f0aa615341ab8351020e055439f879100ce004c3598057922e23dc047893680ab19a4333835d0a8a0d2402a81750fa5015602b80af0cd2199c02a8791008601442ab835b06ba027438f840b044215342a283ef117e04e4084810d09c6237a02bc6690cce01543c880430aae0d6c1ae809d0e3e19ac47380510aa60d5c083873f00ae019c1b0811d111a0c5c01787f90d6a143a18bc6670cd2155c1ad835d013a1c7c02a879100ce154c028866b11ce010c1ab81070e7e0d8408e888d0762015c33688f70d6a15e208ec4b1081608840bf855f006202541cc86870d761b02033c6670cd20d741ab8553020e1cfc02985570a9a0eac23c888d118a00c405988f680af014c33486670aae154c006800b0756100c775888c80ab19a4333805700aa001c03380650cf5015e334866700ae22342ab835b06ba027438f8545069204740a0831702e61f4a08ec0530cd2199c1ae85530a9a15141ab8351020e054439f80a9023a00c423b849711be2424462842711a50c5e7c380a5014602f6350866e80af19a433385570aa60eac00686ef00aa001c05e83170e7d0156333866900a2015402b833910290c5e33386690aae0d6c1ae809d0e3e010c0288221081619ac47384b10aa60eac00686e305823e9401787f906921514377814102e61f4c7c380a501460c5c33785f703520fbc03e46ef8aa6155c1d5800d0dc6143e49b895d0a1e2592371c0530cd2199c1ae85530a9a0d5c1a880af020e054439f8039000e02a4053812d04fa1b1646280b510711ad605780530cd2199c1ab83510f2202cc05888c510720db413f819300e9101602186690cce19ac47380530d861e442028047102a22a40c9836d10721ad446285b912cd1b0e1ae854d06a23d6c06281528d6b038c7ad80e68d67014c334866706ba15341ab8351015e055413f869b8f2202c441c468592c609fc12c88388a1f19a433385570a8a0f9c1fa88be822b014c33486670aa615341b084510229036e2ab854506b60d2406d440380a619a4333866b11ce154c2a6835706a209fc23c83fd907216e446243b5927a19a433380071e1620540f5803b12290c5e335866706ae0d2405280a31f0e0a9c2fb866e822b11e446240db87ea084403ec6690cce22fc02888250b2a19a433388bf104a01f44a540c98daa1a12048c22108160242029c3b50aae154c201805307560dbc3fd405388060ed433486670cd6239c2d9835d06ae014c2a981070e7e0b0408a855d0cba12c430386e50dce1acc367817d00a20d6c1a880c91ece002c7808279039a084c2e680db07fa0f2c4298241035221f44128217062e0cfc17982f10f22019440a43fd80a219a4333865d070a10c445f88df07fa143c29e84ef09d61e4403388a888070ed433486670cd6239c2d9835d06ae014c2a981070e7e0b0408a855d0cba12c430386e50dce1b3c0be80510a9a0d4434d80c9073e100c1c288bf07fa173423a84310866237c003850f007214f40a884ef0f21100e08a869b076a0e7c06486670cd20d741ab80530aa6041c39f866b0a9a151420185cd08ea02ac003843f0d5300e4271469b876a19a4333866b06ba0d5c0298553020e1cfc2ab854507563d7424b869b1dba173c2e6836d11521a841e5885304863dea350c66b0cce17c234dc5530a8a125c341c66b0cce100e2f880bf8cd2199c1ab8349017d0ed633581150cda15da08ac0530cd2199c33588e700a20d742a98357020e1cfc34d86690cce19ac473835d06ae014c2a981070e7e12c416083510a9a1a0c0aa804302a200e42d980510cba155c1d983b11eaa0d847ae8007022a047405387d311be19bc2eb86030b9a17c4371836d070a1bcc45488bf0d86100c27583b48d3b3dcc3fc46838cce19a4029866b11ce01441ae85570aa60d5c341810707661cfc34dc88d0abe1a6a34cc19304f119ee33d88148d1b0d742a983570d191a0e333866900a61a0c44680510cd2199c33588e70abe258c1ae855306ae041c48586978d321cfa341c6670cd21a0c41c80530cd6239c028835d0aae154c1ab810707621cfc064800d0d2e21447c687f90ac21a6e4b1890b0d3303dc4c246978cd619a41b685cc8d1b041c39f46838cd619a433ec2510b9d02fe15580be8cf719a4333805106731614454425d92c627a42248a1280b3284c4c2847f11a5014e02c80530cd2199c2ab855306720ec4446825d0a3b11c400883768673016402986690cd63c6c23885cc817f0f2c429405980b21ad42ab854d0ff611c41ec4069817e033c00340598cce19a435a80690f2201640048fb30cf504e60bf807b0a3a024433e86830dfa1b6c34d869902d20ce409c467b800e3dd433486670cd60d742a685450692029426f817111be1f4c086866f03b6267a33bc0510cd2199c2ab855306b60d5c0ea83b10ff200ce019888c80a7032401d80528bff15840ea87f880a7032409d80090cce15342a2835d06a20d240038f2d014a028c0b885ff0ec20bbc27080528bff0d242a2835d02e2014433486670b061e443e985ff0cdf19a4333866b11ce154c2a283570692126415588d30182177407889888bff19a433383490a8a0d740b880510b061f4c33588e7015e) (ReplayFast.packedGroup 6 0x19a4333807912c601660528f8700b101e60298a1f0cd2199c2a9854d06ae0d440578477015601e2046c0570cd2199c33588e700a2155c2a980698abe0ec4446405786c200cc33486670cd6239c028865d06ba15342a2835106f601a444684070abe12b41cb88ed0d7a1afc37386db0d9e1b1c02b808d1db2001c496803d1342054c50387910afe04dc09a853d099e237c26f842508ca114c462408d80ae023403480530aa6153405580a308ee0dda02bc01300ad023602886690cce19ac4738069111a157c02985530a9a0c5c067801306ee001c04681330e5d023602886690cce19ac473888d0abe0d441a482ef1342276c334866710fa0b6c5124069806619a4333866b11ce014402b801300d215843fc80bf042a014c334866706ba154c2a6835706a2001406381330152040c046827d08ee1b1439f40c7800a0d5c1ad81d300660dec334866706ba154c2a28349018e02bc0b881050fa61cfc0bc813901a30e1430040c780a619a4333835d0aa615341ab8351020e02340a8827d0d361cfa05fc6670cd219ac473805100d215843fc805306ba154c2a68351017e02ac05380a31ef211dc04681510e7e23140598790817f0d5c33386690cd6239c02880690ac21fe4019805700260d742a9854d06a23b64003803d02a61e4405f8107011a1cfc05980b1118a03d441c40bf86ae09a477840698066015c00986690cce0d742ab854d06b60d4403487f9018e034405182691db2001c04f892d007a1c7c0a9879102ce02fa068c357018e02bc47686690cce0d742a985450692033c0998171130a05cc33486670fa600cc1bd8357069203a409c8853070a3cec04540cf807e00ca063c90b0cd2199c1ae855306ae258c083869680f309f44ed8257107101a602b80130066014c33486670cd6239c028835d0aae15341ad835706a206cc0cf819d00d21cfc7b9871f013e018c76c8379018e3eac096406980660d742a98357020e00fc0344057806619a4333866b11ce01441ad835703aa1fe42b082fd062e015600880a3042900ce33486670cd6239c028835b06ae0154019807900ae01f42ff894880fb19b43358ef680af19a4333835d0aae0d6c02b805300f225340198403022a029403e83b5088200cc03c894100a6253420186690cce034447a873f00620da203ec05300f225340198403022a029402a86690cce19ac473835d0a8a0d6c1ab8349118a16e441c843b02ea24ec3e981df019e23d439f8031005e03a444687f910a60e140e681a900f9077e08a805300f225340198403014a0ed208ac0791282014c4a686690cce154c2a68115128d01e61ae855306ae041403c407b8012033203cc6690cce1cfc33386690aae0d6c1ae805503be027438f854506ae0d240ba87d300f201ec41288bf070a234c35080eb079623ec429802f055e06a43fc433980a619a4333835d0aa615341ab835104fe041c201847910721cfc4b380b511890c5e0298a1f136e19a4333835706a209ec4ed82551071077e0ef80510cd2199c33588e7111a157c424890a85fb014c50f89b70cd2199c1ab83510d09077e3348667111a0d742ab855306b60d5c04e871f006205ce082873e81eb0db47c680d2806703d433386690aae0d6c1ae809d0e3e05fc019800f015e01541bd85530a8a0d5c1a4810502ea1cfc3e98031005e22343fc8139070a22fc03e807b127603a44298f3b014609a400381df124904e633486670cd6239c25882c100a60d5c1a488d301d614644c380fb0d121bf436484850bae17f443f898510a6209c15740f58cd2199c33588e706ba154c1ab81050e7e12c416080f4823b2404029890d0cd2199c2a9854d121204562398447118903d602886670cd2155c1ad835d013a1c7c20582210066003c057866b11ce03d47d281150aba157c2b088a7111a10143fc41158cce19a42ab835b06ba027438f8033001e01544858849073e036e02186690cce155c2a686c307b21e4405fc0471151019e15f81bc806719a4333835d0aae0d6c0198057813a1c7a019c05500a619a4333866b11ce0d742a9854d0a8a0d5c1a881070e7e00cc021800b00ae223403388f712ce00bc3fc808d073e11e44ad88c5088e16e44b0883904fa02ac00386a90879023602989670cd2199c33588e70aa615341ad835706a20bf40e9821304fa20e42dc88c51daa11da033c6690cce010c02b888d06ba0d5c2a981070e7e023402a80530cd6239c028854d0dc61e4405988c508f20e7c35a869c80af199c334835d06ae154c083873f00a619ac473805100620474486811511ed00ce333866906ba0d5c2a981070e7e062402980510a9a0d440aa80570f2202cc05888c5107211e40338045008e2054454819306da1fe47b3803280cf0d8433486670cd6239c0288357069223c408e802f111a1fe41b6891f01a50156334866706ba155c2a9835b06ae027438f805500ce041c39f805701b61aca033c66d0cce19a42ab835b06ba027438f81390cee19ac18b85790aa615141ab83f500fa06a40338f87014604142fb80bf0e7d019e1ad83490cce19a42ab835d013a1c7c2a283f5117e019c003804102e61f4c03d83b4862f199c334855706b60d7404e871f0cee19b43358357039a15e209cc6670cd2155c1ad835d013a1c7c2a980db82720ec441380da8273015433386690aae0d6c1ae809d0e3e)) (q (ReplayFast.packedGroup 6 0x19a433388b110ba187c45946b38cd6199c2ab8553138e27344e0864307be014445e85fd0abe272c4408f5d0751138676589c90d661a9c27046b383be02ac76589c90aae154c2a6854507da2824350849d087e131c27180410d523c1c4a546a986ba155c1ad820b0112078c003805d013d1a8605585530a9a151417684e3093a10fa0efcecb0aae154c2a68545092a1a840ef43998c860e62353c35706920aac34e46a187da137433d810787de041a1ccc023129d041e2ab854507da14642ed810707be2514506820b0c860e6233dc54d0a8a13742a984950cf627041ef851889c3008c4a541df8a9a151426e8553092a19b43348a1509c228240ef84d103ba231c464858310091a7610581b08d370144336866910c2187c45c4697807e022a346c35706920bb4053868c8d0f27e44ff89f714021a1c32180508d230bb4346c2af049d177e33586670bbe3b7c06045df8bb2177c42246878b4627e2341c5fd0bc917de336866b0cd2199c42e88ad116622bc45887e90ac2187c5124405880a22ca270c5f71451085e10b84e1145919be500866f146519ee34189cc880f19ac20343e7937e0f9c4e445db8cf6176c4fc4407880e1a163f7855f0fc1138633486670a9a151445988b10a32187c27082ed10b91a0e4df847d138919ee1f283e713e519de31689fc8cdf11f450d45ff8a8a155c03b83f5145a27e450485f707c214622fbc9f908fa28522edc3e1141116a602e81fa8b3f167c7b8899e8b3f1354268899a8b2f15342a284e3015213722cac66d0cd2014446b861f10dd15fe336866900a2187445c45198cd2199c45888b30c3a22aa0efc6690cce077c0b3886d0c3a21aa287c4d31155133e3218628892f135c1de41df8cd2199c0ef886688a70b5c11f442789aa10ba203c66d0cd6220c46a85650fd90ed601483b488070d241ab82a90cd228b44e48a2913ba2854147847d0182212c30e842e87fb0d241ab82a913f228044ff89bf075e274a1f7c3ef080627fa1f7c3fd07dd085e3368667042e2072202c8410bb622ba201c9f5090225f21fec47d0906260a1d6c3ad12e61ccc14889bc82e719b4335866902e50fbe50c847f13110ce6335866700a21cf419c856311150f2e01489cc876b009c4b943af8c861f5a1d6c733051e25d21ccca0d13e6199c2a98545130212742418820872f00a44e443398cd6199c39e87f686430a3411f43178c86167a188c48313090bf62a28553093a19b43338a2d146628047ac898d0906085e4598593115908065178a191eba27ba0efc8c90c3e232a0b9c8e10fe2159444341678c46188401941558cd2087c42c861d10ad04e61e18996826f00a44e7412d871e0d9a08ec7fd0c3e202a08ac3c71269041e2cb859500a103d626b8643116d03ae26b83ba81cf226c44c8583100103860bd80b3057a03fa06bc0d7061a02fa06dc3ad0aa20eba069c3110c79034620b84fb0ab5033e33285a8818f19a416785c70c2d02fe0c18154817b02ac21f408d81ce000c07040698a7e150c1ea4059896a14a4208855a80af003c0cf4053814a119c21e4035858212c429e8f8b01f500ce333866906ba0d5c2a981050e7e155c1ad8035013e1c7c02b88a70cd619b42bc86670cd2155c1ad835d006a027c38f805706ae154c082873f114e00cc33588e70cba12c4160855d00d21b9c37286050bae181c01f8545069202344138053055e001c4298f5b07961e4424c80a500b102362ab835b06ba027c01f854506ae0d441a481cd041606c404282ab02e20bb403cc1fb03c5014e02986690cce19ac47381971dda0ff2034c6670cd2155c1ad835d006a027c38f805700a2102c110817f006601dc2a686810126024401787f907b222a40698f77032a036a01ac033007e015c33486670cd6239c32e835d0aae154c2a28357069201a403c80af1f66001c05180a5020a05c408e873f0fa605f416084b10cde175c01a888d07560ecc2ae86050dd61b5434880fb01d203ac42988d301a20a9a01ac6690cce19ac47384b1058205f4019807700a219741ab83490abe00d430287f90dc21bac37e86d50d4e1a4407d80e910a63cec15388250346085c190820080f319a43338069006600dc03c879100b2001a03cc05306ae0d4433386690aa6015c2a68479118a19ac47380790b7220e413e835d00d200cc01b8f6080f3199c334835d06ae154c083873f00a63eb2034c0570016002419c405980ae014c33486670aa6153423c88c500d202cc34640578066016401f805680b3014c33486670cd6239c1ae85570aa615341ad835706a20034009801102aa027c13f81070f221c7c41c873f0162259c47b85b9006223141b7888c80af001c02b807d0cd2199c1ae85450692016405180a501423e1c0b880bd0fa5016602c806980a619a4333866b11ce0d742a9835706a2259c083873f00d223142dc883904fa090c7d4885312aa03a43e940598cd2199c1ae85530a9a0d5c1a880af00b2041c39f8069118a02cc3c886e302a901a602985530a9a11dc05584330d05016642480578cd2199c33588e700a2155c2a9805700d2033c02b86690cce27dc03c89630022016400340798cce19a403c88c50cd6239c0298a1f0b7220e4067835706a202bc22582fd04fa284c009890280f3033c02b808d00f202fc17e8013000d02fe02b808d00f2033c77e407993ee) (ReplayFast.packedGroup 6 0x1c761cf83888e3737040138ccc8e2b11042154713877e11041bc470f87860ee237ec57b0aee0b4c379c4b7075d1bc60a180148ddf11041bb46e785ae0a0412746e58766150c24c46e383660672370c281036606ba36dc5fd0b811b5e00c8b1a8dab0b1415546d187861b3e26983ba8d9b09c478f46cb84ae08ea364c41b01391b1e13981a08d8b06fc0d646c3879e0de2026c3c7011e0132360c2510ba11afe32783868d7b0f0c224836a8d7706ec0c646b9850206c230bc6170d6f0ef432ac47b0ca91ad62698f09070d1ace0d981ac8d5f0e1c354c38d06cd1a9e225842a8d4307f40d8469f871a1a6e1ed83868d231124215468d84aa08ea343c017153119ee01c800d000d19e633a87008cef009c66f466f9c2a196e0138ce08cb318ac2d085888caf004c1bc465587b60e2a328c3c306d5193e1ed83b88c9b029c126463f8026068231ec29119d118ee01c80a1028204ba31bc3c70771186e1e183668c3309440c8461789a610ba30ac4711f0900d60be80348c0f05ec78c40e189560382302c17b13bd180e1658f248bff19ac49045f78cc6181a2edc6630c0904f60bd813c827f05ec09f45af8cbe193a2d6c65f0ca116ae32f864c82ff198c301409582fe025207fc17d01fd03ee0be80fa81fb05f407e457f8cc218da015c6fd005514f636b853c8a331b4429e450f8d9a14f219fc6cb0a7905ae35b833e805719e4015416982f205a2049c17f0125035e0bc816a80cb019406b44e18cd63cba069c66901a512560098376880b003c786409182fe0242201c00b1e250ff61658f2687ef003c790409f830e027a04dc187013502760c3809c82a3060c0a8414f8306053a0a6c1830299054e0c1815282eb06040ba4171830205c21fac66d0b5d0fc633685ac87df19b42d54101830a0402081c18502050f9e334863e879719ac30d43b58cd618621d7c66b0c2d0eb633586148733199c32d43978cce19621aec6670cad0bf63338654855319a431e42178cd218ea0ffc30d1e69077e373869e820f0cfc29e8f3d0d710416357833e81eb0cfc35d86b881e313441de40ed87ee150c1f840c181e2280408380c103be19ac33385f30cda19a42ab854506ae0d441f680f5104e084c4d989d30af23c6c77281a913fa09ec07682550c5a250c2ed882c81eb03c406081071da626fa078c66b0182199c08385f303be19b42ab854507da0ed42bc8f1b035217dc076c35d0aae15141ad8349007e18040448171013e02a476c40c1820e077c06089f9140227fc32180331e363d7433b40c181ea0d5c1a482ab0a8a155c0ff83f506ba154c1a4849d02ea085c35e8399146628344c486a907f20d742a98357018203b407881050e51085e2a2855707ea28a44a585db073103d60ef80f5104e041c2a9854506ae0d440558f1b0d423d74126827f08ca12743b541ff81ea0d5c1a4869d0556077c01f81070cda19ac2a985450156001c24e843b0aee0dbc78d40f58cce155c2a2835b069203d44fc8a0113fe26fc1fe864305520fb44a182110bb607fc40f40f58a8a03d42ab83ed0aa6085a07ac1070a9a15141ab8349015603d434884e281eb0aa42ab854507da199c3468029139a273c4e489c1132224fc1f380f48553041c055866b03be19b42bc854d0a8a0d6c1ab803f0552138c176824d000e065c0e642a9807e19ac0ef866d0aee041c2ab8553087a001c1b783aa818319a406088470c3a210a10bc49d072e0d241ab82a907960eb41cc80c107be190c5084137847e2762083c217020e28044fc89ff0c86154c2a2849513ea199c2a689f309ba13441f788ca820f19ac33385530a8a3b3c17e8107026d0bf62a2866b0cce154c767803f0aae15141f681df06ae0d2409b820b0d3a180478d80890f4a3b647d482aa826f154c2a284950a9a13742ab83ed026e15142ab83ed0d1a0e5c27082fc820f10141d7854d0a8a13742a98495020d0ebe2a6854509ba154c24a8a290bfe252a09bc403026e0d241ab82a90cf6143c1ef8a0d075e2752287c5530a8a12541f7851889c300a433d41df89c2077c76589bf0cd6199c2ab854514021a1c1f682130be6274c140866f1286143c4f944e183be19ac33385530a8a3b3c34341df9d96155c2a281df09c20fb42bf8ef50bee19be1ae85570a8a0d6c1ab8349007e082c30081ad011205c4054800703aa002c04f457f8cda15342a282131392271c4e789c10b460f7c34d857f05da138c45a4601807e18022fbc027004624ea2efc2db047d143e2ed823f02ce0ef2270c1df042f19ac33385530a8a3b3a0efc1df1d96273c10b86a7080b008c4a842fd8aae15141f68a111eb2143a10bcecb03be273c2ab854507da154c5198a11042e3d6405586a1049e12744c682fd090620740d485f6842f077c51984051d96273c2ab854507da154c24a84e10d7a19bc10b850f073206a417685f68a1f15142a684df0aa612545088a1b0cde143c4d744e18aa6151424a855707da082c508866f1eb2085a202c1df14590fe626383bc8733177c335866708090c4632183f883bf0c4476581df09c2155c2a283ed0d661a9c35e8399004625221ccc3990cd6199c2ab855300a222f42af83b111011aa6333839911650c4676581df09c2155c2a283ed0d66154c2a680ab0d42127421f84e300821aa435e869b0d6a168c1888a208d7b176c1ef89448d6b)))) (q (q (q (ReplayFast.packedGroup 6 0x19b42ab854d07a22264028866b0cce11044a485f1112617641b589ee823f0484099811f08820d847ae813908f610a41dd8a0482730144336866b0cce231c2ec85f1085a0802099c54d0a8a13747ae811e8243155c2a6837706e600341ea411f8776282a065c66d0cd6155c2a6854511aa227c2cb84e307aa19ec1e8404b8092158c028861f0cda19ac2c3804b10ee0774407404b8092161c2b180510c3a19b42a6854500960424271859503ba201a025c55d071a158c1df80490b0e159408f862d00a219ac334804b0a3604841e180cb0cfa282a090c051123e2792065c55d071a158c1df80490b0e159408f8051009619144f081210c5a19ac33485530a9a0f0c1e4891d1416249c0c88ed5007226d42e6813308e9012e2ae838d0ac60efc02485870aca047c0908139095a1004317865d0a1e012c78b80ca827323a41e188ea824304e44cd411f8cda0dd43ef81650fa9032e1c6856300a2012430e862f0c621594065862d0aba19ac334811f0786247450585cd12920e2208fc0510cda19ac334866713ca27b41e385cd027a25242f887810bb22782065c3bf0aba19b4203878302ca04f41e483c713c9012e024862f095a197420086750aca161c1df862d0ac6014430e838d0aba19b42a9854d0a8a012c06584dd080e05944f085d90932231a065c0490b0e158c028861d0cda153405480cb023e0484403843d00ca001a065c565077e0124316856300a2187430f838d0aba19b433586690fb216540b289e10bb221a44a485cd10ca0d8c4f6404b8dd615342a285d702fe0b0415b82bb00961fd426e404b8cda0d5c1a884070b2a201c39b884d105e032c12086988093158c028838d0aba19b433586690cce19742a6854502e62384256804909ba235c0b385110b3e21e408485890b160efc20084eb02ca2024025878b022e1f3c14a85f0809705ec17d804b1e6d0a5632e85570a8a05e4191833f1f1205a403b83f30529202633686690a8a014433588e10aa627842ec84991199115e22b853c8093158c38c855d071a05cc3fa80488e3319b43348351069202a4055859705de235c0b3887880930304334866d00a2155c2a6854506b60d5c0ea838707e600fc003800b032a0f54497809f0e32204402488a08feb3b5406045638fea0e342af85630b46160c2c080c1101228a41c383db076e187444e8388901303042a685451daa13740608ed50cd6199c50a84d1101223740ee89428bc3190c2f045638fea157c1c6855d0cd619a42ab854d0a8a158c41a85a30b0a22941e889291242137446d894b89a22852490c4410aae1534334866b114a0f447ae85bd144d20d62ae85a30b1e0efc1e189eb02cb05941ba47f58b4628220b2c35b06ae05922b1c38d0cd619a40b985630abe1fd2419c259031d20c633586690cce20c44198921106925262a68545086213724a3c28104a2092a4a2c0030a9a0d441a48f4b05de028c0a849438cd619a446d861f10e125060f2818c92670aac0d7492f925e190c499493f888e10aa49ec44706d2207c214493b878a0ee20ccc0030332093249bcf6d0a1d016e01e812700b60212489c019122524d640f856c925b260401289c092571344217492986b60d5c24a81d4924b28643218a1a9243187c77c491f8c3a0ef248eca0713e60e3c4f2491985920ed248ac01306e924361d18389096e15da485c1c7035d242611483f49203168c2c648fb8036009454848f7815210f2113c227013d23d600d8aee91e3006c42e46b983fa1ae2476c1c3109606bc0cf82c311cf0cb415548e5871a0e22471cce711bf006456948d98146318a469cd5f003a2a92468c6771c09233e00c8ae6919315fc7b686b0918b120421548c38786200a45fc281035d22f60e181ae9177007457448b995d2006467e48b783ca068412883bf0b0e0de422085c28dc7079437148b582e2022a459c01b160122c6183822306bd22be4248b12915b006c455c025152d229e1c384b50931227623d85e0912f24ac494835e911b267c4ce835e911717f42b641a7851e069a444c5fd0b7d22062238c6890ff0f1c1e18b5690fb08bc1fa487b804e33aa43ac7c1033d21b601487e890d7006c57e486187c20ee242ec0251525216e012802900362a4a429c3f510a3104c1c3484b838606b22d6cf330b5921261ca861a908f0b2c0e948458032299a421c26b0495185e26986169083357c0508c5e907b2b3c416c01919c520960058ed09047114432848218856207e1c6847b07112076055824e8d370e7c34d48158fce3382409c4410ca101d600c8cd080e301d40008070901b0b241d7480581560932158cde5003a2b12156c2b106860ab2401c3bb098e10f43ffc44106d51fe6148823e8fef0e7c1ba47f387861f323f8c0a508c210f23f7c46306f11fae1c686be8fd3007456947d18fa210f23f3c01915991f8600683748faf118c3e9c43b0fa3000c1bc47cd8e1e0f6c35747c184a208ea3dcc3df0771106620c83f48f4b334c00c8ac08f230e7c38e838707b61e441dc479b88260fd23c8c47b077e1c541b9478d804e007454547898aa212623bec62b0b151dde2d1856a8ec307140d6475985ae18ea39fc01717411cf626983bc8e770a44346402b80560cfa39ac379088210b2327c64f07151cce1cd83868e5f0e7c1c34729836a063238fc027003a2a321c1c3df0705) (ReplayFast.packedGroup 6 0x7cc0058121059606822adc50102f1155e0ce8307033d0f5e20783f287a70f5c2a583d28aa707c4201800b061206822a6c5f30bf212dc1e545458a5e0e6229dc39106cd146e22085d089d712d406844cb87ca0ef223ac2c50819115e197852d02e910a61948174881b08ac1818172880311441b443c1838615f21b2c18703020d7e105808486b711cc202847486af10741f74351845a16a21a4c26b04910ce62f6880c862312dc1da42bf8a6e14e429d861f0636232215dc2d30bfd0a5615d85b702fd09ee18782a884bb08d404f421f80e601b4116809c8427118407280df059a3c72100c1c7053a06ba019c0331161034601980d080b300cc02c41db8066180a0bcc0330ab505ce019835e82d30c2413e80a702a1059e25687ca82ab04343ba413f8ad61b8c2c640c18366067a019c0330182263209cc44b085904de28f83231e8d04ce00c8a6882071dec3de810b10ad039e3a08799021e1e5a060c033122501f60508efc80a313dc09f404989a20592019c0490aae1534060803300fa0f44336866b06b60d5c2bc81730a8a04cc3218103039a039c4f084011daa13742b184d103e60142073c1030092155c2a680c1006601f41e881330c86151409b80e709ba3b54487801b139904de08180490aae1534060803300fa0f4409986490c8e19b4335857702e619a432e835b0692132c26b861d114222942c985a50b222064447821101060e1403b87bf112a05e40b484a508ad040e02485570a9a0304019807d07a204cc321866d0cd615dc1c68173104e040c30d89b0826704cc10f40518cda19a40288801101616044034103820600cc41380490aae1534060807d07a205cc1ab8351026e039c1e189e11daa084c2b189d102ce27b413d82551061039e336821f01ce055444c81d70b26205a081c0c1006601f4336866b0aee0e340b984d102063b5430d89e682070304019807d0cda19ac2bb838d020504de2a680c1006601f4336866b0aee0e342a284dd1daa040e4f0836713dd01460f2866d0cd23b3407340498066030403e89eb006605cc336866b0aee0e3430d40338182014476a8103009210940b9866b0cd200cc09b8201145e0f0c14a85cc826f040c188803300a2040c02481730cd619a45138f5d0b9a27ac22083c306c9012e009819c806718b401980c100a23b54081804902e619b4334855706b6012c2d186430e32221c09c81e50b120efc1e389e1125e3b6404e803b1eaa01ba025c0c100a2040c02484250a9a151402585fd0ada22242de81b304a2110409b89dd015610a4126413784a2095c12a896500ae26e2081c0c100a23b545108137143e18b40818032826f03040288ed5144205cc2ab854d1eba0f444f483c3043e040e3218a1c80a3161c0288a13020605cc26880c102ca10b409b83bf078611047c289e8826f284c060817302ca10b41df844106f20972081c0c11eaa0034004838913d2258c23d869080a304dc028810282cb146c1db41378092161c2a6854509ba05cc2ab835b06ae003400584eb06720f440ea84d10c3a158c0b24103820604dc50a41678cd619a40ed413782e603042168441085e11ec1c583db076e0efc1e1837913d5040e4a5817280a301242c381730cda19a42a98357026e13440b3859f0b4604ec02889610c3a21e444382ed1eaa27647a581030f1608f40588738826f01242c3854d0a8a137427582bf0076168c00380510b2a249416b86a50502091409b42bf8092161c2a6854509ba13ac0b980c10cda19ac334865d0b4601442ca88d511ae190c32386490c6218b4317842d007612a4003856b128a0afc217878302fe11ec0bd86eb0dda0e2c33a80f507b60f0410e840c8b0f05cc2c385970aae15341ea8173077610041e3842d08821fec7c289310896245a2cbc35b06ae0d441a48eef112d161e2ab854d07aa05cc336866906b60d5c1a8834909a2284c44b83c7043e187445085a31429158e1e189e68a370f6c77d838a89d719b4335835b06ae3d540058885110607542b0868482e703040b989e51412146c5038049125a241427589d50eee06cc0dd81af136a0a04009887489d724142b18a0b02e627947ae851b140e012449682131dba28344da81bb09d615b22b1c17313ca282428d8a070b46012449687770ace06cc0dd85fd035e26d450682810026084c0cf87c113a905ce0b98a0b0a36281c0248f6e82e70d84504851b140e168c02485b306d21ddc2b385b5036605ca28dc07d13ca24b441389b50cda19ac2bb838d0af206cc334818d031e0d9c1b482510b0a161c22085d511c216e450544eb940a19ac33485fd14161734220842b09022602256c87302161e1a098c041014e04c2214c2ed09c610f2203c0a51e290ce61ad83571eaa075419c41558cd2087c44d861f02a9039e336866901cd10061ad835706a20d241e383c312450ea60f5818c85f7134c2164173940e282c4f2866d0cd619a42ab85530a9a23840b985fd0752283476a8a0508e6111c460429588820d920b2c66d0cd619a445087e50ac2229209cca210b46162a099c0510b0200ca08ac481085d012e5148ed514290126060838d0092012c35f8a10809728441df804b0fc20452090c1f30016067208fc2810d39032e14885e4809728441e189f080930e3433586690ac60144024861d0c5a012c065811f02420eec2e68a0a8243)) (q (ReplayFast.packedGroup 6 0x5fc3e386650816040c18a87a30b6e1f242b080451f4a025405780b10d021e7c79c81df0bee019c2d9818904fd011615e821d005e06040c1834f06b2010c022813501ce03fc0fd868f031219fc0334103857a0874017816b0206032418c410581f20af40c3818102161c3410e802f05e605dc2ac83590cbe0c6c081816b026a032404a840b0435031e0c080e90216061c38680f9012605dc0c1834f0a9e0a54082833b056a0b0415c87a30f921e7c06b87c7081616dc1ff80c70bae17b43e285170b5e1c0433a811d0b97171c1f340c78302060c08585b707fe061c386840b05e615541aa8177018e0ed4406811d0f9615742d98a310afe1bd437b86d90cea192c35245b78a8e0d1c2f58396820b06040c1810506360ffc2d6c547068e0e622d5c34f0a9e0aa2082c0e90216061c0c0870d0ab20d64082822104370fd43e3410581d2042c14a818703021c3417980f9012615540bb80f51f6a05ac37c86ab019213c43dd821b0f3e04143e482bb0b66171c08e82dd8afe1f2a082c0e90216060410d879f01f2061c3868177052a0bcc7da86ab02d6032427887bb0abe1f1c08286ad01ea1be41a7854f05ba0f9c2e583fd0f85086e0bb80e902160a541798fb50d5603e4058821b01fd0ff6059802d01fd0b7607482f30216024c0c08183023a1f2c2bf85b70b0616cc3cf80e707fa08dc16e455f8ab20d642b98f4489e300c420484a981fe0c6609a8094852b060433286630f8e035c3e4421b81d2060408580f9030e00b43864103805e08743bd80fe81d3153c1a7818301d20aa43c340e98302060c3a8831901f20bd40748785058212c43308183030e1c240c087510126151c0bb855906b20d1c081839707fe147c10d855d1e8a1e0c11085a30b59086e0c081830ea2147c33081870e1205dc0bf87830442102c07a81070dda18cc2fb417f8ab20d641fa41038cc2060c0c3870902ee15642eb81030aba176c37680f5043608843af887d0f05040e2eb80930cc2060c0c387090aaa06040bb85590a9e0d647a28a230f06168c110855f0ac216042c180f50ef21d74081875f0e061bb42d5817f09520a541ff85b30efe1d941fe836d08e602ac12785ef017903a617a86610302060c3a88319030e1c2407c80930aaa0d540bb855906b203a41ff86731e8a0ed41e58a230f06175c2d985a3044216ac37f87031eda03d42bf82b909e21d942e4877e8ce7024c0c181870e122444018802f0ef215d43ae40e98a8e0d1c1cb818103061d4407c80930bd61da4074898a8127151c1a383990125194e0c381810e1608843d945198302060c3da810d0ee505560c0818302a912860c08183030a1c8c086872682cf024409a80fa823b042c27b87ca81f306040c181850e56042c39240938a9e0d3c15481870302060c2ac83ff02ce209c388809301f2086c110811d10fa21ba07cc1830ede153c1a782a910e613dc17f81810f62147c19181850e62061c388865f02ee15641ac80f901ea1c0c37686530bae12844378f450aba1464438856f10aa102425781068a33153c1a782a910e6061439884b10c5a17da250c17701ea1b7c0c28731030e1c442aa835508161a94083855d09620ed443840f983021ec428f8323030a1cc40c387110cbe15541aa8177057a0ad416082b90fb620ec438882901ae21bc20580f9076a202c2eb85ed10c6194c43384a10cf103e62ae8575019e215436e84af0ce9035e2ac83590ae23d12049c54f069e0aa40c0818307fe059c413876f10e613dc17f87b10a3e0c8c0c28731030e1c4432f854702ee15641ac83f510de0884205859110be0fb41f98077105e146419f81070ce63e2404980f901ad20be25384af10ce0e1442a4297820a3e5c14b41678302060c311861f02cd209e0c081830c3a05560aa87b680db061c0c1834f06b207ec01d800d00d920664cc83c71235205e16182ae9023029c171824c8c8b201c32245b5841606b2254c4a90b6a05fa407c52d02e1202e16785c907952026116809e88db11a42368178900f0e24208838a90030c1c13c47fb85da09a412647f584d6174a3f2c20d040a05ca361c00d0d851f862e682cf0ba51f7e05387dd849a0b0c127411b8006046c0394475864a068423a819e8fb30e741bb47d589220e2a3e7c30f0a06141c1bc86570fb91efe1cf857a8f7b09ac0cf479985ae08f23cbc44908591e2e129823c8f0318242e7458f8c5a163a3bdc6ab1f691dd617f857e8e8323cc00c89388e7307940c8473785960b0c0d7471982e60b8c15546e3824e1afe27f80be8d4b088420580ce893f0b0425880fd1f46024a24dc49f0a82126a34cc4d508591a460d881af0496093c19382250596099c0b94685897612cc1c4467d89ca138c291848d071519b62fc85f309160f2a0fcc53f0a960fca0fbc1f703f205ca335c3e907d616e40bc839d071119a601b820f010a0cbc0d845b9870a16e448a85010929199e2d888511e8919761c3838b096a0eca324c41307dd191e0d7832d058600ca322c3b3071118c60ec819a8c5f13f41544197832e06b2163c2c7035d180e10481728bff070c16481ae8bcb075c42545d986fa10ba2dec4c1097a12522dcc0590a521254259817889d7148427545a9878a0d9a2d2c62d0b85167e49b857e8b2f134421645958a1202fa2c9c505017d161e0d082cb033915b61ca83668ac7) (ReplayFast.packedGroup 6 0x111c2248b9282bb004c45b415b864a1c62059c40f0165055605387fa8237001408d4137841206b2098c2030d89030e061816880cf12c4033411d83a20d4c0e7410b84460fd2083c03f06c9041601f835e82070bb409840ff865e203a07cc4c1057503d625b833881d3108412e40e7815610ea070c50704f50196282806481a7142c06940d7872a0da2067c1af036207040df860281930c3c063c503055102ce20883748163118c21d809580060dda049c2e10fc90246273853f09c901b6292839880cf0b042ed40518da61a2a021c10b0ec900c632185e6805b06040c1812b005a26b40c08183025600b402180310a8e0d3c2a783470552019c1cc80511136188c45440678a8e0d1c42c839900a31ba430e861f10ad011e3048576808b18242bc40438302060c095802d135a153c2ac83d10086060c1ea800d030e00ec03581e5030204ac0168403131e0d3c15480451326064412882530ba611c44ab40458a9e0d3c154855907a2010c0c183d5001a061c01d806b03ca0604095802d0806263c4cc861906aa0d3c1ac83470ba6201422085971119010e0c185590a9e0f541e8800d030e00ec03581e5030204ac0168031134e163c4d6403589a20eea018c999030e060c1df8819078601c4201806d132900be34a86ad05bd00b60178183006a00b408881870302043c382817f0ea6102c1108665030a1c84049834f0ab2153c01883e70eae13b417a85ad07fe0c6c2c0874b008612ac257874d0e920db41e84043830206140c187210aaa05dc19f81070df60ad416085af0e8a1d542eb880c806300bc0c18035005a04440c38181021e1c140bf87530816088433281850e42024c0bb85b30b561d5c27682f50afe1bdc33a84ab094e12c43a6874f0eaa1724063874307fe0ae415f402f806a060c0c08547068e14441cc83fe805b061c0c0855906b200c4385802d08160fd43d9402d8ab20d641fa8035094200bc28c84b102ee06040c180310e8e13bc07085ad07fe144429e82c1030e1c2c329802d0d26206c254402f81c2060401880350306019c01780450a1a14443d780c707fd00be0c0803103061d1c01a84a10aaa0d5425584a7095e1eb43d787a7018e0ffc0288653008600bc1da83cb101617b42e2879d0f42055417c80b105720c7c303402f80a2194c0c087b300ce061c38585470ab215742ba8793005e025406486dd019e16443d5838507d9010e0c081870e16060c3a385590a9e010c02384f50f5101462ac835900a1019e0c081870e1615641ac840b08121ecc3d380518ade3d12022c0350302060c018874709de061c38584a102ee15641ac86750a1e14f437b86a31e2e206c34980450f663d1406b856f0f261e9c10e82bd09e1011601a8181030600c43a384ef030e1c2c25080930aaa0d541a785590a9e168411080450b660f9c1e581550aba16042c187a901ce019c3d680510f3a0ae412d84f1008613d43d340518302060c3a382ff030e1c2c1aa834f0122010c0288095015e00bc13f81930f2502461a785590a9e0d640fd83d903260db42bd40678302061c38581830e8e0d3c1ac80b30b7618143ce804303f606240c98793005e0af40de40458302061c38581830e8e0d3c2a787750f6e0f9c2e285c70f5a1e7415c83fc8063153c1a782a9030e060c01a810d0e0e05fc3b8840b044206042d683ff0cbe011428984a1012605dc0aa84ed1456168c51180310a320b0425881070cea18d437585f68063061c0c18707122200c4017876d0aea1d6a022c187030600d408687070942060419e832302be056c18e83ff0ece05fc2db87710a32102c016849e806b01142ac8359006a0fd44374035830a0114398806710e203840c1876f030e1c440c087b102ee0d3c2a78035055212b201ac22109620b0417f803502c605840ae816b01923d440b3403585fe13dc205822109620b04083853d02be056c40d8091026a00d2033c0e1008a061439881830ede061c38881810f62024c2aa835502ee0d3c2a780ff00ce0af415a82b90fb620ec41480d70b6e21bc1ff840b0a3e03a41f383af057612b42eb885509ee12bc09b40e9830a1cc40c1876f03021ec40bb85b30b92171c43184ad09e612ac2cf40e1812623ba033c045020603fc03381850e62060c3b781870e2206043d880930aaa0d540bb834f0a9e0d640b586b11f6a03247a880f51eda077c42a80f90fb600bc070886301d20f9c1e584ad0aba15bc0de886f0312102c2c180950ffa010c0fd40f9808a040c07f8067030e1c4404980d701f2102c437410383021ec40c18323063a0ffc2db883a81ff060c022876f03021ec41a7854f05ee0bfc41485cb095903e60c2873103061dbc0c3871103021ec42aa817702d61ac47a88f6d01ea215415d80e910c613cc25580b3020e057407d40f59ea2032425784f081d316cc2e284ad09ee15fa033c1870e22087411087db01ae21ba022c093030e06040bb818301f203a408582f30e1a011429a85390a6e12ac25384af09621f0c3e287bb0f92019c06383ff01fe040c07a821d04421e542af87c6820715540c082bd05721e543cf85c9057503fe2aa835503021c0c37c85af0bae0ebc2d985c505b9031e2a383470bd20e5a033c18103060c5418d87a30b6e0ffa022c18101d2042c0c3870d05e603e41aa817703060d3c0638795005e087415e810507fe))) (q (q (ReplayFast.packedGroup 6 0x16363f98dd28ad3168c2b387b10b1a15a43f987ab1a560b6c2ef86431dd20a042cd86a119c91eae00187f905220b6c11d8251034207940f9890107922dfa2b4c0a90ad20a440be8849151115a62d180a900061b2c11d82510342067c0f281b31202162c2b483c30c5617ec2e78d9a8b1b168c2b380a90aba000c3dc87ab078619442c4858d06ce1104228862b03ca0e346dc85870f5a0e223dcc5a30ace1fcc694801f004a30047648e3b0f6b047c2ef47b181521ec43da86610d460f0c32882910b121104228823b0c56355412885d28f6b1ed43dc8cd519ba135c3ddc2db099d1ee6002801f0ff20b5c16d8df71b9a2f341e1820b0b1a1ede0f281e28f6b3ba416d87b3804a33723d8c7f31be9159e24885668f5f32a40508da88f5b0c442e647ab9b3a02a475c47a99bf602a46ab47a7802e2a4a3d1cd17014a30aa3d0ccbd0152345a3cfc2571bd11b4e36980a3014e30823cec01715c51e5600d8a968f2733f40538cc48f0f32fc0538cf68ee71dcc5cd4785802e2a523c1ccf7015634823bfcc23014232d23bdc017152d1de666280a91a5d1dd624883888ee7005c54545eb8bd62a5a3b8c01715351dbe180827c8edb1db405480ab17691db65dc80a717bd1da61ed870e8ecf0e2407c85f48ecb3a040518ca48ec70064562475f8032298a3aec3c916511a7e34f87768eb70064572427b88a2096413d47579b460284652475580322b823a9c1bb0a71176e01285da8ea30fac1f481788e9f124c1f5838a8e9b0064583474b9882181e12986068acf0e242b3838a8e4b1c946b780a318811d2600f8bdc8e8f007c5da4745804a381a3a1c01915c51cc600c8a5a8e57006453d47279cda028c64947258142029c637472380322ad2390c01915551c6626981648e23006456c470d80322c2a385c01915f51c262fe848101951c1e00c8a648e0b007c5dd4703872a1dda380c2810f8119ce22488210ce50bd600f82f48dff06cc3bb46fb8882168c3bb8569031e0d8c2fd82510b1218ac2ea46f9872a1bde0dd87768deb0f240f589008ddb35340508c548c83007c5c54567871a0f6c2b385990bf619042f846eb803e13ca374c5f50a8b0cc42a246e1852200c236fc3a30dbb122c1c446d98db202ac0518c988db339cc0528c708dab31dc73c80a107861b3c6bc46bb99ae02ac66745e98bd202ac35d46d3984e028465c46c985920f2a2ecc5d9015202ac65c46bb8bd2029461346b38d66028c0538c428d6735c40508c708d5b1a9405480ab1ae11a9673980a71b291a8e66b80a919691a560548d088c0f181c11d469399ce0294612468f815e02b2345cc25014232da340c1eb027919fe75a80a91b3119e633c80a50142358a33ccc63015230ea33acc9b0142365a339c44906d1199675980a91b2d19866f780a91a99197e69680a9198505f669080a9197d05ee0bd817d016d019e0338f8f01f9187626384368b97187405285ca86ff0dfc1b34653985a0294690464d8c9a02940508d948c9b32640548c428c9730c40508cc28c6b30b40508cbe8c67308c0528cd68c3f02a40508c568c3b308430dc1090152172a30cc02719c9181e37085388c0b31540528dee8c07009463045f7888e19422f7c3c3025917ae0528a6e8bd333e40518c2e8bb7236470445d99982029c67c45cb985e028466045c78a6205c22bfc57f014602846b945bb8152029c5b745b7865205c22d7c3c906d516b626a82db064d16ae22484471955168608480ac8b3f008c5cc458380462e0a2bfcc73014e31122b7ce83014e36922b2c027198115860138cfe8abf007c684453d9852006453b453984a6063a29bccf300322b7a27ac01d09e914d601182bc8a3f0074548451983620b140d64517846213da289c02919d9144614e81b08a1f009c61844f7835a06c416281d489eb009c54744f3857a13c65d1801914bd13be00e8a5289db009c67944e784a608ea200c2570171054635d815106cd0e461c8840089cb06cc2da44bf803a2a52257c53f0a960fb2256c01915f912a6684801915dd129e0138d348943009c617449f80322c0a23ccd1f08170064582440985461a72201c2a30be90ffe0138c2887fb009c61943e7866605c21ecc44b05f505462c2856a80df0a640d8406b80d601bc284815087a32e941dbc01914c10db65ff844717f10d9603586c900e50d7e16783ca857b007415e4359859a12e478e433d8602207219dc1c502e50ce615181aa864f18b4313432389260fca099c13317590c7e5fb844717e90c761a28353038a24ca18dc3d1043d058e19a85f282bf0c940b9411183621b540d6410f82be058a086c32505b9010e08680430e86043c3cf40438222010a086c763105204343ce431983fa1acc0c7430f8a9607e432e42f9852208ea17bcb9b05eb006452b42f38722186a16fc3c30f710b7619381b0858314fc2a08478857f152c2a88478857b009c52942bb890e0e8c1c442b5866a0e6214ac6410be5096e055825a84f7063c1b485650b8109760c781b3117e08ea12dc2a30495088e0128a5284430a4c0184169805205a210ec4870711086e1e183b683bf002407141d19efe23941b441cf85da19320dec0a500f5061626883c3076e17641b3418389a23b5a0bfc2d71dcd05de12a816b85b608f20b4c0251745059e0128ba682c72e342288c0882c3037425f80e482bf) (ReplayFast.packedGroup 6 0x5c5ce434795ae006467542ef94a2007c537415983e21b1a060c017151900b6417843302b200b4060834705de109435e8003069e192c323884b038615642a38555020e24240d7857907e60e2c2f68498869f212444b4347886620bc0ac80c1005a0bbc35e868a85df10cc41781590da2030601680c10ce6000c4438a951a4a0bbc691897f0c8d03060168ce48093316c0508d5a805b03043398049005a028c05382430da20d1c623402d805a0d3c0508604869f1b4442a402d805a02842b386a1068f0f0c0b284d110922a1a016c42500060d1c323884b0386153c2a3819d09be075c0164347884a02b436883c30ca2111c1a3840503ca240442b4347956a35e41778dac80930f0c3688347014201246364347809235aa060c70d0ce6000c41385eb088e03040518243193e326c3b487bc818317ac00180c10d6621cc1aa82ef80060e5437f87008183111c0018425021202b4048855709aa03043238347069e0bbc01640c18006199c5718e791cea0e5413b80c10eed199e09886670aae203c16d80030b46177c0b5886f050209440d881d703411a4e00c8b0c8bd717ac051824314f6035c64d45eb8bd61a64001887301ae0d5633a864706aa02844cc45eb8006283c587864701ae3af209fc5a3027d159e001824306a9155e00c8b0e82b310cc0ac85570d2505662ab856708661b440ac8df08aaf056421984490ca237c20acc1590aae33543bf83c30e3210ca0acc1590aae1fcc37645678bd6028442f41598866155c3e486d10ace37dc5e382db09aa056408947c98aae0424452820b0d3a1f241c580ff0d2d1f26219882f113e22a426a810907d60e143e48567115e0b6c2678df4915f1a742da820b054a0e640b88105046217c42ba84f69153135477d8388914b20bc450c7f31b85227e0848dcd1bee1a7435a87c901fe22761c286009137135409c48998c121742447c147043d20be012888f086619cc31a83c3034620ba44bca6f01422a22417c16509a2332c050882e912b332c0538d02912700845d2488f804a10cc442c6d1110a22364438d2b09aa1a6416d816b0b5a110431382511a4e18ac2e9488799ee028c616488588920bec441c6991a55146e13b86090a3521e60508c7890ef21dc05180a7189d21de63d80a11af921d66cf80a1194521ce55680a114f521c66cd80a1193d21a66ce80a11941219e64e80a11b311d8e0f981a08d271a4c66a474d8c1217c2349c3c302ca134c3bf456798aa028c6e945578ce610ce3a684330ace000c2ab87f30d251d36219874c8aaf155c3f98cd48487000c0e181af0486067a2abc56708661d8c2ab48658c120684064c5d10192173a431c3a107e921660b987e505d6078a3b1c003004a006458889070c8e2b4a349ceb31406191c719463385ca180e0fa81e28aaf10cc3b143558386191c0d7819f033a155c1a3855906aa09f443e8045055517ae00c8a72886710cc05285670006180c31989531862191c349801b0bd5181600c8a808c071fcc42c8433014a000c302895f0c8e180a350c01914fd163600c8ac6886710cc2c6877908661634350885890bf006455146a1800602a46a989a30c8e1a8242cc5670b1a02a442bc0191561215600c8ab2909b067c2ab827c9077006c54747a988f600c2330c2570b4910ce2c680ab015210cc2ec8019154d10ce2c680ab0ace000c33083c30f5210cc3e588ed015220c64188cb700362a22418c0250c9f006455244338152197c327847b092210cc6d7829101961b2c11d85fb0d8236b23d4c5670b1a19841e180a90d4619943d482910d9608ec6aa82510ca20d9c220838d0ba20e246ac86a98bf611ec2f0466589221aa2330c0a900061994330817d133200943238d608b1b159c2c687f3000620c44bf8d23152a006c67286479096070c0cf8647033920d639b80329063000c40788271053212c0e181d90339209e00c802515a1203e00c8b088c3f187c677867980362a7a30fc019004a2b6a2a2c5f50be215141c5458d81561fcc2c68cd5003e2f1c6fb85df05020a3434e8dc28bd3007c5fc4569955e028453e45678ace15a433c880f036617a44578eb48bd3168c3bb861f072a2c1a2edc5db0bd119e633c874d804a1fcc69046798fe638ca30fc00307861d322b4c5670ad2187c6a7860507860eec26b8f308acf15a441386790ace029464e88491501159e05580a50006168c2b38769033e06bc0d6873711cd1da60d98777071a0e541c3876914f519e60528829078620c42e580250cf120c61dd84d7105f31b40128c369053180c6164827814a15a462a83c30152029461c83bb09ae3162407c003033e06740d781ad0e021cdc121832d101d20866d180a71d01206e00f8a62903309d40d0480f93ae00ca405c5d30b9a0b3c188477b8ffa007c3bd47fd8ebe2e9a3fdc02102cd1fae66b80251b891f6e0128d208f87335c00f8bc88e9b1fac09f45698ad21fcc3a68d208d4300946b3467f804a34922b4c6a10f8615a43f9867e8d531aa41c447cb89221f223e1c5690f861f2c3f98d248f971f2c14885df0fe63b0a3e5c01916411f261e1864e8f8f0a042ef47c5898219123e1c49107120e34054855d06c20da422084370c8a152433e4701833e1c040d747b985b60c823d8c0251c211eb6664828d1ad11eae6678019157915a62b486a181561fcc67b80ab0e85)) (q (ReplayFast.packedGroup 6 0x1d5e570801919e91c9e3938e2d0642347218fc31f003e3472347c6d30212109434747218e4232f21c0c38108551b4e11b802d0eae1b4c3d78757046e009c2ac47af8eae028c01686d119151d5e3dc87af089208dc3c38237004e1d5a3c3c0270f0d1ee622487af05f610ac23f88828f5f029c01687af0d7a361a3d7c449005a0bec34c8ea88e7b009c6c84559910e15641ef873c8f271e4c3d6c3df01e11c9626a8ea88da71b4c01387248f53007454447838b2e33923bfccef004e38ba3bec48100611db600c8aca8ed3009471e47578b2e2252110c48104411d26118809c8e8b14ac17e472b98ea02846ba4719883e0eca386c01716311c0600b8b12872f0cdc1cb46ff803229b237dc481084d1b6600b8bb087ef05641fb81728dab134c08a46b780322ada359c01910351ab6001813102b2033c1fb870c81df08fc07781128d4b111c0e846659e1e121232fc4d10d6e24aa329c4d11dfd18162698e3c8bd3095c0b5457f802e2a822b7c9190ba1159e0538cb68513112446241e7804a34c2016c1e7005a0a2421280ab0fe61d143c14289805a1fcc2b387db1c65062e12c85a482fb007c695402d831602ac0f3802d02fa1fcc67b81090312001400f828917b9062e01687f303ce062c3398e731a4209142f445698a560e62122c0050d3a16d41058245036619020f4c2a30159079e016818b04a605f40b5856904761fcc695828d1c7905f60be80ab015210940c5802d03d21ab42ec83c3003e1db46be8d770ade356c0f383671af60e3414987a9071115be05580a903120014144c69d0b6a082c16281b305120aac0868640851312443a7857e83d305f4054818b005a094c2b482890ade07a411d456f996e3324147823a851305f40f3818a83d30a443d641e7815602a4057802d0312000c002849107160e241c6836906ce110422883bf07920f0c21b8d9b16a2148c27184ff09fa01cc2e987e1100105f62b3817d031600b40f386a50786208414481e90ca211442b783670dfe0e341c3838908f618140538da91b421a2c1108da68c0b39fc3028e8704423a12144c56703ce05f400f876d005a0014105869d0b6a06cc14482450c8325040f142898ace079c0be86a5003e1db4016869d0b6a0b140d98107000a35cc14482ab06820d144a08858851320840c5802d0512094412c856f0ca2110437d88991cfd0a260c7802c83d3358c0538e0883cf159c0be8569031600b4129817b0a72064411d82b303d207ac0f3828d0512270c3588f1715a603dc05c80b7089e04f22edc5b5036614e22b4c02d0c0e062a0bec56702fa0f0c016818b0bb2094c2b4877919ce194411d8451051e34c429c83670dfe06d41c6865f070e181458b45698ace00b40c586070bb1159e339818b8316159c21286528acf062c32085db0cca15a43688641031600b42b386b30146328c63084d5022a07446508447193e109c37f847b0c8e326a359c02d031615a432086d10cca159c7038e7d09aa074408a893d0daa1ec421386ff08f6191c73a46658ad21b440c588868c8315a40c586410ca71fcc36c464183161b4444386530146328c26a811519420a8c34e86408ca7062c36888871cfa135408a8e7b0e921b4473e8109005a06243a7842708f615fe45783888aab2f740518b8a809315540244569831615a42bf464b988e029c63a45698d66059443b418b831602943f9872b0c95062e2b4864b03161fcc75d87b91c66177c00f82810d3a2fe22b4c64b0316193438086ed07861c6432986650ad11c661488367103e00c22b4c18b0c9600642b4470d854a05ca380c7af014a02a462746ed8eae02940548c488ca7194c05280a91899194e6d380a1194d192e0c587f30ca5062e376818b0e1a0a443258481084e24fc3808ec68e1b1bb4368888c8e0312040e8823b019611042a346ed8fe6062c31a82910902219c01888748dd3005c54f46c1803229aa1b6c3a30c2215da0c5c18b0d820db43258d290f723b22360c18b06da192c0168ca11c763b04374825104aa3b140e884410d82174c2e880d30c26184478e808c86db0db4434816589a205921b6ccb3014236f20c5c18b06da192c37646ff836e1bea376c0251119191e345838a86db0db40b284d1004a332c0508c3686db009431a418b8c8e192c1b68e3d03a20b6c325802d0882111c71c818b0d8f2264128823c8317110471b8e350b461bec0c5816a86db0db40e8467584aa09721b6c64b084a110422386750d820db4363802c8d83111c32584250d820db66938ec70bbe007c140869d06d91b06220864b005a1b0475e84d505b6189c374c25d005919d622384410c963b0c75f862b89aa0b6c0b5862784a2174c31586268c97134c0b246478c96191c0e88867005a110422388710d8219d4363c89904a20972360c4410b461bec12e818b84a2062c350c77d0ba5192e0b284d10c9619440b284d10d4200b422386e90d8e1a2c36083c312021bec0c5825c8dd30f0c35746c7996202846dd46c19b62028465646a19b6e0284657416587860592345c6050c120e14333c6e90be1192e6b580a118d9191e63080a11ac1181630480470afa08cc3cd45eb99be028c6124567993a028c73b45599866028c67e45558146029c61d454f8a9e029c43c454f989a028c6bd45478bf61b0226fc2910bbd10ce26a87ba86ab006400f8a58869f) (ReplayFast.packedGroup 6 0xbb4127492383de080c0f1459b8b46166a490c40f074a0dd248fc463045121561a582cb02a50f861f080f08453215421d4181830208a242ac18110a9024e0c08092906b060441a455b8302156a235c18108d512ce0c084b2821706040854859830221620afc18102bd0cce0c083328e17060438543f783020fda3bec1810ef91d460c0875088db060423640cf8302033a335c1810cd507de0c081f682b706040ad47e583021f92275c18109d51a460c086908b7306042dc440d83021032019c181006503460c080d080b3060402c491d83023d3a0edc18103b505e60c0817882e706040b9406380c6202247ec39f06e523e61ef849686e3000c1b84435800610d41bc474188ce09b42e9418183021d020c3c255031d06060c3818111f2041447e801912dd23f600d88f991f2061c0c0810511f9246e1df8914922f06d40c7437186e210f247ec02511f91d063a08017003e23e2237c02d000d11ae235846f02f116f611581d286bf16f407c839f06be2292489c6430b3124461cf81d2921f140423b4907838206ba482c54b076123ce2948498876b16f41da48ef88e21742199c8e503620ccc0b948ed84d61742437c0ab065221ba19ec2a3067a096a475c525017923a615188e491cf0ed418884bd087523960d782250361238610b862f11920aa243ec5f310fa12dc1af48dd8462027a259c4b30a0605e2392c8dd1b0e1c9475248dd91b63aac26b8d8891b7134c2688d9291b30c941574265835a0a9a049c7e504160a9c04980a304ca093246ac30d03c5090601d81f303c508a6135822881b3090405580bd110e0364095812f007a115a05fc309017d233618485929193117c21e415f8586057a362c2070d89054e06e80e30a0a054a460c01b161d22fe5dc8bf909ae303245bc8b7117e134c26a8e98917f3a8426b8e90916f36146c184d11b0122c64578d591a9e13446a648af9e62135c26a8dee91530a7c0b848a7882616d41fa81c507dd2296009819e913f385c1e48b5a911b000c0d046058c0a391c6b184d71c65181630284d509a23582302c6051ad5221e055843c910b104c484488389f6138a440c26b033521f615185f8902f207440b880490f3355c3218d5290eb21cc70c8e1f08963172439c8731102318a439c4510892390a116c8a7093507ee116806103f521c6053812710df0cbc127486983e2098c0d080030499171e04285c7011110862108f448a17142c0a9486785da01040f1447580823d7a114c4750499042e196822902e503de0e1819b0216212a05cc0f70171217e231843a90b313e4259852102f1215642a837690af0b0c16485ce90ab0de4275843c90a314a41f9455b86ee0dd4259855a90430e844288576903f09dc0cf47c5883e20223bec03d10b11c2e005877c80b7000c02d46958d2a32ea319c0390c65056600781588df70b2c0e643b78282049a077c0270e161b4440f831f01de08dc37d801f076d1bee01f820b0d3a16d400382c505560d04086832f03c604140ca8350876f300437d8c0281df007c410881f01de300c2da8ec303661ddc1ca8b0e81df207c0778361076e04243e2482f850208fa410c0ef103e04241b08ebd003e2fec3e2c74f0e4e05c4213860108f6199c3e28388903f1b44413470b8da21c2a40dc01b15f5203e00c87e194f2003c56047c980322b5236ac019159d0cee20e887c820f16d40838727038e0cea2abc2d703c503be3e48481084e007c0778557046e0c7c36a86fe8f93155c0778237063e1b5400f86c08dab16d4105869d007e070c0e3800705560d04086832f03c60d4404240ef8aae03bc2408427004a1b5471e40ef804a39540778e3a8ed3006456d45578da2155a077c4d305b603ba363cf1d0a92054a349c01915b9155e2ab8441088e1a4c3b48a0f1d8e182444c83210402146c18582a502e607140d6822900891a4e2ab844708820b6c36386928aaf1a642ab436388fa0f7c215838306c60ee22b3c56719bd1cae00b8aaa8c97192c051872a8da736440538e6e863f0c7c369802d1a3e1eee00e8aa08da7009c18f802d08150c7e369831f070311241c046d38da600b40c18d148da70c7c36984490f7311fc21547af80322bfa3bec19f034207040fb4727854a083c0d846d3805a060c38546ad85221df228dc1b10be617d429582b4863f146c18f86ad003a225a356c0270a3700b418f851b0d43006455580a114f11a3e2be855984660fd228dccbd014230aa18fc885004e0c7a289c0251a3d0c7e18f802d0da23aa218fc31f0d1e144c18f84d50f2e1562289c51b09aa3bfc289831f05b61a3c11f802305021a745d645138a26146e16d84d50a35144e26a8eff063e009c289468f89aa11fc21746279602006468e451b8c4e10b2190c6090b990c7e34784d50da600b418f832118de3744735851b1cd2168c77f842d1cda1104202827703ca1a8228dc02d19ea04547378eff085a146c7364321863e1a3c36982db09aa042421280ad0d5a0c8434c86278882189c11e4321805a135416d87af0d32111c19046ad805a135416d8eff085a110411e86270e4d0c866f489fb0d5a3aba18fc02d0da60c7c3688e64863f0b6c26a831f06421a64220862704b90c8601687b906421b44712431f82ee135418f842c8f731b4468a47af899e045468d431f85b600b4212831f1a3a0c8411f811f1c59))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dba20dcf29101508ce119841b10a51f3e3e782a893cb349c3168d2a93c3202c28384fd1325277e1e6891488bb117436149dd8b46244a4edc54b0aa211dc4ecc39b06e6103c399428d89260a324ebc39f01c924ce1bc84eb06ed22d61cf8370868b264c4998370844f0ae404f8227068a22d24eac1b70a71272e73186431cbd260e0ff81a092cb25944c189cb0376386a4e9c01f1a25274637f8bb0939f09fc12549cd849e0c0412549cb836a260a4e4ca8d15a603bc55248ef802e2aea385c01b163101e61968325068a0d0403c41bf837e07040b944ff837e0704385827502e5077e27f847111de028c13682d503bd236613588ed1086093444c861311b125c6136824c852f25c414b490f802e2c32466c377121e0dd22b9c22b0ae516de055887c817b02f42db420384060b840b9459b8c86166a285cb4307862d12239c025168d0b0e126824f102e0b0c071c34104fd037607180dd0d0a11ca27fc26d0a15109e23e842681b3221c054881d100a04bc06c88cc829f053c27f88c890fb21f4125421183ea00ec10849c7807a022a4e2c41f013d27061a289c0876f00e41db45e38bfa178a4e1c45b091210da10ec39d04391ece3d98dcc8e63005c39849c18462171a398c731173d0d5622585a4818303040128354818303045ce801b14a50306010801f018126fe01288928dbb0e7436e49bd804a20ea4ddc70717510b1e16882c6937326e474384d71ce526e626984d51cf926de0d8851909ee0d14155469f84760a042cec1b1035e07f40d9869f0b3926d600d8a988e231c446764649802e2a021abc3570c920e1a4d9c01f1a7926c656a89af802e2f424d6c76919dd26ae00b8a909353006c57b49a789a6132a4d2cd0d00322bca4d1cd13022a3a8a4d0cd1100322bda4cfce17133b0094683499b83fa171a4ccc0a1014a360a4cbc01914b92656614801f17111a3e104817286530ca404245f5854a033a0ffc0e3011a02840ff40e58d1e15da06fc0df01c901b6304874d0bea0cc4036493584aa18ea498c5cf0ba612f448c48e58bfa24d4341487d91ca093a20ec4fb00d2138a1d5c609008a15f420e83aa8c7706ec0c744ab814218ea028c4ab00a10e3e498838e81270cb40494871854621f2285c4710a150ba6174887091230b0c44843f7801e0fda4c7c2cb131d118605084609327118c3e849238076248a492c0a7124923be13688ee9323148c441486985c221a24adc3050c5d14ce27d895a872f14cc1cb43f782620fda497c6090b9a0c2c44c452b8bea14ac2f9479f82e607dc0e4804a8e7b000c22a472983d61ca2332c1d5023a0b140d8451588260fca245c28f052233aa146c48b02f1019e146828f00cd108639e8cc8846b08d4210437d8a2a0df2251c92f094638bc23f8e44894712042418e2687f70fec129825519250fee3cf8c5286fb128c1be83fb067f199419f498f84563cfa4c6c01f1a6525964c18af1036e2b3232cc3210cb2011a26dc96709b605e212dc25b054625924c5c521093a1524271446189b2118421c42a5854a0a740b940df81be10ea4c4c26104ce05ca4c3c3c7120124861c687768b13168c2c4491b878a0dfe1bf83b88d13018c46e841f06e90db61cf857706da18343794455873e24821f3c38d12350ae604383e7011101360f5804c81f7112c2238c28816b3c3c3444051816a0ae422a805101f526165f0801f19f5260e55f8ddf037236fa4c0c32f02e522ee45d8e6a92ff13d4733497d84aa16fa4bbc507055125d625a8417091e0c84283817892e7000429185270115073630480470afa08cc0e6496f88c610f24b5c843123223b24b4c24b12cb239440e432b8bea17cc195856891cb0c0408688e512c9259e21f843d091a11740bc418b8896062a4b2c73702e5255e1cd817892430e241c3892112ad14161c488f3070d0dc6231837306e20dda280c50102f111ce2828472911b09b41254835835e067c41a81ac8807029454b435d89ae3b5a19ac52109c500ce0198335120e0e642b4835d0a820a8c20188bd079609ac446884292c732ec00c8aa88b3f009c2cf4033866a241c0eb803304920a8c1ae49078532241a4b0c00312bf12444aec43f08760e2c403852309f21a140bc415f8602057a4adc523081e05e24acc4c1075d218e2be88630af1255e294855a8eeb0e7c3ba40b381661cca4aac02d1da1253e38e872f073e14a44a7450b8ba60044051824d01ca0c147a5850a92a70f2429d481f801e207a0e9c2d103a5254620b83b0929f00441ba8377081e11aa2dcc3870712103c2dc494d810a24f4045442983d60642094c129085204ba31dc0390012050431d8ed1085204a23f8c3c906cd0d6626c87f081bf0d6406f494b878e163a4a4c52307e525160128c2a8de73bdc3df82d30de61c723b5c3b106e516c625a817883030604421457385a605ca262c4670ed5106e11985730b610b5616a84c51e39018e20d80629287123c21f440d8342067c12382dd85ba10324a0c013035a06bc4528835833a0cb441a493d882a2372108c34d068208440f14411898210440bc49399a4e335412a8cf6926f095454e4933882e0f521c7cadf071e2b82498c393072a395a497cce319de11f4673492d8eda337a494c34d06a609f2114c0a50022119411449278716201c2918178817b149c29680bc866f14cc19b8398924b) (ReplayFast.packedGroup 6 0x1cec6c745658c0e08a42c14465838e108438741c7884208e4418806f141216d434e81c70aca0a0401f820b046e11941558325065e01e40f180851db2018c05686150d1a288a2b2c83100de08dc34e85b5038e00fc210823904520aac03c8ed90d6e109414081b3140e14e44e285ca884308e4418871d073e1154397800d0a521e241f98ab50aa222d4282406f941201bc2bb84211afa35ec6b78d751aee28cc1ef8912884315dc03788311412108404783e18aca36446de8da707c22efa2b2c59f197a236c6c444659ab2352c6a787ad1aa510862bb842100de08e450f8a090aee1194418825b140e02ac4b482810e42266424185648aef01bc418808f0e8e20c42bb8233811e28242ec8233141117666de8db51b4e1d2c5df4233846629e400b890c84672f045cc8233177115de4188239143e27bc2db847b0502096c35b85658aca00c43418db0811f16d4105803f12c501be418823900de023c18cc59f0e550b3e1d7880d059e092a047c831047201bc50485b50d3a082c01f81c7038a023c18c85771afa35bc6bb87ad1ae515de01f820b053e05cc2e382e103c607d418387c500c60dd412643198d3a0a0450485b5036600fc105806f084a15dc6be8d7b1ade35dc1ef822900620c6429d8c3d0906096426385d912de35e22bbc29f1432245448185c706de1164406800d01d215da047cd591a8e354c6a5829f0f5a05cc6a782e1100a076c0f1406f94121c7422a872f0a5200343a2806f1afa35ec5538b4f1aee190c3c48ab503f20fcc5da88b50cfa105404789f90e2d1e262da869d07d2237407f810480df1cbc38e852900de2ad41f988b50f1101be397873d114e01bc45a86f2956f181c2c14ab58de61c74397841310a12ac6304851a842f0c2c10b4a2b88fe24aa37bc38d0ded195632a873d0be5236e46d81148b07160c62049c59882313c62484830061266665e8c21198a332c12c8a2a922b118c50c490d957208cc54448b5916a14ca12ecdb904aa09746ab47a98e760954544863b19851de6220892e84731ea411c4761840e1d8211cc23914121de46bf88db1dad1de611c8a09122a1de23e5c1b30a751de632f8d848e970f94078453b899e0cf616b86408467134408a406f841600fc2da869d00de001c0e28233053e281448685c705c214140f1805d1389096e55a8019198d08e653c823910620cf412d8d6d0e96257c29d474b9a9226643038c3e867302ac19c433d847220c45048ab1067a1d2c16f80270ef11d2e05280ab0f9628843a547cb944235ba19ec7cb140d0ce6151833d103a2894173860f02e6080c0e2833895632ac43d4c0270f512ac64af87208a2f041410585170b691d1e3a38cb88e1f1c3c6a547058e0a330a511ca231b1d2ab60138d8e8133026415c4963938213da2b2cdab0d0636ca11cc9630aca258c11c853b8a7635fa515c3df063114ee0138cba8473258c4848831084228245568ab104720f0c29d8a2a847319442208d6f04ba094c62080a51ade363421e843b098e11ec267825d047200c2558ca0910262862556cd93078614ec55c4963922a258a554c05d05c2078a30ec3bd08be1872551c023177d29e6557801919811ade35b8cc894bf05e41d08916943b248450e4a518922191a519c5a31aed28c62a4854109c6270a517c54b09c528b630a8471125e25dc1904a2b804e2a22514cd93004e332a503ca071a95289e1cf81cc8fa3118c441892f06420e9c1d2897701a21f4427e85b0944b0cac1274a23804e331a510c02d12bd10fe036843e8f971f2c5044a1780123b42395c72b176d12c6770837880cf12c40334713806a1c4c2cb446588ca285c2034a1f81560cd2441c46306e202c41b985211105264601385d8916b0e7c23188b50e5e26441b94a118502178a19ac46310be25bc4f083348a6728442994a1d94360e223e6c3c50f99286e23d892a88fb11f44954a19910e285e4c580e690c30f0c43045658aca362250acd6f004e32e2461c02d1185200e1e28802941f11042638886922f283c1c449158fe62822442c1b1006619b22dcc5b91229195615181af11d2075439b82d306560922249c6090e3a19544108201092607140b1846d125d1f5e16384c28cab1cbc0d688850f7d058e152817302c606c22f9c2a310f917960d681af03fa0a0418b86550061156e4c4824c8167000c1c480b30926156a2bec255122d073630481cd0afa0d0c162852b073217ca0ffc01308e207fc32b4525838609ac44085e51009034642980b10fae1d3429280d0942724bc13c88988a67214c3eb821d0a660e2a508c491091a121c23189e113b205e2507c751070d2836009845486330c6418b4a0b89fa138a504ccbf00322ab2484caa3003232d2022c1ad12120112503c02719691c3e0118bb28a030f94387440f881e1402502c173038a0aba501c5250bf116c629085b094030f7c49d4751890e1d424ffc52f05f927f613c85d093f714a40bc49f989a2135c6b949f792020f9e1f3877693eb1cbc4f9c3db01e11b262f886c90bf10c165698b11036e2b12063c305018d016623187d700b20dca4f8c01108ca0de24f7c0ab12b912ee25d84b501cd11de29f854108ed0dd6001837493db34a469185fd1a4d038607082a9061618fa4f5cc07181a190c60549e98b4630124f3cc9718820b6c637485388c610da3b7c63f0b0e)) (q (ReplayFast.packedGroup 6 0xeca07bc95f014a124440383890faa12442a283f312920d7c0c340578182016407b85250e6216fc02b853302ba1fcc52e415d803221245d0405782ba307460f8bb105222394365823b03662e5c128805682bb178c60d862d1832168c2c4858b078605745f845e38d0e0a4400c8a690bc6190c5334687975a2eac2ce8643142116fe2df8a6d14d6294c3fc82db008e02a44ae847b0dc2299a33ec67514d116fe42485bf0a66177600c8ba08b7f00645cd86751759149607b8059137503de00b801f01ee005c00f86f115422a6c1d7c3e513b903de54c805980b203dc06042c98bba16fa07bc1c3057622f40d6882912c20b242928907075e20842bc80f704c6042a164c8bd038606b4196831d05560b2443140598aba016228ac2a311091036483840c89b70b145024461801e260a218c46313c1104e11289c087d70b4442a43b78a7e21aa1d7c80d0759096e12d86a28747124c51341ff83fe1012101c2090405038628380e0861b02841db41fb861a07ea1d0c0a311190ade051897081bf029406f4067856e019a109c0a909b5050e0a182058d2633c20a1c0d50286011c26b82051e121f52102c2db09ae081467584cf19dd081616d84d700322b5c2678ada828702a40a1817f8fa225740a2c4870cf9050e7a98961028633346e38dcb1b920a4401886cb08f631441c58389100e05120a1cf5312c202a401e814319d633bc67682551dce0b5c0c8818f03ca06cc0f1820512ba1aa443141439ea602a410983a1090e19f426c8143007a00540a3817e82871364054803d028605fe0bf812e874302a44ae42139ea625847298e4f052200c411d847b04a60e2c1c4880718d205161f583a308c205e206ac41300b203540a2898510f214cc1d0804705b6084c5e58ee718210e8605480411dfa084c5e58607171d084e00f868681ab01642098145130a084c248887908f60e845d48d371a7203541f286b9062d0e8600f8c130dc2303a109c38b100e0fcc2a08644828b01644d841298a2a1cba032c6f313ae1e6c1a983ae80b3104c06080650eea0162032c065008e051409487f317b62fc45d084df17e505160a281298922257c3ea8807014a04a20a2c1450426007c2808d408427135c10982db003e1dc426786e88427007c2808cfc828b007c4d5412994a225240c383f280cb02a44af831d0082001c15d895d091a084c1d08821070e20341ed861307f202a40208007087a014c094801500ca05140b9810d0412078a109c21302f21ccc00a4413882610c44d840e38a66038c40b4431815625a414089ef12be11ec43c80d5003e304c0188c0e81ab34dc0188d3881a702ac1768041039e11d408181270862034c18480d5101609fa34dc69b092d104e06080ab12be01640558969050227bc23d895f0826011c40886fd0dfe02ac4b4828113de11ec4af884500621b02408c9ef08f602ac4b48281003e257c2bf84d71dae34340188d10882702ac4b489ef091a257c46484128dfb2ec45d58031175d104e1c383f30826204437e48c993de02ac4b48457091a0aec1d0817909b2040a3b9c773179921e669d801f182921ae27e84b3110d20c64cb8ba090230a7c14c881089b7136c26c8966902315ec502826710211dce00b8ac885eb0bd43b9481b91de2f0a378ca9f002e2eba109c13b015205e426c821300021bc2406c3af101a242a39fc73f15211f4605487d0842702a40a182128de3001c37881288fa3136446447318e62296c00f8a8e80b31c74397848d03f20f5c1f9841300b21bca18dc54306351cce01c80a90a7e051c26c812887d30fa439947c580361c660128a8a85731c6424682b88f53000c037474789a601be037842c8e5700944da4721803a2a3a38bc3bf0d9d1c3e36780468e0b185c02346b799ea02ac68b467d891a297a2ecc0291035172e00d802514dd167e00d8af48b07006c5864577942e29322b2c01b15210c6600d83188a37009461644b180362b8a210c421047511961298539034a08ea210c1a5031d0f861f283b884470084111436f97522ebc3418bac8673006c54a4319804a2a52160c39f0d690a36014886a84b70c7c6684239836e0ea20e3c38d1115061e24782c1086d03a60d180c080df110425840479062011c0c3806f1062011c0478a0912121c1412d8bc1177a2ee452a81bb143901be023806f047220c40748187811e0c62074c08f116a087424887d5100e1b240fc891c808f071c08f8831047201bc1198a09063208dc2da81b3140e011c0748a2914f21eb400e8ab281d3061c6c74047807e082c39385c7020e28b449780ad042a3b641b780e9008d08ce249871d129e115439789db001a0a343c481f8823f071c11c883100de1dd43e88229023e0c642da869d03660a0429c868d1895047e6a58d551872095c011823b023e2eca0e3c239106201bc50481c704662854151851b1562183415185f3035e000c05180f9119908ce397865507b635f40788d72838f08e4418806f0eea0ce450a406f80de071c119883084b7005c55c8aaf0e962aca037c1c700de08dc11c883104b60974387856507c2167c2bb43e1866a029455b425d841626da12dc1c700de08e441888b507c2097445a87a904b50f866ac8d571aa2355465a829110f2178a0e3ca090842071c23283e08acb2a8c6c8446588ca071c2108239106215940374577997a) (ReplayFast.packedGroup 6 0xf426c82e3029204ba1a8cabb05730064666409996921a0c5a5403780ae00dc243848d0ea202640bc42138572015a103c207082606b2080c3c506d6283c1dd405180ae04040288213137a24b20aec9551c05040602881011a021ec4080805100ae00fc105869d0a8e0d0c28c80650556057473042ad8dfa39da080c10100a220ec012810180a2015c0808cdf04161a742a383430a320194155810d08710406028805702020d0c3b64101820201443a1410180a2015c08080650a8e1db20aec95506820434334835103c50406028884500a2015c01f820b0b6a1a7428c81b305560d04086866903c60d447a98007008e00b47318dcf1cbe135c29d405180a2040408fc0250cf1040602880570202084c4d6410180a2015c0808cef19b616d41a181b3037a14e461a4101820201443b4410180ae014401f820b0b6a1a741a1851903660a04155810d0cd2078c0f2805d1ea6011c11f82db031a380202fc80316c9014602f806502ba0d5c0d182ad023e1d1402b82bb007e2044080828f04763ba412881a707a6014437883970152006c5488a9b030e2a821cbc57f101a0f0c16d883f0c863312028c3d30b6605fc2bf80510792142a028c057084a1cb41b5836700a20e342748916823f0d5c0ae805f00ca0a3c11d8ee9072e34ac49c82db02fe047a1cbcee9051e08ec1cb817f0b361fcc668459b803624da1cbc7f30afd0d5e0ae805700be01941ab821310250d5e02f815d00ae01941ab82810d3a204a1abc15d00ae017c032855d047e0b5c1cb8357087300fc10585b50d3a14640f181b3055607940fa8669031a0d444aa8cd0872f057402b805f00ca15741a18357828633921a1c03f04161a7428c807905550576012805700be057410982ad0e8a0194148823b04a2069c1e9834310d6227c41f4343852200645668add08722b5a0d3c00b0ec50576148805f047e08ec032805f05ae015c01f815d041616d434e851903c606cc00c82ab03ca01e40c6866900ba255455f415d852215740a1886b1b860d5c2f3873b08f61ba202fc0570a8e017c0ae8397051e015c01f859b00263d4c11d82510c7e229407181f303661a241a1899b034d166e147801b15222a6c550802d030e2a522bfcd1305b632ea1cbc05f02ba015c147803f047e0b5c00d8a8b153206dc0d3818d046b07f43db415d804a017e02b854702ba015c6758cf10c8633a401f85a30b3607f42cc83db011602241cb823500be33344088c250afe33b42998ce1005a20945468b3f0be30f242b6457f8c5a095c444405f80ae33ac2d18643007e15fc670802d0dea33940038b3f0786017c451457f83b22a343a98c248a8f084c12e43578be2370a065c2910476151c065415d8522015c0ae857f04260d5a2bfc15d0522015c12e8357855a38dc1ab874510d615fc71a415d918605720ecc0a51df905761488057007e057442780131ea6084c11d82510c7e229407181d903e61a241a185c6909f0a441ab874504260ab470d88551c3a15fe2d1884e842700fc10585b50d3a1464155810d065e09044a6415d8522015c109825d0afe16cc299815d09ce31722bfc52f0475084e02b803f014a3bf44ae825d08f6388c3708e1c80cb015c15d83e9042622d402b82bb00c914be29782530afd01961f480650e5d21ae71b86431c79215670e86431c451d163a289ff071521163f98e02902733843f98ce490230294782480d9a861b2c61b417f815205fc02b480780322c923cdc01915910ae624382b88e6706cc49046ff878a03aa37ecb6d1cea1bd46e946bf86860e6202bc6bf00ad1bc669386cb18590ece48383b287a3007c54a42fd8e8a23ac17e405780ae0f42374c4c51c711b8e12a84288d7f007c02b87848d73094c0b546a9804a344a351c9590af11a1e0168d128be3094c63045e3858e3c7215fc54b057e138c44345bf8736277a2dec2af139d0b0e05582c28aff095c6e4452f98a20954634445782ea115c1a08332887300b40c3436f8156210c1358805064a0abc1a588e110ad061e76b8031098e11ec409843881c7067c2de81a081ab1f7c13f4059830e038a02bc0e90182016406a853300ae02ac4af887d050227bc23d852f0dfa0dbc68885011a7d0dbe1b7857e8a5f030402b80ab12be21f414089ef08f6007c360884500621bfa292c29f05320eca06ac0c100ae02ac43e8299053e03541d9c13102e6098c170880486df00c43f989a482070bb40208155020621a437140d58182015c055887d050227bc23d895f00b20354292804707660dbc2978d451a7e15be26b84ca8a5f1a0c69e80311a850ece06a80c100ae02ac43e828113de11ec4af83b28a4b015c060805913de02ac43e845712be0a6406943b3803e1b043418c1700623072186c17304c60932174c467098a121c1d0826d0add0a761e380ea81c70bb40e7892501b2205c3ef832d0482038a0aecdbf0a66372206cc2ed039e01040ae881701b2098c35f82e8830f0bb40c3881710de0c320c3c04102aa0576176892500f2205a07bc1b1035a0a040d988e480af030402c805712be1f5405483db01ee011c0c3849709220e243ea880702ba17c426085f9053a0f2c2998a2117e5061e24887d5100e05742f88389098217e414e83cb0a66257c05480f7008e0f6c24b8a2113a5057629783f281ef257c0548491100e0e2407b85331462))) (q (q (ReplayFast.packedGroup 6 0x36403282370c2e181c0238017008203d46428c89190e2e2426885e504161f2a07ac13b06862fcc0698b2681b32bdc579806515f2134430b85e5008e06cc26580410a76082c52e40d580f62a02032c037028a0146028801b01b2014603280f9006e050c08f80510e3a1cbc1cf803701aa1a741f488a713ae0db407a86090a09035638e872f0a52253c1cf8037171a0f5c09483f304a60dcc77b89db0b9218242e2874513d620e44158581106d019601b80650286014406a87f3006e2fac2da874f020e1c9c0d98399031e094412a8e9d0c121d344978781104212ca06ac7f3028600dc0ae8beb1d363a7c2da820b007e06cc29d80d5116d057601b87f31d41050e00b80f980a200dc56980f9129e29f42ed803716261c74397852908f6253c09483f31dee276c2fd8493162e178458c405180a2006c06cc0371155014601b80511c7e00dc7208ad303761d4c49a8c631c862124490851d1c3101460a1803702ba0364028808f0bb6053400c8c2e81b303643f980d482bb005c0a1c03701f2181c53e814d011e050c531414d808201f20a1c037003e2a5a028c037180a301c3a98935171a3024008847106f20efc028804102863bf207cc03715a62bbc01680f901b10516562801919ad050e30380190c35047e00c8ce682030b940f140f9806e03e453185db14fa04ec08040f9806e2c4c1f280f91276292206ac03715de38646ee801717d616d40d98539190204ec06a40d98fe60362080c03701ff1f3452440f980f600dc3038a7c81b3011c01b8aef1c32005c5f5869d0f8e3a8206ac3a916e90266225809881a70f1c01a40bd89a23d5a04cc2570db5021e01e80370716021c0b7822c80cb1fcc70c405f88921a6202cc6f51d65015e00f8d2080a30f8445f83ba806f015c01b84910e9e1f544b0895f07123d4c05280ab0cce1304028805914a222d4322405989820262028c057006e12441c4874f0faa199c20884c100be257c05580a5000a016402880f90eea16d4016899e80bf015c01b895f01560294248838912c21f543a786670982017c032809980a203e4307884c80cb015c01b849107121d3c3ea866708220f6c30e405f80ae00dc24883890e9e1f5433384110982257c05580a5000a25847a983db008e0164028877500be125c343405f80ae00dc4af80ab0faa12443a786670712130400280a508220164028877501f216d44b08f5300be00640128acd0a2e28fa02fc057006e257c05587d509221d3c333838909820014052841100b201443ba80f90b6a258402f802502b9017e02b803712be02ac3ea84910e9e199c1c484c1000a0294208805900a21dd407c85b50aba00940a140598c16117c21b84fd0ba609e4400834106020e640f185f904160a9a028c6c90d7e0f2a01bc05700a200dc032803f1206004c069809900a200dc02b803f1206004c03280d300b202ac02f853305860b8417385bd06a602f402b8ed9043a0fa44b3809f098e3c2404340d381fe27ba04cc8270672339202fc0510156015c01b8ed903b227c4203803d083900de02880ab00ae00dc15d895d091a05142a5803f00be0264412821306de03641674099806e015c02880ab12ba05142a5848d01aa0d7404c861e80bf014401b8057007e02ac4ae81450a960edc24682bb00f61d041ac82ce806f00dc04c811e806f017c02889ef006e026406982131359034e4f780ff1b9631ac7108e4b04f6394a02fc09900ae0144055803f00f620444f780ff023e38ec02f8e20806f014402b82e9007e27bc481810101fe005406980370a96117c1db880a820301441b7826b100a02ac42183250765026602880ab00ae05fc4128439034600fc4f78811090e123406c84e900ae05fc01f881100a221a405588250872068c06c814d13de1234243847b061a0dbc1d682bf02f20edc2858101013227945048c2d13da04d43c7410181560402285c02508710406080809996922cbc5a5809908a2251c36d4439861a015c02880ab02fe209401f89ef1022121c246821301b210e4274c1450a96142c167c2cf044d10e606c803f06de0afc11383db087238d4568889f0ad910e627484390c86125c2cc85a31ac9084e246805700a202ac412820b0b6e084c3c488a90d2d145e56e86ff1549142e055845f11b113a60808b60887304045b342cf870a0b3c072430d91f60c321abcd0700322bb2186c17f00a2205429285b68427241c43e86c502b60a7c186417f80a227bc23d817f04261fcc00d8a9505260d5a109c17f00a227bc1098057028a03542a5848d0fe60d74171cad1003233920bfc8fb00a227bc1098057028a10e406ac05705da073c0bf835905c6035221cc05113de015c10981450a96123440a835d80ae014401f8903041616dc2da88a9010a0a7c26d8aa911b9084e02884390426068c069835d008d13663cd8cdc86bb0c641ae82fd804a006c550426184c2092a109c05101fe0d4402b803f00a210e407f80d30426047417e84d91c6a21ac56881bb0fc5084e1c2821289b3014402b80ff01a6011c01f820509ae0ef41ed8213070d10e621c8051015625740d180ab08f6034c26c804681a70bb440b87df10de034a26cc0251a0e344c68684d70c8600c4373862888730144055895d00a2205407fc057041616dc2da851709ee03fc1158866872f00646784357961e00c458542e38156) (ReplayFast.packedGroup 6 0x6cc02e815706ba01943ad836c82af082c023803f040e13dc15389b9061a044e10581ad036600fc35a8575031a07940f182d7021a044c0888157113a1512153c20b008e06b42ed82a70d6a03d42ba874f0e4e15140b8889c854f31fc0778c2c81cb0e9c07288b901ca0e9c13082eb054e03e42ed8c9c854f163466c40e5874e0a9c1dd82a7074e0bac01f820b000e0aac07283db061a03c41d942a780ba0bac1d3826101f20a9a175c3a704c200fc00382ab0e9e082c08382790c66137400a84fb09f223f2153c05d0bb60e9c01f80070556082c0d88281035a06cc0c78255193e0a9c0ae86648557082c28c81b106860aac175805a875b329474085db1bf108ce1d382611db208ca1d3c1db007e082c34e85b50a320a7c209817305c2093418381e284c30afc13083a70bb625fa1d3c4a11919098613083a707fa32421d3c261057e176c45d4261857e00fc10582610d3a16d414081b3031a07940f182d7047e0e9c637426180ba0f2c13084d10b6a06cc2ed83cf004e0ea435e83ac879f33d410d83a919e63b645a04075807e082c083876104f218cc4b9807509b9098602e85db04c239c21e5c05d0bb60d4473243bb95ca006467c43b395d6006468143ad9cae3b645b543a7804e309a1b7c0271a510db667c8539185d0d7664c85391ce50d6600e8a9686a3009c67b431d804e34aa186c74319ed0b060138d128533009c3dd427b8be61a4414f829902b6156a132c6a30af5098600e8aea84b711a41b940e58e4e14440d8826509ee08c4044409f8aa218341d380e480eb152c257809f011101763c6827b00ea1fac03a805d057e1f0c0ed80471bde22bc1608ed71bb901d617a87c500ea017415f8047063a0c34130825b065700fc10582070b6a1a7435a8519053e05cc2e382e1083e180c46e430d9b861024186431d80ea017415f83510583195404783e90e3a275c39784b711e501d63e282c100ea373412d8dc280eb017405381db0be61dcc03a830d98aa376c6fa828919a90b0602e830d103637340538ed90582370a186c05d03b60bd2167c54302e1016e105863300b6248c0b6851902e501763c6805d04f700dc3d241ef8d0a103a02ec1ef00ba1dcc02382f7002e15bc56141ef8f5607bc15f805d1162011c15c827b0f6a0c34167801b04b50c3662a87971bb50bee417869c857301946f7427b80ba0afc02388b103de0ae4047827a8583034c5a942b985b60b0415c85e918a908ce0478233068509ee32f827a85730b046f984cf074637d20f7c2bf00ba37f462c8d5903de378c22482fb1bed07be6fe8d591bee0b0404787b280bb1eac15f822d00ca07bc167822d057e07bc02e82b884b7060c6df405d8212010412d8065061a017403ac0750e96295a03ac017178a1af45c2405d80ca082c34e828100ea0174167ca730d7a2afa03ac2cf09ed017610585190c6616d434e8041020e0c7426d877d0cd201742378074861b0194130cde30d7a316212dc01508de001c55f801904b507be11682bf04c200340f784d885e3007c54541ef8e26019208dc00d08aa19ec105854709ee0b0c059892303de3c8c08d426185e2098415c82f180ca136417880d314790bc600b82f700ca010410585b507d223744f9808885d31b0c190892f05510b3e229892285870ddc3ec86c30e9e255a15fc78d0f490ae600d82b883b7082c49281cf10ce0a7c0ed85b48577120c37042858416023c2888284819b003406642b5888e16ba10dc3df04350a9e1058215020e09e4497897309f21372145c0030e8d0a165168a1284f72b0c00d8dc284f300fc105810705ca235409742618e322aea116cac300323352110c44b0cc10876304832a84270f2c2a68541056904a614d826081f304a407c8213003201942ed865f186d084e00b801917021d4c4dd4143801a00e41e7888e825303e4094806481f3050c07c417f829a011a0aec22b0aae08fa07cc7f301f2019400c865f1a25051600f873e81f303e403241298c0e04a207cc65f0fe62be207ac06501ea1e4407c80b700ca006c32f8b2481f302dc00d8065016e03d40a2815d008e008407c802508ca00f403e8a6e82bb0b6c7744145963e275430b8a87029a2ae207cc65f14d902de05b89ad01ea051422a800d016e019411b80f9002e0d0c4fa8c1e828b03e405b81451c9606ec07a8065126a14e4729801718d611c45eb80111f0a0efc4f1870e828b02dc07c801700ca08dc2a3865f183d03e605b8adb01ea019430b8607008e053454240b781ea03e439783db016e01940a280f1072d051630380f5016e03e44a7814513ea01920a2c019186d03e607c80b7028a094c29c823b037618f20a2c0f901ea0514032865f17b231b400889e30e0903e6303814501ea019411b80f90a8e197c5cb4145802e02da0a1c0f900c902de032814304a614e40bd823b047a06440d9828105220a14145821905e206bc47f8add0d623ed42cb816b1e2e1aac222844301fa1a0405b414380ca03d407c81298cbe2a1a07cc14d0e0903d607a806501f204a400d802d164a13442328a8500423d5c2bb8a6a8253006c147806509ce008432f802d150e29b450b87cd149d03e607a89a901ea006c07a806515f22bcc1108a9081eb03d406c802d00ca074422480f900f61f345b384d116ca045459f40f998d631b44958481184903d640a80d98fe6)) (q (ReplayFast.packedGroup 6 0xea43a58b44809b2d34550804d1a5503e630485cd125e238206fc0090282037a022c0f9057a011207cc023008901ee00b807a808b011417a407b85e2295a022c04500f613c206ac489075502de26e854b09f6087a03dc119008b1cc406a804501f202dc4e881e90ce600b45fe80bd172201ec59540f981f22ff2022c1d503f627440f4811b040e0804304868b10420e1c022838d038a0da43bc8162840f07a407a8c010d5a2e9208dc6750ce600b408d8b93017a01ec59641fb83aa02de05b81e9806e01945fc40b7816e07a40fd84930c8e286c5f441fb81ea2fa44a78607171507a60ae85dd0cf902de0d18bf3180605741d180b683ab00dc07c8bf9180629845fd86750c0e2ffc5c581d502a22fa20eac471029a18ac02340d583aa07ec00b802d03d22c2c0328673017a007c06a8a3883f7005c0f483d10e9601920eac1d5028907be00b8b2282a306ec1ca815083d3007c55041d583aa1c74397852908f600dc0ae83f30746276441080f5088217ec21582791d6a178475c41d5802e075407c8b0a83ab03e45878b090b3a181c1408a7b0bbe05fa0e3c00d123d05c60d981c682bb00dc4a7871d0e5e276c428415b95ca0c7c56f414b851605fa08dc67517fd046600f87a6820f13d43c6820b007e1a742da828103660cf411f408f884a046202dc003006e0de41ba8459083e0ec2021c059006e109402181070232010c02c8037020e39c47378e6b1ba2023c02d803f0416011c26b87cb0b69016e10589b70ec2016a08cc7550d6d041e27a8043811e016408c80a9008e029401f820b020e00dc0d8811106820c94197889103c6180408283db082a07ec1f685230086094c24b82cf192d046612e81190416041c02c80370ec206c41a185b50502016c03d81b30a72279c11f411984ba082c083876103620a0402d8047068601ec2ef82ce82270f7c18b410780b200dc08380a501c9041e0478059006e00fc3c68de71bd637b402e81d91bb2061c1488cd281cb1e3402e8de6811f08b4105803f0d3a16d40d98111064a190202dc03f000e082c28c869d04c2056c02d407595ea0064687407387be18da02cc07300b201d4051824501b101d6039805900ea00b40728109011e041c72d408f8e7a023a072c07300ea082c11981ad03660164016804701ca396c08d83a90b75039603980750466016403285db0c9901d60398075022604640728e668233044c3da8074822701cc1588059008e0464050814b0bb6044a0a5c5db0c3504664c88e668227009c646410780ca00b474840d980ba37e203ac1d500e70164002831f00ea041c10585b5036601cc05180a70812057402388b713460cac749853b1d2d01ce03a869d0502082c28c85b5020e016418f8003000a0a1402388b7054e044c06c874f0e4e07a408c820702e2076c0b9860103ea052c0f18073060207bc04640d98b6a06cc105831f000a036472f853b1cc1036618f80d905b63a4c2678e968227044c74c42a79b9e177c6f14285820e016418f853701420c7c0ae85db0a79057602e8de08247272c730410780ea0164002873d041616d404784f7046208ac082812303c501d602c831f00ea029c048815d116e102424d81071d1e3a246828e8b05563a32083c059063e057408382c082bb016403a80a7000610240ae8725050a01bc15342ab8902190c07888cb07b60cdc30042a7822a3a9a142c00300de34520aec05900ea10240538047057213543d4815c80eb016418f8285054e0a1402c831f00ea0aac6ec85db18fa02843da80468557016418f82ab057e28ac68642bf8f1a0c7c01388f9008e02842ed8c2885571e3402c831f0bb631fc68380a108fe22dc2174075850a01d402c428580b2000c14282ab1cca1c4c73842ab857e016414284790556134417582db047a095408485a105f6006408a8307011e28b4580430780063abc238871706f10bee0018d1d08e20de41df80ea85d7011c2ed80a10d4230aa155c2bf050a11e402c85db191602843da8a08850b0164155828513721ea41a842858556016415c84d50f520aac15c82bf004e0b6c08480591a4a10cc7738d291a4e0a1423880ac85730aac18e802709a63b6c6a042ab857e016415c82ab0f0e28ac3c942ab8556016215cc2b9055a011c05082cf804e176c61b42b9804e176c31a42ad80061c4a03ac31f00e90aae0138894854f13b472b42799d76019474340e59d0223e4739405980b20394105803f00f606c40d6807903b700fc10585c7127a2374167860082bb109c1b741139cc6044c07c413b802201ba02cc1db00b1041e0138d070f5a343203ac2991d1d0166072803d00fa0574105813b00ea06b41a181b30466041c13c80651d223ad402c8b7c84f30ea45b74233857237520eac4a71d550576072803d00fa01d450b80070b6a0aac0d9810702ba1eac0ea82ad076602f45208b730e062dc20eac3a916d1057603a80e5007a001c155820b0b6a041c27b822b03c60b5c17d41199e3a0b5425c8544820f1d3c01e8a17041608cc13c81070dbe137409281190bc613e40f18307011901d603a84f50ead01d601e820b042a0a9c288869d0b6a01d4140815d03a90a9e072813b068509860d88111065e08ce01e89c7010a24f40d641578e4e1d84100892f02e503961d3826101ca08cc15383ad054e011c0ab8dff0f6a375a153c20b035a) (ReplayFast.packedGroup 6 0x992034c1b313ed00e601c826b00d201fc00187bd0342032430882ab10b501fe136826b1086093417382e102e6215c30980c711d901a601c826b039e068c03f8087063e0604126800105ce0b84041812902e607b44408225046201a2041c26b049a020c421408780fe09843ed803904d609840d381cf0036292458c86ff155d020e49880c7055215244b5407f807209ac13081a300fe23d44ce81a3007209ac03f81a700362be40698a4280ff004c31f88a501c60b4c064404b821e1d741b5403980fe04ec01c804b0106008400d89bf146a02f4536408380fe09843fd407f809601fc09d80390036009418c82fd15121bfc51c407f827600e443481030372066449287e5010601fc14d808710b501a62e380c0807300ec43481f30016069c2b18121007201ac118817305ce0904106832d06ca0274127854b0185012e025806911f50666176819910cd06e617680410206087c43482ed124a1f7c4c0406984c204ec0d1801300d207cc01d8121034e158c43482b100720ae43cf81c900d6027417387e5048101a609d8261002601a40e5863f04ee098c137829d003606e43a38a7b161a226c58741cb80360984009813b00d209dc0f8826f053a06e43a383188373282455c80d31475012e13088f504c204ec00980290096072c15c82bd002609845068ea516ee3bbc23a8724809704ec0d1804b0562069a025c261009606e431f41dd83ba092214ec2ed0581012e13081a3057e012c423822510ce006c5838a4916320a7455742c1814e010409742bf84c206e60f2801b03710af60d3812103e600ec131879f00720b9c0358241041a1d2215cc551074a2332158c263002604840f9803b108e08c401c806a855721942ba81d4854f152425e82a90fe90a5e0ae86a885131354504428582da021212fc01b14f9072e12f81cb033d09e6169873d122202cc1da42779e861372034c47700d20de2137c5930b2a0de2136c1ed03922202130c029006e23c201cc03900160bb44348563124a090410f832d02e5096e5f68bef11122fc2122cc1f0db63052116c38d027d05fe1d88541096a138c42941558026247a09dc13b02fe0552076c3f101da108a09dc13b02a9059e0698b4282ab05540b341df8c4610ba0aac1df014605520efc22d03be003c0ac8563034e09443fd87e504ba09043cc824483bf003c0ef825b04bb00b410a425b845a009468b8b4712a62a5a122ce6715ca0bcc73940c5801e028406241df845a1fea0aac00f04d2069c0aa815903be0582116c31f001e097210fc1ed033a08940f1416182c2054a0efc00f04de0fac0cf41618d8e05820bfc03f1021059e02a88fa829707dc0ce405580aa052c09d8054829700fc0ec413b806e059a02ac22d063201540ef813b0c2a0efc122821e827718541df86cf02fd015602a813b002202bc0a580251a5633dc6938893042a3b9c16d863482970044051825a80ab04ec0a58055004a34c454b857d19f1097610a80e882970044074803f0296001a02ac05501d1096e10a89be843f087c12e42338e9e1b741f48178845b062409d41b994922c5458c894b160d05a6296838a82cf00840b4413b834600843e2813b045a074a09dc13b04b6059c38581a30466004401f80af000e05340dc80251a62330416d832709ae34820dcce7f1d062b943b2862d03720f9c2c441678276059a12dc13b129e0a3209dc25b04c200440a6813b1412135421684410cae12541df838d0cfe009409f8d2284c323040088025029a098212dc25b129e04ec2ec425b929e096a130c747199509760148eaa84b700a4289424581d605fa119c0110146055413488a5034e0fac07141d3880a207c0ba822b03a508b6238851d103e185413b857501c2175210fc03704f1081e00682c284030d8443f41ff920e14520fec059060907ee01b89da83d3004c3b741d5806e14120a1c54b0285040e053810281eb062407a4051831201420e2c54b076d05d613b81fe808b06240224107820e0132021c0430099016602c804c82c725b414b415d8896165a038c40f00e1051629f831a8277134409d411b88c60ba203dccd7006e334a026c04d05ee013403d411580ba3362026c11b022a013401b84ef1745046e02680370dd50456011804d003e005c01b8a92809b01340a28ba7028a1d7c026c15d008a051408a804d02c6046c23e8bb082c7051408a8ba482bb051408a8ba3028a04545d2865f17610456026831f008a17cc0a286c1090205740a2804d008a0a2408a893f09a6134460e8047172e09b40e7415d828a013418f80450be63004601848117fa0a24018893f17160a041d08bfe828b007c02687850a021dc208dc31f0be62eba026c535009a13c40268831008a19540ae804d0ffa011432a811b17562ec45d48a53037628745d2411b8d82120400c842f14da134453041198a4e05d2026c119008a013432a8144809b01340ae855f009a046c0aec72f073e1c740ae852907ae096c24c404d808a013415181af036223a410481e104921cdc4c4866d0ad21d9a026c045009a046c7508e9b1d223a7c2f283e5099606cc18b88b7031a07f40f288668237007c6868d130e96341a026c04d131a007c6908d2d1a5e0ebc69a404d809a007c69f8d290e963512026c04d003e350432f8d24809b007c022804d001a11d402386170f09013602685e50366)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee5688a590e962b72008c18901160044036809d0e9e00fc11983e9042a278c2358095008e0de41038509044e0e142a282d5011a094405d863b02d6393205dc16b15b902de5e8893517a9022e036809d031202d404580b701aa02ec70b85971c4502ee0c480b50176060c0658c6d04a602e467840d5806e110443a889914261824165835310c502ee0c480b515a2318412984490172339205bc815018200b450b8189016a02dc10080bb0d161aba05dc7cd16ce194c5b140b796b61b8c71c868b070e0e343f8408b831201b405a80b7011602ec0a88ad101971af453a40bb9c6a1af463240b78312385c70d8965143a388a045c18900da02d4016808b019602ec0208037001205040a280b70955032e50b80bb81761bd471a80bd1c9902ee5ad8b5f109228fa045c189016a00dc0458046816b00dc0328e32813f06242978e490c762b62045c10901de272437c8ce880db02ec04f809d019601b40458e271c62034c5ac800d0e25022e0368e310312022c71682550c5a05dc34685a512fa011c14084410bf623dc26382950c49022e0c4822918be094c35c8191008e07ac05481c716b101b6036808a80ff118c07c800300fd01b63d6818911f2011c03680b50fd2062447c804701520f7c31b80cd16c62d7c49a8a3e816b1fa405480b480db062403687e90312175c114852f047608f418a82d9031e06441598219004e058a036c1cd071a0e0c23d886d00da214a065c09d0cde032c71881830cde03547148151159d0356713866f078638c40c480d51c5a095432880eb08521104228804716b2037c62f40d5878638c40c480eb008e02a43ff80f88197022c0c2818911f2011c50083c30ca2086c1b38441098e0e3447b8b5d019617bc32c8e3e8197390c43987591dcd02760c48043013a24b205dc6191c49027604e8189008603d417140b587be0fe44b7409d8312010c3bf81890086027405a80bb18be338c39d8e2d045211c425180ca816b02d443d8619004e08a467887ad19cd02d607180b5004e008c6128cf1173a094c3c58113007e064416b8234813b0624021809d01a9038e6338253091608ea06ac71f18be02ee12982f919c502d6630825305f2339204ec189008602bc04e8e2b1c6e3874728891b078621840c280eb16c22f4c3768a16813b0624021809d016a389470a8e271c62029440183c30ca203ac5ac844101be011a05ac1890086196c0c4804305be339415d8e3c813b0624021809d004e3394671836319c1027e43d8e2a813b38c43568ce28117007456e408781aa10fa040c4d1051101fe23187ef06ee3d4c20b8a31076225d4068406b903a20142f6826711c21732033c0371da2022c0b680ac8043008409d85ca80430c64035802110b6019c0058955006e1af43fd4067941a23ea031c74f00c50086035885b003600dc00580210276068c0f981a7024200940338aa1108e08c454b84d11dc23d22035c85b006e006c45680251472034c5504067801607cc01d81a7024209d4423823100d5018e23682068073057c10e402f923e1fbc231845d01520f340bf8376804304ec017851b027600bc03f81a30072019c031800b006e009461489550ca20084087406383e604842df863f0ab224a4031884680ff04ec017807f0102021c64f8b39056a31fa043c01b150617dc53b4081827600bc28d813b005e004c03f8747004a021c0408006810f010400d8a7081031d1c00d889680ff04ec0338037005e097a033c029027600bc4a24063806e027c379402f84c200bc005803b00c6019c75b80811d2a0c7c003406780720984031802f00ce01fc18f803b0016001a03fc4511ce6095c2d28eba80cf00e41308063005e01fc033808104423a62040c02900c600bc0f980390276068c090863f03d2158c4948241003626fc13e855301022bec397884680cf019c748407f83e639cc72c844b0c7e09442d28e7c80c70984031807f0d7a079a03fc02f0052018c2cf81f3007204ec0d181210c7e07a42b18929048209f42a982110102211c39788b280c7208c130802f00c6095c03f829704c200bc014806304ae01fc225813b007200ec0f9800b0346048431f81e9043e211c22a85970a2501fe01d800b00ce00940038ea102d61a52033c1f3001600e409d81a3024218fc494884708aa0a32031c1a3027600e4130802f0052018c22580670b2e398a033c03904c200bc005809c80c707cc0058e671cb6048431f85631252211c04f807e805f018c2c18261005e018c4ce845100ce006c15a8a4680cf16bc5be4063805e018c130801b162a1af457a406380c600bc0148261010e009403388231a11021e01c801b15ca1af456f4063805e00a413080390276021c05a882316e900be0178583005200bc03182610fb602d6012801b0896095c09c86a70d961704286828f050612942008485016a03f2031c039096200be017802500362a72017c06304c200a40178025115a019e225825702721a9c1e386cb0b82132426683b9051e006c0d28663094a05ec200833f06fa019c2d3856a805f0984031801308e61d1c0174063803600e41308ae50896165c575402f8896165c12b81390d963b8c26482870176170c17f802f0279016e031805a813f004c04f839f1199027600d8ae50e262baa043cb3316de1af45b440838016052a03fc7f70de610640e4819d045e) (ReplayFast.packedGroup 6 0x311c2258db10b2e2822019c13b026a08dc00184550066153c369844b0f7100ce0538047004200cc327413b814e000c09d4135814e000c09a813b9b5a1154556413589021a9c05180a70006311c22a80271881022e3a382e2809f04d4027403381160a8c019407789021a0a02fc077002e007c1778aa11512017c54b412f80ee008c37587a68253382418f8e02824b39a45b58e571cca0e3c2d4411b961a1f3452540758952268403a80990e1230a2070c017161a2b8c5838a9502362a1422580e08243112c462411b8e1212043538a7e81e70d041978332807b00f4107828481cf008402a827e81c31b2c079842a81bf29d400c8c2481a317fc2bc405b805e0b5c0f4830304160344002823f050206ac0df805b0651034600982148163216c38f406b90b62342017c06b08c608a401b826101a202c442f88530fa602a402280e501c200bc20e85cd0aea0482068c0e704c203440358463045200dc06f811b0a7e150c2908371008a039407083d50836048206fc4b501be220a08dc0d10275039e13080d100d6118c01b8657008603e2017c0df01a200dc19a800301ce00bc42940e79106034419a80030fde105c01b84b50761034606880df815200dc114815501ca01ac42d804481a3118c51880df01a20c84247811b01cd037e5188883006e037c2478951024903ae0758d5e824b118c01b8993145e1daa073c88301ce282c4c940e789d6141c1a240df806e217c4298003005f00bc092406b81be01ac09440df81be04bc133846301ce202c21882a8827b348c1c98a948253037c231888701ce14840558037066a220c2718a311209037e097846304ce037c25d80e7096e17344bb837281bf04a406f8463110e039c290813b806e1272097c463110e174c4ad8804825302ac0aa8463110e039c01b85f3009a1d8413d898a81bf02ac0aa81cd0c12037a047c037011d049e3938082824b02a420e843482330f0c1bf410b90ce042c2bd4113806e2b3c01b882c8127024c0f140bb81763c72087c3bf045903ee0978119024d03e6022871a81df008456940d7838618c442540b98ca22e92045c9070546092c0d7824900060b740d04033917a09ac43880330361012e279804d011627444838237022604cc025825104d2098c09280f901722e9c5298ba101f6035c5d440b9825229ac0778b95021e02e207cc1c3117a03e44254129825230145f685ab14ca02e45c7412982661b6c087862d04b5049602685b9128228341c681b3024a1b044458706809701340258941036616e41c68a0d022604cc04581250252222c3604129809a012c50689ba824b2ebc4458ba88097012c0f2804d022604cc4e88907024a0a7c0fb88310d4a04cc3ae858e824b012c02681af032a103401688308097013448381a10c7e066c001800b001e012c0d88203048d012e02681c30366044c11b8281024a043c0e8804a824b04cc07788e517d9045e32286e503a9044e045890704d6044c07a806311da03242e786850a060d6a07ac31109c20e22045c907011603d2089c26b0386090c425819b03ae093207ac0f503fd040e187865d07e615044fd864481fb249c42c893281f3042c13240f5854622f2077c04d17e207fc5ed40e38b7205c44a040df8156118c42f896f074a17340e285b080d702ac42f846305da01aa06ac03709e502760e0809c819700dc2dc805881770b34168819e8107002c36684ff010502de0138e30816b009c702405d80ba371a04fc04501c9027639b819a812f0164083804d01560e9a045c2a30692080c0d8408980421f1203fc1b7036a2c7a038cc3700aa344a031c0c90c7d014e031805319e1018e6718ce10022018c0388a8c80c7018c6124071801e09741a74011999a08dc008405399c6014c674807f199a004c03884410cae12541df838d027e33aa03fc237008901c667180370f06339a031c03719ce1af46724053806e339c67289f519e101160c4809d00c6016401b81070eae00e602285b503661a740c48059006e1c9c105810700a608a401c81db015201c428c8059006e118c03f885f09ee17b41a689fc80a701140c481070072062402c80370b6a06cc34e87270416076c7a9801500a6063c12a862680a7016423384c500a6055c2f684f70b9a0d3431740398312041c02c8037008a16d40d981bd007201c61fd818e8073016410581bd0a321a7401f8071054a13dc0fa8a1303c6031c01c878080e316d401f820b012e104c1158923020a0224054812502de045c21e89c300e1018e0088e07013e2d54706808b1c06018c01b8e0903d6261c70589f51c25027e008808b1c0602740318acb001a115404f8e0f1c1618ec00b8259179e316c3a783e908d6081a04fc0111c0e022c701809d00c62b2c01b8e091c1a06241d18e0b1c26165c37b86ee811700440318e07006e38240c18e1280c72344008c347013a01b40458011031202d4031809f074607ec38e83230e5d027e05d8017170e1d4c5e84063831202d403183a30e3a14bc23d809f016e27d41cb40b79c721a9c630409f94ea2b741aa8ad880c70fa40c480b70196081c03184410a5e027c31d85a51c99032e065875303760ea459840cb98ca2d7c1298428816f0fa40c480b515a229d456e822101a6027c0318a3e8023022c036894f031201b405a808b002202ec05b851d0dee26ba05bc017016d)) (q (ReplayFast.packedGroup 6 0x397405180af1cea1d1c325402d8056109400880330006018c016808b00b200e40248e6b1cde12042158441012a043c1bc408b805a010c0458010805b00b4031802b084a00cc00280591282032c0d981c1071a0e6c05180af0142016c1fb81a9021a03cc0f182410ad6202451981050c2e1e742aa40a38056109401e805880c7010c015831f084a0044019812900b200e472f815b1cc2120400e8e570b3a0a0409185e6805b010c019876d002100ae0088025005a004403180270055023e0018834805700ac019808e805702940548037002200ac62f8c4118a600e464a84df192d00ae01580a3006e1b5400840a3814a02a401b801101ca00e40518d7f1d1a137c74740a3807200dc01780a9002202c412b80a281633abc6c784df1d6100ae0588251014a00dc00180b301ca20a40d0819f034e07940d98037015202d40158d8d15561c0c6c540b5948a2de43818b7a816702a401b80031b82357c0d081a703ca00ac5ac40b1816202a401b8e3105c60f0c07540b1814a00dc0728039014700dc008823b0522127a045c033016901f6019806c805b00b4008804311bd01a60d0819f03ca01a2029c2f9002100e60018829000a04c403b819d0342161c014834104ea0c040f181a90a9a084c2958398805b00440138011095a004401c8019005900e602c8053007200f2029c053009e00b60168aee80e7130c25c838880a7016402980510079016e0ac80ce80a701644a081b3009e01640018829002200cc5728b11162e2c5414888e4809f00640084049804e0042021c025002100ae1e4804e8047005c55740118046004428f802a802300ac00880030086012441481191a4501260158011004204641714043805617bc25f402b808634540118d05063e1e8c00880030066008402988291a3225e44bd8d1b078614041dc86510ada0f741f1844f089a00aa021c011000600cc0108053105201240118037005a342c0218d11022e15443428d0d02061a7410585b50d3e0b1407b825101ea17446874043804600b40218cbb014230a40088d07152200dc6848d13002e1344069813917422d0c0938d0e808700dc0088033021202b401cc159005304c42fa40118052008c01980111a0a00dc02c8a910036014a008c029009200cc18f802d00f61e8c12984210022010c0198038805300cc083878d06f60124019802900d90126019802319e60c7c390804880a305d43eb851c8047022c02880330006008c21280ad00aa016c672805910520fdc6928d23026e168c09e81b30ad5016e03e8023811601440198023014602b2011c051016e02c40118d2501660b8a011c051016e02c400281d9006601143c6808b004602ec65c8cb7198a2e6402d820b00e6090459e40bb80a2007454d88f9053102c60288033008a1e341bd8003105202c205bc02900a1022e02880a906b20144001807d1a4a022c3c6802105c620a4059cd23027a008c3bb84e51749022e045805080fb0144001801d0e262a82028c00300a2345403e87a10e26347a03ec0510066345467a828b1a2e1e8c0178d1d1dc60b6c68f405180a2000c019802100a620a40028037019625041ce80bb007a01f41fb8209021a078c4c78083088202ac21680811a56185c66540ab815634ba041c00308c20de201ec941006e00cc056803d021a0b940df403d8066250401b80ad007a01fc0e08003010614fc0a181f90716115c095814904dd020e03f89410382032c1cd839d000605e4059812b010607c40f9826e8107000c00281a103c6030c05f8209010502ce298816880ff032c1cd839d00063d0c07e403d838204c40018005041601c40df877d007a07cc344407183e20402028c0330166014c02a8115006602cc029805506c2000c05b845500e2014467b8d2313aa30b2038cd0300e201fc29c4051816600cc029883b000602dc3898050816f00cc059805300aa33d42328c2a816700cc00281a300b201140ec811480a7014c66f40ab80b2345c69680a781961ccc4a040a3803a100a045c02900c501de0f885f480df04bc279406380660112024ccf9006e33d2019c063009200cc00d806f1525018e03b808b0c2e018c0c480a7008d022e0248033067101de055804900661e52037c029009300cc02480ab19ce0c7c67080a700063394302806e80c701dc010804905c601dc01080330092018c11b85eb0ace134c09c871104d6069c67880d3167d01de01980a30229018e0198049015608dc67380210d7500ce0248025006602ac46f4033804a012401980a705c61c140138025009200cc18f80a7000638543a38046806700940198049014e02ac001886904d61ef40d086050122077403180c905c60a9c2b982a10662246415585710936128c01388c701e2232c2c88e2a80c700cc024800304d606843de822b004a0c7c711806304f202da019c02500921c44019831f014631740538d5d0272135471140338066000c024802501150126055800500b204c4483886902e60b9c14f8209026e09240c981e2806700cc0538722806700cc05180a7004e02cc0248d9102423102024c0490896029c09c842b090202046de40498146029c0558237189a01dc149804901c60162059c0a3014e08dc09a8c41016621dc23d892b141104d62258139085611ec05980a701561c92059c0a7016615141af80468067028c053813b0066) (ReplayFast.packedGroup 6 0xc402280130016006468981671a1100e6018804500260d5a019c031008a004c0058aed14862bbc0698af8806300cc0188045001600e401f86bd15fa0b7c589403f95f60e045834039807219cc58340398ce603fa019c005000201140058039041606b40d881950066078c19281da807300c400b8019174e112405c4031800a00040228013000604c401881c3109600e42da813703c205cc318830901062654177805f00322e02018c0450026002c001804f007e00c41ff8c7c8063000c022800b0026013c01f81890062016459b82f3146d016648d83c50ada1f82027cc9b18fe2ce42f88a7a807f001402280130016000c01f8c81166a321464183c712020f8430b81e5171200cc61f403f8786011400580030f9a2cec2b68a36807300e404e40318a1e323a007c1030aa200dc08b4003808a000c01d804e80070114007804b008a03140028045007e003c001834b058e016a001c045007e0164007807d03e2101431f806f0062000a01fc03f009e011201fc04504e609a401f8045000a0944067805d850208ec3984059808a003c028c04b009b00dc037404987a6026c06d80ec808b0114002804d00ee016401b809e808b0014026803f00b202bc03b8007006e109404b8045101e01ea01cc0390bfe0cec1e040338262082c015809d0ef900be5718e59072231c2002c71f00660b8c0178005008e185c41e4005805e00cc41e8049000a053402e4049808a0b8c0248815040a0f0c1718035005d0126017804900a20b8c01a8204809305340088a3f107a2cc4017820505da0104019818b0e220124492801f04a201e431d82af07462d7a028c3c705c500be01788e2806720f40c48033000a004c02580c0806700bc08f80ee805f044c43d8051005e00dc043803280a30b7c171402f810a1c44017808b011a196c0428711005e00dc38d8051039e09444928281040a0b8c00e83c300ea04b456d8ad5031e06cc03f408d806e03e4045c0850e22014433b826b039d01460458051006e234a028c08705c6030410286ff00a1022e43d8047011e0b8a042c03705c6021438d887b01160234023808f91f20812046c5b300820bb449281cf003e0944060808d04fe1ce4049408d85c60f7c18483f90539022e01b80f9010b0214043c0c1003a00fc00380131599014600e8051147d0216171801d0182014448d8a3e8007000c06e4083800603ea03fc003010d01f6001816080ef000c1d340758006061a039c003142d01c60018a2480db000c4e6406b8006053a034c0031285019e001824a80c7000c20640618006060202dc00302a5014e00188e680a3000c412404f80063c12025c0030429001e00180068093000c12640438006116c2e884b7087500f60ca81f1026e05ca01cc1c101a100ce38d823700d900c60398f1c805b07b403b402b808201c2013c0d50095007e00187dc8023000c0664005902a030400288a1102900160018215001e0b8c328844901bd000e0158011063e000c02187e70022000c02182e300d21a4a001c003003e00ac0088481009e109402c8049011e070406584c3006600e401e811103620c9400281e30ce21c54041401f8006007c050804f0072012401582ad0c2e36f200fc04f0056109402c800300a2028401c802714123b142d68ec88007004400f800300720044360802b084a016400880490072000c04781c1005a03d4018802709021c24029813304a21c542e84003809e00cc0248039007a04441a0800303620c94197807f00561094056812b04de051c02c80050cd6019a027c027005a00ac01c8049007a06c4140842500b2023c0e080f5022e1a1402787c10ba1013e0198049007200f408881b10056109402c802d022e1544047832f000a016c04288dd038201cc342800300c60684030808d009d018e01e81b10502018a02dc02b084a012401c802d00b5013e01c802b084a00c4013831f00e900f60278049005a00ac212803d0072016e08b85510205013e015842500b200f401c805b009e023c0188027063e083c0df827500e900f6019802b084a016c0568059007a0122031c2510476009a029c053004d016e015842500b2023c0d4805a809f00ac2128059011e013c0d480ce809f00ac2128059000607c40d040398056109401c80588063004400c804f00d600c401680391639013e021802b084a01640314031806200b40278b1e80d7010c031c02d0f92004201ec0a1007900c6013802b00220a442408031002200b436b4049805a012403187af0021018e031804908160042031c02b084a018c02c8049004e004401c807d1d5a120414885e703be01aa03ec0630056009c21280590072012400886ad093d01a6156802a80c7010c03480630e2101a602480431c5600b4015831f1c2a009c21280330006001403e871b03a602b4034825104ea09c411e82d7043e022c0f2877d0181022e01585a3000624042c583bf0c421cd2034c00300d101f6021807d004d01ae01387f90021018e02180490056009c2d68221108100b60248011008600b4001806308aa1b52031c04300560c7c01687e7002100b60158425000620a402c4027805610940088033004e00b40128128805b00b400184550066009c035402d805a00cc4678010804f00b40158425002200cc00180591052018c0138e6880c700cc015831f005a000c21280591052))) (q (q (ReplayFast.packedGroup 5 0x15406c82fd0d362c1c3948b7c8013005c3bd4007800a001c00b800b0002088c000885b00020c64000802106c2002402580150da2011c17682b70d4a046a004c01300e619cc0014007802e00140038aeb15ca2ba457186bd017a13440018a41099600240258a5a800f00040028089000200640038009004711940014007803200ec0034019802e008c5898017000200845248b0700ca280400c402380020c64000885b0f9a05945274019800a006200ec1e50215006642e8000802f0984000401390b60002007c29b0c1e01c2005c8ad0001001600d80008007172c000c00b000600040228005005200b440c400b808a000400280030d9a04c400981f1000e0104005882900de0dec01b80f5001e19c43e785d50882005c0558019085a020436c40199536029c54c4017802e00dc3594017885a2314040880680270114000800500061b34030800b02620684128827502e6082402e81b08007000c005c0010095000e00580130032000c386802300ae002c26b83bd07ca1c02001c0190026000c0be81ef002e269c55c40038032004c001890f003202040018013099626ca00cc0010082001a001c0130016000402280051052000c04080190342067c0f8802d037e009c07081390039009e14f80628033004c01382170031009e1288355003b000c3a58648803302040058091000a0114098800110520fc40018139193a326c31685a311ad004e00280450262000441483f10016000c0138133002600a401681a104a20c2c00380410122006400e8bdd17160884601401d803a2f041ec8b96803b169400e844b17210076268862d0b4a235c22585a3171d00660488c07181a27a445f862d11ad004e09980270026006400e8c0b171a2f7c6028c0d0bfa095c365862d0592178200ec027003a112c0ae824504ae2f9200ecb970e261eb432f803507862f9a00ccc0117f62f745c5809917f1004e0998c0718322f8c60780991721002e0288001800a006401b80010b6a01ba000c00500720114009802b000a070c01e8001003200dc018800b0006078c16b81b1050208fc0928561003a00bc56f891b148100ae01e8033005500f601f8005008a04c401e4033807e00140228131032e09d4347402b80320114002803f0016035c0cd803300a600a41a080430056076c0264043808a001400c803f01ae00cc02980290086066c01b80130016000c098820b03c206a4024804f02f21f4431c806b0625013e034848f140500ce00c8005000200dc2e885cf018e00cc0f1403f800a14640028039803200dc019c20b00dd00c60008005008a04c4483886902e608241738137032a078a00cc0390066) (ReplayFast.packedGroup 3 0x4c0008021000a0e7c38e89d7096e075400783a30029001600483ef00060004044804b001a00040058005161208e4523400b80020bf400081a30042047400581b70e55002e00b84d1031e063412881cf01221fb42c28034801303a40004003802600040108009008e005c49281cf04a20bb400f80010042015406c80030016099c00c839f031e06cc00e81908033005c010801b03fa063a005c0170042015406c81a303f6039c1a683f50df61efc00540098012004a00ac5ed00da039c033400b8036005c0fe88331629002600b8009009600340008055004203640058005149207f41d4400b802e012c00680010042)) (q (ReplayFast.packedGroup 1 0x8a002c0890001000e0018001000e23ea001c0170026000402a8003000a152c2a1839b09ba00441f48009053a02fc0e740098042011c35a89be800b) (ReplayFast.packedGroup 0 0x2009400080070aca00140048003137a0002004c00100aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28945 : (runProg 6 (evenMask 217) (s28945,get4 s28945 0) p28945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h75 h85 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u168 := (R Z3691 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s28945 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5476,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1169 u21 21),(R Z6600 u125 125),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2041 48),(R Z7150 u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3074,(R Z7566 u125 125),Z3074,Z3074⟩⟩,⟨⟨Z336,Z5767,Z336,Z336⟩,⟨Z1360,(R (R Z6760 u68 68) u119 119),Z1360,Z1360⟩,⟨Z2205,Z7250,Z2205,Z2205⟩,⟨Z3394,(R Z7714 u119 119),Z3394,Z3394⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),(R Z5992 u68 68),(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u96 Z1546 96),(R Z6853 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),(R Z7351 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3885⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6264 u75 75) u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1774 3),(R Z7037 u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u54 Z2748 54),(R Z7445 u101 101),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z5179⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5576,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1221 32),Z6668,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R Z7173 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,Z7595,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z437 65),Z5812,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R (R (R Z6778 u68 68) u75 75) u125 125),Z1399,Z1399⟩,⟨(R u48 Z2243 48),(R Z7270 u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3512,(R Z7753 u125 125),Z3512,Z3512⟩⟩,⟨⟨Z654,Z6048,Z654,Z654⟩,⟨(R u32 Z1580 32),(R (R Z6879 u68 68) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R (R Z7370 u75 75) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4904⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6328,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1850,(R Z7058 u75 75),Z1850,Z1850⟩,⟨Z2840,Z7468,Z2840,Z2840⟩,Z5247⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5681,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1281,(R Z6720 u68 68),Z1281,Z1281⟩,⟨Z2136,Z7193,Z2136,Z2136⟩,⟨Z3211,(R Z7614 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z489,Z5848,Z489,Z489⟩,⟨(R u32 Z1432 32),(R Z6797 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R Z7300 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3660,(R (R Z7813 u101 101) u119 119),Z3660,Z3660⟩⟩,⟨⟨Z702,Z6132,Z702,Z702⟩,⟨(R u96 Z1643 96),(R Z6921 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7394 u75 75) u119 119) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z5058⟩,⟨⟨Z1017,(R Z6420 u101 101),Z1017,Z1017⟩,⟨(R u54 Z1927 54),(R Z7081 u125 125),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7492,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5284⟩⟩,⟨⟨⟨Z287,Z5728,Z287,Z287⟩,⟨Z1337,(R (R Z6740 u68 68) u101 101),Z1337,Z1337⟩,⟨Z2169,(R Z7219 u101 101),Z2169,Z2169⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7695,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z508,Z5869,Z508,Z508⟩,⟨(R u85 Z1497 85),(R Z6830 u68 68),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R Z2344 u125 125),(R Z7322 u75 75),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3858⟩,⟨⟨Z739,Z6208,Z739,Z739⟩,⟨Z1712,(R Z6967 u119 119),Z1712,Z1712⟩,⟨Z2646,(R Z7415 u101 101),Z2646,Z2646⟩,Z5101⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z6528,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨Z1990,Z7122,Z1990,Z1990⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7527 u119 119),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5377⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1185 85),(R (R Z6616 u101 101) u119 119),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),Z7155,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3080,Z7581,Z3080,Z3080⟩⟩,⟨⟨(R Z349 u67 67),Z5785,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1372,(R (R Z6764 u68 68) u75 75),Z1372,Z1372⟩,⟨Z2218,(R Z7256 u125 125),Z2218,Z2218⟩,⟨Z3432,(R Z7733 u101 101),Z3432,Z3432⟩⟩,⟨⟨Z618,(R Z6004 u68 68),Z618,Z618⟩,⟨(R u96 Z1557 96),(R (R Z6857 u68 68) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),(R Z7355 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4763⟩,⟨⟨Z883,(R Z6288 u75 75),Z883,Z883⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7043,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7454,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z5186⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5603,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1236 96),(R Z6696 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7178 u75 75),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7599,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z450 65),Z5816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1408,(R Z6783 u68 68),Z1408,Z1408⟩,⟨(R u48 Z2254 48),(R Z7277 u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3564,(R (R Z7775 u101 101) u125 125),Z3564,Z3564⟩⟩,⟨⟨Z666,Z6074,Z666,Z666⟩,⟨(R u96 Z1601 96),Z6894,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),(R (R Z7375 u75 75) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4929⟩,⟨⟨Z967,Z6340,Z967,Z967⟩,⟨Z1865,(R Z7062 u75 75),Z1865,Z1865⟩,⟨Z2865,(R Z7473 u125 125),Z2865,Z2865⟩,Z5259⟩⟩,⟨⟨⟨Z263,Z5692,Z263,Z263⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z6724 u68 68),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2145,(R Z7198 u119 119),Z2145,Z2145⟩,⟨Z3226,Z7620,Z3226,Z3226⟩⟩,⟨⟨Z496,Z5855,Z496,Z496⟩,⟨(R u96 Z1446 96),(R (R Z6805 u68 68) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2300,(R Z7305 u75 75),Z2300,Z2300⟩,⟨Z3716,(R (R Z7817 u101 101) u125 125),Z3716,Z3716⟩⟩,⟨⟨Z707,Z6148,Z707,Z707⟩,⟨(R u96 Z1647 96),(R Z6926 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),Z7401,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z5063⟩,⟨⟨Z1028,(R Z6436 u119 119),Z1028,Z1028⟩,⟨(R u54 Z1943 54),Z7088,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2988,Z7498,Z2988,Z2988⟩,Z5304⟩⟩,⟨⟨⟨Z293,Z5739,Z293,Z293⟩,⟨Z1341,(R Z6745 u68 68),Z1341,Z1341⟩,⟨Z2176,Z7224,Z2176,Z2176⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7699,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z518,Z5914,Z518,Z518⟩,⟨Z1504,(R (R Z6835 u68 68) u119 119),Z1504,Z1504⟩,⟨Z2348,(R Z7326 u75 75),Z2348,Z2348⟩,Z3862⟩,⟨⟨Z748,Z6228,Z748,Z748⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6982,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7421,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5133⟩,⟨⟨(R u54 Z1113 54),Z6548,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2010,(R Z7129 u101 101),Z2010,Z2010⟩,⟨Z3031,Z7536,Z3031,Z3031⟩,Z5391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5504,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1199 u119 119),(R (R Z6628 u101 101) u125 125),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2061 112),Z7160,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3092,Z7586,Z3092,Z3092⟩⟩,⟨⟨Z377,Z5801,Z377,Z377⟩,⟨Z1376,(R (R Z6769 u68 68) u75 75),Z1376,Z1376⟩,⟨Z2229,(R Z7261 u119 119),Z2229,Z2229⟩,⟨Z3437,(R Z7741 u101 101),Z3437,Z3437⟩⟩,⟨⟨Z634,(R (R Z6026 u68 68) u125 125),Z634,Z634⟩,⟨(R u96 Z1561 96),(R Z6863 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),(R Z7360 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4854⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6300,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1822,(R Z7049 u119 119),Z1822,Z1822⟩,⟨Z2795,Z7459,Z2795,Z2795⟩,Z5192⟩⟩,⟨⟨⟨Z159,Z5644,Z159,Z159⟩,⟨(R u96 Z1244 96),(R Z6710 u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R Z7182 u75 75),Z2110,Z2110⟩,⟨(R u54 Z3167 54),(R Z7604 u125 125),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z471,Z5826,Z471,Z471⟩,⟨(R Z1412 u75 75),(R Z6787 u68 68),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u48 Z2261 48),(R Z7291 u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3615,(R Z7795 u125 125),Z3615,Z3615⟩⟩,⟨⟨Z670,Z6092,Z670,Z670⟩,⟨(R u96 Z1605 96),Z6904,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),(R Z7380 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z5007⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6364,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1869 u68 68),(R (R Z7067 u75 75) u125 125),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2892 u118 118),(R Z7478 u125 125),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5263⟩⟩,⟨⟨⟨Z275,Z5706,Z275,Z275⟩,⟨Z1307,(R Z6731 u68 68),Z1307,Z1307⟩,⟨Z2156,Z7202,Z2156,Z2156⟩,⟨Z3235,(R (R Z7629 u119 119) u125 125),Z3235,Z3235⟩⟩,⟨⟨Z500,Z5861,Z500,Z500⟩,⟨(R u96 Z1456 96),(R (R Z6810 u68 68) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,(R Z7310 u75 75),Z2312,Z2312⟩,Z3761⟩,⟨⟨Z720,(R Z6168 u125 125),Z720,Z720⟩,⟨(R u96 Z1651 96),(R Z6938 u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2481 112),Z7405,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5068⟩,⟨⟨(R Z1039 u68 68),Z6496,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1971 u101 101) u118 118),Z7101,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7513,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z5309⟩⟩,⟨⟨⟨Z297,Z5744,Z297,Z297⟩,⟨Z1348,(R Z6749 u68 68),Z1348,Z1348⟩,⟨Z2182,(R Z7240 u101 101),Z2182,Z2182⟩,⟨Z3333,(R Z7704 u125 125),Z3333,Z3333⟩⟩,⟨⟨Z531,(R Z5956 u68 68),Z531,Z531⟩,⟨(R u32 Z1521 32),(R Z6842 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2360 48),(R (R Z7331 u75 75) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3874⟩,⟨⟨(R Z773 u75 75),(R Z6243 u75 75),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1756,Z6986,Z1756,Z1756⟩,⟨Z2672,(R Z7436 u101 101),Z2672,Z2672⟩,Z5144⟩,⟨⟨(R u85 Z1126 85),(R Z6568 u125 125),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2026 u101 101) u119 119),Z7135,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7542 u101 101) u119 119),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5557,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u32 Z1212 32),Z6648,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),(R Z7168 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3103,Z7590,Z3103,Z3103⟩⟩,⟨⟨Z383,Z5807,Z383,Z383⟩,⟨Z1388,(R (R Z6773 u68 68) u75 75),Z1388,Z1388⟩,⟨(R Z2238 u75 75),(R Z7265 u101 101),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3455,(R (R Z7747 u101 101) u125 125),Z3455,Z3455⟩⟩,⟨⟨Z648,(R Z6040 u75 75),Z648,Z648⟩,⟨(R u32 Z1575 32),(R (R Z6868 u68 68) u125 125),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R Z7364 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4899⟩,⟨⟨Z926,(R Z6318 u101 101),Z926,Z926⟩,⟨Z1844,(R Z7053 u75 75),Z1844,Z1844⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7464 u101 101) u119 119),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z5217⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5652,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1255,(R (R Z6715 u68 68) u75 75),Z1255,Z1255⟩,⟨(R Z2131 u97 97),Z7188,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3203,(R Z7609 u101 101),Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5833,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1425 32),(R (R Z6792 u68 68) u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),(R Z7296 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3619,(R Z7801 u101 101),Z3619,Z3619⟩⟩,⟨⟨Z692,(R Z6106 u75 75),Z692,Z692⟩,⟨(R u32 Z1627 32),(R Z6909 u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),(R Z7386 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z5052⟩,⟨⟨Z999,(R Z6388 u119 119),Z999,Z999⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7075,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2962,Z7486,Z2962,Z2962⟩,Z5267⟩⟩,⟨⟨⟨Z283,Z5723,Z283,Z283⟩,⟨Z1327,(R Z6735 u68 68),Z1327,Z1327⟩,⟨Z2164,(R Z7214 u125 125),Z2164,Z2164⟩,⟨(R Z3260 u125 125),(R Z7689 u101 101),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z504,Z5865,Z504,Z504⟩,⟨Z1473,(R Z6815 u68 68),Z1473,Z1473⟩,⟨Z2328,(R (R Z7316 u75 75) u119 119),Z2328,Z2328⟩,Z3829⟩,⟨⟨Z735,Z6176,Z735,Z735⟩,⟨(R u96 Z1655 96),Z6962,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2485 112),(R Z7410 u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5072⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z6508,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R Z1976 u118 118),(R Z7106 u125 125),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3005,Z7522,Z3005,Z3005⟩,Z5363⟩⟩,⟨⟨⟨Z308,Z5748,Z308,Z308⟩,⟨Z1354,(R Z6755 u68 68),Z1354,Z1354⟩,⟨Z2188,Z7246,Z2188,Z2188⟩,⟨Z3340,(R Z7709 u101 101),Z3340,Z3340⟩⟩,⟨⟨Z573,(R (R Z5966 u68 68) u75 75),Z573,Z573⟩,⟨(R u32 Z1532 32),(R (R Z6847 u68 68) u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),(R Z7346 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3879⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6257 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),Z7003,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7441,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z5152⟩,⟨⟨Z1138,(R Z6588 u119 119),Z1138,Z1138⟩,⟨(R u48 Z2032 48),(R Z7145 u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7548 u119 119),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5480,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1175 85),(R Z6602 u101 101),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2044 48),(R (R Z7151 u101 101) u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3075,Z7578,Z3075,Z3075⟩⟩,⟨⟨Z346,Z5779,Z346,Z346⟩,⟨Z1362,(R Z6761 u68 68),Z1362,Z1362⟩,⟨Z2209,Z7251,Z2209,Z2209⟩,⟨Z3395,Z7715,Z3395,Z3395⟩⟩,⟨⟨(R Z614 u75 75),(R Z5996 u68 68),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1547 96),(R Z6854 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2386 112),(R (R Z7352 u75 75) u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3886⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6268 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7038,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u54 Z2749 54),Z7446,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z5183⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5583,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1229 96),(R Z6670 u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,(R Z7174 u75 75),Z2079,Z2079⟩,⟨Z3121,(R Z7596 u125 125),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z440 65),Z5813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z6779 u68 68),Z1401,Z1401⟩,⟨(R u48 Z2247 48),(R (R Z7271 u101 101) u125 125),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3514,(R Z7768 u125 125),Z3514,Z3514⟩⟩,⟨⟨Z656,Z6062,Z656,Z656⟩,⟨(R u32 Z1582 32),(R (R (R Z6880 u68 68) u119 119) u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),(R (R Z7371 u75 75) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4910⟩,⟨⟨Z936,(R Z6334 u119 119),Z936,Z936⟩,⟨Z1852,(R Z7059 u75 75),Z1852,Z1852⟩,⟨(R u54 Z2841 54),(R Z7470 u119 119),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z5253⟩⟩,⟨⟨⟨Z247,Z5682,Z247,Z247⟩,⟨Z1283,(R Z6721 u68 68),Z1283,Z1283⟩,⟨Z2140,(R Z7194 u101 101),Z2140,Z2140⟩,⟨Z3222,Z7615,Z3222,Z3222⟩⟩,⟨⟨Z491,Z5849,Z491,Z491⟩,⟨(R u96 Z1440 96),(R (R Z6798 u68 68) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),(R Z7301 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3672,(R (R (R Z7814 u101 101) u119 119) u125 125),Z3672,Z3672⟩⟩,⟨⟨Z704,Z6136,Z704,Z704⟩,⟨(R u96 Z1644 96),(R Z6922 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2474 112),(R (R Z7396 u75 75) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z5060⟩,⟨⟨Z1019,Z6423,Z1019,Z1019⟩,⟨(R u54 Z1930 54),Z7082,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7493 u101 101),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5293⟩⟩,⟨⟨⟨Z289,Z5733,Z289,Z289⟩,⟨Z1338,(R Z6741 u68 68),Z1338,Z1338⟩,⟨Z2170,Z7220,Z2170,Z2170⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7696 u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z509,Z5870,Z509,Z509⟩,⟨Z1498,(R (R Z6831 u68 68) u101 101),Z1498,Z1498⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7323 u75 75),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3859⟩,⟨⟨Z740,Z6212,Z740,Z740⟩,⟨Z1723,Z6968,Z1723,Z1723⟩,⟨Z2647,Z7416,Z2647,Z2647⟩,Z5116⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z6536,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1991,(R Z7124 u119 119),Z1991,Z1991⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7530 u125 125),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5381⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1186 85),(R Z6620 u101 101),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2050 48),Z7156,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3082,Z7582,Z3082,Z3082⟩⟩,⟨⟨(R Z352 u67 67),Z5787,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1373,(R (R Z6765 u68 68) u75 75),Z1373,Z1373⟩,⟨Z2223,(R Z7257 u101 101),Z2223,Z2223⟩,⟨Z3433,(R Z7737 u119 119),Z3433,Z3433⟩⟩,⟨⟨Z621,(R Z6008 u68 68),Z621,Z621⟩,⟨(R u96 Z1558 96),(R (R (R Z6859 u68 68) u101 101) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),(R Z7356 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4773⟩,⟨⟨Z894,(R (R Z6290 u75 75) u125 125),Z894,Z894⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7045 u101 101),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7455,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z5188⟩⟩,⟨⟨⟨(R u3 Z113 3),Z5624,(R u3 Z113 3),(R u3 Z113 3)⟩,⟨(R u96 Z1238 96),(R (R Z6698 u119 119) u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7179 u75 75),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3158,(R Z7601 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z452 65),Z5823,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1409 u75 75),(R Z6784 u68 68),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u48 Z2255 48),Z7280,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3572,(R Z7781 u125 125),Z3572,Z3572⟩⟩,⟨⟨Z667,Z6076,Z667,Z667⟩,⟨(R u96 Z1602 96),(R Z6897 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7376 u75 75) u101 101) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4932⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6344,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1866 u68 68),(R (R Z7064 u75 75) u119 119),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7475 u119 119),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z5260⟩⟩,⟨⟨⟨Z267,Z5696,Z267,Z267⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6728 u68 68),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2146,Z7199,Z2146,Z2146⟩,⟨Z3228,Z7621,Z3228,Z3228⟩⟩,⟨⟨Z497,Z5856,Z497,Z497⟩,⟨(R u96 Z1450 96),(R Z6807 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2303,(R (R Z7306 u75 75) u125 125),Z2303,Z2303⟩,Z3758⟩,⟨⟨Z714,(R Z6156 u119 119),Z714,Z714⟩,⟨(R u96 Z1648 96),(R Z6929 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2478 112),Z7402,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5064⟩,⟨⟨Z1030,Z6440,Z1030,Z1030⟩,⟨Z1946,Z7089,Z1946,Z1946⟩,⟨Z2991,Z7499,Z2991,Z2991⟩,Z5305⟩⟩,⟨⟨⟨Z294,Z5741,Z294,Z294⟩,⟨Z1342,(R Z6746 u68 68),Z1342,Z1342⟩,⟨Z2177,Z7225,Z2177,Z2177⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7701 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z519,(R Z5922 u101 101),Z519,Z519⟩,⟨(R u85 Z1506 85),(R (R Z6838 u68 68) u125 125),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2350 48),(R (R Z7328 u75 75) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3863⟩,⟨⟨Z749,(R Z6240 u75 75),Z749,Z749⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6983,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7422 u125 125),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5137⟩,⟨⟨(R u54 Z1114 54),(R Z6556 u119 119),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2021,Z7130,Z2021,Z2021⟩,⟨Z3032,Z7537,Z3032,Z3032⟩,Z5407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5505,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1203 32),Z6632,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),Z7161,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3093,(R Z7587 u125 125),Z3093,Z3093⟩⟩,⟨⟨Z378,Z5803,Z378,Z378⟩,⟨Z1380,(R (R Z6770 u68 68) u75 75),Z1380,Z1380⟩,⟨Z2232,Z7262,Z2232,Z2232⟩,⟨Z3439,(R (R Z7744 u101 101) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R (R Z6028 u68 68) u125 125),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1570,(R (R Z6865 u68 68) u119 119),Z1570,Z1570⟩,⟨(R u48 Z2405 48),(R (R Z7361 u75 75) u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4875⟩,⟨⟨Z920,Z6306,Z920,Z920⟩,⟨Z1828,Z7050,Z1828,Z1828⟩,⟨Z2796,(R Z7460 u125 125),Z2796,Z2796⟩,Z5197⟩⟩,⟨⟨⟨Z160,Z5645,Z160,Z160⟩,⟨(R u96 Z1245 96),(R Z6712 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2113,(R (R Z7184 u75 75) u119 119),Z2113,Z2113⟩,⟨(R u54 Z3175 54),(R Z7605 u101 101),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z472,Z5827,Z472,Z472⟩,⟨(R u32 Z1418 32),(R (R Z6789 u68 68) u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2269 112),(R Z7292 u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3616,(R Z7797 u101 101),Z3616,Z3616⟩⟩,⟨⟨Z671,Z6096,Z671,Z671⟩,⟨(R u96 Z1606 96),Z6906,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),(R Z7381 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z5028⟩,⟨⟨Z989,Z6368,Z989,Z989⟩,⟨(R Z1870 u68 68),Z7068,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2946,(R Z7483 u119 119),Z2946,Z2946⟩,Z5264⟩⟩,⟨⟨⟨Z277,Z5707,Z277,Z277⟩,⟨Z1315,(R (R Z6732 u68 68) u75 75),Z1315,Z1315⟩,⟨Z2158,Z7206,Z2158,Z2158⟩,⟨Z3236,Z7630,Z3236,Z3236⟩⟩,⟨⟨Z501,Z5862,Z501,Z501⟩,⟨(R u96 Z1457 96),(R Z6811 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,(R Z7311 u75 75),Z2313,Z2313⟩,Z3762⟩,⟨⟨Z721,(R Z6170 u75 75),Z721,Z721⟩,⟨(R u96 Z1652 96),Z6946,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2482 112),(R Z7407 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5069⟩,⟨⟨(R Z1040 u68 68),Z6500,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z7103 u119 119),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7514 u101 101),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5312⟩⟩,⟨⟨⟨Z298,Z5745,Z298,Z298⟩,⟨Z1350,(R Z6750 u68 68),Z1350,Z1350⟩,⟨Z2183,Z7241,Z2183,Z2183⟩,⟨Z3335,(R Z7705 u101 101),Z3335,Z3335⟩⟩,⟨⟨(R u3 Z532 3),(R Z5958 u68 68),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1522 32),(R (R Z6844 u68 68) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2361 48),(R Z7343 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3875⟩,⟨⟨Z774,(R Z6244 u75 75),Z774,Z774⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6988 u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2673,Z7437,Z2673,Z2673⟩,Z5145⟩,⟨⟨(R u85 Z1127 85),(R Z6572 u101 101),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z7136 u125 125),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7543 u101 101),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5558,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1215 32),(R Z6652 u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z7170,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3104,Z7591,Z3104,Z3104⟩⟩,⟨⟨(R Z400 u68 68),Z5809,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1390,(R (R (R Z6775 u68 68) u75 75) u119 119),Z1390,Z1390⟩,⟨(R Z2239 u75 75),(R Z7266 u101 101),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3460,(R Z7750 u119 119),Z3460,Z3460⟩⟩,⟨⟨Z650,Z6042,Z650,Z650⟩,⟨(R u32 Z1576 32),(R (R Z6870 u68 68) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),(R (R Z7366 u75 75) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4900⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6320 u101 101),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1845,(R Z7054 u75 75),Z1845,Z1845⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7465 u101 101),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5221⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5658,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6716 u68 68),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7189,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7610 u101 101),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5834,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1426 32),(R Z6793 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),(R Z7297 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3620,(R (R Z7802 u101 101) u125 125),Z3620,Z3620⟩⟩,⟨⟨Z694,(R Z6108 u75 75),Z694,Z694⟩,⟨(R u32 Z1628 32),Z6911,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2467 48),(R (R Z7387 u75 75) u125 125),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z5053⟩,⟨⟨Z1005,Z6392,Z1005,Z1005⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7076,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2965,(R Z7487 u125 125),Z2965,Z2965⟩,Z5272⟩⟩,⟨⟨⟨Z284,Z5724,Z284,Z284⟩,⟨Z1330,(R Z6737 u68 68),Z1330,Z1330⟩,⟨Z2165,Z7216,Z2165,Z2165⟩,⟨(R (R Z3261 u119 119) u125 125),Z7690,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z505,Z5866,Z505,Z505⟩,⟨Z1485,(R Z6816 u68 68),Z1485,Z1485⟩,⟨Z2334,(R Z7318 u75 75),Z2334,Z2334⟩,Z3830⟩,⟨⟨Z736,Z6196,Z736,Z736⟩,⟨(R u96 Z1656 96),(R Z6963 u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2487 112),Z7412,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5077⟩,⟨⟨(R u85 Z1076 85),Z6512,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1977,Z7118,Z1977,Z1977⟩,⟨Z3006,(R Z7523 u101 101),Z3006,Z3006⟩,Z5368⟩⟩,⟨⟨⟨Z309,Z5749,Z309,Z309⟩,⟨Z1355,(R (R Z6756 u68 68) u101 101),Z1355,Z1355⟩,⟨Z2189,(R Z7247 u125 125),Z2189,Z2189⟩,⟨Z3341,(R Z7710 u101 101),Z3341,Z3341⟩⟩,⟨⟨Z588,(R (R Z5968 u68 68) u75 75),Z588,Z588⟩,⟨(R u32 Z1533 32),(R (R Z6848 u68 68) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),(R Z7347 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3880⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6259 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,(R Z7005 u119 119),Z1765,Z1765⟩,⟨(R (R Z2677 u114 114) u115 115),Z7442,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z5160⟩,⟨⟨(R Z1147 u118 118),Z6590,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2035 48),(R Z7146 u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3052,Z7550,Z3052,Z3052⟩,Z5453⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5494,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u85 Z1177 85),(R Z6604 u101 101),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2045 48),Z7152,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3077,Z7579,Z3077,Z3077⟩⟩,⟨⟨(R Z347 u67 67),Z5780,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1364,(R Z6762 u68 68),Z1364,Z1364⟩,⟨Z2214,(R Z7253 u119 119),Z2214,Z2214⟩,⟨Z3397,Z7716,Z3397,Z3397⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R (R Z6000 u68 68) u101 101),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1549 96),(R (R Z6855 u68 68) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),(R Z7353 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4751⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6272 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z7039,Z1796,Z1796⟩,⟨(R u54 Z2750 54),(R Z7452 u125 125),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z5184⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5586,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1232 96),(R Z6672 u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R Z7175 u75 75),Z2083,Z2083⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7597 u101 101),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z441 65),Z5814,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z6780 u68 68),Z1404,Z1404⟩,⟨(R u48 Z2248 48),(R Z7274 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3515,(R Z7769 u101 101),Z3515,Z3515⟩⟩,⟨⟨Z660,Z6064,Z660,Z660⟩,⟨(R u96 Z1599 96),(R (R Z6883 u68 68) u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7373 u75 75) u101 101) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4916⟩,⟨⟨(R u3 Z944 3),(R Z6336 u119 119),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1856,(R (R Z7060 u75 75) u101 101),Z1856,Z1856⟩,⟨(R u54 Z2843 54),Z7471,(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z5257⟩⟩,⟨⟨⟨Z261,Z5684,Z261,Z261⟩,⟨Z1292,(R Z6722 u68 68),Z1292,Z1292⟩,⟨Z2143,Z7195,Z2143,Z2143⟩,⟨Z3223,Z7616,Z3223,Z3223⟩⟩,⟨⟨Z492,Z5852,Z492,Z492⟩,⟨(R u96 Z1444 96),(R Z6799 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),(R (R Z7303 u75 75) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3708,(R Z7815 u101 101),Z3708,Z3708⟩⟩,⟨⟨Z705,(R Z6140 u101 101),Z705,Z705⟩,⟨(R u96 Z1645 96),(R (R Z6924 u75 75) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),(R (R Z7397 u75 75) u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z5061⟩,⟨⟨Z1022,Z6424,Z1022,Z1022⟩,⟨Z1931,Z7085,Z1931,Z1931⟩,⟨Z2984,Z7494,Z2984,Z2984⟩,Z5298⟩⟩,⟨⟨⟨Z290,Z5734,Z290,Z290⟩,⟨Z1339,(R Z6742 u68 68),Z1339,Z1339⟩,⟨Z2171,Z7221,Z2171,Z2171⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7697 u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z510,Z5871,Z510,Z510⟩,⟨(R u85 Z1500 85),(R Z6832 u68 68),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R Z7324 u75 75) u101 101),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3860⟩,⟨⟨Z743,(R Z6220 u119 119),Z743,Z743⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6969,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2648,Z7417,Z2648,Z2648⟩,Z5122⟩,⟨⟨Z1095,(R Z6540 u101 101),Z1095,Z1095⟩,⟨Z1993,(R Z7127 u125 125),Z1993,Z1993⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7532,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5502,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1188 85),(R Z6624 u101 101),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2053 u168 168),(R Z7157 u125 125),(R Z2053 u168 168),(R Z2053 u168 168)⟩,⟨Z3086,(R Z7584 u119 119),Z3086,Z3086⟩⟩,⟨⟨Z353,Z5788,Z353,Z353⟩,⟨Z1374,(R (R Z6766 u68 68) u75 75),Z1374,Z1374⟩,⟨Z2226,Z7258,Z2226,Z2226⟩,⟨Z3434,Z7739,Z3434,Z3434⟩⟩,⟨⟨Z622,(R Z6020 u68 68),Z622,Z622⟩,⟨(R u96 Z1559 96),(R (R Z6860 u68 68) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),(R (R Z7358 u75 75) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4779⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z6292 u75 75) u125 125),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1818,Z7046,Z1818,Z1818⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7457 u119 119),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z5189⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5630,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1241 96),(R (R Z6700 u119 119) u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z7180 u75 75) u101 101),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z3163 54),Z7602,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z455 u75 75),Z5824,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R Z1410 u75 75),(R (R Z6785 u68 68) u101 101),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u48 Z2259 48),(R Z7282 u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3589,(R Z7792 u119 119),Z3589,Z3589⟩⟩,⟨⟨Z668,Z6080,Z668,Z668⟩,⟨(R u96 Z1603 96),Z6898,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R Z7377 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4993⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6346 u125 125),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1867 u68 68),(R Z7065 u75 75),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7476,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z5261⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5698,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6729 u68 68),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2151,Z7200,Z2151,Z2151⟩,⟨Z3233,(R Z7622 u125 125),Z3233,Z3233⟩⟩,⟨⟨Z498,Z5858,Z498,Z498⟩,⟨(R u96 Z1451 96),(R Z6808 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2306,(R Z7307 u75 75),Z2306,Z2306⟩,Z3759⟩,⟨⟨Z718,Z6160,Z718,Z718⟩,⟨(R u96 Z1649 96),(R (R Z6931 u75 75) u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2479 112),(R Z7403 u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5066⟩,⟨⟨(R Z1036 u68 68),Z6444,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1963,(R Z7094 u125 125),Z1963,Z1963⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7500 u125 125),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z5306⟩⟩,⟨⟨⟨Z295,Z5742,Z295,Z295⟩,⟨Z1343,(R (R Z6747 u68 68) u125 125),Z1343,Z1343⟩,⟨Z2179,(R Z7226 u125 125),Z2179,Z2179⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7702,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z522,Z5930,Z522,Z522⟩,⟨(R u85 Z1509 85),(R (R Z6840 u68 68) u101 101),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2351 48),(R Z7329 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3864⟩,⟨⟨Z764,(R Z6241 u75 75),Z764,Z764⟩,⟨Z1749,(R Z6984 u101 101),Z1749,Z1749⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7434,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5138⟩,⟨⟨(R u85 Z1122 85),Z6560,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2024 u101 101) u119 119),Z7131,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3035,(R Z7538 u125 125),Z3035,Z3035⟩,Z5408⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z5508,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u32 Z1209 32),(R Z6640 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R Z7162 u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3099,Z7588,Z3099,Z3099⟩⟩,⟨⟨Z379,Z5805,Z379,Z379⟩,⟨Z1381,(R (R (R Z6771 u68 68) u75 75) u101 101),Z1381,Z1381⟩,⟨Z2236,Z7263,Z2236,Z2236⟩,⟨Z3451,(R Z7745 u101 101),Z3451,Z3451⟩⟩,⟨⟨Z645,Z6032,Z645,Z645⟩,⟨(R u32 Z1573 32),(R Z6866 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R (R Z7362 u75 75) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4893⟩,⟨⟨Z921,Z6310,Z921,Z921⟩,⟨Z1834,Z7051,Z1834,Z1834⟩,⟨Z2797,(R Z7461 u101 101),Z2797,Z2797⟩,Z5203⟩⟩,⟨⟨⟨Z161,Z5646,Z161,Z161⟩,⟨(R u96 Z1247 96),(R Z6713 u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2116,(R Z7186 u75 75),Z2116,Z2116⟩,⟨(R u54 Z3176 54),(R Z7606 u101 101),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z475,Z5828,Z475,Z475⟩,⟨(R u32 Z1419 32),(R Z6790 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),(R Z7293 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3617,(R (R Z7799 u101 101) u119 119),Z3617,Z3617⟩⟩,⟨⟨Z676,(R Z6100 u125 125),Z676,Z676⟩,⟨(R u96 Z1607 96),Z6907,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),(R (R Z7382 u75 75) u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z5046⟩,⟨⟨Z992,(R Z6372 u101 101),Z992,Z992⟩,⟨Z1873,Z7071,Z1873,Z1873⟩,⟨Z2958,(R Z7484 u119 119),Z2958,Z2958⟩,Z5265⟩⟩,⟨⟨⟨Z281,Z5712,Z281,Z281⟩,⟨Z1316,(R Z6733 u68 68),Z1316,Z1316⟩,⟨Z2159,(R Z7207 u101 101),Z2159,Z2159⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7632 u125 125),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z502,Z5863,Z502,Z502⟩,⟨(R u96 Z1458 96),(R Z6812 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R (R Z7312 u75 75) u101 101),Z2314,Z2314⟩,Z3763⟩,⟨⟨Z723,(R Z6172 u75 75),Z723,Z723⟩,⟨(R u96 Z1653 96),Z6960,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2483 112),Z7408,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z5070⟩,⟨⟨(R Z1041 u68 68),(R Z6504 u101 101),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1974 u101 101) u118 118),Z7104,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R Z2998 u114 114),Z7515,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5323⟩⟩,⟨⟨⟨Z299,Z5746,Z299,Z299⟩,⟨Z1351,(R Z6751 u68 68),Z1351,Z1351⟩,⟨Z2184,Z7242,Z2184,Z2184⟩,⟨Z3337,(R Z7706 u101 101),Z3337,Z3337⟩⟩,⟨⟨Z565,(R Z5960 u68 68),Z565,Z565⟩,⟨(R u32 Z1523 32),(R Z6845 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2362 48),(R Z7344 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3877⟩,⟨⟨(R Z775 u75 75),(R Z6252 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6994,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2674,Z7438,Z2674,Z2674⟩,Z5146⟩,⟨⟨(R u85 Z1129 85),Z6576,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2028 u119 119),Z7138,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7544 u101 101),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5560,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1218 32),(R Z6660 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R Z7171 u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,(R Z7593 u119 119),Z3108,Z3108⟩⟩,⟨⟨(R Z404 u68 68),Z5810,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1395,(R (R Z6776 u68 68) u75 75),Z1395,Z1395⟩,⟨(R Z2240 u75 75),(R (R Z7268 u101 101) u119 119),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3467,Z7751,Z3467,Z3467⟩⟩,⟨⟨Z651,Z6044,Z651,Z651⟩,⟨(R u32 Z1578 32),(R Z6872 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),(R Z7367 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4902⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6322,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1846,(R Z7055 u75 75),Z1846,Z1846⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7466 u101 101),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5236⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5671,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6717 u68 68),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2134 u97 97) u121 121),Z7191,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3208 u118 118) u125 125),(R (R Z7611 u101 101) u125 125),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z486,Z5836,Z486,Z486⟩,⟨(R u32 Z1430 32),(R Z6795 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),(R Z7298 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3654,(R (R Z7807 u101 101) u125 125),Z3654,Z3654⟩⟩,⟨⟨Z695,Z6116,Z695,Z695⟩,⟨(R u32 Z1629 32),(R Z6917 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R (R Z7392 u75 75) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z5055⟩,⟨⟨Z1015,Z6408,Z1015,Z1015⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7078 u119 119),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7488 u125 125),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5280⟩⟩,⟨⟨⟨Z285,Z5726,Z285,Z285⟩,⟨Z1333,(R Z6738 u68 68),Z1333,Z1333⟩,⟨Z2167,Z7217,Z2167,Z2167⟩,⟨Z3264,Z7691,Z3264,Z3264⟩⟩,⟨⟨Z506,Z5867,Z506,Z506⟩,⟨(R Z1488 u21 21),(R (R Z6817 u68 68) u125 125),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R Z2342 u101 101) u125 125),(R (R Z7319 u75 75) u125 125),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3831⟩,⟨⟨Z737,Z6200,Z737,Z737⟩,⟨(R u96 Z1657 96),Z6964,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2628,Z7413,Z2628,Z2628⟩,Z5083⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R Z6520 u119 119),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨Z1980,(R Z7120 u101 101),Z1980,Z1980⟩,⟨Z3009,Z7524,Z3009,Z3009⟩,Z5369⟩⟩,⟨⟨⟨Z310,Z5752,Z310,Z310⟩,⟨Z1356,(R Z6757 u68 68),Z1356,Z1356⟩,⟨Z2203,Z7248,Z2203,Z2203⟩,⟨Z3392,(R (R Z7711 u101 101) u125 125),Z3392,Z3392⟩⟩,⟨⟨Z590,(R Z5978 u68 68),Z590,Z590⟩,⟨(R u32 Z1534 32),(R Z6849 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),(R (R Z7349 u75 75) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3881⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6260 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,(R Z7009 u101 101),Z1770,Z1770⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7443 u125 125),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z5164⟩,⟨⟨Z1148,Z6592,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R (R Z7148 u101 101) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3054,(R Z7551 u125 125),Z3054,Z3054⟩,Z5459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5499,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1180,(R Z6608 u101 101),Z1180,Z1180⟩,⟨(R u48 Z2047 48),(R Z7154 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3078,(R Z7580 u101 101),Z3078,Z3078⟩⟩,⟨⟨(R Z348 u67 67),Z5784,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1371,(R (R Z6763 u68 68) u125 125),Z1371,Z1371⟩,⟨Z2217,Z7255,Z2217,Z2217⟩,⟨Z3399,(R Z7717 u125 125),Z3399,Z3399⟩⟩,⟨⟨(R Z617 u68 68),(R Z6002 u68 68),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1556 96),(R (R Z6856 u68 68) u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),(R (R Z7354 u75 75) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z4757⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6284 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7040,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u54 Z2754 54),(R Z7453 u101 101),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z5185⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5597,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1235 96),(R Z6692 u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R Z7177 u75 75),Z2084,Z2084⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7598,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z449 65),Z5815,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1407 u75 75),(R Z6782 u68 68),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u48 Z2249 48),Z7276,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3536,(R Z7774 u101 101),Z3536,Z3536⟩⟩,⟨⟨Z665,(R Z6072 u101 101),Z665,Z665⟩,⟨(R u96 Z1600 96),Z6891,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),(R (R Z7374 u75 75) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4926⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6338,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1858,(R Z7061 u75 75),Z1858,Z1858⟩,⟨(R u54 Z2852 54),Z7472,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z5258⟩⟩,⟨⟨⟨Z262,Z5685,Z262,Z262⟩,⟨(R Z1301 u81 81),(R (R Z6723 u68 68) u101 101),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2144,Z7196,Z2144,Z2144⟩,⟨Z3225,(R Z7617 u125 125),Z3225,Z3225⟩⟩,⟨⟨Z495,Z5853,Z495,Z495⟩,⟨(R u96 Z1445 96),(R (R Z6802 u68 68) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,(R Z7304 u75 75),Z2295,Z2295⟩,⟨Z3712,(R (R Z7816 u101 101) u125 125),Z3712,Z3712⟩⟩,⟨⟨Z706,Z6144,Z706,Z706⟩,⟨(R u96 Z1646 96),(R Z6925 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2476 112),Z7400,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z5062⟩,⟨⟨Z1024,Z6428,Z1024,Z1024⟩,⟨(R u54 Z1934 54),(R Z7087 u101 101),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2985,(R Z7497 u119 119),Z2985,Z2985⟩,Z5303⟩⟩,⟨⟨⟨Z291,Z5738,Z291,Z291⟩,⟨Z1340,(R (R Z6744 u68 68) u119 119),Z1340,Z1340⟩,⟨Z2172,(R Z7223 u119 119),Z2172,Z2172⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7698,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z511,Z5872,Z511,Z511⟩,⟨(R u85 Z1503 85),(R Z6833 u68 68),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R (R Z2347 u101 101) u125 125),(R Z7325 u75 75),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z3861⟩,⟨⟨Z747,Z6224,Z747,Z747⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6970 u125 125),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7419 u119 119),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5127⟩,⟨⟨(R u54 Z1108 54),Z6544,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1996,Z7128,Z1996,Z1996⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7535 u119 119),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5503,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,(R (R Z6626 u101 101) u125 125),Z1191,Z1191⟩,⟨(R u112 Z2058 112),(R Z7159 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3087,Z7585,Z3087,Z3087⟩⟩,⟨⟨Z354,Z5794,Z354,Z354⟩,⟨Z1375,(R (R Z6768 u68 68) u75 75),Z1375,Z1375⟩,⟨Z2227,Z7259,Z2227,Z2227⟩,⟨Z3436,(R Z7740 u125 125),Z3436,Z3436⟩⟩,⟨⟨Z628,(R Z6024 u68 68),Z628,Z628⟩,⟨(R u96 Z1560 96),(R (R (R Z6862 u68 68) u101 101) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),(R Z7359 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4848⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6294,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1821,Z7047,Z1821,Z1821⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7458,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z5190⟩⟩,⟨⟨⟨Z158,Z5643,Z158,Z158⟩,⟨(R u96 Z1242 96),Z6704,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7181 u75 75),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z3166 54),Z7603,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z459,Z5825,Z459,Z459⟩,⟨(R Z1411 u75 75),(R Z6786 u68 68),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2260 48),(R (R Z7289 u119 119) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3614,Z7794,Z3614,Z3614⟩⟩,⟨⟨Z669,(R Z6088 u119 119),Z669,Z669⟩,⟨(R u96 Z1604 96),(R Z6901 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),(R (R Z7379 u75 75) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z5001⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6348 u125 125),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1868 u68 68),(R Z7066 u75 75),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7477,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z5262⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5704,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z6730 u68 68) u125 125),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2154,(R Z7201 u125 125),Z2154,Z2154⟩,⟨Z3234,(R Z7627 u119 119),Z3234,Z3234⟩⟩,⟨⟨Z499,Z5859,Z499,Z499⟩,⟨(R u96 Z1452 96),(R Z6809 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2310,(R Z7309 u75 75),Z2310,Z2310⟩,Z3760⟩,⟨⟨Z719,Z6164,Z719,Z719⟩,⟨(R u96 Z1650 96),Z6935,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2480 112),Z7404,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5067⟩,⟨⟨(R Z1038 u68 68),(R Z6448 u125 125),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1968,Z7096,Z1968,Z1968⟩,⟨(R (R Z2994 u114 114) u121 121),Z7512,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z5308⟩⟩,⟨⟨⟨Z296,Z5743,Z296,Z296⟩,⟨Z1347,(R (R Z6748 u68 68) u75 75),Z1347,Z1347⟩,⟨Z2180,Z7239,Z2180,Z2180⟩,⟨Z3331,Z7703,Z3331,Z3331⟩⟩,⟨⟨(R u3 Z529 3),(R Z5951 u125 125),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R Z1515 u125 125),(R Z6841 u68 68),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u48 Z2352 48),(R Z7330 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3873⟩,⟨⟨Z765,(R Z6242 u75 75),Z765,Z765⟩,⟨Z1753,Z6985,Z1753,Z1753⟩,⟨Z2671,Z7435,Z2671,Z2671⟩,Z5143⟩,⟨⟨(R u85 Z1124 85),Z6564,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2025 u101 101),Z7134,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3044,(R Z7539 u101 101),Z3044,Z3044⟩,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5554,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1210 32),Z6644,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),(R Z7167 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3101,(R Z7589 u101 101),Z3101,Z3101⟩⟩,⟨⟨Z382,Z5806,Z382,Z382⟩,⟨Z1385,(R (R Z6772 u68 68) u75 75),Z1385,Z1385⟩,⟨(R Z2237 u75 75),(R Z7264 u125 125),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3452,(R Z7746 u101 101),Z3452,Z3452⟩⟩,⟨⟨Z647,Z6036,Z647,Z647⟩,⟨(R u32 Z1574 32),(R Z6867 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R Z7363 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4897⟩,⟨⟨Z923,Z6312,Z923,Z923⟩,⟨Z1839,(R Z7052 u125 125),Z1839,Z1839⟩,⟨Z2807,(R Z7462 u101 101),Z2807,Z2807⟩,Z5211⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R Z6714 u68 68),Z1254,Z1254⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7187 u75 75) u125 125),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3181,(R (R Z7608 u101 101) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5831,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1420 32),(R Z6791 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),(R Z7294 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3618,(R Z7800 u101 101),Z3618,Z3618⟩⟩,⟨⟨Z680,Z6104,Z680,Z680⟩,⟨(R u96 Z1608 96),Z6908,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R (R Z7384 u75 75) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z5047⟩,⟨⟨Z993,Z6380,Z993,Z993⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7073,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2959,(R (R Z7485 u119 119) u125 125),Z2959,Z2959⟩,Z5266⟩⟩,⟨⟨⟨Z282,Z5720,Z282,Z282⟩,⟨Z1317,(R Z6734 u68 68),Z1317,Z1317⟩,⟨Z2162,Z7208,Z2162,Z2162⟩,⟨(R (R Z3259 u119 119) u125 125),Z7688,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z503,Z5864,Z503,Z503⟩,⟨Z1466,(R (R Z6814 u68 68) u119 119),Z1466,Z1466⟩,⟨Z2315,(R Z7313 u75 75),Z2315,Z2315⟩,Z3764⟩,⟨⟨Z724,Z6174,Z724,Z724⟩,⟨(R u96 Z1654 96),Z6961,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2484 112),Z7409,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5071⟩,⟨⟨(R u85 Z1070 85),Z6506,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1975 u101 101) u118 118),Z7105,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2999,(R Z7518 u119 119),Z2999,Z2999⟩,Z5362⟩⟩,⟨⟨⟨Z300,Z5747,Z300,Z300⟩,⟨Z1353,(R Z6754 u68 68),Z1353,Z1353⟩,⟨Z2185,Z7245,Z2185,Z2185⟩,⟨Z3339,(R (R Z7708 u101 101) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z567,(R Z5964 u68 68),Z567,Z567⟩,⟨(R u32 Z1531 32),(R Z6846 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),(R (R Z7345 u75 75) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3878⟩,⟨⟨Z777,(R Z6256 u75 75),Z777,Z777⟩,⟨(R (R Z1762 u97 97) u114 114),Z7002,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7440 u119 119),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z5147⟩,⟨⟨Z1133,Z6580,Z1133,Z1133⟩,⟨(R (R Z2029 u101 101) u119 119),Z7142,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R Z3050 u115 115),(R (R Z7545 u101 101) u125 125),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5565,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1219 32),Z6664,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R Z7172 u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,Z7594,Z3109,Z3109⟩⟩,⟨⟨(R Z405 u68 68),Z5811,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1397,(R (R Z6777 u68 68) u75 75),Z1397,Z1397⟩,⟨(R Z2241 u75 75),(R Z7269 u101 101),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3510,Z7752,Z3510,Z3510⟩⟩,⟨⟨Z652,Z6046,Z652,Z652⟩,⟨(R u32 Z1579 32),(R (R Z6873 u68 68) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R (R Z7369 u75 75) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4903⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6324,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1847,(R Z7057 u75 75),Z1847,Z1847⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7467 u101 101) u125 125),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5242⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5679,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6718 u68 68),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7192,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z3210 u118 118),Z7612,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z488,Z5837,Z488,Z488⟩,⟨(R u32 Z1431 32),(R Z6796 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),(R (R Z7299 u75 75) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3656,(R (R Z7812 u101 101) u119 119),Z3656,Z3656⟩⟩,⟨⟨Z697,Z6120,Z697,Z697⟩,⟨(R u32 Z1642 32),(R Z6919 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R (R Z7393 u75 75) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z5056⟩,⟨⟨Z1016,Z6416,Z1016,Z1016⟩,⟨Z1924,Z7080,Z1924,Z1924⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7491,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5283⟩⟩,⟨⟨⟨Z286,Z5727,Z286,Z286⟩,⟨Z1335,(R Z6739 u68 68),Z1335,Z1335⟩,⟨Z2168,Z7218,Z2168,Z2168⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7693 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z507,Z5868,Z507,Z507⟩,⟨(R Z1490 u21 21),(R Z6829 u68 68),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2343 u101 101),(R Z7321 u75 75),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3832⟩,⟨⟨Z738,(R Z6202 u101 101),Z738,Z738⟩,⟨(R u96 Z1658 96),Z6965,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,Z7414,Z2645,Z2645⟩,Z5097⟩,⟨⟨(R u85 Z1082 85),Z6524,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1989,Z7121,Z1989,Z1989⟩,⟨Z3018,Z7525,Z3018,Z3018⟩,Z5370⟩⟩,⟨⟨⟨Z334,Z5760,Z334,Z334⟩,⟨Z1359,(R Z6758 u68 68),Z1359,Z1359⟩,⟨Z2204,(R Z7249 u101 101),Z2204,Z2204⟩,⟨Z3393,Z7712,Z3393,Z3393⟩⟩,⟨⟨Z591,(R Z5979 u68 68),Z591,Z591⟩,⟨(R u32 Z1535 32),(R Z6850 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),(R Z7350 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3882⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6262 u75 75) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u3 Z1772 3),(R (R Z7015 u101 101) u125 125),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R Z2679 u115 115),Z7444,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z5173⟩,⟨⟨Z1167,Z6596,Z1167,Z1167⟩,⟨(R u48 Z2039 48),(R Z7149 u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3073,(R (R Z7563 u119 119) u125 125),Z3073,Z3073⟩,Z5463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28945 ok28945)
