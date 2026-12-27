import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s29521 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 120958896275516) (lf 90117)) (node (lf 100617059377319) (lf 116553870327824) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 1116988373153480750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 127552476479496) (lf 7584211023) (lf 7584211023))) (node (node (lf 11275411590) (lf 10939383824) (lf 8117477220718175928376) (lf 11275411590)) (node (lf 130303739125901) (lf 963875879145439256) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 1117009263874408532) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018073) (lf 107761535320076) (lf 17249018073) (lf 17249018073))) (node (node (lf 1946329107) (lf 1116999921515298860) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 954848888547295260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 107764957872164) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023615) (lf 8707754996888236507156) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 85763786211344) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575917) (lf 6862972516317008347180) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 1044942872669577284) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 990900775847247908) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3285391) (lf 127556905664586) (lf 1597575)) (node (lf 57728185999399) (lf 864776894657298456) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328513094792527882) (lf 9298276005921082507318) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056435) (lf 7305757404690416893960) (lf 2056435) (lf 2056435))) (node (node (lf 7453250302387237781643) (lf 105564055535640) (lf 8560235109484052758588) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 1117012562409111576) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 828737104602660872) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255135803) (lf 8560117989505461846028) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 954863187500105782) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 6862963506918730334248) (lf 8120705081) (lf 8120705081)) (node (lf 121510733455517) (lf 1044940128051331110) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 882798990016725028) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 783712100156669968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557073053) (lf 9150449846254446313516) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040911015) (lf 1062964968028889170) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 118758396592166) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 8707691962986127622194) (lf 4630814725)) (node (lf 127555698237576) (lf 1134999473395925016) (lf 127555698237576) (lf 127555698237576)) (node (lf 15906414733) (lf 963875879145553984) (lf 15906414733) (lf 15906414733)) (node (lf 138555110080740) (lf 8117540244724680163336) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1171471) (lf 837759151358033948) (lf 8707836089169320017990) (lf 1171471)) (node (lf 4094107699) (lf 6715389547731715719196) (lf 4094107699) (lf 4094107699)) (node (lf 1108004270019068054) (lf 860280996711710732) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050138345532) (lf 1044916484390027284) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84628054252200188107210772) (lf 963875884313002048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136352328261800) (lf 7084387486198430908456) (lf 136352328261800) (lf 136352328261800)) (node (lf 1810649) (lf 13289119814) (lf 1810649) (lf 1810649)) (node (lf 3457297) (lf 828760191729549348) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 92366493253648) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 7084369475098456277038) (lf 1564855) (lf 1564855)) (node (lf 136355080093864) (lf 7231790284410349322248) (lf 136355080093864) (lf 136355080093864)) (node (lf 3342661) (lf 120957688315946) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 10939293712) (lf 7305757431078695960632) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 95665028186136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 9298276011418640646208) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 882782497342259212) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 92364211552291) (lf 1812111379) (lf 1812111379)) (node (lf 65424633258023) (lf 9297942725255005323292) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 882786897200971796) (lf 16711885015) (lf 16711885015)) (node (lf 1056879) (lf 7231925398996240449556) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 1117009268907638868) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 981877083783938088) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 891810589130145842) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 1044936275599491108) (lf 3440925) (lf 3440925))) (node (node (lf 1581217) (lf 1116988373152940048) (lf 1581217) (lf 1581217)) (node (lf 614467) (lf 7896071250339426730030) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 1044909887320260616) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440975) (lf 127555295051826) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155655) (lf 3293533) (lf 115461874925636) (lf 155655)) (node (lf 127005875314855) (lf 1117009263874179088) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159879) (lf 7896044233139708969014) (lf 7047159879) (lf 7047159879)) (node (lf 16040911023) (lf 7305712368694143107080) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 119859854393360) (lf 8560262128882793775160) (lf 5033271307)) (node (lf 129753983303820) (lf 116553870327832) (lf 129753983303820) (lf 129753983303820)) (node (lf 14832804051) (lf 9298276023513268551766) (lf 14832804051) (lf 14832804051)) (node (lf 16711884985) (lf 118756651761676) (lf 16711884985) (lf 16711884985))) (node (node (lf 46730922074117) (lf 864786796906020910) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362543159) (lf 7896161312436369653788) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 115455096930340) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 8707836061681529323540) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 100059182202896) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311917) (lf 6863008545114027376684) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 972886383981690950) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 972888576092618788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3457393) (lf 129756465823826) (lf 1597587)) (node (lf 57727112224777) (lf 1116978477548142616) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173196812426) (lf 864793390553235514) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 7969876220142187741192) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 116561319460888) (lf 8560181070686570725444) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 6346436651858344083484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 891817738707189768) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980598971) (lf 8707745985290935238668) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 12282159251) (lf 12282159251)) (node (lf 35737953443865) (lf 7895981175048344272936) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353237) (lf 12819185706) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 1044928579017981988) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 85769423388688) (lf 270351) (lf 270351)) (node (lf 864795044787617948) (lf 1116987273641574444) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870068535266164902) (lf 1044956066809110620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 8117396146029278461990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 8707709977384637136946) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 94563234840600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879339913230) (lf 1135012667535769664) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138555109966036) (lf 8707854069482969071624) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 5301739535) (lf 954852741669879836) (lf 8560280157574954451026) (lf 5301739535)) (node (lf 4094058517) (lf 7822194192156302082076) (lf 4094058517) (lf 4094058517)) (node (lf 5973401685) (lf 105013292859412) (lf 5973401685) (lf 5973401685)) (node (lf 16980598973) (lf 93468420816916) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269787) (lf 107215269527616) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 8043618178033072422952) (lf 67623924949035) (lf 67623924949035)) (node (lf 140752254075040) (lf 14094426194) (lf 140752254075040) (lf 140752254075040)) (node (lf 3277077) (lf 909824986230177828) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 837764092583575568) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601592) (lf 819750797209681966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 8707529810309797806088) (lf 7315742763) (lf 7315742763)) (node (lf 3375433) (lf 6936804527508742930474) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13356032135) (lf 2349006864) (lf 8707709980683172020280) (lf 13356032135)) (node (lf 24741897609229) (lf 954863182198259736) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929188018558074372242) (lf 981902372551442510) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259417176) (lf 972854491231846412) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10134659219) (lf 981877088682983464) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 9150404801462079504412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 972882532805312532) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 6936804515414115024916) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 117658683834454) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 954855487496159272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 882810542673657912) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 990895278289027108) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 100063074762768) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314407980) (lf 8117315064743311228936) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195219) (lf 108863999754296) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 129755526299716) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1135024762163740688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973254153) (lf 864791191529979958) (lf 5973254153) (lf 5973254153)) (node (lf 13577380161132323242088) (lf 8560090965708674318344) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 136352529055760) (lf 7305793462074738245692) (lf 10403029131)) (node (lf 1433647) (lf 138546787237912) (lf 1433647) (lf 1433647)) (node (lf 14832836821) (lf 860268901815189512) (lf 14832836821) (lf 14832836821)) (node (lf 136904835801273) (lf 7231925394598193938444) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 117108525670547) (lf 95668451278894) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 9298113862040845713436) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567320846287716380) (lf 860280998456541222) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8657969217) (lf 828753594659684388) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 116553869885456) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 7084387488397454164012) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 1062958370959122502) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 1044950569250865188) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 127558113624156) (lf 1409359877)) (node (lf 128105521160359) (lf 819747494782369816) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663117) (lf 963872580610670650) (lf 1663117) (lf 1663117)) (node (lf 16980582643) (lf 7453376393276635529224) (lf 16980582643) (lf 16980582643))) (node (node (lf 95118293049483) (lf 10939662360) (lf 8560262135479863541828) (lf 95118293049483)) (node (lf 3959840787) (lf 756690504540028956) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 972882532000006152) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 9932406804) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719529) (lf 6862972514117985091624) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353181) (lf 1044928579018416170) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 13153894436) (lf 3178765) (lf 3178765))) (node (node (lf 778267) (lf 783718697226534928) (lf 778267) (lf 778267)) (node (lf 1135011022429847708) (lf 9150539918246993887276) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7584161833) (lf 630578717038575624) (lf 7584161833) (lf 7584161833)) (node (lf 3473729) (lf 97867943788586) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3539325) (lf 8560172053591711318066) (lf 1105927)) (node (lf 96218878664843) (lf 94565516541976) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020456222141603906) (lf 9150539929242110165056) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 6789068428839538032652) (lf 7986667575) (lf 7986667575))) (node (node (lf 95667109314694) (lf 89620667564060) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825508373) (lf 9297933718055750565916) (lf 3825508373) (lf 3825508373)) (node (lf 5973401625) (lf 860280997248581652) (lf 5973401625) (lf 5973401625)) (node (lf 17249050813) (lf 107762072190996) (lf 17249050813) (lf 17249050813))) (node (node (lf 3959644179) (lf 117658683621454) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 7822284270745919422504) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 14764728412) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 1062947375842476068) (lf 3408153) (lf 3408153))) (node (node (lf 2214830105) (lf 819750793317302288) (lf 2214830105) (lf 2214830105)) (node (lf 106115557171361) (lf 837765193437495342) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726059) (lf 828737101985251336) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 8707746001783609655338) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666230281) (lf 107212852920336) (lf 7969876246530466807864) (lf 22541666230281)) (node (lf 59926403964941) (lf 1135007169977434136) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076883) (lf 119854284357710) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445145505848) (lf 93467883945996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013723795) (lf 837764099630121004) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9150422815860589019164) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 1044940126843371540) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 8117414150532183326740) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 119857707090010) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 9150548923247225389096) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 1044936275599810616) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 945863679390810148) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 954865381221548048) (lf 1466531) (lf 1466531)) (node (lf 14295801989) (lf 1135002771931119662) (lf 14295801989) (lf 14295801989)) (node (lf 139104127639725) (lf 101164197019656) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359063) (lf 120958627840056) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 120959567364166) (lf 1597573)) (node (lf 31338833174565) (lf 756690501989793816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1477237858288304136) (lf 9150539923744552026166) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1657395039200706664) (lf 7305739390291907379208) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624270987) (lf 94568939094040) (lf 7969885255928744820796) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 1135023662652096536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14564368533) (lf 765686709819359240) (lf 14564368533) (lf 14564368533)) (node (lf 8389615707) (lf 7453313345080875483148) (lf 8389615707) (lf 8389615707))) (node (node (lf 116558702747794) (lf 1135002774548742190) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136297) (lf 1134992876326748188) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810651) (lf 882796792805621798) (lf 1810651) (lf 1810651)) (node (lf 2105593) (lf 990883183660941348) (lf 2105593) (lf 2105593))) (node (node (lf 6936696433977169445004) (lf 136347495104528) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472891) (lf 864785691690139692) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577798375) (lf 1044946171204460618) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 1062977062656868388) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 7231952437086679138354) (lf 2483134469)) (node (lf 127555698237606) (lf 954855485616750616) (lf 127555698237606) (lf 127555698237606)) (node (lf 1613965) (lf 1116994970223247418) (lf 1613965) (lf 1613965)) (node (lf 16980582613) (lf 8560181037701221892104) (lf 16980582613) (lf 16980582613))) (node (node (lf 10537246853) (lf 756694358065217564) (lf 8117513257211776352326) (lf 10537246853)) (node (lf 837769598262853778) (lf 756690506821730332) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441649815) (lf 1044909887320743944) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019261) (lf 882786895388770324) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 48932092846101) (lf 105558351282211) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532897448) (lf 9297942731852075089960) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353181) (lf 12819333180) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 14496235556) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614215221262) (lf 92364211552272) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 981879284283686956) (lf 516151) (lf 516151)) (node (lf 136355080093924) (lf 666607514057605128) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178821) (lf 108863060230186) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 8707836078174203740210) (lf 9597689991)) (node (lf 129205167022219) (lf 837765192095219736) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953392339) (lf 9298122889031309770816) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 9395535884) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784716) (lf 783718705078321192) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1387141674337337364) (lf 783712102304301084) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 66526426865689) (lf 801722103908155412) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980353213) (lf 118757188632596) (lf 16980353213) (lf 16980353213))) (node (node (lf 10537361547) (lf 138549404860494) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 9150449844055423057960) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 860288695843356722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 909828284765110308) (lf 3522841) (lf 3522841))) (node (node (lf 4362346521) (lf 954858784151683088) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231151776) (lf 9150422825756193669166) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250155) (lf 909801896485879816) (lf 16846250155) (lf 16846250155)) (node (lf 3293515) (lf 101167015591986) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92368171745412) (lf 100066497314832) (lf 7969885253729721565240) (lf 92368171745412)) (node (lf 59927477723149) (lf 1116994970222805016) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995624981) (lf 1135043453861691470) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130745) (lf 7969759128750899150860) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161436819) (lf 963864889196724268) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 7896071240443822080028) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241098) (lf 105014500835364) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056439) (lf 8117450179329202356244) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 1135026963804553306) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 1116985074618597416) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 909834883244310596) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 1062957271447273508) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 954868679756480528) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 9298113871936450363438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 111059801817096) (lf 15906676909) (lf 15906676909)) (node (lf 3490135) (lf 108864268189756) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 127555966140476) (lf 155653)) (node (lf 96218610196615) (lf 117653516173328) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973270597) (lf 1135002771931398190) (lf 5973270597) (lf 5973270597)) (node (lf 7584210991) (lf 129751499767816) (lf 7584210991) (lf 7584210991))) (node (node (lf 11275411588) (lf 117658683621392) (lf 8707773031077955321912) (lf 11275411588)) (node (lf 130304812884109) (lf 105560632983576) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132995510293) (lf 1135023662652325972) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018041) (lf 108861046964236) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946361877) (lf 1135001675037114412) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651826838) (lf 963856087936253980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 107758515421220) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 8117513229723985657876) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186389) (lf 92361661284368) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362575901) (lf 7084333445201925619756) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 1062957271447494724) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 1044943972181000228) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3375473) (lf 118761349382226) (lf 1204363)) (node (lf 57727112241161) (lf 954848888546885656) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519691862294538) (lf 864793388271534138) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990867) (lf 7969840191345168711688) (lf 1990867) (lf 1990867))) (node (node (lf 1155085) (lf 107215269134360) (lf 8560280145480326545468) (lf 1155085)) (node (lf 855780147877691534) (lf 136347495825432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 846751503112175624) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 8707691942095406694412) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 981884785264377910) (lf 3691192343) (lf 3691192343)) (node (lf 3825541145) (lf 7084324435803647606824) (lf 3825541145) (lf 3825541145)) (node (lf 14832853149) (lf 1044926379995160614) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 891806189405683748) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615890572) (lf 837755296490422288) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472877) (lf 9298023798844391161900) (lf 139101174472877) (lf 139101174472877)) (node (lf 16577781959) (lf 990910671653404760) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 127554489745446) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7231970451485188653106) (lf 9463472261)) (node (lf 1400875) (lf 783720896249823256) (lf 1400875) (lf 1400875)) (node (lf 1062970471896088716) (lf 981890277923471424) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 138555110080724) (lf 8560262102494514708488) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 1140973579) (lf 864780749122306076) (lf 8560280150977884684358) (lf 1140973579)) (node (lf 3825623077) (lf 6862963500321660567580) (lf 3825623077) (lf 3825623077)) (node (lf 1108004270018969750) (lf 12818939916) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020102025498287898684) (lf 1062930883167944724) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 84628054252196339615170568) (lf 963877535526600768) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 837761894902612008) (lf 1531963) (lf 1531963)) (node (lf 1810593) (lf 13288333382) (lf 1810593) (lf 1810593)) (node (lf 3490065) (lf 846774590507466788) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 1116985074618007568) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 7822239238048180518958) (lf 1564847) (lf 1564847)) (node (lf 136355080077480) (lf 7305577260705321746440) (lf 136355080077480) (lf 136355080077480)) (node (lf 3162439) (lf 127554758180906) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 10939293720) (lf 7453331383668640809016) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 1116988373152940056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361344659) (lf 963886874261880910) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 891789696731217932) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 92369916117032) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258007) (lf 7084369465202851627036) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885013) (lf 891794096455729172) (lf 16711885013) (lf 16711885013)) (node (lf 1056863) (lf 7305712375291212873748) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 1135023665269669972) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 92366493564968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 990896933328093234) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 1062950674377408548) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 1135002771930857488) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 8043645202929371578414) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 91268592222216) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457359) (lf 129754318340146) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 118760409858116) (lf 155659)) (node (lf 127005875364007) (lf 1135023662652096528) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973270537) (lf 864791189248278582) (lf 5973270537) (lf 5973270537)) (node (lf 131407344877742) (lf 7453286321284087955464) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5033385995) (lf 10939662352) (lf 8707836081472738623544) (lf 5033385995)) (node (lf 1062952877763674252) (lf 117653516173336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916741) (lf 1117012562409291866) (lf 14295916741) (lf 14295916741)) (node (lf 141303956185305) (lf 120955675049996) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5704458261) (lf 95668451000366) (lf 5704458261) (lf 5704458261)) (node (lf 3825655849) (lf 8043735265026314502172) (lf 3825655849) (lf 3825655849)) (node (lf 68725718556701) (lf 118753631862820) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 8560280123490093989908) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 102258473893904) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 7084369473998944649260) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941733) (lf 990900776048754758) (lf 1941733) (lf 1941733)) (node (lf 3408175) (lf 990902974870536228) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 120960775323736) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 1134992876326060056) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663173) (lf 9150449853951027707962) (lf 1663173) (lf 1663173)) (node (lf 16846315731) (lf 8117450172732132589576) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 117658683621400) (lf 8707755023276515573828) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 6420223628153316507676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 891787499385962504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 8707754992490189996044) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 102265520767034) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 8043555127638289121320) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832803997) (lf 860285396771553322) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 11945787428) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 1116978477548142608) (lf 778273) (lf 778273)) (node (lf 1135012671898730668) (lf 7896161321232462676012) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1908841) (lf 1062970465587028060) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 8560118003799113007142) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 7305793456577180106802) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 954857684640038936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 7896161332227578953792) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 963859940924637212) (lf 8707908153360427843666) (lf 5301985295)) (node (lf 3422855189) (lf 7895981168451274506268) (lf 3422855189) (lf 3422855189)) (node (lf 66526426882133) (lf 81370236092436) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067180221) (lf 97866467393556) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1946378259) (lf 1116999922857476160) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665770) (lf 837761897184313384) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843877) (lf 14497079384) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 945853783786012708) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 954857684640038928) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 9150404811357684154414) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 747672307484622856) (lf 7181262891) (lf 7181262891)) (node (lf 3424585) (lf 7231952432688632627242) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7305658333200028598407) (lf 10938941456) (lf 7305793459875714990136) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 963870381587218456) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206032956583854226) (lf 117655261069390) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 990868890009763852) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 1134999476013858856) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 7084387479601361141788) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 972858889748545556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 8117396136133673811988) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 117660831318102) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 9150539916047970631720) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 882806688410271800) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 1044938474622779428) (lf 3408159) (lf 3408159))) (node (node (lf 417827) (lf 1116992771199516688) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 954858784151945262) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 8560036922513145774088) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227987) (lf 111063023042616) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 111063962566726) (lf 1138821)) (node (lf 8486322021408760414342) (lf 136347495825424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7046995977) (lf 9150449851752004452406) (lf 7046995977) (lf 7046995977)) (node (lf 1657386792662171752) (lf 8707664918298619166728) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 138549404860432) (lf 7969876248729490063420) (lf 11476770955)) (node (lf 25841409253391) (lf 963886874261880856) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510599237781) (lf 666607518017028104) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445854497302006923448) (lf 6936804511016068513804) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 117108525670533) (lf 1116988373152940067) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 9150548916650155622428) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492372788973043740) (lf 860285396503117862) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050873) (lf 846767993437601828) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572181645) (lf 117653515730960) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 837764093925867564) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986798663) (lf 945866978798223434) (lf 7986798663) (lf 7986798663)) (node (lf 3391797) (lf 1044953867785797668) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 129757136912476) (lf 2483101701)) (node (lf 128104447402121) (lf 837761893560287256) (lf 128104447402121) (lf 128104447402121)) (node (lf 13624713357) (lf 954865383100809274) (lf 13624713357) (lf 13624713357)) (node (lf 16712098005) (lf 7748524298456525225992) (lf 16712098005) (lf 16712098005))) (node (node (lf 10537246859) (lf 13087146008) (lf 8560280149878373056580) (lf 10537246859)) (node (lf 7718002739) (lf 7822176177757792567324) (lf 7718002739) (lf 7718002739)) (node (lf 135804250415315) (lf 972852292678778888) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 801722100888141844) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 102265521045562) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 783718699374067752) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353237) (lf 12819251250) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 13288128548) (lf 3244301) (lf 3244301))) (node (node (lf 188431) (lf 819747494782369808) (lf 188431) (lf 188431)) (node (lf 1135012671898615964) (lf 9298113870836938735660) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 8121032745) (lf 76974940848136) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 101166478721066) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 8707746006181656166450) (lf 2617319431)) (node (lf 129204361732267) (lf 1116987273641295896) (lf 129204361732267) (lf 129204361732267)) (node (lf 102157552558725185994768402) (lf 9298113881832055013440) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 7231790286609372577804) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035172900632860393480) (lf 1116982328255512604) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4093943829) (lf 6715398554930970476572) (lf 4093943829) (lf 4093943829)) (node (lf 66526426882073) (lf 12819005460) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653501) (lf 108861583835156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107389979) (lf 119857706909774) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 7896071247040891846696) (lf 103916399648923) (lf 103916399648923)) (node (lf 843811) (lf 15570821224) (lf 843811) (lf 843811)) (node (lf 3424537) (lf 846777889042399268) (lf 3424537) (lf 3424537))) (node (node (lf 2214830097) (lf 837765192095219728) (lf 2214830097) (lf 2214830097)) (node (lf 141300197728441) (lf 7896044228741662457902) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 846751500763168776) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 8707755008982864412714) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1677860873) (lf 92369915805712) (lf 8117450199120411656248) (lf 1677860873)) (node (lf 33538124849165) (lf 864793387331960856) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972369477) (lf 1117012562409111630) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872528070709319761976) (lf 6936741460621285212172) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1044916484390510612) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 7305793440084505690132) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 119859854573658) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 9298122875837170237480) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 891816086688284732) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 972885277557686308) (lf 3309861) (lf 3309861))) (node (node (lf 3020234789) (lf 102262098051088) (lf 3020234789) (lf 3020234789)) (node (lf 1026937276495052932) (lf 7896161322331974303790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726061) (lf 103363220307976) (lf 15906726061) (lf 15906726061)) (node (lf 3408215) (lf 127555697705016) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 127556637229126) (lf 1138823)) (node (lf 22542605918217) (lf 774704900767711256) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 963870383332311094) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 7969822176946659196936) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476885643) (lf 95668450738200) (lf 8117459208518689669180) (lf 11476885643)) (node (lf 96218744414351) (lf 117655261069336) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832804037) (lf 12818907144) (lf 14832804037) (lf 14832804037)) (node (lf 8389615675) (lf 7748461250260765179916) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558232961156) (lf 837769597188259894) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136281) (lf 9298275991627431346204) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 909832139229970470) (lf 16980353243) (lf 16980353243)) (node (lf 17249018049) (lf 1044926379994693668) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117288054694580748428) (lf 138546786795536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399599773) (lf 7822284272944942678060) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638257863) (lf 1062960569982378058) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 6936741474914936373286) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 7453313365971596410930) (lf 4630618117)) (node (lf 127554691580040) (lf 963862685005709336) (lf 127554691580040) (lf 127554691580040)) (node (lf 1941725) (lf 1135009369001164858) (lf 1941725) (lf 1941725)) (node (lf 16711983317) (lf 8707754990291166740488) (lf 16711983317) (lf 16711983317))) (node (node (lf 11610988677) (lf 774708756574732316) (lf 8560235114981610897478) (lf 11610988677)) (node (lf 1089973376620322978) (lf 9150341751067296202780) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 1062924286098661384) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553852) (lf 909808493555646484) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 48932092846089) (lf 105564055650368) (lf 48932092846089) (lf 48932092846089)) (node (lf 1116998273120780456) (lf 7084369471799921393704) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778331) (lf 12617244732) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 14764703780) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 954855485616750608) (lf 1319067) (lf 1319067)) (node (lf 516143) (lf 1116987273641852972) (lf 516143) (lf 516143)) (node (lf 1117020816129425576) (lf 81372987424776) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227973) (lf 111062083518506) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 8560280139982768406578) (lf 10134560903)) (node (lf 6862972516324592599178) (lf 864786790262095896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092925651) (lf 981890279399964736) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 801717702841630732) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 819747502097350696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 860288693830090772) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513899808129212) (lf 120956211920916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550643867) (lf 963886879429279828) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 9298023796645367906344) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 860290894866645042) (lf 1892581) (lf 1892581)) (node (lf 3244315) (lf 945857082320945188) (lf 3244315) (lf 3244315))) (node (node (lf 4362346513) (lf 963865983540641808) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119008) (lf 9297996778346138517550) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 945830694041714696) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 103366038880306) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9195012228) (lf 102265520603152) (lf 8117459206319666413624) (lf 9195012228)) (node (lf 11068532865973856059428) (lf 1135009369000722456) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 46734814781461) (lf 963886876006727764) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456473) (lf 97865930522636) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7748434236364146507923) (lf 981879287706239020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 864776897878818844) (lf 135801968418967) (lf 135801968418967)) (node (lf 990912328639266970) (lf 1564708) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056431) (lf 8560172037099036901396) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 136350381572208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 1134999473396514856) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258181) (lf 945863680263340100) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 909835981346619428) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 105560632983568) (lf 56628540203047) (lf 56628540203047)) (node (lf 126458200121538) (lf 963865985285799982) (lf 126458200121538) (lf 126458200121538)) (node (lf 16980484269) (lf 115457848393736) (lf 16980484269) (lf 16980484269)) (node (lf 3359067) (lf 111063291478076) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3244381) (lf 129754989428796) (lf 286725)) (node (lf 127005338443943) (lf 119852807864336) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047012421) (lf 9298276001523035996206) (lf 7047012421) (lf 7047012421)) (node (lf 7449731119) (lf 6789203534629336137736) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 117660831105040) (lf 8117513249515194957880) (lf 1138699)) (node (lf 103365704237196) (lf 1116998268757737496) (lf 103365704237196) (lf 103365704237196)) (node (lf 14564368595) (lf 1117010363386036310) (lf 14564368595) (lf 14564368595)) (node (lf 16712016089) (lf 111060070252556) (lf 16712016089) (lf 16712016089))) (node (node (lf 46731190542357) (lf 819750800632234030) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 981870486714171420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 108858027065380) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058960071049406) (lf 8560235087493820203028) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 121506572230805) (lf 94560952975376) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389140541) (lf 7895990184446622285868) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 909835982755938374) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 1062958370958917668) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3408241) (lf 120960372670546) (lf 1335435)) (node (lf 31338833158153) (lf 963856087935844376) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233317385788735498) (lf 7822284280641524072506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990835) (lf 8560136001704948105224) (lf 1990835) (lf 1990835))) (node (node (lf 15944059559947) (lf 10939383832) (lf 7453376426261984362564) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 138546787516440) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 882810539452432392) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 8707709956493916209164) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 100066497790006) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 774711500119310376) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 1062954526560845862) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 909820588183601188) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 864776894657298448) (lf 270363) (lf 270363)) (node (lf 139101174472861) (lf 954857684640317484) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781927) (lf 1044953867785855064) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 129753513033766) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 7969840214434912895026) (lf 10000343173)) (node (lf 32438747504683) (lf 819749693805658136) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339946054) (lf 105560633098304) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136355684057300) (lf 8707836055084459556872) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 1140973575) (lf 89620667285532) (lf 8707854103567829532742) (lf 1140973575)) (node (lf 3825623061) (lf 7084324429206577840156) (lf 3825623061) (lf 3825623061)) (node (lf 1108003719927611542) (lf 9396019212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599021) (lf 91269397528596) (lf 16980599021) (lf 16980599021))) (node (node (lf 84628054252200188107210760) (lf 981890282822516800) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 7822257249148155150376) (lf 33539064487979) (lf 33539064487979)) (node (lf 2105561) (lf 13557555274) (lf 2105561) (lf 2105561)) (node (lf 3522833) (lf 882803388063301668) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 1134999473395925008) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 7896026214343152943150) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 7969660047360073564168) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 129753781469226) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 10939383875) (lf 7969840217733447778360) (lf 11208417415)) (node (lf 1417261) (lf 1135002771930857496) (lf 1417261) (lf 1417261)) (node (lf 8929206034056162730178) (lf 981901273039798350) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 909804095509135372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 92364211773480) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 7822239228152575868956) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354006221012) (lf 909808494965243924) (lf 136354006221012) (lf 136354006221012)) (node (lf 1007735) (lf 7969795161945964691476) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 981902377450422358) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 1116985074618318888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1044940128856637490) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 882808885621522468) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 864791188308672528) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 864786793483468846) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 6789149491433807593480) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490127) (lf 103366441533496) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 120959433146436) (lf 286739)) (node (lf 6715398561535624495238) (lf 117655261069328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047012361) (lf 7822284278442500816950) (lf 7047012361) (lf 7047012361)) (node (lf 70926084186217) (lf 7969795155348894924808) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033517067) (lf 13087146000) (lf 8560280143281303289912) (lf 5033517067)) (node (lf 1062952877763674252) (lf 119852807864344) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 117112149942421) (lf 9298276025712291807322) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956185273) (lf 127552744914956) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5704491029) (lf 954858789453594670) (lf 5704491029) (lf 5704491029)) (node (lf 3825655833) (lf 954848890426392604) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846287716436) (lf 120952655151140) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8658034801) (lf 8707908119275567382548) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 105557411430416) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094009373) (lf 819749695416352812) (lf 4094009373) (lf 4094009373)) (node (lf 1876165) (lf 1044943978019749958) (lf 1876165) (lf 1876165)) (node (lf 3457327) (lf 1044946171204288548) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3506545) (lf 127557845188696) (lf 1089541)) (node (lf 10920940896786378424328) (lf 774711497837576216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1810635) (lf 9298023806540972556346) (lf 1810635) (lf 1810635)) (node (lf 16846315699) (lf 8560172030501967134728) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652990688889487364) (lf 117660831105048) (lf 8117513256112264724548) (lf 9887652990688889487364)) (node (lf 1466419) (lf 6862945485923151052828) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 909801897895477256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 8707836057283482812428) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 954865386523361338) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 774711502401011752) (lf 66524816023577) (lf 66524816023577)) (node (lf 2072797) (lf 891806191083634730) (lf 2072797) (lf 2072797)) (node (lf 3318163) (lf 12348489764) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 1134992876326060048) (lf 221207) (lf 221207)) (node (lf 1135012671898730652) (lf 8043735273822407524396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8121098345) (lf 1062977062656868447) (lf 8121098345) (lf 8121098345)) (node (lf 3408193) (lf 7231970444888118886438) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 7969876243231931924530) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 963864884028997656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618231379) (lf 8043735284817523802176) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 666609713080860684) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 8707908156658962727000) (lf 11745222795)) (node (lf 4094107685) (lf 774704905331245084) (lf 4094107685) (lf 4094107685)) (node (lf 48934106603545) (lf 860278798225293332) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249050861) (lf 101165002326036) (lf 17249050861) (lf 17249050861))) (node (node (lf 3959660571) (lf 1135012670153392192) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 9150422822457658785832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 14496292952) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 990889780730806308) (lf 3326229) (lf 3326229))) (node (node (lf 855771900466610318) (lf 94565516541968) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 11806492703664705601568) (lf 9297978763947629002798) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 9127100424) (lf 16040960235) (lf 16040960235)) (node (lf 3457353) (lf 7453313361573549899818) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 4496490512) (lf 7453367412465659838520) (lf 1122313)) (node (lf 33538124898317) (lf 100063074762776) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056095482002) (lf 1117010363385823310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259286072) (lf 1044912086343516172) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 7822257242551085383708) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 990896931314827284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 8560117993903508357140) (lf 909407) (lf 909407))) (node (node (lf 51129505521685) (lf 1117010368419266646) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362575931) (lf 9298113868637915480104) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 891817741928415288) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1062952873400696868) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 1135007169977434128) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 95665028448302) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314358828) (lf 93467615510536) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3277139) (lf 115461069619256) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 115462009143366) (lf 1204357)) (node (lf 8486322024707295297670) (lf 138546787516432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159817) (lf 9298023804341949300790) (lf 7047159817) (lf 7047159817)) (node (lf 1657395039200723052) (lf 6936804508817045258248) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624254603) (lf 89620666875928) (lf 8117450201319434911804) (lf 13624254603)) (node (lf 61026049810471) (lf 116555749425176) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564368581) (lf 74773166325768) (lf 14564368581) (lf 14564368581)) (node (lf 2056315) (lf 7231952416195958210572) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 1116988376039227438) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 9150566931048665137180) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287667228) (lf 860288695038050342) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2105597) (lf 909818389160312868) (lf 2105597) (lf 2105597))) (node (node (lf 121508719730837) (lf 119852807421968) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187757) (lf 837764096207568940) (lf 106115557187757) (lf 106115557187757)) (node (lf 6912794663) (lf 972888576562495562) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 1062968266563715108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 129757942218856) (lf 4630585349)) (node (lf 128105521160329) (lf 864783491727163416) (lf 128105521160329) (lf 128105521160329)) (node (lf 1810629) (lf 981886980865081402) (lf 1810629) (lf 1810629)) (node (lf 16980533461) (lf 7969885227341442498568) (lf 16980533461) (lf 16980533461))) (node (node (lf 11610988683) (lf 136352529055768) (lf 8707908145663846449220) (lf 11610988683)) (node (lf 102816619585683) (lf 7895963154052764991516) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 990866691188293640) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 828743699055018004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 1116994973108994106) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 7822203205952626606120) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832803997) (lf 12819300408) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 13556596772) (lf 3260685) (lf 3260685))) (node (node (lf 778263) (lf 837761893560287248) (lf 778263) (lf 778263)) (node (lf 532543) (lf 963864885774172204) (lf 532543) (lf 532543)) (node (lf 136904835915945) (lf 6567671468958578475016) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522881) (lf 103365502009386) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 7969885250431186681906) (lf 4764803079)) (node (lf 129205167038635) (lf 1135001672419213336) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 963875880890449984) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 747674506507878412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 1134996726765027356) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1387141674337452068) (lf 6862972507520915324956) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 8120901717) (lf 9932890132) (lf 8120901717) (lf 8120901717)) (node (lf 16980484317) (lf 111060607123476) (lf 16980484317) (lf 16980484317))) (node (node (lf 85232590957988797898440714) (lf 10939662414) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001394393267) (lf 8043645199630836695080) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 15839256684) (lf 942187) (lf 942187)) (node (lf 3473689) (lf 882806686598234148) (lf 3473689) (lf 3473689))) (node (node (lf 4362346525) (lf 864786790262095888) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151800) (lf 8043618181331607306286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 882780298319003656) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 8707773023381373927466) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2751602697) (lf 94568939094032) (lf 8560172056890246201400) (lf 2751602697)) (node (lf 59927477723173) (lf 954865381221548056) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933972369429) (lf 1135026961187029070) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130793) (lf 7231889365801174908940) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013756563) (lf 94568939372588) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 864776895597117468) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855771) (lf 1062954525352886292) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 7748515297854340235284) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 1117012565295038554) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124077) (lf 981877085260431400) (lf 4094124077) (lf 4094124077)) (node (lf 1990819) (lf 972880879981101116) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 990899676335603748) (lf 3326245) (lf 3326245))) (node (node (lf 88255274378863047984037892) (lf 1135009369000722448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 954858786031042606) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 107761266884616) (lf 16980484325) (lf 16980484325)) (node (lf 3424599) (lf 129754720993336) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 129755660517446) (lf 1204359)) (node (lf 57727112241189) (lf 783712100156669976) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519692063694914) (lf 1116992771199991862) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 8560117987306438590472) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 100066497314840) (lf 8560181066288524214332) (lf 13624369291)) (node (lf 131403384971431) (lf 1117010363385823256) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832803989) (lf 9127583752) (lf 14832803989) (lf 14832803989)) (node (lf 8255332411) (lf 7969822179145682452492) (lf 8255332411) (lf 8255332411))) (node (node (lf 954848892909928580) (lf 864791194952532022) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543145) (lf 6420241649148895789096) (lf 4362543145) (lf 4362543145)) (node (lf 14832853149) (lf 945847187588923430) (lf 14832853149) (lf 14832853149)) (node (lf 2105537) (lf 11408850980) (lf 2105537) (lf 2105537))) (node (node (lf 8117414157133615939732) (lf 756690501989793808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021037) (lf 7896071249239915102252) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257831) (lf 990907373118521426) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 101166210285606) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 7969822200036403380274) (lf 2483200005)) (node (lf 1044936279962468488) (lf 92366493253656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1810573) (lf 9298276008120105762874) (lf 1810573) (lf 1810573)) (node (lf 16980418773) (lf 8560199052099731406856) (lf 16980418773) (lf 16980418773))) (node (node (lf 11611119757) (lf 783715955829489692) (lf 8117540278809540624454) (lf 11611119757)) (node (lf 1089971177395601554) (lf 9297915703657241051164) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108004270019068102) (lf 860268902083624972) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020102025499227422780) (lf 945837291111481364) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84626873552489231146975240) (lf 105558351306816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136352328261814) (lf 819747498674798632) (lf 136352328261814) (lf 136352328261814)) (node (lf 778327) (lf 13154902084) (lf 778327) (lf 778327)) (node (lf 3408145) (lf 15570108452) (lf 3408145) (lf 3408145))) (node (node (lf 1319063) (lf 963862685005709328) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 1135001672419770412) (lf 1581247) (lf 1581247)) (node (lf 128108541542568) (lf 6567707497755597504520) (lf 128108541542568) (lf 128108541542568)) (node (lf 3260741) (lf 115460130095146) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 8707908135768241799218) (lf 11208302727)) (node (lf 8633913991695816810658) (lf 95662746484760) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 118211795902611) (lf 1116998268758130752) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 828739301008506892) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971768328) (lf 837761900606865448) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772796967) (lf 783712104586002460) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 860290892853379092) (lf 14564384981) (lf 14564384981)) (node (lf 1056891) (lf 127553281785876) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 963886881576763476) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 954855485617061928) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 882810542271004722) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 972878680487821348) (lf 3375389) (lf 3375389))) (node (node (lf 12953329821) (lf 981880382318559248) (lf 12953329821) (lf 12953329821)) (node (lf 565315) (lf 864786791201767470) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 972852292208590856) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359055) (lf 107764085456946) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92368171745412) (lf 105564055535632) (lf 8560181064089500958776) (lf 92368171745412)) (node (lf 103915460059277) (lf 105558351282200) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076869) (lf 9150548947436481200212) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775456441) (lf 101164465455116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 94568939651116) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9150449837458353291292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820241050) (lf 105015306240036) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056383) (lf 7969885233938512265236) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663780156267462668) (lf 138549404860528) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860077) (lf 9298275998224501112872) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 972885278027612228) (lf 7047258149) (lf 7047258149)) (node (lf 3457321) (lf 945864778902454308) (lf 3457321) (lf 3457321))) (node (node (lf 88859811084653856798556166) (lf 1116998268757737488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117661100425350) (lf 9298122879135705120814) (lf 117661100425350) (lf 117661100425350)) (node (lf 1135037413930598572) (lf 118756383326216) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391835) (lf 115461338054716) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3277149) (lf 108864805060676) (lf 90119)) (node (lf 100616656707719) (lf 116555749425168) (lf 100616656707719) (lf 100616656707719)) (node (lf 4765294601) (lf 7084387493895012302902) (lf 4765294601) (lf 4765294601)) (node (lf 16040943791) (lf 7231925392399170682888) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 119857706909712) (lf 8707809059874974351416) (lf 2885787659)) (node (lf 129754989961386) (lf 1135012667535654936) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311307530389) (lf 1135024762163953750) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712016057) (lf 115458116829196) (lf 16712016057) (lf 16712016057))) (node (node (lf 1677893637) (lf 837765199141748782) (lf 1677893637) (lf 1677893637)) (node (lf 1515577) (lf 1116978477548552220) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 111057050353700) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 8117540251321749930004) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186381) (lf 95660598820880) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 9150368781461153497132) (lf 35738221912093) (lf 35738221912093)) (node (lf 1908965) (lf 945864779774967878) (lf 1908965) (lf 1908965)) (node (lf 3391789) (lf 945866977925742628) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3441009) (lf 127557442535506) (lf 1335443)) (node (lf 57728185999397) (lf 85769423388696) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698504331) (lf 7896071256936496496698) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 7305793433487435923464) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 13086867480) (lf 7969885260326791331908) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 1135043453861691416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 882780300131205128) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599003) (lf 7748515293456293724172) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 7822194198753371848744) (lf 8120639513) (lf 8120639513)) (node (lf 1810645) (lf 1062940778773078054) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 972870983906312228) (lf 3227907) (lf 3227907))) (node (node (lf 270359) (lf 954848888546885648) (lf 270359) (lf 270359)) (node (lf 139100905906333) (lf 94565516820524) (lf 139100905906333) (lf 139100905906333)) (node (lf 15503777959) (lf 1062968266563772504) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 6936804525309719674918) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 8560136024794692288562) (lf 13221568645)) (node (lf 58827831894059) (lf 864785690750451736) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339945998) (lf 1116998268757852224) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138554707312852) (lf 8560280116893024223240) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 3154255887) (lf 107212853329948) (lf 8707908146763358076998) (lf 3154255887)) (node (lf 4094058533) (lf 774704903049543708) (lf 4094058533) (lf 4094058533)) (node (lf 1777753) (lf 860285394758287372) (lf 1777753) (lf 1777753)) (node (lf 16980599005) (lf 6936723450620822208532) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054252200188107194376) (lf 105564055928896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 32439015923739) (lf 7896044225443127574568) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777825) (lf 13556768842) (lf 1777825) (lf 1777825)) (node (lf 3178773) (lf 891810587452260388) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 783720896249823248) (lf 1564827) (lf 1564827)) (node (lf 11806208975238779568160) (lf 8043600166933097791534) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 8559955857719852957704) (lf 7315742795) (lf 7315742795)) (node (lf 3227975) (lf 6936777505910978658346) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 10939662403) (lf 8117414170323392626744) (lf 13355901063)) (node (lf 33538124898341) (lf 864791188308672536) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043744303020015894674) (lf 116555749425230) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 945832893064970252) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 963862690173468712) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 7896026204447548293148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 945837291984273428) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 8560090972305744085012) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 981902379597906006) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 1134999473396236328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 1062954527366152242) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 891816085010481188) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 954863182198259728) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9150449847353957941294) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144620) (lf 6936723444023752441864) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162451) (lf 107764488110136) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 127556503011396) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 1117010363385823248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047159877) (lf 7896071254737473241142) (lf 7047159877) (lf 7047159877)) (node (lf 13577380161132323242088) (lf 8117369107938839773192) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9597722763) (lf 136350381572112) (lf 8707854095871248138296) (lf 9597722763)) (node (lf 129754989961356) (lf 7516831768) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295916693) (lf 1135043453861691504) (lf 14295916693) (lf 14295916693)) (node (lf 141303956054201) (lf 129751768203276) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 83418980732527781374738436) (lf 981880387217866798) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639543) (lf 9150539909450900865052) (lf 8120639543) (lf 8120639543)) (node (lf 1567303803656110108) (lf 127550328922148) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658034753) (lf 11140382756) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638221) (lf 5234688016) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107757) (lf 819749697698054188) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 1044943972181205062) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 990907372917112868) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3539313) (lf 129756868477016) (lf 872488965)) (node (lf 101716168335497) (lf 783718697226534936) (lf 101716168335497) (lf 101716168335497)) (node (lf 1941707) (lf 954865381221711930) (lf 1941707) (lf 1941707)) (node (lf 16309182643) (lf 8707745983091911983112) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997285959254020) (lf 119859854393368) (lf 8560235113882099269700) (lf 9887652997285959254020)) (node (lf 3959873587) (lf 7084306414808068325404) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 945830694914506760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846250203) (lf 8707908114877520871436) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 963872585778118714) (lf 14429642887) (lf 14429642887)) (node (lf 66524279021593) (lf 9150359772062875484200) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810589) (lf 990885382885965866) (lf 1810589) (lf 1810589)) (node (lf 3350935) (lf 12616957988) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 774711497837576208) (lf 221199) (lf 221199)) (node (lf 9298023808194401632412) (lf 954857686519414828) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66528037642281) (lf 5460866824533992112136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 8560136018197622521894) (lf 3440961) (lf 3440961)))) (node (node (node (lf 882786900221427845) (lf 3506557) (lf 8117450195821876772914) (lf 882786900221427845)) (node (lf 102816082665643) (lf 981879282806915096) (lf 102816082665643) (lf 102816082665643)) (node (lf 63228026183699) (lf 954868681635692608) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147447) (lf 81373255860236) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 981874339434151964) (lf 11745222791) (lf 11745222791)) (node (lf 4094107669) (lf 9150359765465805717532) (lf 4094107669) (lf 4094107669)) (node (lf 8120901719) (lf 747678908379611156) (lf 8120901719) (lf 8120901719)) (node (lf 17249050845) (lf 103364025614356) (lf 17249050845) (lf 17249050845))) (node (node (lf 6107144219) (lf 116559171977294) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 864783492666884136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 14765514844) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 1044932977064558628) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 1116987273641295888) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568800) (lf 7084387489496965791790) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 801715503818375176) (lf 16846266603) (lf 16846266603)) (node (lf 3539273) (lf 8707709972986590625834) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13745036271623) (lf 89620666875920) (lf 7748515317645549535288) (lf 13745036271623)) (node (lf 59927477723179) (lf 1116992771199516696) (lf 59927477723179) (lf 59927477723179)) (node (lf 1744981) (lf 1135024762163740750) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 1062926485121433612) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14161191059) (lf 819749701120606252) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 837755300114546716) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 990873288258060308) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 8707691946493453205524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 1135024764781297750) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 963862686750916648) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925315) (lf 891813887665029176) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 891820483057057828) (lf 3178789) (lf 3178789))) (node (node (lf 1400995) (lf 864793387331960848) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 1116988373153202222) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484331) (lf 97865662087176) (lf 16980484331) (lf 16980484331)) (node (lf 3342675) (lf 118759604551736) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 118760544075846) (lf 1335429)) (node (lf 1384489) (lf 1135043453861691408) (lf 1384489) (lf 1384489)) (node (lf 1477237858288320520) (lf 954863184077553718) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1657395039200723048) (lf 7231952413996934955016) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 92369915805720) (lf 8560172059089269456956) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 1117009263874179096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311307415701) (lf 747672311309844488) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615723) (lf 7305739392490930634764) (lf 8389615723) (lf 8389615723))) (node (node (lf 954848892909928580) (lf 1116988373153112110) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 1116978477548830748) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853205) (lf 860290894061338662) (lf 14832853205) (lf 14832853205)) (node (lf 17249050817) (lf 945847186716147748) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730829) (lf 7516389392) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 9297996777246626889772) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040927463) (lf 990902975072010314) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 1044956066809085988) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 6936804531906789441586) (lf 1409392645)) (node (lf 101166412513416) (lf 92364211552280) (lf 101166412513416) (lf 101166412513416)) (node (lf 1941701) (lf 9150566947541339553850) (lf 1941701) (lf 1941701)) (node (lf 16980582629) (lf 8117459179931387346952) (lf 16980582629) (lf 16980582629))) (node (node (lf 95118293049477) (lf 138549404860440) (lf 8560199086184591867974) (lf 95118293049477)) (node (lf 133603213631667) (lf 8043537106642709839900) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 1044940126038065160) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 846758097832935444) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 1135009371618508858) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184553) (lf 7895990182247599030312) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103053717661) (lf 12348809272) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293453) (lf 14093533220) (lf 3293453) (lf 3293453))) (node (node (lf 778255) (lf 864783491727163408) (lf 778255) (lf 778255)) (node (lf 516155) (lf 9150548925446248644652) (lf 516155) (lf 516155)) (node (lf 136904835899561) (lf 8707493781512778776584) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 107763548586026) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 8560181060790966075442) (lf 4765048839)) (node (lf 129205167055019) (lf 819750793317302296) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 9150548936441364922432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 765688905285795852) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224988445433233416) (lf 774711505823563816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1387141674337452052) (lf 7084333436405832597532) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 5973385241) (lf 860285395295158292) (lf 5973385241) (lf 5973385241)) (node (lf 16980484285) (lf 115458653700116) (lf 16980484285) (lf 16980484285))) (node (node (lf 10537361555) (lf 136352529055822) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 864783494948585512) (lf 103916399583387) (lf 103916399583387)) (node (lf 942115) (lf 15838576735) (lf 942115) (lf 942115)) (node (lf 3490073) (lf 891813885987192868) (lf 3490073) (lf 3490073))) (node (node (lf 2214797329) (lf 95662746484752) (lf 2214797329) (lf 2214797329)) (node (lf 9445602264933595545760) (lf 837765195719196718) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250187) (lf 891787497707962376) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 8707836073776157229098) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2751668233) (lf 95668450738192) (lf 8707746009480191049784) (lf 2751668233)) (node (lf 59926403915789) (lf 102262098051096) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 138546787516494) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130777) (lf 7305676342096147333132) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161240211) (lf 954857689941966892) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 7822284264148849655836) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 1062930883168428052) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 7969876226739257507860) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 1117012567442522202) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 9298140890235679752232) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 891820484734795844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1044942872669356068) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 105558351282192) (lf 1368103) (lf 1368103)) (node (lf 5839118407) (lf 9150539919346505515054) (lf 5839118407) (lf 5839118407)) (node (lf 139104127590573) (lf 108860778528776) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473751) (lf 107764756545596) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 118760812511306) (lf 1335431)) (node (lf 31338833174537) (lf 819740897712504856) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175256455500754599946) (lf 1135007169977909302) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023667) (lf 7231970428395444469768) (lf 2023667) (lf 2023667))) (node (node (lf 13624500363) (lf 102265520603160) (lf 8560199080687033729084) (lf 13624500363)) (node (lf 131403384971407) (lf 1135024762163740696) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295802005) (lf 801715506838388744) (lf 14295802005) (lf 14295802005)) (node (lf 8255266875) (lf 8117396131735627300876) (lf 8255266875) (lf 8255266875))) (node (node (lf 116558702747780) (lf 100066497511478) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362543129) (lf 6715389554328785485864) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766869) (lf 972868785353195558) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 846770192460890148) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 774704900767711248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 864785693971841068) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 1044950569250971730) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 103365233573926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 8117396152626348228658) (lf 4630683653)) (node (lf 1044936279962468488) (lf 1116985074618007576) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1941645) (lf 954868679756595264) (lf 1941645) (lf 1941645)) (node (lf 1135043461781422292) (lf 8560235080896750436360) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 774704907278172292) (lf 819744752848519196) (lf 8560262136579375169606) (lf 774704907278172292)) (node (lf 1089973376418857106) (lf 6420241642551826022428) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 972895731106496662) (lf 860278797688422412) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852675792889672121417788) (lf 990873288056274964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054144109948558278664) (lf 107215269249088) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136351858475176) (lf 9150404808059149271080) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 13154115652) (lf 778319) (lf 778319)) (node (lf 3440913) (lf 15838576676) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 981877083783626768) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 6863008546213539004462) (lf 1564859) (lf 1564859)) (node (lf 1117020816129425576) (lf 6936642379230459625480) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293509) (lf 118758665027626) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 7231970454783723536440) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 954858784151683096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361361107) (lf 1135012667536048192) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 846753699786424332) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 864783498371137576) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 9150368772665060474908) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043093) (lf 882810540257738772) (lf 136903762043093) (lf 136903762043093)) (node (lf 1056887) (lf 129752305074196) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 116559172206676) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 963862685006020648) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 882803389875388466) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 990893079265738788) (lf 3391773) (lf 3391773))) (node (node (lf 1319069) (lf 95665028186128) (lf 1319069) (lf 1319069)) (node (lf 581699) (lf 7822284274044454305838) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 990866690986508296) (lf 1941613) (lf 1941613)) (node (lf 3408207) (lf 118759201898546) (lf 3408207) (lf 3408207)))) (node (node (node (lf 92368171745412) (lf 107215269134352) (lf 7748542339243313807416) (lf 92368171745412)) (node (lf 130304812884139) (lf 954868679756480536) (lf 130304812884139) (lf 130304812884139)) (node (lf 51133264076821) (lf 9298122900026426048596) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249018089) (lf 103363488743436) (lf 17249018089) (lf 17249018089))) (node (node (lf 46730922074131) (lf 1116987276527599660) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925158) (lf 9298023790048298139676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820175514) (lf 105015708942372) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2023663) (lf 8560181044298291658772) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 1135043456478969976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 6715398563727063498796) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 990899676537126980) (lf 7315693637) (lf 7315693637)) (node (lf 3506473) (lf 972886377069330468) (lf 3506473) (lf 3506473))) (node (node (lf 88859811120682653817520134) (lf 1135012667535654928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126457193447558) (lf 981880383795314734) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 118759872987196) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p29521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bba408c8590ddd1db642986ee8ab320442ac4769902a15623adc8130ab106e63b681b88e571da40dc41558eb60552007c72b001d1c9e393800e8e471c8c007471f8e3e003a1a6c3b706990d3e1db834e89d714ec27544ab8a7a12aa257c53d095d12a629e84a8895b14f425644458a7e1112224c53f0891107e1f0841e88470f84211441d87c2107222ac3e308a936c62408db0a3330efc8cc43f387ca0fca8c2c3bd23090f6e0f083daa31b07b48c6519583de46528c3c3bf230d46461f59190a2e3172c8b8513583be44d2895c05f225544de1db9136854b0f0c15242ab87860aaa12dc1ef04b5097e0f7825e84bb07bc12e442987d210a2873c1f121cd0bfe1e082fe86070f04181430587820c12232c3eb08c90da61df836886c70efc1b14361877e0d82109c1ed042508560f6821484c307bc13050df812e437a15cc1f105710af60f882bc88db0fac236446787d6119a106c1ed04190bf61e082fc86030f0418050e9877e43a215dc1f105750afe0f882be84c707bc131440187ce10021ffc3e707fd0fee1f383fa87fb0f9c1fe446b87d611aa1eac3bd07a90f5e1de83d6a34b0f9c8d2517b83de45ea8abc1dd22ad44ce0f89132a22b0f0488a45ed83da17b28d8c5870c811d4e41c8752a35f074c0548649035e05da8d6c0ef02391dae3b581b8a357159c32047f9901e1fe23cdc8390f3546a603081cca34f07741ec42a18e0a0a840e651a580d2169c20051a3819e033401551a19db640040b78e8a88d30fac234519f83aa0dc48cec14d02f11d9e3db8766a337054c350844d09d5466635483629d7f3afc7b88eb908f23dd21f9c04707e520de41c883686330c648cc8a35062a28c28ccc32d06362cea18cc32f06320cac53351938b3a16ea234c62f08d1304e6099192a32f0564058819888d303e4234519587d2176c2bb4365877e0d923c2c7a90f09304e609832906262cfa609cb59062e304a8c9ca6f147e0c44542519181de11aa8c7c01d00f1463602e82128b4b16942d08704a31709e472c518987d603bc23451878d520d9275fd1871d7a11dc75f5187890611ec7c751858e2e0f5a8c1c3eb08d146061f3859b07fd083e0f6859d041d45fe063829886cf0efc1b3517d82b6067a8bdc5db013e09828bcc7070d790aa61e182a884df39c473f826f1d1d42fe15290b18c12181c2bb424b83d2021c12550a7a17e42c420690a68f0309c43c050bf8826101c85f43db8e3a0f6a09bcecd1be204dc7f751778df21bc434951758e121af287bc3e10b9643dc8b85173807645b28b8c1e9011a092a8b7c6430c4612828b6c57f07dd1e062bf85c907ba07a4043803b04961e041f747bf901a1efa3a5c80d0e9545ae2c586d70c8145a636c91678922190a8b2c7c10e9b1ea43a650eb8b4e43aa8b1c10d02f145861de871d03c20f5a8afc7170db5457638e81e107b1456e30183bb018e0a5a8acc847109220928abc3a50e2e0f628aac6030bca18528a9c70b079545468a487130e091a3633e868d0e09453e046824885d30ee4174514d87ce018c200514b8f561e2642a87888ebf21243af51498d4a1a8c2bb51478ba6182a108c1ed042143ae0f690eaa28b0ef438d833307b5450e1de83daa283161c34385baa27f06bc06c513d8d4e149436d44ed829e13b289dc6030c2d44e630181f90531117e355845f09f944de3508153069944d62958548a26718bc07c82bc8347187c2bb86550c8906860d081bb034544a62ac91290bd5445e88b8587211117a62f4913190321dc2897c7f110aa1d3a896c22903e944ae2b0855b07fd44a640b88411021449e023807aa24b171c2f351238b9209c42f35121817e06040c481cca23f1014838511d86ae073288dc5eb0f7620664188818a233063c05f5113830e07323c0d1130f01445e2c690710ac2156c202841320f2386c02f83fea22b198c09883008fa31f44889c8410f7144463e888410edd443e00d801300f54436331813109811d264108748a21719d433f8704a21304943268145220f19c4882c757101e20f2881c499023144060df81bd05521bfc181411f8d4e13f208cc11f002a0462041c093017d02060418011010143fe2dc90fd8cf61a2c38245ed8b3a08c41788065042517a62f6854d0bd143ee0758114a1bb171c2f540eb81d603a40e642a787860a9a3bdc1f121b91cbe397877a8fdb1bbc30b885310aa208a3e1c8410fa11c8639087c2800b21043c04001800a00042e482488f8b02fc01181148e531ca43f647258e4a1f1287cc7d510621faa87bc42110871cb43c147d98e12185a3bcc8430ef10a8e1e182a28e5b1cb43ec477790821dda87ac3e507e51d064158740a1e704ac097802aa1e304b4094802a87b30ef41ec50ef82ba13f2876c0c701b543ae0348212a1d30e5c0ee83d8879b0ed41e650e781da0af2324c0a901a5190e324855f0c85439687290e7064e0c3c53350e7a1ca304c1868a84a1cb0c84184831f14dd438e73882771f89438672c8f3f04e23c7286fc1ed0536096a86ec0ed0c4a0af286dc1bd0386067a86cc1bf038a067a71ac4050826103c71a50d785d60cf20fac1e503e943560f68567056e0852869c06100ca0732781c049023936c6239847d1e0500be6d890d3005e00cc72650d39b6236e401c8dae9b6300c401b803d1b61434613c826f1ce1433e13782751e39) (ReplayFast.packedGroup 6 0x1c6c8a152f39be23fcc1148f2ca5e320a43b152ef9d1a09dc79e52ed9cfa09dc79652eb8b5a2df2974cf39205e09dc74452e782621312972c64d0cd903ce07b80f303994b8e023807ea17f004c85f4c358d361a6461a52e18a12108a96fc1d9070a1c2c96ec31f07954b6e1df815b0399491e0399246a5b3080415552d784d233ea96acf2f1cfe09a47da5285824e4a12969c36f25a309148f252cf831603aa965c34f25960f32966c34f25971e843d652c981264b1e2e8825ea58b127c32252c38c4a1912960c53103be45f2938c14f0a0e458a2e1c6a124e117062e0855b0b8544fe0e987430eca44fa95fcedb03223a2a95ec043017d48e60e9810300e648e40a352bb88b21302955d2ab02c20ae295cc58b0c814ade15181c906094ad60398144a55744cc95582baa567176413052b1820607440bc52af8d321afa956d27302f14aae31684fca553011403d52a7817a0e6c8be52a58c2e07dc2d58238a547055c088819aa543060c884529f855e3f6294ec2af226d4a6e157834ca5330e5c8ae5293824e4a4a91dc07324754a5e07682b8a52b04c426152938a7a0edc32882af05d21e7442952918192031c5f7528f8ac215cc320528d9c06101c80e52418fba1fc49208448a517468c15452898df60aa2938c24522b649c41a752878366036a942c65105d14916300873b0e861f744169244a507011403d9281803a0452903c6b70c8543de38481d30bca02a487b47e1a40e1f8293fc1270ca2440293ec06d01b549ee8cd80daa4f31a6c34c8c36a4ef0cc48a186f30dea499a93ac76702f549ce3b287a6a4e31e843c5526f8092020a936c7670d7949ae02480bea4d30944153526584020a9415186ff24c9488622484470b224884211526784020aa4932c1c90605052e39c87c0820304040a552638faa1c9a930c06d03ee16ac11f525f8dfa1b6a92ed0e51fc9496e358825506cd496602291090055495e24f90f4a4ab057428e819ea4a703b408d52518a5e4362927c55d0ada1912926c3cd02f6492e3b287b2a493055c0ac802aa48f048c0a252458892102430b52438e8a1f3a920c6eb095948fe2d880750c2643b406e47df8ffa1f7a91ec5b100ea45fa91dc1452473480406d52378de61be436d52358bd648ce39c881ea463098c146522f8e2a1aa436d522d848a3ed2915c65b0e0948a630284468c5318a438252278c0a0a5a912c40f1fed488e2fd828ea4431cb43ad521f807602ba90ec0bd0515486e02f807aa4331ac41b352178d4e146c36d521587161c2c1e65213818e0362908c5d104b9483e2c690f4a41b1c2c905c3cd0d7e482641087aca40f1fd4256520580e6036a8ffc0a923fd479e38891e6a4070a8c154860704c148063a9873ea3ff031c12280d922b61e2439d51fd84a617728fdc3cb238205128fcd0f1060547de0658448a3eb04140a0414b829605e28f9c3f70ca2049c25651f18c0247328f7c0c90892103430b51ed818e47ae1e691cf01b147a630191e7a3a6471430a48518ff61d723b5c75f0ed51d9e3b38850a3cb054c350834e9cf339e413b8fd6a3c705ec8b680d8a3c3098c14451df84860a2289fd13f02f547762ce8210a387470c09f51db82ba13fa8ecc601088d475e3d4884ea3ab44c42f551bd8d362154301824510461e243cf91bd052d20060b386b309fd1b8608281788c3304fc3ac88008c2718643708612a3a707548e8c7110799473e3a187b2a39b032422351cb8b0e16fa8e4c8290c2d471e30083f7089147163da882ea3871d7c3a851c18eae1eca8dfc3f7082d46f60d7834ea377010c03ed10900f946e60a78699236f113427551b5a1da036a8d9c60107ee036c224919b8fba1cea8c5c605053145fe06d90ed0c2d45b63a08762a2ab1ca43de51538d3213aa8a7d1590d7d1e161118f3c8ed31e143b45121824a050288cc1dd2285442602c805b039944060dc8812a1ef036430a90ed8e8a20ba85fc01b00f10f6e1de83da9827032406d485f81f218bc15f485d8022007408e42a187860a8242dc049224121661e190be90af134c88448558e124552324c1d30c91212629d919a908f023487b484184ea462a41cc3bb22fd0c6618c8c1290630ed48a9482b87ba45b2407c5cb229d13b629d84ec901b070488047ff808644621e7c3b5079d0a5e1dd8296849b07a4126424983d20922212c3e108491ede0ed90ec83ff079c0ff41fd83ce07f214cc3bb053110861f0842085cf0ee4173434b876e0d2a1e5c3b507950f261da83c8878f0ed41e343ef87ba0fba1fcc3df07f111461f1845088af0f8c22b445387c6114a223c53f088d1ed63db87b48f3b1edc3ce47598f6e1d623a2c7b70e8906e640781b88ecb203c3b247e5901e1f923d4c80f0ffd1d0e40787428eaf203c3ab47758f521dd239cc7a90e71003e406800e901320344044737901a1cda414c82b10511f8e41587e28f9b20ac3e6478d90561e323bec82b0ef91e5641c87948feb20e43fa47cb90721f2a410c849108d1ff642487fc8f4321243d0479390921e4a3c3c8490f0d1db642a876c8e57215439547fb90aa1fea3f8c8550fe11f7642a87dc8f3f21543cf479790aa1e5a403c821100d05564188154900b20c440247d590621f52399c8310e65156642085588e3f210438f47e790821f9a377c85b0ddd214e42f86ee902b215c377481390ba)) (q (ReplayFast.packedGroup 6 0x11ec8b29172a703006c05f537f86a20eaa9bac3510751179e02085e6892f013424b811aa44f032c9135165a2ca043a9b8d1c9079d1cce3998726a6c71c441e451c9a3921ec29b0d2090d79119e0778466a697017c1fe52e78e2a14c498152c18c9a0494387832d079e1ebc3a987f5106e0514256840d0ce1482e3858699241549360f6823887e7122c1f9516981e612148c151558f420d32860c55508a9359e072817109d2333422a87e70e6135961a8917a9ac71fac402850e9abb1a9c27c4d5b8ace084a6acc089015934ae1a882be884302242e3842099eb1724138824a99db10348604cdf85d6084a66ec2eb0579335e33192e699a30e7c9604cc7a2aa0fba65ec0410b060fba0cbccfb263e065c6ae82cb19bd065e66e8cfb263e065c66382cb19790a0e3449168832f0a0c6688cd70906065c6b14cd199a20a0a674c5870c46336e342864499a30b2c668819719d9334623e8ce9268e0b0c66d433b83aa4932141c33b0506334419d82cb1a550cee13e8d128507160c02083bf077a0a0c66b83ef0f821dd419d826504d60eac36b8cf48507356416583bf077a0a0c6b34cf181ce356a19dc583008202141e083bd03ea0b0c10b821d19b60cec3438cf09ab309ac1658583008202141e083bd07de1f043ba81f505a2085c10e8d5906761a1c6b24197877e0ef40cb4d5b8c3a115266eccfb263e4d2c6ad82cb19b94d569a98812a69f162c323534b99f64c7c16982c719ad4cbe2e485eaa5c31a2432252578d12190a898c7b5107d35b6021921a9ad31c3c1e74b9787162e5a0cbc1970db20eb26a0c56d0c7d0a0e36b8283075507f63bb81fc8bcf179c0fa4d218b0a16e267fc3bf07824a5a67ec315065a295a660c08503ee08da652c05f25511bf6021807a8bcf34843b9420d84ee07d2042c08526c20832219c08909d2108a106c20d1a65083e89885e6841b329421c820f19fa33ec042821704520832107ccfd0866083c67d857d03ea1dbc3b987710f861cdc40c86fd086632941078cfb19fa15f4661842b086a35146a790dd0b8e4b8237ecd55086e3292219cca507da33ec0428cc108661bf2660c08504ca4d2c67d82691a51329667d8cfd010a4d3c69e9371080a4d8c1618d6c841b083464d4c91880a350237ec08504ca4d2c67d8cc104d64dd2219c44108661bf49ba420f99f600cc020802d0586083c64892571949083e67d820f010a1bdc1e08701078601749b182151ad24d542ad8567265e127c349864499fb083c6a94cc980ba4aa2654c7830e6e3332107c08507820f0c107823119524dfc67f8cfd19914dfe654808507820f0c107823126a94dd60428265269634f46aa8d29088209a46615355a6c24d5466d82cb1ab14d561689374992300f49aa8c90a6fb188c8c1537b8b0e125487a53798b124dde2ce85b899530f0404283c30b3a0854654801d00224dce24f811a9a030efc1e19372995332a404283c10786083c1188d011ad21dec1618d5c9b131a14658c5870b7132a66588ca9010932c62c380850b3a4d3c203841122e23622654c3c10786083c1198587269e32a42ce840322e232c29bac2c326c2335a67ec2c526c233f29b9c28f050a174413151718d0a16e23b4c5cb0ed245c29b8c405082632a29a5c3bf07820f0c12e934b04b51fde3f187f6a6df039c38f536d824a4b949b5d10502814da62b68640a6cf188c077848f23054d96008801d02354d8e117820ca6c30efc1e083c305760ae42b3935f803a08529aec09304c54d6e04380ac8dfb1bf41df870307820f0c132935b0aca177410a801b04b54d6e1df83c304ca09ac12e8d28a6b3159410a53578bb6027c1315355806600c466453538a7e032c0dc535193120c544c6534f87820f0c9a6c5a700d208529a5c56500360852970c08925c202ba68bc0891a2d4d0e258932380be1002990c08d0b96108a692c089015d34863df83ee9a2f1dcc39b80ae9a2b2f0418d8a5a9a270efc1e1933c99f30efc1e19210810b021467c4d11a46602ba666c087015d32fe011811a810b4c8410b931f1a260b2c16182c7199a345468b8d2526861a1c690857d1a22064465f803903ea021468dc7330ee134461df83bd26460462042c3bf078605ac0c88cbf015e021404380891a22346c2ed8262a6874c7c68982c326863452692d31f1a260b1c68b82cb199a0efc1de826507520eac0c886d71a494d260269256a68f0f041de93458d120cf29a1c3c1077a0cf29a0c623267f161c322533d8126096a99dc4b123114ce62cd8400a66f011499ac48f266703bc08d53318b1a12541f9532f808a126490752578b1a495a692cd2504ee32fa996c6b702d60eb2995c04d21e94ca62c683f2a64f16241f951918c464642992c3c1077a0ce2990ccf9263e344c1e083bd05864c82991c63907594c8619c8d14a63f0efc1e0931d8c4a0aea106c3c107860174106531b876e1a6c3b653198e2247ae0ed91eaa62f07bc0f682a48c5318b431446bf8d361afa934c02b234649a298ac6350c7a42c2989c2a70552094c1028576a62319342678668a453032c914530f82ce1acc27e530d8a564c2e38c9302a39f473c1e75309829a1a6c1a653078a5a1c542fd839d0db54c163308304a607077c2a453018e324bfe2938548a5fb0e841ec52f5866e4bd297dc79b0f454be680d8407201d4bde1128f3ca5eb) (ReplayFast.packedGroup 6 0xe0c9d05277840208ea22dc45b025f130425e812f07fd24061f583e70979203619892770402203247fc8ff120215daa55d4ab099e13245d854ab975613545db54a99f06101c7bb54a781921f82a05c5ad28155016a028a4b021a286aa52d0f3098519ce31186448cdf19cc36f866ea16f1b6432150a59c6242dc20990a4a94703440e65477898651dc25e54a1812e097a280c50103861312a4fc10b1565527606587e1824e1f82a4dc699029e526635e876702f147ee09291fa8fc30fdc32887e0a92f1e6c17454078642501aa4ad3ed0475524e11c93b504815246092813ea91f04140be452382ba148c27f548d8a4a476aa45c073225d1cce39980ae8cdb20d4336536ba6d619b2a44c023003a0342a43c1310609480e09384aa82ab055490154858206042c586540582065012a41c20104714ff62d693fca903183c9fd8672a8ff040c0a0547d82062c3aa3dc1bb09f91f863f08448a8f3136c26b8c80a25f0494a36912f028951de095846aa793008c0ac93c8a8db136c092946ca8eb070c182547382464f72a38c4ff09f205848c1546fa38222b2a36c3f728d719342564835904220d2a34c23b04020cf412054678a3613fa853c1b30891038685380e09edf104c2068f6e8117022c0e6539f83b2040c1c1939f0285519607a81cca8c713445db5105a20a0512a30c59507f1517e0b3815f08d551760988302a8b713843495459a2ae190aa2bc493274d515602393b483fb07f43b75453a7c6514600e807aa89f3abc6db840d1d5551361fb93ba9c97392c85a8407218d512e37d86f5073e1b6a000c817103e00143ba800103e9509607a9424a89307541c58830a88f1ff43d6544581e611aa9adc42b086a13fa68dc03926b6346c0fa52af829e49d49575443820604f2888c6910b8105fe888842282fb05f40d2817ea88300f40fa543f89b6051aa1ec10b028d50ee26e9134828f19cc41e87570287051c0d38142a8734f4c2215437835a05e23e4c64d024a01cc2d687c8a86b13749dc5433887a4ee2a18c3ff019e0a8aa16c069279d4fe69fc942ca85f0c9c5bc542d98ba0c3c608542b865e2a0aa14c4cf09aa2a4a8fdc1d923f55076048941ca84f10f42a4541780b61312a07c52d220f149c3214e3582ce0da2714c06904211c9e3279107248d0556066940e81c3390c71a8e2881170714a0b82a280df1c1c064853f03ae19b441e88330eae1f940dc931b0eda05040a2844701c2022c34c8103020e01bc0aa8726a84b0d4c15f5423906e19b2a10c7070cd94e060089380a83f0c7c591541d830e02fa3e2c0490f89506e2378118a8271a241a047c987ee46fc25687f10f912c96a098b24a7fb1c349fe403180623752a0cc7cd1075505e1ab809b240550561ab8260a8270fdc59454118a4e4ee2a07c093054550361cc82bea81716cc59650ab881a104c85547c583221f12a04c023017d501e1938a46a80b042c564540380be4602a00c32f148d4ffe2ae855b0c154ff6327860f0ce24fee41b8826a7ef4fdc9fcc321063e2a8a9fbcc5d064e2a0a9facb5716f20cb451e53f3853a182a9f8cba1063e294a9d6d3ad16594fbe07882bca7db017c1ff53eb88de190a9d6c5ad165d337e17593ad19bd4c0627193008ed30f843b4536d89a64db2934d31724d14c4e8589312a297076c8a5539d810e4e72960c4cf25814fa69779034a48f075c92351e98e2247a28dec37d237947b60ed91eca78b03d49e2420d807208329f0c03b07dd43762bf90dca6a70eec9a953cb83b6484a8dcc507237144e61dd9138849309c4124533b84664f82984c12d27951d6e019875a87e716341f9530786fe4c22964c487267549563549306a42b075490a517383be49521eec3dd22e5203e0f4880e85030a049645191891e4642986c4e326194f9e9f393e9126e0dc446a53e986e60e2c46053e7925225341bf88c28493021c2e48248a7cb480c12d53e3808a046a94ac66325294f862c3868523254f7e2cb85990e094bf60ee92fca7bb193c17453db8126023c15353d98ad215842dc44618d5611829ebc06707f94f560e181bd033511860ae84610a4613f29e9c5d308514f4611a8080a79f167c1ff53cd80c607329e5c20706054bde11592f6a2970f1c8a58838a793046c0cd53c7810a086c64d53c5838e4f0e31482be915b07640a048ab915622b42bb53c183aa076c0ec89808fd7144c40287ea961f28a40858b0ea77f4efc086810314fd4efe510810b15ed4ef615782d6a3df180406487b30f621d0c3f2882923de036a9ddc0c90c0211229dcc1e10e3a15229dbc09304c10f5e0ee83d6a4d70644049827d24d54ed602e807aa767189466e53b18c4a1902860c4e9218210ca08ec19101da04729d7c19124d54eb600e82bca75718e41d952e380ba4b8a9d4c2eb05754e9e0ca8118a74b02f478153a3863e4e860a0939fa3820f2a9cec26d02ea02ba9cdc023023944b60768114941301148c7811a8eb715f4896472d8afa07d22accb0f0152282222ac5d104c1113e38f844f0ab1003627483e108661f5c39687290eb6003422a53998ba217f29cbc4e919e14e56312939381da0afa695c6251a55052e1388ccd029620aa9c8c669106e20429c7c32f10ad4e363e8882aa7171d3408753898b1a125499553878ada11b29c2c09f0bb610a29c1c625057d459601b80e507c6))) (q (q (ReplayFast.packedGroup 6 0x3fcc7f384051fd1434602f94169d4b167c2bb4e739ce63a92790d0e11e4e438c1348e8e9e3f165c2c485bc9ceb39d413b82711e4139d673a826b1cc139ce8688f1f1cbe09ac7394f1f84ee3c7aac2c09b06b603d40b4407f802e007c03f55838b2e182a3bec77d0ea952fe2028f32a7e747041e34ead8b3e4fb2402c1c309f91eee40287ba9cf339e475646118c2255a2960c5a127e547162e385c91f9942d6a5f84d109ae2eaa7ebca4b09a22eaa7d5cb23145a0cb45974f27a1c209ac8714f1f84e209e478f4e799cf23c9c1388e689d5b3f5c75682691f293c6e2cf860a8c2347143084dd19ba24742788cff31fce104c6f84deb8b6616c46404de58b6616c45514de383b24b026e8d1c52acd372e72c8eb102e23cea111c2251bc508861118de51bc2372c1108dd09bcb379411382191bd537966f28e1c8447088c115821f044a3c6a111cfab1e22088c7b04fab8452086c7d54f998afe15ec7cc4faf8afa16042c190b49f4716841084de5843a37926f3cfbf04d640ba3c2c7851c02379c6e647859f461e147874fa38452086c7d14f139c02089c6e64de7845208746f14dd39e2638946e9821d1bcd3c4e7d78f6b04463c4a7d7c21b04523ebaac0ce032aff37341358dec9f4337f47d0821b1e71405e80b900b080e37f2abed0171bfa1034816557b8b2e55e62c285bca5f34be47008df7080a37d297cd2f9081a104c8034e7984d639e2abbc29d29fd55d69e7956d003a11aaa99c27723a948d63179532815b17241388087246a02b2946d28d202155aeab595752036100c80755758812103c80351c99f8a4722ab9ce010822403aaafcf3d1f8609ac81a50cf9f6e09ac7984fb99e6609ac7dc4fc5a19e3f141338f3ea6d709b48688fc4a3933ed4802826b1e5d3f3e38891c923a53db618d936a943f287caaf4ea59d4a3f3c1348f6caaa31c3caa883ce943f0cb450f5571848a489aab7c5ad0c2d55b637f859f025e5472ab5d017205a101480555698e220f3aab3c7110c2918463888610aacb47148e84d1b84d2346aab1c24f073a0a1aab0c699029e1424275555f95d20c4c514555d8b164ec2939c377226e49cc938555b8f2a4ef29eec3a7227945568aa93dcaab34f74aabc1ad06995556aa892deaaa70e8c1475551a26219ba923c4db248d550e26d9542a5cb443c11d450183de0a12037c32709a61934092806e888f17fc224844707ea106c28041ff80ae07fa882c125220a4b92aa7c33107b51b8628586e0a743134c9d05155a2aa1e62aa6c6430a2e50d2aa5c1bd0a9155261bb837915fd268e1c1836d13451d9e1c88766aa8f0904178823aaa8b44c4972554380e6050aaa0c5290db554fe0ec81d1134954f618383daaa77074488fc103223d54e61d1915caa6f3ba481b82cb1ea5457e1d1915e8bef17dc2bb550b8bf61b6a8d4c7032a1646a410a515f8bf6457aa9ac0ed299954ce07c846a93fb54cc4fe8327131954ce18f8321133154c631184850c89518602b9460a6a354c49a8832d06362792a98c9fd13320c4c4f5552f90be4e54250552da28606f418145018df61bfc2804a1f94420c5450f511f855e4ab2844d079223e4222615c377185554ae19e8238a8cb03c4a32505b9e163e5c165905aaa531c441e55527860208bc18255258ad615c430555238e1e0f2aa40c5ad0e1a5202a86c625057951f6a868c2906ee2bea423c345108d2c3ea3e8b0eaa170194a85445d88ba130260dc64d0c9e306aa14d0e5222d31f6a1484d109b6135c63e5429a8522a5c2648a9caa431754131551f8b0e5312a8ec59f07f501ae00f801b0022081c878806aaa37542c11d551998be2bec1bf8c28a8fb51f40868a969f273dfc6ee840d1f25529648094a4aa2f0db41c1838515e55456144828f0736098a9d0c1252741544e0f78288aa231614a624c37829e053461b550f87060db4578550d87060db45774ae187060e14570550b8e061bec37a94faaa1316b472390c3080e42caa83c091011e0732a82c04b017d022e381829d053e022aa81c70329de528488e55018022004c06850a780c60ffa256c64d07ee429c25654ff8baa097aa7ec09b039953ee2d28214a9f3165c2d0823ea9ef12843118640a9d70c6ca7554f583de07c44a28e35125153ce19684d9286d53c609083048ecf1a64284814f0ecd53be2ea825ca967049432684d9064e52caa76c827106e19baa75c70729d52b96081810b15c953ae0e884d9020a4daaa74c52d2771508e3279422a56f07bc0f681f1256d539e1c19270a9cb0c345c554e38dae191aa70c5970b79537e0ea8383079553762b3856d0c1550de08281d90716142c41887af0f661d4c3b294368ecf05e43b39178a9b74f3c262536b8246193c9b54ac387060db4561412d86020bfc0968210a9b3167c8a354d780da04f2a6ac1bb07b152662859498a9a7138494a54d1829a0ddc8b154cf8b5a19c2a66c0490229532e2e685fca99314d40d054c783da07c417f5437a86e050240ac53d23721a643fe8814a55b4c1c1bf814d255953162cb85b8a98716b4337548b89a6075ca45445b89ba116aa60cacd07162ef2a5fca4b09922932a5ecef71dfa101c6e254bb863e4e82a5cc391158952de0f092f4a96b52d452984d7176152d626d84d514954e860ec93a0a967042c9b554b1840252be19a8236a95b1cc405753a18206) (ReplayFast.packedGroup 6 0x97404b82a8a6d739b40b88ec09d1f217c88a426f86d64dac137484190823cfc1398e8e935f588c4d780771309588e03a80731459521e3319486ac431354a764ca9995233d297dc25310b14a161bc82af253a4bec942561f8a521c542a4561d8ace157c2dc54cf8c9a133ca67561b86e2474a957c509255d4786009804323c145be8b78640a16f126c85b5619aa2e552457555e3abc607d2ae0c3a307b154461579036a59b04c43319115060a08041a041a981d6046a06ec2332a220aa206bc0d70352037293dc70d0f5e1ec441b8829247f5704338433b8e16053c284833aa37f032498c4cd18d521c54668839f087e1b6a876c1db1527032493d93ba94470dc48e9814d25990b5654a90ed152e1c6c16a8a23237e292c0f0923f14ea45741ed914506d60e8c1838a6915320abc384869b260e1e8c3cf879b108a4a1454984e10a92140c35e56178dca0d3291fd1bf21d2292a8dfc99105aa288c05490ed152e074c8df8a990bca078497a923f147146fe4c882d5144602a48768a9703a6078497a8a390a5a4ee454484c709c216c403a8a9301ba490c8df50ed9322585c5258a9505aa288c05481d31512032430080d921da55bab0bd15d0cce0e8c32154599ede4a52874c39522b90b568ab8a9928b22a5c0ee92f514721c6c97e8a4b22860c1c8a28a6921d229d48d3836b03e62a2454a82af0e12179430a88270f2a0b52b0ac55b0ace191ab09c52f27715166333945882a30de40a854458c4e5112b08c25b29fb025ca7e560f8432086c6f8422384463e728a0d3df2281583632c8692a3ff074c8ff560b8c021f82b04c5b50b6e15daac3c2791cb955662c1857d20e950ae195942aaa572a8c1948c5c9fa315942ae85b89d5319641804e759cea3f447bc82691d51083e2c0820f04195276011801302294b8e13f8cf88f2f1814a4e4791ab0e393c0b98e7e8e9707a4043871e85cf08cc97141fd83fa07d20d2ca3d02062ae20a8c30f055e193c34d87070f2e1e444198845277a0b54a10866b0d7a1aec23f8579034a1e8c983834d0696054413585b3007a07d43b9874b09b6043a0d2c69b0e0e0abc1878797108a1af4281864f106619ac3c89421098e0b54aab81a510620b6c333879b05ce517410e955903ee16ac9dc952aaab34ee451a41a5861e0abc0d247978f2e1e7caac5607855e4c1c086955baab61e8ab02c15d03be14740ce56038a0a2122938c073027d2146283927110a221223fec1bd228512ae36f86dd089a12ac27587f38ffa1fcab00c63b0c6615daaffc3c30c121c12afac59b07f505960b295f4a4eb49d435e55fda4120f32afdc59b264557e62c3863eabef360c9988cbaabeb0584015472786361c9aaf9c52718c9492e92583caabe31aac3578576a73f01cc9cf55ef8a7e14ec26e8c64a737004c9cd55ed8b32196c2bb55eb808e486aaf4d5e102e21f5c403850eabcf012c87a55e585224d32af1c5c923a954d60c89534abc314fc29d95e0883b14fc29d85c708395786044841eabbf05c46b195daabbb05c428755db8a7614f40728452abb3107c3e18802abaf06f425f55d58e2e0f52211c5c7084552a61e086590e091c9e26d8726a71f075c038938e9edf01a4aea4dd59baa3dbca5455d58b4e0ffa6eacde11baa10146eb44c38cbe130a959c35925655746ae882a4aba718a415d462b880637da313c62b0c4e1c12ae8c0cd04c1573e2ce8212a4e70abc9394835906a45e2ae6c6210c3e1c12ae5c22f0101464e1189192ab93076c3879545aa8a0f3a0bdc1d3072602a40bd55c78d520da28c5c0cb2315571630281f91071194e32a86530aed570e38887b721da44ea2fbc3cf03661ebc3a992b48be317c42fb46158c0218528e7c1db239d45fe0ed80c90e2218048bf51cfa39e036aa35c12509a651aa95ac1d7256947068e09568ab831bac30b55bf8336028c0cb55bd8976019c20055bb8cae130aadcc30925254e7e18f939eab6f156c2af812f28ee11ac00e83feaae755cc6fe902d0826402aab9d573082a103c6fa551d87f65474adac5a30e0956ce9ef85b8ab63567c2e055af8e3a4bf2859c4cf216556b68d2951d055156ae98b802b2346017415455a983b63742a76c5ad29da55baad3c55b21e94fee0ed83cca62316b430193fb262156860ed871123de0f32ab7c70d2add42e622683f7217142ce300870d0b5a185c413882d0fea5682857d0b308f242baad2c5670c89568e2c385b90ace4cfaad0c7e5095935062c58d410bf9567e9bb8236ab3b159c2dc559b8b3616e23ddc7bb0a2956662b390a6ab2f120c80455958ab615942fe53fba7f6185aac9d00d082637fa6a9cb6b0b5a2da2648cd3d1922354a812d00d204a11ec76d5591870a1c2c9b092dea2ab173c2fe41a78c02185a0d2c1a7034a4552aabc7af0f561e6c3cf955705d150d62949434ab1f02f40d0428b81460a2a965c36f048a1c44301958f052e06a40d792caab1f1e2c3c487a10f560d3c0d291d0ab1b489c91487e50f1d562e2cd85bcab1308c488851718b2e45c2ac3c17102ea3b3a752c3e71d4954fe5578b5b06fe2d0258cc373163152368189019080a4032960c5d525813e662c18f98a8e7075ca9f54678d4e519aa2ec31b28e547de30291f6841b160410654178d4e5232871c66328b938a62d38e28889f0f8c2274e959d423a5c2028e94a1c3)) (q (ReplayFast.packedGroup 6 0xe8c03c85bf1ba545d644d90bb06622364013801703e6455c45e811502063ac285dc1f103da1ff617f82fd0de61ff2852c7090bca1aea778c2af1de138de45a890706ee0de471b89189de307c418581f31e8138f60f988b5120e07c41998905055e3caa71bd15711790ba6b0b82e892c3140cb2f48b583e207bc4b088bd0aea158c45a91990c8e38dc081889a9c6f07c40f78961116a46641b081bb038a38f448c88bd07221b0c48785091c6d38f61de801721f538de2938ef0916b07c40f78961117a1b0c487814f06d60e6448c850911364ac43b2884f0d86243c34c81f103de258445e850922ea2442361c16711691b0636186dd0d8138ce1fb92409c631674119918c9c4b12c48d24e1d8c02229a4bbc4df2b7525b633b86810e0925ae954910f00b6016442d4967890611ec84244759e7211d479b49578b0615ec79e49438caa16a2463c1bf038a066c0ce80b707550f2638593610791211e13388468f231e448d048b583e207bc3598368915f07540e9887c915b04d409c8dfc91574f041e348a78e224dc2448c8911c3e103484b4891880e1014712463b803218cc31d9312911347bcab4488580e6473a43fc1d9238222b2438c27d25651fce8359075081a385a3f8ce19080a387208bc407082641f2014cdf11fe610347f44021846616f200cc021003201ec08b966b00521a14b2d47278a82110a2b9c5190d6915be301856e8447583c111456f83ee0a622b4c07b25f1158632c83028a3f07848a143d7872e0f5a251c3212b910fa61f487f32c05113629f8900805300a44a143eb8e1a16b439343e9889a480a1f2c5fb2ac500a601483e512ad0f9e03987b30e861eda1f2c029112222d494783e512ee008400c83e707d21c5429483eb12da01ec03983f7115e38c2014c56f0ad200a494785610ae61c5429483eb115625ac2d69675251e1c5429483eb27b20f941f4888512ce01cc71e43eb87ce0fac26e95d70a910f9628f9654805300a494783e509465954010801900f64f6444488a687cb14cc9474029805221fc387832703b2045caa24029a51e455c01441418e1a4c42014c327118e00a40e8887080530c9c09280190052045408b81410e9e1d5c3f8883d28d619bc1f284051da1231e193810310e321c4a4588c692e70784ae04961872e59da459cfb31e5a09a473e488d83ee462a444c3e507ce0fac4b0896707ee222445788b300e622344b9889091670f941f383eb116a22cc4b9c5ad2a1213a485d48af87ce0fac71b84e91c65222608b888912e622bc3e4897692cf15cc2b0856f07ca15a41f383eb115625b4442896b12ce01cc2d696532a1125862b985610ade15a41f4896107ee22ac4b6888512d601cc2d68e3c92c30f941f383e9214925761bf919c920318149aa4117898e0f9c1f58117097e06f44b089010de6152249fc7190a911e8ea4b87a2919b11d485648a98c02374208bc961098e045c973930b251d045e4b084c700520f9400c83eb127e22a4466856f0ad215842b988ab12c200a41f2801907d6257408b81051b623be4b2ec4711de922a64b084c72d0659744545683898e5a0c973928ead072584263930aad031c2c8e7567f87ee47dab3ec28f05120e5413154998e22185a4b0c9610a4e22a626884c911512586b3e89610a4e59fc4544961898e526429389612cff135c263949909aa22d2b3ec52712ba15cc2b0856f0ad2135c455567b8d321c2c35e496189b625826f3cde71e71331e0208583198e4e5ab3cc65905fd1dde3bb81feacef056c1b044578a7a14ec22b566bacd659d6010801900f5179e2c185e6ace719049868646ace341c4161904c87ab1c6c1ea566f8db21282b36c49d088559ae1f283e7202d59a62c181f483ff16540ff566781463c9e2ef8f26accb075c03880daacc717f4790566183ba4bd23b5c12307721dac958565f89c64ee28c2c1dd074a4612b2ec02907ca00641f5893eacb70f941f392f8a71f1c342d7938eacb3399c2748e64acaf1b5c8ae565587d20fac6ae54d582063b2a8ecc717073253548c347dfa96e1902276d1d90fbe13b2a4cc6571201252e1c8870912930434a4c49438ae61584322493f822a1282451c37f029a1a6c384850b24e921fe43f893f00e6228a49fc87f129224fc30080c92caa036c39d87430fba20b48e3956f1286252c32b84e112011afe1bf86beacab075c451565389d238fab28c1c3037a0672864d0c908f63c2ab27d38310be03d408f564d86660f52b25c3330cb20c040de91448feb1374b0f44a9824a1d4c3fa88ad08f212a2b24c32f06562a1ab23c6a70c7211aaa0cd3cf055113c638284f12c8d105ea0c8416ac8f189c2355645a6ae110a991c5a30cc64c8ab21c5a30cae4c8ab20c5d906b2098a59dc31f061a2ceab1fc5cd0b9e1c12b1ed507294558ee3118646aa3317e42f9857698772d645a6837316f92c66a42810d144d2bbea8c8b1915de0e2c61d4b1986e22c629b4c55d26d158e695983d30e0958c607c910c94db29b41869630ac6f04acb134faf8c4611aa22ec65708b93e6637f86f50d253de67d78f991ef215e47bb56358c6218dc2bb5633950e0de4539563186122a0ab17c391185929b6536831f182158b62d18657080158ae2b28428ac53196418256278cae1302b11c5d12c454bee2b692faac4b0a3c049828694ff0b5453f562388aa) (ReplayFast.packedGroup 6 0xa5610d915d11e60a544228929116a45744618027002e228408a81031d9d0d8e0f881ed06c521168ae81f103da374c48e833b06c70cd4b3c433b8aea158c32042e383e23f6a14ad15d11e60d8c8ae88f3129a22d41c888c28437457419d8295129a24a41bc915d0436237a14ac29506764574171890311e221d4422870b03b64fec69d892085c74574280821b017a4f9a14ac33b07d20eec0f881ed03de23ac46e89150e1621cc7cf8d3b1f6a3f6c06381db094e0a541a387b30f5606e498d812105c6192c18288da908b211447949218f661eac1f483bb03e207b40f78f9f1f6a3f6c0fc829505260d1c477931b0372192ca78491591d60dcc46e4363917a4f9a19dc33b11d6247c49381f103de0d840ad88d507d207e48ae894d03da0e0c7cf433b83e207bc1b0815b22ba0cec1b18385118523a601d8ccc86c70e4419dd15d07d20cec48a81f911d2235a19dc1f103de0d840ad83630d2a247c361891d11de248c45f81d50a120cea48ac1ed03e207bc1b0815b06c61a5448f86c322ba2484474830b06723e9a474c1f103de0d840ad86c311be23a445c870b03aa245219dc33b05164832490c8f311ae23ec45d83110a120f22485c1f103da242a48fc1f103da07bc1b183610df251d2488c33707a9243e0a689488517177c145490b866659e2484c5630ad616f210dc01f03da005c7978f9f00f2086c6f948f7817e23b2473c0a3121d238e47188f1071a2302471c37506ee22ea46cc31d06da2372464c1ed0f0922a676182c51ea1228e05e951291370d2416f82e122012226ae383a890ef192c18248518192473a427c87d10f60dc4437484586e623c240ac1db0e2222223f0c5ad1f9d1f263e488bb06e223c23e4c36f070e23023ccd48709c91afe26d87c88ad323cc4a6837d125114862ba85632ce512ae0ed88a8894f0dcc9fd43e98a4207b40f7931705461bfc95b83e9094e14bc00f93cf0df6148c0e480c10dea15d40138563002e4c0c3cc846b21ea236403d84e525f2158c0f6856b0b7a1a4411b44a7a62e1bfc95b81ef03da0a8c0df81c501821bd401380170a5e10c4981819b0f32046a1f4c521262e1bfc95b81ef03da0a8c0df81c501821bec37a8575004e007c2b180250ae2005c43b83e90852146427e8549230612c421584e1298a15a21f4c521262e07b40f782a3018206fc37f92b710ee07240e286fb0dea15d4013801f094e152427f84c708d623641f48881111621e4b05888287d3148498b86f503de07b415181bf094e007c37d81c5279e152426384ff01821bfc95b887703e20da42ff83e90a7a1afc0e987e1123e253c495895307721944093814d0a0e1a8425591008fc315d4013846b0fc2248c490850721711afe46287e1117d0fa6290931703da07bc15180c1037e1bfc95b88770ac6005c37a84a70df6071487a801f039215242ba802709fe11ac46c84c703e20da42ff895112b6232c4b285070d7e0fa422185fb11f202a474546bf9196074c29081ed03de25a40f882a3038a4c5c37d8369125e03040128017014602fc21f828711460dac4b7931922be2502253c521262e07b40f782a3018206fc37f92b710ee17fc2a0889a87d3238c25388bf1182233c46483e911a9129e2538931123624b44998937077219443848814894f158c2b881ef11ce177c2fe828506d6129c492897112fa0fa44af44a783a6129c4b1885112f1129e0a683b703a614fc34d87090d7e213c42287e503721db425393ba91cf07bc790951311f6240c47788f707d319441f448e392b625bc49788cb12d2259434c837f0e1205340e9894891b31bfca6d489b887a15d4013856b03de10ec28c8f212a2611ac09788ef11ee23d447c84c90fc121de37a92ff0f3317fc00f856303da005c26384e309ba531403d87850476239c47187e111b5148646c87990a42242444d83c712221c4443b91ef1215226e290890903b2226a48cc2cb02ed23b60f792d48f331e6447685210702242248ac1ef050e0a142ef80a3255d243e2ef9512920f1d7c3d683c6920b07c40f7839d233123662908909063e226a45ec0bd0a011e663cc89190a4224242ba81f10ac607b43208647070a1c6498684e3117a23643d587ad0f3e2084486890f0d86145c4838549260e0abc0de962912092436284967a91b3148448492df113522d60f881ef073659da3ccc91111b222f445a839d0dae241c0a6852112121e64388889b121a028ca89490d8a4224240ea810302ee1d7c3d692dc91b30e9c45a47998a4224240f881ef06d646641b689068a431e64476852112320e8c45ac1ef0b7f17ec1434521921a1e6447685bf120a38dc45a89070aea158c35b869b11b222f40ee83a112221c2448a86bb109621143ca879f055e4ef494e834d01fa243c32381490a42067248ac1ef0bbe487246cc8d9121b16fc482830d1135236644d81d10b7e241471b88b5120e054488f9607122a258448647999c7a16fc482889b11b2245418d8e37116a241c157815128ba24643cc83a50f2622f408193bc9c7b16fc4828e37116a241c6e9c1f1055e3f6a46cc5bf120a226c1868dd311b20cdc2df8905116a241c0f8929e9ba716fc48288b5120e3bc471e8dd2a17707b47cf4dd3842e16fc48288b5120e0cfc77845bf8aea158c85d83330c8207b485d83330662236471b801f0ac615ac00b917511da)))) (q (q (q (ReplayFast.packedGroup 6 0x216600c8858921b00648a841a38032068a47bc019229123be00c90f091db0064879402b803200aa2bbc0190aed1b061c5944924121b02307c60f0dd619a23cdc37925390ba63d787ab0f361e7c17448e38032442c2ec960083f707ec14b48d9838e1c1234ec4d90d390a5e10b8296894f1c2c25348bd8716243245ac477198d227e301949891371c34a6745698b0e45c222dc70f0ad1022e045845a86c7196c1b1400184d6000243bc0412cd1117626f845c90e31c6cb264863a78e33ea429c52f19a1213e0ed95688f93024c438476980320a441f491a28e5711e46b344ad899e12b2370c50929351ae618794228d3b0c9ca1e461189a244ba2e1c3c5143d15a619693a08a030744370445b8baa540a1b1c56708b500062c080008693188c8b441e983d21da21a3c36d2a910c6e2d091a885c70c6c923428b83aa539a111c2231e1e3cb410f8dcc83f715d42b186870c8107e60fd81f922ae0a2a16fc1530b850a2e0f7850105160b8c1b182df07d20eec0f881ed03de21d447e88f3018e180c0ed871123a23ed47cf8d3b0f560d1c1a4872b11361db4090887711dd0d8e16f828b07d207bc91642df851607c40f781f923320fa443d88b511e224cc16f892911da1c4405191ec86c339c41338e58851707ec0fc915705150b7e0fc915703f50a2e0f881ef03f2466416f828b06da0fa443d893311ba076c30188d9052e16ac453428b83f20b7c0f881ef23320fa41b0887b1266076c301838105150d861b682de851723c4145956906420c2448a42df83f607c40f781f9233224a41ba88bd11e50a5e00f81ed002e01e43c241fb852e07ec0128017116a23dc45d429783e207bc0fc919903f6230438a88e306da25cc46141fb916a07ea149c027002e045210dc10310d507ee0fd81f103de07e48cc8025002e457443a884f11ed07ee8ae83e904360d8c0e980c703f207c40f79199077607b40fd9487052e0a4c4998969029a14f41b0872b0f560b7a1b0c1f103da521c4b4812511610a4e0f883e903a6031c0fc81ef23320eec301871123a21ebc3d58d3b106e1e248ad82930e5605341b0893085270fa430181f103da521c0f781f923320eec09082fd060a0c1c32586590eda0a4c49a81f103de07e48cc8568852f07c40f681fb290e0fa410d836303a6031c0fc81ef23320eec29d814f052e180c38891d10f5e1ecc3d588370372048417e8305060e192c32c876d0d4224d42b4d4cf125d0a5e0f881ed052e0b7e9fd83c70e1e0c1cb3c897a852f07c40f781f9233224cc1f487ab0f3e4b4c45a88fc83f70fa410d836303a6031c0f881ef03f246641dd81ed03f60a5c29d814f0ad224cc492897b0d421c3c18a864f27f61eccaab81b905be3e7a2b4c14f0a760fa40e980c703e207bc0fc9199077647443d981b90ad2246c091889e8ad30fa430191d10f561e2441c915b0f3e1c4429d80c707764b4c89b889b0ad10a5e0fd821b06c607e414b8d3b0a5a0fa40e9836323a21eac3c4915b0e22180c0fc871503e207bc8cc83bb0c2225d449889230c9e09143b688fb0d2a542a308c36307d2180c0fc8361848e177c8f34297924a25ec3878315124107ee0fd85df07d2086c1b191e906c20d8c14b4361804a005c45a80be852f07e42fd88ed11f907ee10d81f9048e07ec1b0897083f7086c14b814d06c634ec0fd436183f218e414b814d03a614ec0fd892524e6257a14bc1f9048e07c40f79199126624c429d814f03f5091e38a921683f7074c1b183e923a21ecc06383bb03721ae41f4860303a60d8c8e887ab0f1220e406382970f6a1c440f881ef03f2466435b83bb03c6227c44e8863048a091c30881fb1136214c7a190490d3a0d8235cc3e90c06031c3d58789052e07c40f781f92332048c48d82450ad30a2c477421b916a07c40f781f9233224a40128017017e086c4794363a2ba0d8c1b8837b116a23ca1b1c1f103de07e48cc915d125222d43e443618b0244a2149c34905c5086e1bd88ec83f307e421f821b03de47220fcc1f911da086a0fcc1f9043609948ae81f103de0e241c985692cee230a0fcc21b22ba07c40f7894d03f20dbc1c389372cee23520fcc21b07d207bc14988eb217607e4493891f245a24da149c21b07d215d40f8856303de0a4c49b82451f8e0abc49383630c810a4e0f78fb50d720c1c8ae894d03e207bc1b0815b11aa07541e387b30d8625e429d891f124e05248ae894d11aa07541f483bb004e07b400b88b7022a048c08181b905263b1a35cc21b07d245744a681f103de254412289370d860d8448f815b12f2052449388d50a76075418486b90f660f1a4a8d15d129a07c40f681ef1f363f1c7e482dd124e0d8c4bf832d116d24b628492b092430fa406388851161245648d836312690a2e3d888290f661d0c1f481ef2ace0a2c9e548df8d2a1a6434d94f4852b0db414a46b987d20eec0f881ed03de0c2481b8fa71f920b7c14981b88c231eac3c487b30776031c0ed883905ca06e2170c70b27f6485443742958612544210dc21b052a22d448182e106760c1c0f6833511de2264091838525be07641718f2f0f5e0b2c343875329ae08ea170c295116a240c385821b07d20eec0f881ed249a16ac44c81d9067659e447788fd0626180cab48fe50c223e7469b8fd90f561ae4170876c916b07bc280c287087e1402422c1d910d5) (ReplayFast.packedGroup 6 0x7bc03f88c512760e9cad493192cce23d203fc07900de003c0fc836b00fe5684461407f8d6e01bc0fc836b2b4205ea03cc00f00de07e41f4886f110201e444983a5073e0e9c0bd887b10ea0914965958d0d2a1a8420d8523110d01e603c81f907d20e841cb8fc710e901e61f4860303f20dac43e807910ea17944228dd080f321f41f4860300f21ec441495670bbe228a03cd2df10d5003e1f4829100de54943018025003e03440078079110221ec29f80cb00fe02944498709014e1c241f4860303c202b441981e310f20abc0a89307111e1e9497a878d227221ca0f1c1f103da521c485888310d6223c080c4d30c9a0c9ca1040ad83e207b43cf931b260e0abc43c94871216220c326888e814f05341f480cb0a7e07e41b581f103da22bc43e83cd0f661eac9a987892636048414c864b05ca0c1443c40a590ea0534430816b07d2180c0fc836b03e2078c35b83a3115e21f41498fcf0e2247a41e6821b0af21ecc3d587650fca1e240bb922923ee489c2e58591015a44a401c82b31d6501fe0a683e903f20dac8de824511265634913871508361e2c3c487a10f560d3cb0d86950d4221f444383bd03c2146c27c8705277212cc1a4407980f201bc007807f014a029c0e983e9018e040447a852d277207a417080da83d30fa430185750ac615c42b5873b0e861f7441691c72ade23e427088fe82031c5c00f856b07fe0ef40e983e9018e0a44a9286030aea02a48ff921312561cec3a187dd105a471cab7892f126a50d432b84e10e0a1a9ca3b40a787d223cc8ff8928814b0fa406381f906d61c4471e95a111e901fe0fc8079074601bc007816b03e2007c0f6856b00fe24a449d8293014a3b2c157891d290e10044a083f71da5029608188a080ff0fa4063860303f20dac052407983a60fa4063806f001e07e41b580a700f2256449583db0e120c1c487894f0a4e22949dc84c7247101e603c83db00fe07ec475407980f201fe2ba85630fbd01e603c88dd00fe2424464407987d21c240638603003e005c19d890b00f2040446485ab0c2e20b441187430f125994ae2889c820305ac0138017022a07c446d8897055e5352053c00f02d60eb40fc40a5ab52239c98c400f80de07e41b5800f014a029c1ca8905129a56844ac40a780de003c05281f906d6029c47a89030732568447940a780de003c05281d307d21b0c0fc836b0152484c39e875f014e25e40a78177020622da053c02502d6005c05f81f906d607c40f795c702922462052c16b03f20dac1f4802503de005c449839d073202fc43a887d1e4e47a2007c06f0d860d0c1f4860303f20dac00780a5018e43dc1f3814f0d32142444c80a72561029638481f906d60fa444388750d3214242f2914f10a9003e03787090d860d0c1f4860303f20dac1dd8265072a22bc0078881110e21f429f80cb029e1a64284920b079a13b42f187b30f561ea43f287890eda454c8fb92270b260292007c6c303f20dac0078509128a56844a9400f8d860d0c0fc836b001e251446f814f014e4ac445040a78e1207e41b5926c814b186c0f4400f87d2031c384860303f20dac0f195a926324fec2f080a5014e1ecc3d587650e861f943c481010f6e456c14c805304961e0c00783df277621921f3c8f10d8623ea170c073113105ee0fc836b07d224ec4a6839f074e24a447982452b1a489c20d878b282e1e84968894480df00941f48291003e0344442952512aa0f9c4be888b11a2074c29f83e9018e0eec2ba8027004a15c417083bd03c21c740bd89330d360534037897102d21ad40e687050242192c0dc844d0f4e1c1c3cd897b29522492037c97d0aea158c28c93b90c8e0fa430288670776078c27184dd12f622c4037896882f7074c0fc83e90d860e544b888fd029e1424054817b22da484a170c97d11a207e41b583ad128e1b0c38582e112e21eb434c850910421af21f3c88b110a23440e9895503f20dac1f48025002e0f9c05f88fd0152484c39d87410f121ec4913824512660e644a38293078e39641688e4e87cf22140fc83a3128e222c1f481f906d622c418f83e71155246672c89191cf522160fc8ded074e0e841f488b1111625f44a380c70e160c7c4424ded9116255447e8fa7128e37b40518fc89f4f3e9c0fc4ded87d223f444588b103f2007c2b1857103de005c79085fd073e24cc03d824500e637b27e4c3e9018e07e41b591eb27961c2c39d897d0f120e7c913824512653f1e8de887a9f4f0e942904f9f8c06229a7cec1c7038256fa7cdc58b29c53d462c386469e1f16142fe4ef180ce4f32763c70906421aec90493629d87059c359930f08d20d9271ec0a923d538de04f85db04bd374eaad929c921f1a6c4874d67829e454ca2394489a77123c9a0465b897a4a5432d82bc95eb2b5c5718af50f2e2be269bc51709ba15240de92ba99a3042c18f84cd024a51bc1e34cc783ae01cc8da956e891b0134077848d0235287e311848b230525fe2ce81ed0b0e25d633f910b2b9a17642bb40218b3a00824b9c59f2b69006600c963492df0064a8c45f1803217c24b2c0192515258e00c92fa92c30064b04495f803258024adc0192be1254600c95ec82cb00640b24937803256aa498c0192491194e00c8652924f00648fc406b803201aa491c0192629248600c9268923f0064989491b803242c248ac01924b1)) (q (ReplayFast.packedGroup 6 0x29a482c5cf0d5a15da45fc011117d197e915865f0aed240e2b6826092030d641d548ffa2f6110a47ec62701e703cc8c148fb92e60ffa47cc8f91df6371c2038efe91f323e420984051b8523e66e0840d1de523d6330865d0aed05960b284fe91e7193c535460985220fa4304860712bd175e2eb870491e3442437e48eb85964102473c6790d061c12471cf551ec210147ab48df837e152246ec5d10b1617f246dd6230549235e2e8857691ab008c09948d389b2042c0a148d18e0a0da4314866491734b3c0c5818311710d5e1ab83a888ab026c22a46cb8d961b4c38248cf9ede2242465c393150d025e04b80d091932f2c1898a62916f392c8558e2f080a38ea448c891116e4242048c091017d231645585fc91870c344f248c183ee021431482f92c7e15da45fc01d126d22ee0e281bf033922c62c285d1116122e609981cc916f42742098e20916317f4457c3c3053a16742dc88ab8ca62432452d5cd0aed12e625c83fc91470bac9a648a18932190a440d0bf258d218688792bc8fdf443c120477981da00aa3bbc14f0d3249d23a3c58d091658ea397c72f021604344c0472f9322040c4d3472ba026102480f47238e4639bc2bc8e6c8e4715f42c08eae8e3f3ca47c68e6d1f221cac7cb45219d12102474142e79eae10247ae42db838a072407d41e7a7060aec094889683cb10e499382db2806011c03d805b12ee079c0f28307110203f4173843509c60f6c985863907662182173c2e703ce443c023807b00b210dc79093e5077e4c9c16d800f010216d4290895e889f29145218a490f2e293212cc2b504b200aa16dc2db0b12079418382e7008e227487242dbaa7a07920ffc95b09f1079e21c842b086e0a3c144826503ca0b9c44094030102085c1f99327086a1254993846f05a20b140ff8f8f1cce3df478b8f871e9605c401b83df00ae079c04483510c4a02bc15f873101be1c7a0ffc0e5089e39a47328e6b1caa398c72d84a509d20d44312845305761fbc16d872f03fd113e0728037089e3e247c58f151ef63d2409c817106a2189408782bb0e8e0b6c3bb444f806e03941f18089089e3e0478c8f4d00ae079c1a886250e460aec3bc82db03fd227644b805b00f5226631289612ab9225e2b083030b3216e244ac28906ae0a3a0f2d3d103c9224e7dc901c83cb0794447c2170101222e84281711d350796173842b11024c9c2379403086a122c21c84371fd63cb473e81e50b2b4bb47fa41e5811200f40f29087211e0394227c17105ca52b20f2c089007a07942c085c7041a1dbc3b987c30e6e108c057817120f63ea484280570b2a113a43dc2651e4221ec8bd48878f861f9c211800b08a5220e01c8d58910302049939403092a011c03d805b264e149c0078233046a16244408549086e0704441856106061be4ad948838a4e10ac21c801d07b611bc44185b512be17142b6849f09163b147698eb11db6393c76f8ed51dae0af42ca8581001a1874765488587be0f8c80a4883a1ca127c76648818b121c5438c85b90ace1624320417f8b8e05fa3a5c74b0e6121f69ab887ba61e4e12422c629057913de27b887884d3211443d8eab04d23f4a43dc26b04ee39da43cc5d7085113d627a88d890eb256c27f472b806e1caa439c6a702d121be79c8ed905963f7a430c1a10f22286c430886b89a22b2a433ce5d1ebe05c475a48659e5a0b3c75848619fde3ffc1668f3890ab0b2c168903c908b398c7c282711e451f7e0b1815f00551e96711840721311e864a894a48f371614ac5478d86a2217a3c5c7150a3615223c1c7150a5a15223b6c76905551b0e0f98f3c8d7b13648fa432f8b5e0cbc33746a183aa0c7ca21465b8192180491e464bab3a18fa30dd2f71e25172e082859389b23db22b8c1d50706241c1454563830243ea291cef107fd14862ea88e289db07b436286cd0bde16942bb444d8ace157c2de43e780aa1d2a1a7c49b265109162c5824486930044940433b93120c244c642e58f861f9c86042e184d64cba16fc04502290a5e2c3868723250a4e2ce85bc84974e1c21442458ba21b5c13f85fc843716b42d88aba83f715ec01f83ee80ff076403f41e98a5e4c2a0f1c50b0d7905ee193955482a717bc2fa8652815b08e404040a78cb604ac25f40a58b0e1a1c9d8407f824a4e8a03cc14f125901be26991fa804f3c1c6d88ef8804b14246b3400f804a01fc1f48079018e01bc007860303f20dac01388c311aa56a498c85df0bca028ca8988ba804f01fc290402580fe003c03781f907d200944ac88c507420e5c47a91bd1255009603f83e900de01e400782912a4a009400f80d1004e07e41cb83a103c201bc00f801700f60fa42b1856b014a16f414b88eb11ae46f446e40a58ac607b42b5823b25ea16e2013c1e107d2031c30181f911aa1c2405283951182009c05387dd1046185cab785b111a64bd445c40a783e207b428c93b9238e232ca4384e1117e0544469402791aa230434d871d03c214fc1de83e9077615d401380250ae2233c35a816902a61c140e6864b024224040eb8894814b158c012857103de005c05f9663117501fe1f48079018e01bc00782912a4a07e41b5807f077a0e941d183990e2e231445d88c105be0914467958d22b61a9c28d841b0f1e1c149dc84f90fca12cc8e388ca80ff0fa403c80c700de003c30181f906d6) (ReplayFast.packedGroup 6 0x100c70c46138bca184a7b9c38f0bca42948ac86129ea728fc2d68a3c9def519415f4eefa2ea3bba6d8ce931ea609dc834430b86460c9418548cd919a3bda4a1c659128523367b982cb2099009e6d8802708fe5972013cdb1119a009a35ac6832b9a1ad24a1c91b12853e562b690f09e133e5478482cb20b146a6301860115b1250e4a1890c8d6b1ad4473495b85da0d4c0e644fd92b613f2889cf3308123cf20c7c18f2225254e37f8952a347156c8d551a1857e53749e1519d8e321c5432151998e32583288ec4d10f2d42fe51883091469422685f911ca0d741ac8444a4d949a518c5294a4d899e136c5264b3b86462cea8c7c58b2c7e1b142fe49438416250a8a4c28922920a3a43cc6c70d4e21e42214ed79da211dc76b44f589ea51128c6c86f2162103c7df4ec5aa1a189407ac0f501e23b1415d430b861629ba59fc323061a2cfa7edc2d31fb545d6191831d148d45c679083511c753f6e1658fda94cf0c8c18e830b14cd45b63128646a2d30b441628f2aa2cf3cb476682cb1fb1457e323915ba9ba57322ebc5d30bad43ee13290faa2a721e49e994a8a2a3040c0a1514f8d12459a777d41f145939ce7778e73063e0c9c5ac4907a952241a8a4c24f075944e6318891b1e991b2e48686cb03f144be38d92fc9f531c6c32c8fa8a2533fac15f511f8bb21754473507d9fd64e0a83ac31d064629fa835d06b20ea100c83e506b8812103c8354e538082394a85fc5b3217e317288ed0bf16ad24961e089249e2b09dc799431186223c52867c041219d44069fa942b2a553fa62b2855d0b790c5e2018fe886230c445c58317148d393601d8e4c9ca700e401e8e52a1f738dc79050f794660dcc52050f3887606827a6c7131e9911d623a8eb0a1e3157c2fe509983a2426210dc21b162e16cc55c41fd92360aa202bc05703f9433e01d8e58a17f16c42d68b5880df1c3c0374735900e1cd285dc8f5124d42e600a918ea1633b7479e82cb1fc142ae3f38cf09087203c4219320a13b333405780891f753ea6199952c84b307bc12c45cb83a2172a276c5f509d901be196806e921f0de448744a38996128a0f1c39103c518ee007863a8b271c1c2c94f178d46591a561c38115850d861b08f1691a70c9c46942e18b020b824b2d31712c9258e2ae8962834f1c440d3414b8076052a48fc00f123d216600788589e973ea469a445d8c5a3d2a095c12b08b916960fb85a4a13314f493f476b83a21daa254c4cd095125261c88948a10b0ef4b1c507b83b24e8a83cc323285d32a61388ca8841f09dc10741a78b62069a72dce5b1ffd4126798901104ee3a027d5ceb11dbe09dc727432b86563eaa7dfced11e620b2c7ee4781a05e402c7df87811d111d9e0e88766a0830534958503d863a0c8c543503796a60fdc5a750158602531c4774fed8512098c7f5c28906a20a3a317c62f28be217a493d4c7124d3f7e1ce885f2cdd3f4e1938c509f930c8418f8a969f8f102c8354fb9a0e2386c20390789f670e741314fa9810a086467d4347868e58ba7d3d34d04753e3647684c09f17026c1314f89956a0e2c5b94f87aa2e54fa7c2d64105113deea0393f09edb3dbc2cd90e307f5197e32f87049e2f3c5ca5c8ba29e9b194c36287049e970d5415d4f49a1a60842791cf23148d0c46194831114890dfe1bf8b909e53573499f4b9786e22e5a793c6fb0db51af60e886bc9e4729541c58a1a9e3b04940a28e330e9d3c5e1c2838315a1222644483b286570cac5d0832914a50cae19594009e2b2c8c5168313163d3c4e9878469129d169604285a49dff4f5c77f492b92e624aa77fce29260a0fea668c1d919a102860e180a111dd3be620a8df68c37186c9794ef3900211aa726c03f1c993bbe191831d064a2a12231c463023d3b567f38feb1fe23f647f688b51e593b161df81cc95ff1254321437d8ab6159c31f437b8bb209721b7c37b06de2bac1be8afe9d6b1764382427384e63a8a757c27504ee3a4a747cff7082237ca46ac25b11aa584225ccef109720732741ccc31aaa09dc67d4e7f9ede0fec9eb93049cef5164a434e73946a0c8451f4e6f94820c9c5be4e698826380a731d0031be6104c7fb426f84de39ca616d0cf20212bce449928d219e101cabf436f86de0e24579437b870e0e4c1bd8c2c9cb740bc13a8f389cab373479984071e61392e79e8f33080a3cc2133cd2904ce33ea1b0c381071a0e3c57f426da5aa0d84139826d1e3938d61328cf91c6938f67f28e7d04e63cb271dc8411e5e39fc13b90049c6b34a496b8cc29c5f3ecc7fa82711cf9388e9cd93ae9bdb07242f682a89ba3026ca0a4dc380e6270a6b3c8f506092c660ad83aa95c716144aa46718e1a19c2535c10b021a28724f2c5870d9256ca4bec5872b9a19024bdcafd061e2b8a4bcc29d046d1ab635686b112c125c6b18911492a71be44a94969a23a58424acc6d70b162556b1f85fc92a7177447a495187320cf24a7c6b31c69253632a8214928f162c9b485fc928b17d42f788f49283573495c48d58036235249dc4fb0d691d9e0818766926b44548d246278c4e460a499d48516322a52497ce8f221924b619b824092573bc42004929a6be0af2232d47108c9249647a8704917f006c45f491d89c23bc41fe491980e62702475cf6311d63bba485c7132951242621d93b8920f169410940a7a266))) (q (q (ReplayFast.packedGroup 6 0x18843118545005a0d948ad834705222c4c58a88b521223d947d685910afa015a84dc00f0b164a0c9548af100b64f8c98691bc8f331e6419e509588764f527b5c18b25413d9e02284e302352c562f38f67080a3daa589d09b2146101484a4af1802a514227ac4b5096613d2574caf115d22c6c58992851629479e17783550e09413623d8f369de73cec2f3900c86fb063477985fb0d124d2c9f684dd06f9405e1df82b8a00f09445504f8b817a3e2a779c18d1de6017c040807b066a0054022950d23193bfe77d82cb20a13bce0c6805f0bf601ec00a80450bf210ec217890927da4d2c2b394f7067a39dc8868ef3057d363620784031b19233e11d83408d1f4134203905486bb491c9a6418d86ba1a1c0c6462ba02e1a3c208862a8d1f37d42059006831b0d740c685850b72159c8b5435d86ba4be2316c549037a56ea1aec8cf0c5a3bfc0c295730d1e13842a3835c9dff1a24484462d8c5a4be2704d15b22d524ee2028e088c5b17e446785fb031a09fc00785f3087610bc78d924d1c520d041ca83d3067e249477f862d10be4f1449d4effa90e3bfa467c18d04fe17e48f392f8831b063434385fb24820636467915d24d24be4ab985470a8a06341aec35d067149a697c924d9ede08ea467c8cf22ba17ec9269269068249b634481e8a49b093c9265269a2ba0d1cab98891031a4966ad680cf07f9233e2fd88cf087e10ec14281df254e45cc2f983c322ba08ec10092c10d6a0cf2467c5fb22ba10fc142824f04760d1c467524d887e0a12924d5932061491e8f38f6f0ab650c287bd2cd067924161d6890506791e2e38a878b0d4e07049ef4a31831228c27c5c3a1050a4bf40ee85350dea43641548f8a920b241487b82b706d149062c291a30b7148b636286cd2b652a863b482a294f32a745378a79154e4a145504e29a3ce38a27d3c3311f4d48ae4c48999131605444cd521d8662546a90bd3c12a45484e0ef852f254d45f60ef8f8b833e45f47c5520da04a11e4acb520b8cbe13920c2c23b066a4d3205bc18510b902c605880b7005548261648fdb1e55480e8ad8644a3ff4694886934ca3f70db455651f9984a0ddc57b51f585e60cf28f6c5fb0c8547ae8c484670ace21d2178d0d305e2528a8f3cf6f10b2566415151bdaaba359e9b48d67067946d60fb8084a01311c480450f783860d4c1824c2b98562bf21aec3c107f63bfca8e93d707fa159c031835c899f136c2678a24a1430bb4177835d11b2073245ac8b5214129eeb19836d070a29ea1a3d6192a2e0d1a642c77b2266128260ed0f70e09306e60d8c1d0ca232122f8c5a50be132de69e8d4b0822103c65b51758e0213020c6c4e1068106160c68185039932fe0098cbea1ef1694305435d839a0d7477b44ab961a2bdc4d384ab1601427e4778304a12f13841fe504796ba56844dd48b5a13e411c84b88b51ed5424e9758b7aa0d316bc89d487f824621fa7b4c15d09f53c962c585fb087645ba75bcccd015e022479247018df21bfc380865e81eb03d415e4e5f9ed23adc0b88e5e98a32f9c1938a5a90e700744394c1998a20c841848c1898a330341878c509f8f2dac18c4dbf89324cfa01ac03f006a36fa7bfc015281125a6a508968952f03b49e14a2b8cae516a465c8cb14562882465c38711951fce54b832114fd1fc61fe962d28b5045e3f981170fe113c625984f09edb22b47dc4f49803a0344a324f198d9225b275aca1b06262b02515c3891455386e0398a349c3326dc4ce838b138925ee6898eb5276d170e2e1897a814307240504a3182220604778802a86170c2c5184e178c6a18f42bb4dd3a1ee28d259dd679065517a62f4820c94cf09542bb48ad9c323f1c70b47a58206374a261c7a521250cae5338b3a8623130c195919907b622b4188432b8986186c4568b2f07b60cac51684db1c350c461888f7e965316c45dd44c3915a3c642c485bd0b3a088c2c485bd0b36170438c8a2d086a15240de9069098613445944f1987b622b44d790691bea37c41888f6d0c5522b645684372ae622b47a4843f2af616142de95950d8a38d488548ad915a3c6421c91b4a1e310d49dc4f19aae622b67a483db115a10e471d8f211d0607bc38c85d9086a4c2c1d986c921e122b62c385bd0b3a22b4111917520923c64974517581460dac1ed8f4903d24eac711813b147a28d44c191bf146d22b62c385bd0b3a3fa47a490cd0e3238ec8e4809304be0aa40df9426827704dc09d88ac9e9345d421b8f48a2eb45d42e091b5a7d246ae97484151bd145d621c8f498b8255ca58fcb1f09ae135451f4b1f963e0b52722c5a51e912dae7b78e44963f136c5b5429596462c7c14a8b209c4f10547135159893e59b2878d3df003125d60f78974a19b161ca7050bf8e0a4f7c30550a5ab9a4b12834c9af1bf922b67f788ad1db1210e274884289eb13d40e64f7f935e37c27b1d3df0aed391687183fb27ae168c1814ceda19a33b47224ddd9bba10347bf48f591ea0bfa78cc411080616f42cd8df6827704ec09c8dba852716241494eafa09210446f4ce031b9a09dc6d9421f843e377c10c8de8843f089410f8f189b63179455345d98baa176488542739d5e36c41398f629d5f36c47579586967f0764ab44a31967e28fc1878a30967f0c9c59f4b3b967642fa82cc67f0cea2434ae68f509c3726bc70d4e198822) (ReplayFast.packedGroup 6 0x85c040861aa1db1264362865f12da1392850d38908853ad675a88e89fff1a249614eb5a4664cba66fc26d0f220b8a568cfff244a400a567d1b504752b3602294529597011404093b5047103d685080f4958b157c2ad8cde957f09041884aa9a2664c3c95544b5a5b612d250dc14f236d267e608884e85c70b8c50d486b8cb2499a171c99f10d654f45548abf018e075c1718acb024a134491d486b95522afc1718acb024a2b144cf831f10d601cc95a87550e821eda435c2e310d52b1e09284d125692b060638603198d1fde3fb967e95532aa4562831f05c62b2c268899f15522b1409292b50ea61ebc4278acc9553267c5668ac7159e0b8c565938f155220341f58ac0958f2b1c0f092f515522b344cf82e31596075c03880c923650b8e171899e95932daca6942e385c62b3c0eb8073159a13845638ac9158a07843c18ad10e12196c97a8aa8959343b440a83f529a63ad2171c2e3159a180456342e3933e0b8c56348d383ae01cc26d870f065a17de2fb91ce85c7075c03980c918261cfc39d87530fba0b8c2248ac107ea4a5426e88d3159145ae0648c131c661cea8adc1e12601447608c8ed8a20b097c44450f3a98e0bfc3128576a17f175c85f4b3b967639ca726ce531c99227eab2889ea15709fc9cc50a38bde00625cecf7b17392e365c6922916fd41c67f385e71e592e7683885e71eb92e667af85e720e52e2e5cc8b83171644745ce509ba022179c79f4f278dea3c9a84cd3ff240542560408310915716144558d20852f0a5cab98fa1808a486cab54297a7a2402c79c82970bce11bc7d0508da6ca4f3a7d0c6872b450a5e14b8fa0a0bf11dc65e504d8a3a4c0a69bc51708b234dc2a486f928f5405e38282ef2ba53ff614483ae9ff300e40fa4fdb8d0a192a29cc53903413be623785e69c73104471c4df79fc237bc1148f2a964b26bc5928df69c73100c71c4de1935e2ca47004d019a023be46f04e699cd240427ecc3a1051d3f5630194ec9f071c1417994fa97632ebc2d68bb09f035364400435b8e2241ea176c2ed06b6073277cc40b1f05375e2068f809587375c2048ef889e753045cf437595860dd427944b59dee0c12079c4b501e53a4e7498ed097470dfc5d14fad8112021c7ea4f918d0a568a7c5c6e50cd53df62c0953304193b067fc8ff708063ffa452c58d0d06447c452471f8e3e3b0222ace3b08aa09b27b2c97308013c962b3942526093c761fe83fb0022569a6f5cecf1ffa11ec7fb4d539bd6354a776d04d1e61236676390a686bf0d7c46c4d5d9aba05a21afc35f12f501a60f6806900553ba630586ca9dbb41cc4b38eea9da71a142e04ec78ab65692481c6a728e10d6e04d835b12063bda336c66d09891bde37b925e9d273b742098dba9d1f18ac99c95729d073a3c7ff4e75a79e4be2728d1a52bea08ea5c8d62b07f509a61348e79080639d2594d3ad28162ca2279cb9106ee2b1207bc0570511027607b809c84971be4378918e813b0274279824a9c6b423477681711d4137767a790ab1f21375e700840b203536fe987917b04c21abc27c4c118b5a49ea3cbcbe518221e5c62a4d019bba10542048dd6986f095414348f3986e08ea069c1b301a51df632688f2828b075c038822d0efa0512646ccf11ef9255e4ab8f310afa403a053d295014d322e1338d38987b0b1c7654c37a4ee0bc253ccecf1fb63cba05fc00f005629e405f4845a02e211261ac6612bfd30ae9e08a20983f11e48374b1b8032194caff4b158092046a589d0671ebe0b1c81f4af98b4a0852575cfd91fca0b24766476d861a305204bc29b012d0b6e15582db0ed92ba657c8377184d17c631a86c50d9a17c253cc93101f528ae161905e8ac7071c2b144638d0a36fa013c4c7004d07f600781fc82c305842314a0f8e3228aa506ce351d05258e0078962853f175414f44f7813a13da3bcc1f10ef1235e0f788d691a30efc46841e78c4a079a4f9c4d11e3922be0f688ae93d7074c8f149e58da227923bbc5090eed22660f88898918307c4460464b8b0e192a2b1c1bb0ac5134e269910493d30e14763446788ce157c8c448c991922f9a0bac8b502ea05cc72845c38f22170a16ac10305a92486498819e86eb0e34561837515d524160898111005522d6774906702e23a4a14fc29f29411e9610090e28e03455c19e466d8de61c022c8d50f18550bf617f82fd0de6552a012c44b004915d66dd8edd081a3b4a233c46702ba47aa1bec43700ad0636101892080af06349e8818d0102063402b822f0bf60ef419b93690c863e2c941833100da0c1c1be836b04fe0f4c1ca89410bfe4ae431185750c86468c2c5843b085e3c940ff859122b5187e7df90b10bce52fa2c8c4c70bbe0a8c26e80c10b22187c3368a7924f22ba48a88c370ea21d7c41092b10d7614243848c8a8cdb52043838c35183619b435d461f8c3e520458d8a79191a30f43d28c208c3f321c63b94a7183d164691585910c3e27ac50989ab186e49e450783b90e12426230fd4810e0e283461a89e9252627ca2c8ca1713da4ff450a437da2ba015e007818d045e0df42fd909b087e015c13f85910b1645ac8de91a30c3e42544824057831a17ec1be822f213610fc887800f1a0243cc21d80570b231a24ab540578bf610bc2c5818d045e085c1be8265067a4ec48de864325723c940e188ef08de)) (q (ReplayFast.packedGroup 6 0x167e37982ef108915ce051828e8ac704940e885071436041430c4539a2ee3e6448345318ace15943c185730a91148e8c7859d044513de2c684952bcd02860508953060512e61188292896b127c92944978b3636221f0c6d7128d0e9e2c591552996239c4a343a5846602021afc3490637016400885630312442217ad10f275d0b6e1c88385155d0a7e42f9486852b1384321425b8b0e1a14248806b2bf10676382896d249e068a0c7c49927c5056665f919682a71a948fe40cf98a20c8418f8a62817f1fcc7e48fd2810f02f49a480868173246ca90408f8c622582043c3a70a7101ae36786c72b9a3d8a029c70f0cd500e60358087074e0e7c97380530072151c38a8531092a1b24994858d087210ac87a819b27aa003ca0b8011002600540e388fb1f5e023c27086890d0a19dc0a98241231e3c84592408f89ca493c3364087807214c421c81a080fb07dc04286c9249e3072035c05300724b9c26385470e2a14c403e81a12ca2067491b8f272b1e021c0358689017d01ae298871500a61b6c351803925ce151c0ce81c5246e1bdcb28806b096a0684ac78f2702b64f141af84c722ae0cf4047408780724b9c2a3853100fa067402992371e4e068438a958f06be02e403581f912621b6c351815b038a1bdcb28943b09ea43449e284b5019e461404340cf8a621c54029807d0db600e49738547033a594491b81c50dee1384351806b096a1c02035c03925ce151c298819d038a014c79392370dee594438a8f6f00d650ec27a84c480d700e497385470a6206740fc81a1017224c402e8f6f038a033c344915700d5033e97380530a6200e42a3819d0342563c79392372ca2131c38a80bfa30a0d7c0ad81c5278a0c04047c2a72392113c575831f1715021e8e48223046e0a52035c33d00d60d0203ec07d25ce1a2403e805300724b9c2a38531010e023c0cd844302b205749e9408f874a0cf41e0834125ce151c0c380b3053e023a043c07d074a0cf41e089e50d92003c1cf83a700a600e438a92e70a621c1480b866105ea198c272951d08de121470b85c5010e110c2ee80b90166063c05f80cf2679021e1d28341042e014c29886b702d6021c218948d0a2a201c7bc8f21103617ac84d408f93ca23ca03ec39f074e00e497385470e2a14c403e825b03360f8418d8497011e0a7c4f28116853f151c478408f9ede2dac29184b91de2159c2cf85a30b360724047829f07fa58f415d823d0962010c16d44978b8246ec788431b8e2a4b9c1f084e1063601f424b425b80fa4b9c38a81c704b6138418d84978d0a438218dc6c92a390b860408f1084b7061c0ae815900fa014c38a8531088610a42ae856d1fa21914a1d8b9121c101f61d283a700a64b9c298807d038a071c0ac815d030e110c04393d31e3243947398f7b25b243ea03ec00f074a0e7c1d3805300724b9c2a387150a62066c05c80b304b60f84170807d06563bbc32c8b6b11de2bcc14f81cc85c3003c17088ef001e3c6434286370c62246c18d823887c300e42988f9c85c307341708061221208da170c6fd212e1a1497c425b801e43947398f7b07822dac47781cd11e208dc86f8af280a71b5c029419f9c9a0fba029c0390a6210fc0d0403980a610bc01c415781e6073201cc0530856014c01c80878e2a4e1489e93dd073e45ea01cc15725ce00e49b380ef0962138469d93e325f100e6029843100a64b9c2a387150a6200e40cf84f70db500e60ab80fd25ce14c435b80391f22255a01ccf2102d60f8401c90cf04b61eea01ccf211d0240447db8f31265e021c01c8d1084b73c8423b8f371d0e3ef4814825b05c10f860b5900d20663f0475a92be84b748cc474415789324b9a029c05325ce14c40ab80bd2141055e2fd805282a7098412d85650baa0f0c48640eb96d6335a029d417232214c4973941701d60f842a3819f02ae054c029849709324f8c5d689cb149601cc6ec8ddf09d2376a24bc53125ce505c07583e1214217d42f784370a8e067c0ab81c700a6003c38a846f26ca4f8c87686c511f615a46ea43e18a62505c07592e70dae42820a9d41701d6214c97385470a624e2422186d708aa067a075c8530e2a4b9c29880ea80a7214ca0b871525ce14c402980eb832210fc05986f7246e3c9c8c8897b02a6472407541538932012400784e111da131446c885a81d714c438a8191087e1b6c35292e709321bdc4b58f27246e0604007854709ca00643428689162a4d94074963d07fa16a4102918f1649014e38a8497004614c49738547001e005400e892102d6214c06f8af100a603ac9518153053e0f8436b8f2082a71be437f90a10bde17d40a9920a87c3125c011801d25ce151c0b5871510a6037c5788531001e0054490805301d6034414880ef0d6e0a7c92383e087cf00e468b8ff88003000417043e1910a1cd43a5909d0e6200141f090131f760f9c6fc43e1901e0f823a5ce8b1ce23a144218e868e6b00e40198db287c339c41f080390e6a427214fd2b3053e1c121f0cfbd1f8213a4288405387860214661825b007228346a28c9b1a5242741f080530e95125e97385470a6242340e3819f092e1b5c221508d801e214ca0b92e70a8e1c54298915709324e248c8939508861b5c2f785f5033e436c87684550dfe423426284e500321a2475493e329f20a5410b957b231d1eee3dd83eea31f) (q (ReplayFast.packedGroup 6 0x522407a4b9787b6078434487829593075c90241fdaba207f2276c08509d9096612c921886df0dbc1718b9717451a2e042868b217d06a6042936501a206a2518cf3d04ea40d2506c5270a5e04624aec08512fe283a490c01300460632455c013115523ce19695229157008c803418d831a2592451c4df0cae4aea2d1c2ad2c95160e00a82b5202915ce042915e89870cd456443c39c761e4447943bf823236ea1decdbb26ce37ea1bfc58b03da1894aae85770d8a1b342d24367842e02043c24347810a161433f86750b6a58fc00c895485bb130c16e840b0806387a16ed09108223882034d1a5025601a2160c2cd05820b3c75940d383a605f43b087630ea61d04069813e84ff2ae40548b2c84df021402b83a684ab075c8e092b482bf0d1c1b0836b04aa0a142cb834706c20dac0af957904fd057e05d86fb04aa0d9c0b1815f0b2e07e401582dd0b4609ba16ec203154109fe1a3836b04de0d8212ac24f04aa560a13cc6872a3d09be2cb8287186e093c30542678b0215f481a4249848208ec51888a3111108760868a18839708dc0ccc1e50471065e45594731855021616e8cfb010a10ac21b8439086a35146aa8cc302fe353a042c197010a06642d581f7015a072a0ccc1970b56072c6488ca5032e16ac0e58199141a33ec69e8085043a32442f3846f19a624846a58af32685072e0cb8d3d0826326a0e0c37713dd0666051895c832f06640e58d3d077e0f0c69c8d2926ae35140cb92111a2609746aa8cc30b8a15fc13c83bf077a0b7467d83e71efa0e2c1bf4197832e099c0e081c780ae0a3a0e0cd39032e34d467f82c11a65065e0e080570ae6065a0e0c265038209fc0cb41c187860efc9ab8d451a7a065c67d8f4b0b060f9a0ccc2490486072c0e081c7032e322c0518199050a33d2124c2490486072c69e826705ba322c69c8cfb219e330c6aa88770ee61cdc9ce843b1a9d092668d826701fa0b742ef81cb048609bc69e8cfb0492330a68dc5df0486072c0e081c7050e065c8e480a3033233d6171827f9b1a334a0e5c1cb19a64c7c69982cb19f5072e1e181c1039633d46aa827f1a52099c6618d3d19f6160c16e803b141a07d43b9873711d205ac1df83bd0dae0eb267acd3d19f6160c16e8267198600ec50681f50ee2206407e83bf07860ef41248d2926ae35141f3932d21b909262c1803b03ea1dcc3df83dd0ee2206439b876f000a346c12488e892bb099c0cb424983a6448c1248cf511d24cbc285870912ba4bc489d4eab8c464b22745d3df0d253a1e258937c9d031c44a6f4e719e0205c47554e4da06a3926204901c8ce7122c3394e1582e239226edc68915fd376620a902e8a6307f4aff81bf0a61352e69e84811a9536360b78d388fef1fdca364d67a6460c126a4c6dd1f1534ee0408dba8a6f15dc47b963f0db5149629b852524690f8e24181fa83d70f8c0f5417f8b0205fa69bc04d26e50d7e133835e817307bc05c4d1783863c922f8c1ed0be125ae133896a8b3f1bfc2cf4d11866a020267cc4dd1a6d025e1f68e4c80c3018404b43c1a762359a178c3c105e1337e2c3905892870f044a14cc1878644e20f3c58703cd28c67d382408c4f012451844f189e2189a0c2c18504811fc68c087f0996f163485248798d8a21e2628c36b241125d62c389749197232c79147c9a09230b43e48ff697231c4c61a80189717138c49f4ac383b20e0c18f924b22c5253638c86932332253246ec51d07363b0a097c6572c2a04ba46dc28f06c122c6561957c915707440e981d5131917d62fa856919f21c545d681ef1162174445593df0d52236a2faccf903de2e2c0df88dd0e2a2e445d688b1251217d4ad993df21452eb667c85d103de4844ac186a927be22aa5c8c4372ae52e2e3c188dc957b12dc92c42db85b62d6c1c18abc92d3567c12045cda1aa15dc10482bc82eb05d445a8e9f02de3baa075c0eb09c909fe2e8827f25c625a211fc23f1ce5168e2e6860a8983130425f85a307fd1de6a4e8778971307641c193f30d412bce2b3855b25c12b8e1478fb3051122ee29a88ba959f45dc7cc85dc949709dc2f34a1b89624d2a4e5c8f721fd05fe044820d02fe171c13b83e70a123df24bec4e12b7525ee578823a92af4dac7cb49318342337a490ccd308f63522483c1c5037e066a460d1151182438a479c1a105c523c6342897c91df126408c803924ad03ce31180f2910b012444248d989d2108a442c023016604520f5c1eb26dd218e43190092015218e23b847d2045054e303815290b7419470a840b20c1214e37986f90dfe06721a2d41b0bcd0b7610b808110c5099e13383c1077a0cac13393251a69099e42d88531a260f043bd8085077e236469a8d291a6634e41a282dd04ce2e2242dc85b07820ef4442485b810a07dc42d8d4b268e08e242dd349098e32dc9a4885a91b3344c0e383bd0322222242dcd3d194a3632429c21704ca4d2469e8cfb1df20f041de885310b62216343833c90b72b34567485399822bc49d24843a6b2098a40dcf3b1d1609dc819480f89ae50da3f9c6fd00ba02b23ddc58b24590c6e57886fd06363c0a367c5852b2a1b3c2dc47038e061bd437f8ae28e97029c23447358e6a120c240902a8e6b3b6423e8eda8e03140c37bd67b16e91b3e345867b15c51b1e11e831081eb18a407a466d8206527a30cc1252385) (ReplayFast.packedGroup 6 0x674025825704e6163400087150baa125436b86c9001e579c3038569002608f412f8b1b1bc239cc2ca427384e655dc009860684e71c5436484950b1a003c0ce42578d921634007803900021c54188826d2582095c9d5827284af1c545ca86c90b4a00e487a801104ad09ce615824084af15dc32283a919be095c4a6426d846e0c42025c58d001e00e429680010e2a012c21b92370db63c9c35286a911ee0dec9db82610026006c303934921ea01ec1888639040a0bfc8728273039705d4171404b8a5a1c5402584370db5012e025858d001e00e4296800104961aa435388f723920b8c0e580810622148c24a8b2716422c8c59583711c41012e00780390a5a000438a804b0db616942f7844109da385c00c826d0c4a04647bd8aea809714b4125869f009a012c1e1469f8b1a003c47b859d0c0e4ed455f465f924a21120fec20503f917a6a2a82388a2b3e3c0b88ebc8a0f399473388d91cd5128e467830288bb14542869659011205c475d44479b9238546db42ffa1760bfc0118c36833301ec040805d03310f9689b834d029a2c2a1adcb69208e2d4218cc03902310a2e175845c83ff2d745b48b51237e26ea0d1cf211bc1021e2fd82890b1a14b438a85fb2a26094c91186c903462c6caff867303fe163491185fb2a26094c38a86c91636191431281a30e0a0a742969539010e4ca49a495a30f0a08ec1458aaf16a242245aa850720b50a2e29695390bf60a2412983e5010e003c2f4835b0516213c18c8e1f137d0c663888715001e076c1e687b30fca0c645598ab715761a9c2518ab10b1a068c3398ab50192111c382431984861adc0078a230d2a1a7c2c681a31d8e1c1414e834121e60c647968ff51efa39f2145c711010e2d144da8aad03a60f343d987650fca2d3438a84a305162d1c5a486a71686163433980c9088e197a1adc3e50bd21c442fd828904a6021c1ad8b45146626d455684d7273d0d6e388800f1b5e26744c189bb0e5e053426b8ac306b6141c09189bf13661a9c5c84daf9b5e36e6ad08a369b5f0464040866d1c1117a62fd80870d6e09944e08081034a28f408c80731b5e37242f48db89c3f16343398ec703ff10ac0ff484faa7217ec1448243010e479470f85fb0512090c8f2879f0f56021c7229529109e07544ce4e45aa7239ca710c5072001387e3cf87ab16f22ae438781d522020f2a704c0731b7502160428e8a8a6f021429b40f3810a03ca429c08510a523c604288f08637021418d46cf810a1b3a4e5c08513951eee04287ba9bf702147b54d8d810a53f20cec085033901ae042806a923b021448e43a7810a0e9a12dc08504b514e604285389aab021480b4d4f810a3d92176c08505d9256e042895a9a9702147c14d45810a480a69ec0851dd1229604288a49a7302148f344f5810a13d269ac0851c11189e0428626816f021405b4c1d810a3072278c08509e134ce0429140952f021454b4d29810a3c6268dc0851e5132de0428cb69a27021472246b5810a1ad266fc08519bd33fe0428ef692eb02144ba45d9810a17624aac08512a9092e042824a99f7021488f45d7810a175a365c0850d95256604289588cbf021432f4cf5810a3d32495c0851255279604289e4928302144a048b9810a22e247dc08511f5239e04288e6918b02144624cd3810a434a661c0851de125fe042897e92e702144b9496d810a25b264dc0852c793246042963e9917021487e4c37810a4f0a615c0852b652e8e0429506972b0214ae64b93810a54725c6c08527bd18a60428628922b021448a4abd810a4422346c0850d192436042890c91fb02148854705810a1c120e6c0850399201604288fc82af02140ab464b8d0a12143254459a57611644024a258102088a4e4c241010a27240f786430bb219fc4b095cd12f2560a50ec085053a25fa4e4c5872c2a16f2000c00107b5235652985ad14a11fd616182d11dce3b842028ee28f2728745138a29028228920b0c023249e19140b084288c0f125490744b7810a46840118f48889f1604af14001810a45745cb89e5010a45741d18399172e07843c180390e3a1b5c36488ef0002125499884390b1a43d49278011002623ec13082f39e4250142ba4001810a457436486d7060e0e8c1cc836b172e07843c184c70a5a00e438e80012b9a1c1417984b709ba547461583310cca23542d2823b25ca01b495e84431e42106c171844f0206181c0a144b7810a0bcc38e915d0d92000438281e10f0623bc36b83a307320dac5cb852d0072493c12e8793185612dc2724793860e131c19884e5096e30dca0282e311f201b488792bd0886106c303915114a629447ea8a428c0f1d3c3a887dd0f262e349de89c9172a47c45c942f3810a1c748ae86c900021c14ae686d703c21e0c47783a3172e00e455e8607054a1694ae582f30cca1fd461b940511f1181e042915d0e3a1b24000870503c21e0c55e86d707460e64296803922f6110c9ed92bd25f100068ae86d707460e645cb81e1001e1e0c2968ba31246181c00088ffa76e23fa000c29111de1b5c1d180390d6e491c6158217186e50147588edf00023b2261bd55f112610146164ba3810a0e8c47786c90dae0e6426380390e3a426423784dd2a3a2e8c615c08125f12e8ea77821706624c745d18f2127021bf490e4ba385c6113c7df81030bce3ac207ac0852706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac69f8cc51a8e10d49a484371aae14fc29d84210b521f5c6658d0d100e05c422e851108de11fc35b8fdb1a1511663788458841b223c10645c588f2576a2d4c53f08421f0c40b87db0eea1ce437681ab036e1b8c2c08277041a220c91e912488af14740ae81df0335039e30e80e708ad15f63e387d5083915d620e8d788a2b10c46bc450786be4aa2275c4dd16dd133e9c6841c897f14fc29e9460897b2af403d445d811214fc29d95d907e111262018d912806104465d409d89620ff404e85471985111e13b875a888336042068ca687e314ecaee42ff8a7632b4af48cb4845757843e893e0844b089464a822b1a1d0896113822519710bce3ee87fb08921b9c275428d80e62b24900813e84e74b6c67f40e181c209cc2078e3884e709cc20584091c5909ce71390a88383330c1fe413383822692057ca5f026602bc18f8bde815f04cc0579075166902bea5b80ae84af06cc564413382662f7c0578257172e2fe212bcbeb13b2032452f81d7015e01cc56489f30e7e1cec5f987530fba2fd4384924527764ad41fa812112f904ce4ec8a5f03ae04cc1e387b30e8601cc6098bea8417112cab041eb92c245da057cbf713b22fac52f81d717ea1c3432d88d3166a02bc5ef4133870a0e0c5fc803915b502be1ed89d906622f0c1f58a5e810f106c4004061863e0c24534402f86ee410200cc04b0bf600bc21c80190d0e27941474019805e10e402592550b1a018400c84950d0a4dec27280152706445200cc5fb001e14b438a8549037a225c2ce85b9010e0062030c061005e028624a8f9080c300e400087150a5a00bc21c804b24aa17ec2c6800f0a9206f40df80610cea028478f87050d920a3a050c08f010f1764144406183ca065c9a485ab001e19cc7e885b913ca58742e090e522ea166c48f885b02ea51f48d490e5114e1e4c57484d115e900be025858d010e18e49a495e7265243d400a820b141e287c139842b0c72003c4298a0f002a004c008863124aa17ec01c852d0e2a240c2a381690fe200bc0a9891b128615dc69481330b520a3403081cc805f18e40078853002a4e0c0098011005e099435b9501014207340ce81332a4259e47d18c1d042e171412b82f31152513c7d680af0e5a0b4478640afa89e1dbc3b98737015e111c17f840d00aa432c0f5905c85ff39c486242f3805e073c01782ff0bd6205c40e87c30e6e0bcc1f88eb70a2a11040b884331d7511066eb8dde87e3395c283808d1cc90bce4ab8eb71cd9095e475825705e616042bc8f6085e717ac40e881f0e6e1dd40fa8eb71cb909ce043858d0c7243d400a820b009649549c1801300224ca49a485fb001e000438a8693233210ac3298acf02a6210c1208b3b22cd082e0259255010e163431c90f5002a4e0c00980112652579c31885fb001e14b400087150d1219e42a4842b037606f40df94671f5e589c78e820b0672250c18280a11f46352a105c631066a247c0508af90475073e2c091d503e9028635286c92461021e02592550bf61634007852d00021c54339843908564d240508549037a06fc0438b950c8a0fc4105833d0682443448f8273039e0b9e1fe83fb003a4e0c98241cf801e0cf41a08273042e2e54322846f0d6e073c36489251aaa17141738e4d1e110b9e1738f7d22263ce2139c209040e23dc6a5420b84e6524c1054273a6922dac98e90e522cd073e91b85a90a6d021e29680a1085610e42c6804b24aa17ec000808707e2003c49186350ce63c9c38a8549039e4d2413280390d6e09cc1a082f305110bfe2a785790e3d0bce05c92c125c90b9e132872305ce17ac2e38e8485cf205c40e881f0f8620243ba82e70a0e117473542e784ca5104727427386d655b437f86fb0bfe082c10b827300f6443c57893092a424e0c87288eb05ce47147be82f31d390b9e1738f6085e73a842048e9684e712f41058217005e08f40fb8c1d0b8a09cc06789fd018e0a643c7874301b603641798d01082a102c7be90c685e733b47be8f9284e7095c13984cf1d3a422c7be8f5c84e72bf456f914b1355095e4338e350afa1cb43b787710f8620642f5908f210e3a8c21990828417020445840878a5a012c2fd8f2706d6163438a8439010e3512050c439009617ec2c6852d0e2a12543228d45172a3c9c1b580868097163400780390a5a000438a804b0142152421c842b086e06ec0de934928ce082c3648257275618c434388e7265243d4aba891b002653fc179425784160ea4364934913ca19cc19e8341221a085c12b95c722e22934130cf39205e3a24815817f203d095e19e910d17264dd412b92e927d239342048f150a41095e526886e84174d2400786db1e4e1a9435488f71262098412e8013004643d431c833d186e082c98240a18c0e004424a804b0d1213942c6800f00021c5457988530ce60cf447b8705279e335a025c4392692095c02586d70d92163401c8715014209cc24a860700223e4417f823d0442068c79084e11a9e2c9217fcf2104825014714857484e7012c12b80a126921b5c364858d007214b400087150a9210ac0dd81bd28ce09cc87a8011002a23ec7d784bf1e42501485a8ed884e71b249d58c2b157d028636b858d001e00e429680010e2a4cc4023807b15e2152402e842b03762224050950c84af095c0ccc0470331095e02586c90b1a003c38a8257092a) (ReplayFast.packedGroup 6 0xc0028439036f12fc68c840b0812329c1d28d808013000c002853f0a7614f4aed845308a2002c00485550aa20fe43e387d5084a063c9a485148363001458a818f800a052e21c8ce08007100c002800308ee052c21e8da28297000c23b847b080e06c4002814b15e2063a0d8c005087a32d20a5c43d19dd000e00187b90e421f9c20384bf080a576c0d840038a7614f40a5845308a2000c2a783ee82971fa43928407097e052c20281b1800e06ae20284bf000a06ac0d8933b199e06d624c831a836333cc6648d228357101c64981ab080a32e20d5c4990b0e1a1447792c3192a18bc650414b8fd21c9425f8407080a001c0a58cb9192e161c342919319420b4464a414b807e10143f48725097e052c0b7cd232b96343c1688d70829712fc1d280ab1056349a055c43f0009001e6598d1f074a3692002c22b085a0e7c17f8005000e33ac04ec40f080610446798ce32806324a003c0052772111c1cf82ff198a1bb429f800708ae027422c8b01187e02ac633409d873e001c22b800527720bfc66286ed0a7e14f45818c41015631aa003c007000a4ee411582ff198a1bb429f853b270a310c638809d015705bc0b88fcf081e368a04ec44705fe33141ee87bd100e14ec287814b1a5d001e1158007085e001417f8da7081e36b2003c00504560bfc21784491b4d0016223822b198a0bfc29d8d51000a001c0b8850f1006201c3f387bd0b8a0f74217822b1b2202746d04007873e0bfc671845d1926104c24b8cf2800b331417f84c704560e7c210800519e610bc67b83dd0c961ee2002ccc505fe00ec37686e90a7e14ec0d881ab036a06dc29e81710a1e200c4058807000a1c843a687390f7a101c25f83dd197a4f842a6854b07f2001c004921f0156043c06d873f0e761cf43a987890f3e1e1c95a8299058a0b3c1a6824d04f511762a2805f279e4d2c895909711f62e5426e95ef0d4e18fa223c2ff088e1204241847b1b4636742d48d8b08ba10846d4445d85fe120424184471b4611ec6ce862308b91206223839f05fe33bc675847719ce16a46718421090233ca325c721080e12fc649933b199d16a604e822a89030e7c17f8cef08ee339c311844719d61176237858719b5111e1cf845d05fd08ae1cf82ff0d3e08ac223845d890211f46774447998a1a7c22395e10f861ee41cf82ff197a194a223c22b098e1a7c1cf82ff198a14ec6cb8ce5088e05c428788070f7a32f4683422b8d3e0e7c66282ff0a7608ac6cb8ce51b2a05c4241845d0a1e201c3de81fb07ba36646cd86850f76192a115c69f073e331417f803b2bc21f5c40386f10e3e133c2d4822b0d0a0fc63dd924084570bfc662822b0af60e7c6d483f119e51c7e34f839f05fe11bc38f8cef08ee339c3918cf30826324c2028a1b19c51c8e34f82ff07da1c8a38fc46f0d3e0bfc1f6848308f6367438f8da90e473f6c34287bb08851c7e34f82ff082632d42028a1b1b151bc61cf82ff198a368c675848307e11b8e23d95da8d3f146434f853f0a7657ca34fc69f0dc5111e1cf82ff088e3392371c53f0a7614bc582469f8dd214fc29d81b103561b8c34f86d9129231d234fc46f0a820e7c17f869f19d611cc673862308d6103c201801d19e64604671469f85fe33140b784811ae91a4e2c586cd0bde25cc2bb46538ca6332a288c4051b59111e2408d94884f43e4073439f873e1274213439f941a0e7c17f83ed0a7e14ec29e84430a221b5c223919d0232190c7b4930309c231a2288c0fd0a7e14ec0d581b5036e14445468a0518ca135c1464511a2e604621cfc511023210b428893650c3a46741cf82ff07da14fc29e80392606190c27088ef1fb62a2c9548a03022e01cc6ea862f8586327a30ed19d0632190c84b9303023117ae7b78cd68a2310b4213c0fd091e1264213853f0a764ee422c8c71188628142888549037a2a34b1388d318e51446376853f0a7606dc38c8c73198e2a3222cccf90de61162213d3b905fe1bb429f853b035606d40db853d18d231ac5018c41261e30c4213930316062a2c1b88fcf081e0a32213c53d0a7e14ec634930f18621bb437887150e3243bc6378c6d16060dcc3f0439f885a109c1cf82ff07da4e54312877b03e2494c00880450a2219642f586470d521c4c48585d71d4a246cac1842f116d17ae2c585871b5a104c65d45118c4a4b0c99f8ec70b160ffc45b439f885a0e7c213d3950ef614fc29d853d091e1264987910d18d10e7e21693950ef60e7c9879253002614fc29d853d085231a492784e122190e7e17f842d198a4e541a1862501da07c401d91910c5e109c28881bf122a04640b590d9195234ac1cf8c991ea2104c6984511823218bc3bd8625231204c40ef81cc888f123c3118f9a8843101417fccc51a7e10849a48435085610dc28882ff26520fcc237844708b916a630e8cf688bb14ec6cb8ce52bbe364a223d5e10fae1ca466a845d2bb6367217fd34905fe339467b85a919950bfe21a85eb05fe187422386539a1a1174683461d9b5611746cd44478a7616a42238d970ee605c4404850e8bd7163423790f5002a17ac6cb8d0d0b5236aa2f5c46f08fe11e42f586530c46460c34984b10c3a1034afb85a919591a4e6ca85a91b4d194e6c985a91b4118766c885a91b0917ae64a8d0b1a121034311918309623412288cd991b5a16a468744219a7e)) (q (ReplayFast.packedGroup 6 0xaf41cc835101461b64368836b083e0bac17c807d24ca0204188861b03fe02ac71292f8883f18dc2c3839d1efe3c0c31282bd07320d4405186d90da20dac1b3841f049a34e433182392306108220fc5871efe1bfc9ff8aa10546010c0e484a2812b054c02586250072039c1ce8f7f057a4e041cc8351284a1b6436886c906d607c432294a91236107c04a915329b2534c789441f8c4a07c415e86452952246c7818801246a02ac21282eb04220bdc2e685eb1936107c2a38ace884b028c37e94af03fe1e14699822282a70fe4025c0e7073a012c0a9427d8da21b240f885a505f2175c70b41538c7a189401c80e7073a3dfc15e938106a207c42188953049a18f431c86d10d9230ac9e786fd25f1039e0518625284a1b6436886c906d600e40f8939510be0afc15d8015004604a47bf827d074610e42188153084e109431e86392cde254c2a3834101ce249a213c587171a16f2212c2bf2172217c210861b27521e12210c0ab03fd08462d2821082a7189415f82bb02a625ec1758af10481054e01c8625057e10c421c8f7f04fa0aec094801d0046005442f94250da21b240f88587171a254c2bb824d02a6326c8c084c5083e09e4493441f8466151c7474161804610a48a9855d02c10fa614883e91235107600993c887f31634af343ef9d623b7c13a8ece873f08e4120805d15f10c6e7f18f3f05963b7a001c0030ed50bfe00187ec85eb000c9c842a1800620420dcc00303710a6600186ee84f7000c409424d8da21b24382422b9dbe120c819422799a608da112c2410476239c8fa41b58a4a512c42f41b1815a1b1a0d5cabd0df9052e53c8c51187a3ac208ec11d19a608ea08ed4692a8e073404c80d081db06040ad845481cf0a8468940df92564be2055d20d1dae409204ec44322f63c82004c4c107f9001e242937c800b161c5ca85768007001c6a68003092e052a001c003000a002404e8003001204746c740098156001c00480df01da00240d580ab00da14fc07381b1036a36a46b88d9f044a0b4423b8cf309323dbc11e8b5c836b047400441b1801206c405540ed801202ac07681b18826343a076c009035602ac07684131ae103b600480ab000e03b406f80ef890a3a1a076c0ef01f20b441618cd8801300240da8d03035635ac1688ce1036203b41618d5e836300240da8ce1093206c20d5c1ab001234fc0dac4f7000906ae055800701be1a2407388ef023a36a467981ab036a367a0d5cd0f0dc61ca43de905e823b104c055c0070a7606ac08e80ab1966325407388ef196a324c2418cbd0f721ef43f388070dc6143465786b7036f121492b41b5890a12c4272414b8006350a055c0030156350a08ec003000a04746508d6d1add04760a58c95000e32cc00282d105860b346498c9f1946012424c811c829706ac115857b000e00140a58d0b0082089c0da87db0eea07d41688265059a33ac17a8d74836b001c00284311b2a10740db414b80060014055814b036a338a0a5c0030156052a115c003000a363c6b68cb88357000c002800903564cc46b68d768357002400284f7194d063e49a835c81bf104c6d24009800e001421c8d7c800f001c06f8c9c800f0014021921b000e000c0048d6f02970b4468240098006037c6558009081e4f446c740df882200260018005013a001400480df1ada329a06fc0091a0610546c0800700161a1c1688d6a800f0014003814b000e037c0028189031d037e0038005110a037c0c7d349000a012499a912d1af6357c213818e81bf037c00281910302064c0fc8cc30c4e187206fc003000a027621c8d76800f000c00280070c460274024848f2312037c1158ba3035612ec6b98191235908ae0028049091e003c0779365005506ae002848f0c46462402480030a7e02540499253174612ec6828d611a5a211c6c240df83be46b2055cd6d0009001e0018005000e338c6b680070822324a005c5872b35001e0558411000e06ac0058041000a10c421f8cad099e32ea005c00f000a01248878003000a14fc29d853d086232f43dc87c30fce114c00580df083e00ac02f8d848357001402480031b0e486c65740ab8156104464a40ab800632946824007800a11cc23e843d1b39000e0558007000606ac2028da4836f10fc6d341ab880602ae0038003001236042048d7c800f000c00480071afa063c3e98725036d001e00284310156000c00387c70faa100c6d3841d1b29001e2d58003080e12fc201800682df1eec36288fc8007000c311816f0d0a121499f416f800a05bc21f8009049905be13d800902de35e42be822a82df0a6413d84051b3210743e98725035612fc0b74299853210142038cb885330024220424d8a22360a001c009000600146bd8405080e367c65780ab2676368468e84bf0f8e1f5420e824c84f710c4002424d8862364a0c7c005087e10c42ba8d8280ab1214674400988720012001c005087200240018d7d031e338424c8054831f063c00480031afa576c3f48725097e346411585870d0a464c6b582d11a0508ae25f8d19000a36042068ca72b961fca0c7c003000a11bc02a818f08f208aa073c43d0009015600480031afa093407387e90e4a12fc68c80551992329a02ac53f0a7a015420683f91b02163c6c4424d81fa357c07681b08013000c002800908e210e4115c43d1afd002600487e90e4a) (ReplayFast.packedGroup 6 0x11c3038ecd0b0206ac74f8e991d363a7474b84e9094a221c3b7888f288106ae21b843507e610e4994846f085610842c085951d9a06ac445844920fd06ae21b843507e610e4994846f08561084766859505a60b2c01b8581008e181c072844708a206ac81d9063041a33347e68af11a55083639b8773041911468408449911e0f9a223cecd059605ac0ba8171207e009c87881b4884310847ad4441806e10960b881aa88433b3407285951ebe39744338f59006e06aa1b2c365042e02043c28687042e28921b2c21701020d9430d868506210d9610b90eb01021a1c1b2441f8cf20934318863712350d9634488b08687438c10488c085f70c2452242ef8472332412042edac9229041968b5a85cb1584195428194fa0c346054279919233f468a425d824a075c039916a84230744193947e82cb01dc6dd409b8d2237f200dc01b00725274963401b84f2026c2e8825d0d524b1c00d828102ca0b9410883670dae10ecaea80390f2218e41718aaf15760c8471e42e5a58e09e404d87ee82cb09e421d92c70036004c0f785d104ba1aa471b8165013600e40118281086e443c120861b0dae3ebc3c880ab156509e638a8bac8137174412e86a901361b4c13c858518562e3433e8d3c84f34b1c00d80130ba210dc03d809b04ba1b4c17286a9057a352c78d92f881371744963809b04ba1aa41b2827905ca4b1c011855f0b0a337415e4279a58e008c2e8825d0d52026c1b2859f00361c5438282e503de173413c82bc85cb0b9444085d104ba1aa4177833906820bb448542ef8b1622042e892c70046097435481ef23b21c5c32f82ed886e3c6c31542e5acae504a15ed2e5258d0ad60408e0084fb00ec2bf87730ee21cdc3df881911d220ac285932e816f016402d80b684d319b450c810d1471096e04080e084931cd4768847f201508fe126916e8443148474641ff881e41220f8c28f05120e6c0ca9644836b0eb47f583b28363009c9d841ab85ca1cc469241a38c5244a20cec045255237ec08a4161a2ca3cdc162878d1e55055e2ca907082a7010c887941d0ffe06aa08ec6850ad23f44b0e825a81f3024c95e40e781ce2abc1bb8b4081cf0e0c8fd4099a1ae233a04ac2ed1d89013e38a954080970bbc17c8236804f1b4436b86c9012a18dc04c94a901d6009c0258288804f006436c86c9012a18e404c86d12952013c312863703e2246c01380f910be1d2c7c0846a804f1b6436486d7012a18e401c80990232039c31b86d1295203ac027910d2ada009c7eb8c2d0806224a073c0950c6e1b443648099295203ac36b804f009639e402786d70096025431b86d10d920264a5480eb007218e407340eb8c4a0d4469580230171039e14494052239026604a863700721b2436b8639009e1894368877b27de4c7415e91332c4e0e741a88015003a353c87a809900962bc473c94052979026636c86c90dae025431c804f226618949f79627263a0e7431b82bd002a43d43bd80271fae1b4400e8d4f06a2012c1344095809e189404a931d073202640738645067a50a2073c095009e1b640734099812a189402786d901321914073c0191909026604a931d073a0e641a886d922661dec36b863d0b1a012c0138c19067a38bca5a4095809e039c12682ef05f202642c381b10c4a025404c863d0b0e039c12682f905de013c1ce83a3057e31f4578823f222d026600c80e7049a1b5c36c804f0c4a1914a978399013211bc1778095009603ac10b9171149a2e72075c04f0c4a191404c80e7049a0bbc84a40e7812a013c36886c90032039c6158b932ad5039e36b80190096013c31294250db218f4234811f01ce189415f80232871039e1ce8351068611a48b894ab2056218c3c04099809e0e749ca8fde812b198c126804f252a189404a8ead0c8a1634a8f9572812b013c886885f073a189407c940d0da21b2494a89730cc609340f8951f0dae06d43c6942512464fb45b582490681013e36b8625009e0e7404c82be809f1b5c0258095002a4e0c8b88d2b005a004c36c8019088600e431294250d6e440c0278081042e039c9e9811f090a501476f8ec9089e3ac2073c6d70096025400c80392206013c00a938301ce1b440f8824d1a720be433080ad0b0e272a073c6d70c4a0af404cc015012b006402586250db2110c04a855d01320af455480230851026604a863d0aba006402586d908861894a1286d101d60ad4073824d09e20bec08f84290132151c0e640e78db2012c00c8443012a18f407380eb8db21b4431282bf2c9e0582073c0950c7a18dc3129425056a4ffc3b4854712b6055c07540958032012c36c84430da21b2431281f101ce025432c94a90d0a1a242eb891b29b2307487189270a8e443c25b839d044208f48b88b24812b189436c804b0032110c07394250c8a121413e811f270a02542b493d30046026488785472706256c1ce823d0345025631286d90c8a012c00c844303e21b2436880e704fa00e4492811d0002151c04a83a8823b1b6402580190886039c12686610cc60bbc31294250c8a09f41ce839916d607c44e5854722e20d9c056811d1649039e00c804b0db2110c31294250da21b240f8931d057a2aa41a8802327a606744b6844300464f4c214856509ba234204ac963096d01f651483211441012e04a86370b0e054c01c80e7073a3dfc0258f030c4a))) (q (q (ReplayFast.packedGroup 6 0xe4171866f0e1a49ec41d8e811052185c3018001170514e66fd885c84fb0ddc29c4079872201e2138c27104f90976268825c8a971c3483440858caa021204bc0970a9511ee388847a8b07008c2c145f383b223ca06ec48501b9116626e84588bdb020459245eb810237820cfc3ed033d17a614289308bbb0c7c5c4406b8b0e01aa2b1c4cd0ac517361838b3a8b534d2c72844f583de22921afc4f5100903ce38c87f081bb072407940b7810223bc954805d04720204477928300724aa402e85a91bf60d7c05b805915e20a142e880811ece03748be45a98d9e08e22bdc57b1e163bec23b8f048af742bc24190c8871329044e28b6704ba2dca1c3c4d316b20e2401c8abb03aa2de438885a9071200e455d8b59070e0dc4597925516990e265ac8b7d0af617341c48c3b24262cba2e6cb5916f21c4451f81d90b530f345ac8b790e22270c8f78b648af72df455d8b7916b20e2c4e195a116c913ae039968104ab06cc12a44d3a2ba0f4e1ed81a5860e17742bd8f5307a62de44e0857d03ae17340d280392126042c3838d5309a613aa1e9c3d3034a17742bd821b1ea6131c18385e91386370c8a8874f0ea21d543ee875f0e8216a432184dd16e251345b245e98bba16b42bd43d38bba15ec7a983d30b82020497e80391bc2424c2f285ad0072370c4a38e02834b17740d2857a8bbb17a42f541a5834a086c08185dc8bd717040408dfd205a15f42ee85ad1b8517a69dc8527163d17762d68a3e8b9b0c1c2bd85ad1382550c3aa87411382075c2be8c1316c516a61b580390746086c8d78b288af702042e0857b1c01163e1a480130ef115ee2e0857b0b52163c2be45a99b8616a42be84c7060e53b22d4c57d0c0201cc4dc458f8b1e180451b458f947e0c1c1e2858f2c4229fa2c7c4dd1476226c41e87f90fca12b451b457d923228f22bdc367067e0bac2bd86c3135d15ee2e083a1220642c22bac257256915be3d888290f561e243d987430e22180c41c913b24c21eda185c0932a0908f62c68ffe844b0c7c1908aa6842b0b441668ece8347031c0ed871127f6227c3d585ab0f1215bc11e40b983b6075c5414017962e0cb4513401594520c7c57e4013802a004c343804d008a23bcab94013802a013402b8045009a00544778013234632c4ab9401380920a3c1448015008a004c01c9553073a1b243688119068218d431e80b9185608941264015842a01140d182370092005c00a80131fd60ae489482010b1d085602281a3048208dc2ce8049002e0a2410a85d512f2182a10ac0450346090411b859d196201140d182370092005c14482150536094c127820107b6090414780110b6e22bc1d6895d1171085602281a3048208dc2ce8049002e0a3c144804d0026004410a9641222a0c2c6458e8e861701142ba81a3809a16a400b80450092005497c81a31fd62dac15c41a38b52011402692f91e22068c49a857a834701142d4804d1e220c2c2d48017008a01340248015002239d4ab98f1125f2068c2dd85cd0afa3f6419545cd8026004492c84010aca59f419545bb926a59e20d1c719034516a68668049002e0a24022804d1da61704315859b12e9005e2d480170b821a1402680450b52005c2c2c79b0c55005e00b85a90b0a0114ad882370b3a17cc2dd85c583d2257c08c45bb8b5201142c286852b6116a6026804504823c44ab992f900220f6c84b8fc68b4b2e549a7459f9e6237342098f3c8b1f15b47f6457d89be04622bdc7fd167515d611b82410b3a32c22b0c7130d9218dc58d455d89c224ba2aac93b1c211546270930a86ab1c6c438964b29520d5454b454f86d6236a232c62308c9153657191048a97394c73080371d7114fe954823a80ff134403f453d8e1657f4b3d453b8d360abc1bc834c8a73053494d4525859636ea290d61d2361145e03b899a8a2b45745cf45118bd20202287cbb714a6273c526825d175114367678e5f05a222d2278cecf2a6e0b441628f42899f18940138646896b013425a44c184821a1425fc5872b61124e2c68672816f124c05b44bb82324efc76644a5a80a0464766448b8e3214e2094c48b0b0e00742ce8e31004600540f68d890b7219d423594a502523ee2245c0650b0e0074ae7859d042a00540f685b921ea19fc33a8633143a122c4af84a51922175c48d81c50bba03ec356931c896f3b744b38c1e8913161c2de42f78c464df4244846d0aee174c43a4129a67222b2032c065037a0bdc0e48ec480cb16746c481290bda08cc03291671fde03a469b88ac80cb161c032859d0b724ce4ade910d08d504a625b859d00ca084c17b85ed22ce16740408065042604a48ee85ed02322c5401c86430d0a28741889579051112962c384a4896f01948ee81c90b3a161c2dd84a5943a18cc1f482a68947060c0c581cc807b13840f44031807e00f401844598a2e1162240d48502323b3a23dc70f0e16323a238c28f078511ae9a68a1d06b9088699893d1044111a613b8f3488bb256c67f44558e0a0d5461b4453916641c2228ca91189231e46f18c6e8893469411b444780860a3a1dcc3b9076a0edc60344258efa29bc3288a9c8843031c06d919b245108362c0827707cd06ae7668437086a0fcc21c932908de10ac2ca8421007a0834af581aa841b3a8c8419087211e039421241ab886e10d41f98439265211bc21584210b2a) (ReplayFast.packedGroup 6 0x19f42f786cb1e3617d4923401f80ae0a5419a858b03da10ec12f80d3003e1594a4a401f8b1617f478d8cf50ad6007cb1686ca84bf07bc2e8939925ca330412f41ed83da169ca16835d0ba2231214ac0810b0a55ca13fc1911c45092678787030b9e1a347e841e38e6a092480641939e9e10147a341438aaa101c2099056821b043429086750cfe324400789610d0a226414a81430b0e42ac310843b07b607a42a483ad03760da20afd5fb0891050e08685210cfe19d464881f90b6a00143428295122222640f485c502be13c2086c7bb0bf61b5c0fc834681a70a9415186f511bd01be4e0806f16d228f40eb81930216050c59e8593070e1c64069836b07220e1455c91a716ad034e0868b5701a62ae4297810d16ae078c0c9806f0d6e083e92b93b883c7064c51e806f16d2050c59e830d01a62ae44e081d70216164c1c387191d9a0f5c5048b4b252e0abc2be8e04821b064c51e806f16d2050c59e8123061a27040eb810b0b260e1c1e2870b021a41ec19c8ab9098e3b349858503032a078a0a1c19300de2da451e810b1382075c107827f16ae1c2c96f831f0f5e1e5416b82ad02860e1c1a094b3222a2dba0a1c06f16d228f40c9820f04fe2d5c0868ab925be1ebc3a9831f02160af4263857d0285043618f810b25be1ebc3ca82d90f5a20843d987650e16142c360810d291d0af638c8a3d032609fc5ab92df0f5a2084107930b209a1c0213fc1e1228a064c0379206841f064c1c88379071e2ae45a592131659078e0c98a3d1382075c41887ad1042419c28e86f6832701bc51e8b6909ae2dec0378039023228f45b48ab9020a064c5ab831f1d9a02042be94131b89064e5bd803901a62ae2086c1e30d2e083a037c10d000228f40378b6f09ba064c1c3910109b60af20c9c639021901be086857d147a00e455c800100de18e41c3406f96ae0e0c037410d821a2d5c0f0930109a504360868b7b078a09fc55c850903261c2c13f8ab9147a049426894ba84ff0f145b189c1261a28f41c3910109b6522c5b784dd0579043629380810afa37fa069c001147a0f8400083f1004a2dec1c989c122b62da4086850b04fe4ee451e84c701a509fe1f88b7b22b62da42858025072605ac4e0827f021a05f43ae87fb094a14645ba91b916de13849d394331c9d12960f08a3d260212021f8d15d147a0e545a583a316f627040e9810307c20fc426384e309c215f45b48b6f0a161864a6843f187460f84081839516962dec0f089c103a624fc281953b255a168c59e43e182062dec4e081d3070e41e432187070ece4db45ba845916dd0af61a08fee83471ecc0d1874324f90ade1ed8f7a84c715b415b826284df10dc02b824b0b1609bc33c86890d0e1a0c816900f12aa256431881f90d26100c80d426f886e015c125826f0b160fc41f081f9094a4b0c31283a70d2613b436685ef1c2e45741a0833d2ad630d4477843f057a17a2252d0031fc20b1c79e43f19fa21eec787426f886e1b5413742f18f8202a49c542958d0e0fc210ed331098107ae35586af03d50676578819c841719b410e41d18b363482012ca51004a2ed44e6825d174d0096528802503a21c74a1d8039052a0094b0981d1973e009401e8bbb11a62732012c2e303a22ef41788b9f004a2e3c189820b101e2eba105c4a5242a1eb441088bc804b07445de82e305e22e7c90a87b30f5204c40128bbb097a137c451820a897b074417884f307661202012c1d1177a0b8c1788b9f065a53cc5d784dd08b244340128bb885e307445de82e307b60bc41998bbb0ece55345dc42f187b62e3c25e82f1177512f60e88bbd05c653ac3b38baf094b11645dc42f1866e0bc2105d10d04162ee2178c3651659074617181d105e250d45cf89cd063e181c1e380730f6617743a1928685e31c5417181d1175e12f45c7830d094a14542408001173e0cf41d483c70ae2195c35482f08a2b0dac3038514897b12f43038001173d12f600084810cc62ebc38a82e303a22e7c1d4831f078e1aa42b882f18f661c145dc87e50bfe059ca33841b139a47345d342e5954636c452940d3815201cc06942a194d602ba0c9c19305420b945aa8b75137e0e2cad08b6085cb11645a989bd16de3e24ad08b5e85432ad422c8ab683272ddc22c8b72822f045c3fa8dd4830320dc15040b385ca39ca052c1890302189c052822f046202ccaa3820117460bc2059c1930c664c2c19e8633016502960c08189009212f431980a50167064c9dc40a58c4e08ec01c80490c6606440fc819303124c2c2a4833d0de602cc052909e8c4f189c319819327720d02313c633010218fc313843901c1189e0598633032207e40c081890092189c6618b15266658dc20080392c2918fe2e0863303264c2a319c4990c661a242724633893201240c48633035332fc0d4463383224574024925309c243da233c4671ed118be1438191051118a64488dd5059a045a101c02b04062592303c38307020b8a2b4c0731592490c20c416f8d2205bc1e1c9e50a4105be348961d02de0f0c8d8416f8ad205bc36743c38c0e1a440fc8fd111de04741e1922f276d181eac486910c16181ca8f82a48c1715142b488f08c0f47248ae84c7060e16ac348803905c6182c3148607174118a674081d524f6229c3018b868c1700e417186910b560c1c2638bbb22ba2e7c0ea95508c0f)) (q (ReplayFast.packedGroup 6 0x76c06381a3079906862b3820921cd05d60d081751c7a0b8a095c01d02561002131c4f105823b3416982c91e81064e2d5841303264fb46e7422d803e107c8a441fd887a20020dcc14d037107e652d810315ad04b619586ff025a16842e641ef9d5e4ba20f3c6351f2907762d685b1070d073e3f58cf0838b098c53382be8387386c4db4173803e0f6a0a0d1d72cf5046e009811b01d2050427096268283004c999413788223fba099c24f129d01f605294cc802b01f41938014823b005c0ee40fb94b62a1454081411505019e2518067120903561618ee4814300c400b813680d716d40f785d912bd015675885e71da1014e02991311ad100c63438fd1006207e42c385b90b2e468c0358ec72326007c00b8715277248bc2a4833d037a4c1400c952e80631a1c1e140178062161c34285451856005c76994c52c3a3f446c491b10d5207f2018c0310b0e1a142a28c2b1da6005c6c4859d298a587402a80a11242247c42c81c50392093c8d88463263a21e407d80bb0ed1030625b8ecc8063161c342854518561a547698497002e0d1c6c4859d0b32003c08e94c52c3a0154050810d042e131c2d58cd70386139424c9267060e4f441e18ded02de0cfc15488592b1e0c148d88265014610c40608243055a1adc018866f107a20cc41f87430f3e1ed406a92170696308c4f78c2914e61afc61340d5a8fa03544cf89a281ab065c09980d500e628841bb8a72806316447678031039e3fea00bc6850a42005c1a386850b5600e40b98b07162e26ac57e917f00e628a20b9ced30d0a58742c3800f023a1c5408689e5245e36242ce94c508c608b40b9814b0a8e03d20b9c1e71d9a13c40b98b12845b362434283470b3a3f440078587060e0c5487240178d0a587400b84dd267d005e00b86850072148200bc347098e16ac00b8197045a55441968a8f14ba0504545422d93ee2f746228ac114f9005e00b81c3068e1a1426385870b56065c2a28c2b0d2a08b49fc827926a21c3430083bb1582109417f422d8cde554441d82f5105208b20e1cd890b3a1a14b0e82a3260a0f0c0e1918723610a8e769800f023a1a14b0e810d0b0e06c491791b0802f0d1c6c4859d0d0a3f4400784c70b0e16ac1518197002e08b441388370cde0c1c18ac1e711e9005e17a870f2aa2005c196864d1535005e334883f0f6a0f3c00b83cc85eb31545f287f715050a8e1a38d890b32161c34294c5098e16ac1b482f50dba1b9434a86690e0a20ec38a882905462bba17ac3b9062a1c34300822d05ea20bc327864d0f6a3024607961b15cd0c5660d87970e1e0dc417a95510c0a0c545e4437183b607544d443698d0a0d1c30589e5268a49721a3c68500021482116c60104590cfe05086850b0e0cfcad841cfa51a39542e381ce867f0f0c0e3816e85b337041658e06802f005c1b88c39065a29da116c70d0c2d07ce2c3958a83bb043414a41ad81ca11020bbd0eb285a52a20a2c3c514fe05940f0800102ee051450595af25ea2ecc5b681f320ea01c42d8822d0efe1d5c563803d18fd05160bb912f02ee07841e28a7f02ca06b401e81e9098e077416c8c63024a4bd45ae907503e616c40a242d982ca0f1453f8177035a00f40ee85e503ae1c240f080c90c2a20b43a180db25ea034a0eecbab04ba2e920d6c17703c259848a28365137505de0ee8165078a29fc0008177035a1c2439781d703c24bd4559865b160107761e28a7f020605da0d6c103162105de0bb83da82fb131c9dc417782320cdc0698d3a82cb07740bb806f152a24cc08c808102c905de19f802503ba2c341c68a070152074c54a8933068e0ba416c830d189e305c40680af018e01cc324873f0e7a1d4c3af817d02ee140c0d693b9098e04fa1a3c1dd067e0094586838d152a12041a38a070152074c0078307066e313c1d983c70f661d0c20f93cb015d0d1e9038c83068e0004627433f867e313c1b4953919050da6903833f296e313a19fc2d906d2320419f87af0ea62a5450381dd1266550a1b4c1dd06d2320c1748a9503ba2c3419a81191266305c1c182bd1d9e0e74619436983ba2c34a2487af0ea62a54503807306d20cd460b81230d410da60ee82e8867f1c3c0ee94df1619077654a81dd189e281c01c8c8325be0c7c3d78753158e31ec01e833e83bb00e464181dd0e0e0da464041dd940e2a5403981d70e3a0774ad780250a5e152463384c71826097439f873b18f620dc3c4803d2532320461983270d7255c41ba8c17101a02ba1bacc8128f2354c337436983ba5984897914506ca01ba1a3ca95140e0cfe4698c8085d304644998ecc85b30c7c54a42bd829a0c7c0ea838302460abc17483cb0dba1b7c3d1827c85471b74373861684df20048ed83a8803f0df4151810d001e092c1d3871500721b5c00085ef0a5a10fc00f86390c6a385c276833d0cc257fc00d85e9069214fa00fc43f074e006429685ef000200e42c5800f063209bc2bb864515e6007a137c6d70c4618c42ef80ab04de1e445d88af7070212aa02bc3b303be015a151c2a300320af43448294857b0a8c000834085470df41d3425f86ca0cfa124c3750d520d820f6c1190e5e3b320cdc5b11f3d034e069807700ea2642069c9bb00e628e2002c0050cfe32c202bc53503362c64a64401f803e55ac00f93d10c55007e02b858b052a007c12485b527a2) (ReplayFast.packedGroup 6 0x80a008c007010208d47d08081003e001c9dc8005002200b402c85490de601140e4890708e2007c19e81b52a4d01160408235008a190c11f833d234612842af845d2a4e56f4ab54059803e020411a822f277206f40ef8045067a06d46b3956a808b007c238402d803e0204002800700224ee488787150a9206ec0df802d048e023a016c081045e0aa401c801f221e009c22182ff0512176c5714011803e4ee437f86f508e2152498181bd067a549c01381b4800f4cc42a0804500b2110c05b802d0022150402c804511de11c499880971d5a001c00b910f27a64c3c22b83b10182392a016c01100b202dc00380450a82005c9988081221e02b41ed82ef08e21c9c04893d3053a4c3c22b8ffc8023016402285412662110c2a28045002e2e5402c80b7000e15049988005221e0204048802d27d6004411782a51b7e4e12008c8bf255215142a08217015a0f6ca418205017e1374332870504c21acc22b83ab002102fe60c8156805b01640228017012222fc9548289270a115c273828f15e234ac1278265221e24dc01680b7000e4cc47bc8541000a020410b80bf01823afc06e8e611d723dd47b88f4502e2358c67840dda6623afc00b8f79033e1ee43f393311d7e2bc46958081080a03741178643055213748d1914d191a064a06ec3db0759030604082172662005c2a080451ef2001c02c8265051e2bc41448d2b270a139c05f80b7000a1cb43b987bf01824fac0cf40c1a7d61dcc404876f0fce03046788ee11d22577482740c1a15a3bd4aee8ea6817f15ec05f819f0bce37743dc409180b2001c0228541000a024443e8288812343ec20d80172662020410b8e37012240c48078f3d206a3f0c746827110ed0246012806d0b5a23544e78b871752075c21040598862151c37e8abd002e1fcc4778d6d0086001c2a0854526620014040821715e2016498784f902ba1be437d809121a2063413284e501ea037205fceff1eed016600b87f311de151c37e8abd00b2017402d8d6d008602dc9988045000a020410b80bf25b6024413280c10c860d4c06ec46f0c3d03061439585029502fe00b87f311de2bc48878169017a061c0aa933d2392009492b84dd0a1e4e0c2d690b0816f001c2a3854115e2443c01c80b710c21bf421892551aba2af205bc0b7010208bc00380450a824cc40028af1221e02fc22184e50a82151400080c104c2198c9a240c1a61e4e0c3cc40bf800218f42a080810c6a11bc05b88ef045e00e402285452662001410b910f067a11c401386c9017e110c8ca82891e420b8c7df85e71b9502fe01c85650cc2345caff854c816f01142a08545002e4cc40028081042e02b41ed82ef0fe602dc23784dd0c7a469405f90e502ad02fe3f980ad0072020410b800f041223dc36d802702ae00543fa8dca816f005c3f9808105de0f6c00380450a824cc40028217016e02ac05f40b78182055a047d2370629001e57884851f5e01142a08545002e001404080070472023c35386db004e00043cc408f802e020400381b70471001e57884851f5e151c06e80070966286c02285410a8a005c99880052b960f6c32180810d4e1b6c013952721ca4382022c0050b1654c400b801f0fe60f6c05680b70a8215149988005010210bc7b78045011e079c27692b8811f17c4047828525822502047c26508de007c10b8d35290643947668b9911c63a54aac85e702e20f9c8364045816e005c00f87f309ca335c8f6801f1a8200e436b80118b8605d2002caf101021c64a5b817f008a010c02380050a82138c33b84e1000e0d1c008858b011e255431884ec811f005c2c58689068e17ec04784cf0ae6520c055808922cd023e14292c10b490046040800509c22bc4003867709c615040bf910f008e010c02294b70e32110c43d85d704c2115c98780470086011410b800f015611c402a940523c215848a4400582fe011c0218011010252dc00781eb0b6a04342db867503d24604047800511fa25d448686b105120ebc1b78ec0811f02040f4810d296e003c116808f2b06452416f422d83d20204a5b85d30baa110c144852d05bd07ae17b81eb261a18e40bf804700860204a5b910f001e0cfc00f88e70a9e2b449d5822d1f090cfe0568a0f234a55aa17bc17f008e3ab4ab541eb82fe011c00882f7037a55ac38c8af1010216a447d81eb1e2e589a17bc17f008e00443c1956b03d758541ff417f83d6020411a807b00ba0d1c0bf833e83d701ec0f58543157a020402e834702fe017ca5b8af1221e02b4086852d0a3207a421e8169112a0b7e2a783b31d8107ae040807b00ba0d1c0bf805b00be25f4a5b871915e2443c0078549260606ec1a580310b6a16dc33a889703d613f413082df2a1a12840f180891da907ae311846d05ee07ac382434b82fe01ec02e8081067e0d1e00b868904710cfe02f956a862b110c130c5d7085105fe03d8081086e0d3c998843908560794288805f042e098411083151e7a40d4818817f20410c5610b872b08124064889840902fe4072087ca85188e097462b403f807e043c3a487bd03f620ac81a414382864144825840d1c0d0c36266912085ff38dc444408980c229fc1868c0c807700ec2bf8089084634946ac912521ba1a640e9814f12950bd604480e524c610ca164ce73065645dca5442c188361082151c58d036108f624a823c8347)))) (q (q (q (ReplayFast.packedGroup 6 0x1bac37388350cd504763838617104e209441b882103890116948804481e3135c93840d9866a080405694b081a716b438684db01a620bc41f923e81a71d143ac8574811302dc92b40878dd6229a030d1df23c900be0178017010d00be01794e9005e1a241ed402f802a001404386890482186c030852d0c6218dc31c80390e2600bc36d896d004e0fa4134812d1d9900be00280870d12090430d8061005e18e401c86c90d52039c1058ece810f0184296802f0032078a030c0390c720462017c63901a600bc4b687130e0a195c47e88e72952021c0308019172641aa043c0d30e2600bc47394a90c72051401c8089097500be31c81450c6218dc38983e9015e00bc281808713f230fc53f80c701b21cec3ee811d07ea097462584e10c5903660a28ac913f1021e31c8145007200bc28181970c6e18c400a80d30e261b6c013836b07d2059405786ff0e220f343d58789010e269c50089912316489c18f81f7048607b43448549037606f4ae3830513e20af44f340878c72051401c802f0a06065c08c86370c62005406987130db60dac1f48087015e059438883cd018e1ecc3a185030032227c98c87b70b56028c0b8806d0886536447c4087802a034c389802f0a061b6c1b5863902ca00e4109402f847e03c431c81450c6218dc1f48165015e00bc4fc8c3f03a6031c0a480d913d61cec0a6814f0fba309462691f10a36021a0a4c6390c6218dc0a2802f13f230fc11f81d307d202bc00a80a314fe14b400c844300e60b02017c23f01e218e4318863707d20594057803903aa474c3d987ab0eca1e240178a01244e090c08c872f1d9e05e48cf80270292571c4f8402f847e03c431c816523a61ecc3b285ff048a44fc0548ba524aa30bc0178a88848b474c0ea87b30fca1d0c60993bb081a3f3a11fc0f10c7205140b28039134e2bdc109d5a1160103c631c8145007203c457b823f24aa181a078c639028a00e41c1838d23f2495407841938032110a069c0d30f3e1eac35486c90c72051401c81970326059411f91d081a71a9c35486c90d2a18e40a280390232064c11f8ecf048a084c1f282c504923f9419a8d1101a637ca124cae514d1064e08c8192848b29d40818aec847f0db41c18aec842709f494e8b0a842337947a941c9866a21aa023c031008d060e23792068013072400440ed830603b2104c0311be1080e2ad853083a33dbc17341cb83ae0a320b9c5c10bd5018e33d868a8013018c00440ed84ca03b20b4c16904b105560ee806e823b02bc8fb8c3e822f266c03a8a4081eb06ec27d40f1828a2e6a070c9fd03d9005600a80e10037162c36b80f0802b038407a8117007203d4070858b0c4a17bc047801b087e02142a0801f22c2126427180151ef6072a00ace3d002a0e34286401b849602142c58039087e1c542a081552bfe006c88185e8822f092c2c58085299625b4aae40f581c217e42fd80f1810a45b4271955c81c3021421d8437003e005c07082630dae03d426e84e323460fec07840f5803e098c12286d7010a005c2c58545087610dc2b9924701e3001c08b40e1810a005c2a2843b086e007c24c8acd26ca187431480850932005c7cd8e75172903769b2930d069102160b9808501ba00e4070834925520842070c0e1010a1b5c00f826281bb17ec042c58b010a1904b0e84370c860d8c8d183fb2ad502160428437023902162c5801f22ee3e6438c81e9010a2e5446b934f01ba4eac078909506c210dc008820305b903c615381bf2601038607a950d003e0384578810d04810386070801d01ea084c2b295cf003e122c1bf40e1886e03d40788af1003a44cc0e8800901c107460788af1003a03d4899801f04123db40e896272671082607a820912120caa104c01f15e208da07ac01f0412466411f87830bde03d40de837f060508fe00f820923325572104c10d041108b629c92a88423007c188810d157d080e00f823904064d32104c4370529080e00f8239068646920f5c33b063e230a0f3c4db1fdd07166a491788373007c8a441ab85720aec00e8d5a813b099404e419f942e266c26d89ed0356067c50b8a15107e193c2d68670836f1804ab741ab942e0dac3da81ab13fe17cc4cd41ab8eb21e744f6819f142e266c091945d035626b435e8a0b0eb20844263941083570e5c15789f4833f0c3c50b4193a77e47e4767406784ce5102007c00f00cd061e00781c482ff003c23340b1801e02c20bac00f0a6d05a600787de82ab003c429410f801e241207dc00f1f1903d6007894481bb003c4b740c1801e258205fc00f12bd025e00789148123003c476402b801e00aa047c00f0aed01ee47c82cb0285016e1b082490db5016650c92131ba5011e00b826c808b0edc0dc402d837e18ea008c007000a503a003c04500f6016c040802d045e001c9dc8005001e011c008858d00320f02023c04500f6017c040802d046a001c21c956a808b00b40218047002100b602281e5005901160038511015a3dbcab5402d800e4ee4022802d000a443c040810d19623f4422184290f16468a016c007000a443c040800f00da010c3f98d6d005a16ac11985871fa222743d0827926a24fe4ae180fb1582043a022c0070102085c7f780451fe23f9c23e80591ada0c5a02ccfe71e5a114c0ab85e7048a38f2022d349035500b6578910f0102003c02187f32a3e) (ReplayFast.packedGroup 6 0xe4132803f013e10dc8e4830b1c75027e050803f01a600e4132809f1e5a3cbc798801f006228c47e2884101f2104c6e6409f814200fc069803904ca0b4c7f2801f0062472471d80f91cc500fe05080d301fa00e413280270dae459c18d8031216200fc13b826b05963ec473d80f9061637bc2098fbe807f00fc21c803f0862009c05080fd01a6459c01890b1013e11bc7df81fb0f721f9c79586d91e763cd49cb8f37090a028407e918c813f00e4132803f1efe1b6479d80271e56028407e80d322ce00c485886c90d6e10c421c8f351f7e0f8c24187b90f7a1f9c40393971e6e3ebc273826f05aa144a01fc0a1004e3cac07186d91e7603f4069916700621b5c017803904ca3c8472c8dcb02b2493c6e8809f0c8a1634824844311fe120c01f90fb0732156457b90f71bc62c2204fc6d901fa372c79d80271e561b4435b8b950c463cdc08f8479039e13a479a809f27a5056636b86c90da21b64017863d0c6a064c790826521f646548bd8c3512a1034e16282cf05a23cbc0138f2a814300e413280d302b20464050863d005e08f20acc0d31d9a3ac416182cd1d96009c76740d3803e022c7d582650116007c010803100723ac41358ec901f20c2c74940a18072440a04dd61507f500a601c818b0052026c0508a17191e3184069881518f1034e183832906260e1c6108c79142e01cc0eb825d1826322439d87a521c61e244468c048143026c014818b0072028462f89ff15820fac5f48c1501a60c1c17687a508a2097462c40b183b217da050c039005211ec04d80a111a62852050c1d9065a0f3c26d8c10813700a40c58039154a2a1c4cd8a91044a2052014d30d007206340148a9900e6282a014c029002a0082014c18d0136062c01c8029060e0cd40cf807309ae27fc50a89ed021621fa014c18d00da062c01c80b1033e01cc26b89ff142a3fbc0ec8b3f09c215043d78a111fe21d4c254830d07ea03f405080288163177c0c6806d0136062c01c8195154a2a1c4cd830914e202c452a83812b422a42058c659261200e44cd818b150e076c552930d03be52c4532856f23a20dac53d815902b6160c92d80b12a2906560c5803900e60c7c4ff418d8136085c0c68005034a37c40ff84d71bfa13842a08dff002a00840ca8df5090611dc1de41ffa61a062c01c831f18a50696002809b042e007c010819500621a24ab9419582d610e46e68db3041a10ac6fc418d800a063206ec0dd2551063601c899b03162a1c552818d060e06520c6c09b031a16ac120418d80722a944cd818b150e45fc548409b831600e4040809b034a063481e8df0834b0204986803916da29044e284d700e637f4270838881374c340c58039060e026c0378b6d14822d6c4e2871109ae01cc12a91ce81370c1c0c580390136067e5528a871336065640a8a90813700e40c6930d032a020450a8a0b0b62135c04d82b4832b00e40c681e9007a444415a85b1190e097463b418d80ea145a0c5c03907b656bc0c5818d06660d9401e8a41138a2dcc12e8b66831b00e4321818b010245741ed871d2b5e00e49869135287605bc0d28367234a2bfc97c418b87b6007c010915d060e1c74ad78039066e0cc40cf818b287606340ca8aa5153e42cc548419583ae034c0398c870c2231da0c6c2e51912097463c418b80720f6c19b8642820f041c39940e9a4ae03a2089c0191bb5022e0458119011623bc018849f250655ca045c0a50116062c0898111091e127424f80a511de007c986930327720cf437a8341221a0654147839b031a18bc9ab9158832b4c345268296831700e447780e983d2190a045c8ef003e38ec0458039032a062c074893f0c8503a600f88ef25d200c49f4849f03fd022e00f808b250637a2045c01f00624fa404586f30dfe19e465b8242811703a4036801f1c763c84132803101160f4408c83b327560d0412692c1047503a600f803127d203a469b824388264122045c01f04ca3c8471d8d8d0116093484283b2847f08ec1b381a4847b42549418968843356042088c2c83573fac17581aa80cf172403341439baa2244163814280cf15fc88d882a8043008403384990427084c7018acd00cd00861098e03205e008480882192bd6407210cd02f0426380c010901103ca102481a40218426380c033802108e64cdc8144021847e3fd479f82131c0608f42c38243043200847d242439e7e019c2f382c304ca3f8c166822b0f8a401211fc031047b103c81a422ba2e24e52041c0a5009209943e280832391084e033821326924042109c411082640bc00b903480cf084c03380312069019e11580671cd108ae115903500ce380c6ec8213047a0c6a115c03104273fd41098ede80cf3b7c0408067205e08ac81a823f2bd6392211fcedf0102019c817822b206a103c808422b846a3fd4109c2d11e7d019e03381e50455019e04082171dbe3cfc10987c10eea019c169823f0635084e9988212847f4014312826515e2054c8b882be8457084c3e087752022005c79f8edf206a101480e888f1ada2bc40338e3b1e4234ac18d4213a0223b7c00b903503f61504115420b8062005c84a41fd936e01dc4c640c5818a036a0f6c29f2219075673b8e7e838b3dbc31541a9886207f2006c2f508f2154c2ab800c82f3062c0d441719ede429c1554149802237c20a2c0811bfd047638385af023a)) (q (ReplayFast.packedGroup 6 0x20a430a898e80cf484c02dc00d130901461c2898c8083115c28e817e807f19342659420806b180c3c7882d254a20e200cc0ff0e65002e0f0871d228600048ad820f000214648ad800b0a82026c32b95b70002191c311812e80170cdc0408541086a18aa000c52d008200d4017800b09ca00fc00b85470e2a17ec36d86a5246e3c9c12392550032000401c80b7050e4e1422180bb26ba02d4028829b01223dbc1af84c480a30d9c11d815501ce400a020c7150a9206fc01a803f0bf61b6c3528f27048e495400c8041270a110c9ae82a900220712020c0350b7e00fe00a803f006a00bc005871500721b6c7939237245e493c7638d1b0d4605d42c6804111fe05c415282a70402033415d8879257a050a020c0350e2a1b6c917837b0d4648dc005802f1d8e05d42c6803f042e00e435b800d22ba016c7978fb51fee084c020844e807f00bc0414035806a014401f95cb1ede00643154051803200d401f95cb2b12014201fc02f006a00041a089e5000d00d60178001007e439401a800b21c6139401382fc807f0dac005803900020464766802f007d00d60178067006a3b3438a836b001600e428f803f832e12ec17483c70e221ebc3d8883710522c3cab785ad0dd619aa01ac0350e2a147c01790e4806b002c38a8035037a04c42a4802f09c900d601a8027060100d632c86610cc600d48e58019007d024e2d98154807f002c27291a504b500d633186610cb207dc1b5800b0072080410380350b0e163401f809300ce03840cb80cf27ee031c30188390f1e1e243a187ab01b6474403693bf080223e2049c7150a3d00fe01f806780160c6201fc2f922cd00d632c865d00161912003c0070475002e00c8001005e14a40038035007e002c027c0170c5500fe78892f916d6439201ac529000e00d492a8019000200bc19e803f00624be201fcf6f007e13740f6403fa7ae074201ac529000e00bc00c8035009e2794ab98039000200d40278357005e279436480190a52001c38a854709ba037a01ac015001a00bc0008f7b003200e4294800708de1c5435b8035004e27941d488890376058cb0f803f25f100d6010800d00b63f947fb8fb5011600d4033404f802a0064294804f245e1a9447f4083801a05ca01fc7150072151c26e8b9303820ff43548872806f0094006c015001a10e401f80372392099404180112ae600c4105806b097d020e01b803f010647240068265002e024c04f80f90fe622ec0ef809514f100fe00683f9004202742f28165006e0034132803f002e0284049896b15e2025cb028fae812700dc04980208143005c01b91c9001a09940698f7f01f2025c07792f8807f008401b91c9001a00fc1328e5b09ae1354172915d03d2232c07c8e82813f0e3c04ec00d006e4724132809d005203e204ec037239200fc132809d0062082c02389c90b3a01ac658409d806e003401084390125025e01b83ef004237ac13a8eec8127398c13a859e8107003401b91c9012609940698083093203b40888189021e425404b8226806f0274006843d013e00dc132800d08de09fc00b80ab06d6054c9248e9325f2120c25887c90862119204fc265001a00dc237827f087a02740f14037801a09940a98037013a0994006843d0f8a008401f80a10062082c2c3813b22de027c03582191bcd028601b9573013b10e40064037801a09940a9809d006e005c11d8689007e190c00684f725f213748d2409d806e1a2400684f7002e0204a09823f00a33dbc97c4037806e003427b8017013a0b8201bc00d002e008401f8265060e463c01b81650bca01445b64037802e0c1c04e84e3006d0276006826500a3054c1204037802e0c1c8c78021007e01bc2f28e6e801b02b401f809d0b2a4fac01f80ad0c8638ec01f80ad014222847d5800d2092433c0108f2104ca1244242881b10560b443dc8e591e6e1f0c3f382c501ca43040288d65006d02760508e3b013a0a0c003409d815a0274237803f0c85027671d80a1013a3eaca2b8e3b001a02a204ecde90042027409a92ed1bd238ec006904901420994209816f27d1027671d800d2092008401f8265013e038c0289171013a14d41d840e3807e045c86780e301fa0b2c72c40fd85e20f72069c2651c7649bc8e440a981520082056c0a10d12034c1ea800d002e00849779049015a104c6f440ad9e42028434480d307aa1a0488c802f002e099404080ad07620d441ac964b12da0a741cf40d3805e028400b868904ca38ec790859512024dfc4b680d3048208e4887957681a7173414e812c8153110c2ef80a925d2005c07e85df10f6121c56680d31bd103f62ef904881a7177c20993e88153131c050c0151c760034010803f20923c8497480a10b2a034c72c80fd1f5604e40b080a9022f266c2f2899681fb00340ce81ee81a702842ca82d11f56008413b82c3045639ea050c00d20924ba406993d10141034e00681ee8143103c9f4400d814200c400640519e5609dc73d400d81424fa4006803f1bb5003600691aa806f11a4742400dabd602840108221033a449c13b8fab00a23ccc1ef842b1e6a003421a881a801b00dc010827703ca4fa42bc85c7001a0fcc79b40a1833210d4010803f04ca4d242c68f210b2a37a440d8fab026a0284ad8820b002e01ac974847f013d028601f8241231e01bc2f28116813f2a642f28164807f) (ReplayFast.packedGroup 6 0x2449c4801725f2021c0aa4091802e02444778aca8123150400b9031001a3cf4477861b2712403c2f392f908ee3aac813408789c64d9484b4053810e014a03bc07500ee00b2046c3410b8208447f940638596383200cc01900c601d40fe40198122025404084e300c602342d8801907da0ad43158fe90b3602fa04ac09701220254040814500c602342d8801903d200f404d848308ee005c6e393671c7d025e0cb8096813727e453f8c4b04ba30fa04bc091012a02040a28063011a16c400c82b5012e005c6fe4097880611f44fc8a93187d025628c8063011a16c4048801907da020415a85410c5657d42cd86572b6e16f2048c081068239cc6f840198122018c00c80810e3202541b380971f320b246f8409786720bac19c81d5116102561498031044502460408df48033020404680630b6200642a08e2b1c8e4444149821f1be1006604684c70122018c2d884190f96209c00c89f70c021f6200cc08d00c616c4263809108321f2c41386130f9a20ec3e787590e8a140c3ec80d70c0224e449e8a7d065e075c2b48c47018a06cc06184e3027e30fc04a810900310246031808d0b6200044ff8a870ad20324624408d811a316c4fd8c45150602440b28459012d02460488a830102023462d851913f6018c03a800118be135c720850b15f607a42e090891c85024662280910136027427090888123138c048409d950627ec622806300ea000462f81650136138462e87070d39026e54189fb012f097462a40958a16005c723408d811a05944fd806300ea000462f808101722a0c048930d09c62bec284814f012a134462a8527127e31140de80c9182625dcb13873b07ea112c179409589c637f2048ca8313f602e4040806300ea000462f8c5d22021704844870709b6215c72184dd18a902364fd806300ea000462f850501022a0c26b808d18ba44042e090890e0e391c0a381050a5e2bea046ca8313f6023462a825d1889023654184d7010227ec03180750119018e0318091136e01bc031809516a628d435f8b4e812b01bc0318667211217043868a350386020472184dd0d3a2d42048c4db1469018e4db8a3503ae0e1c0378063007a070c5a790371525020e061873280c726dc51a80631682020c5ad8aaf1f0e05340488b51020a14043b087630ea61d04049c1d704ae03c2048c387136e28d40eb806f03864c045a78a93037a0fd44be9036810700bc1c34063810628d41c3800d16460244557806309a2135c5a9845916a1024638c930d209a138446e40638102070c04186b302ce0e1c0488dfd09c215042a3935b038213fc03192f881230e1c38c800d164626dc04186b3146a04cc0818091039648e40908125060e02cc5a9817709c2029a048c9b701922d3a041c083155e00349098b2281072d540418b51146a00045ad8699070e070c04084d70ac62d4c046c4e11bf9020e51a8387136e01bc5a780c900024c342718b5b155e1c2428485270386020456492451c81019ea728a4680b7199c04940558826105446640519802300c5eb8151179100861ed915d072e3dfc1cc836b042e028c00f87c5066e0cc4006802505c6190c23780312a1a0084858860d087a10e40d480551de6040c0b68a550eee293a01fca470016294a016c05b131a00fc0cb8051005a26544c08383000214f44cd405b80a2016c000899b0016481a028c02d132a00fc4c0850900a1016e006898521d2262c02d899b132e1c24005852713324ee44c784dd0c02019c4c9405b801a261401f8981074614cc1bb9000805b016c000899b010600b40f0800b0e3a26641ec9143072a0cc44c58151131100b601f89810002266c1c88997005a261c30184e710d221b44c68197242a47a444f87b30f56178c2f087e50f121e7c28c898f0196489c914841b011a2004910898b05664c1a041c03f0002266c4cb802d130e260c041898d032e0c740cd4083807e26041c88997001626642a585af064a209c08e88370a0605f4337402d805a0146000899a805b265c4c786010a3200fc4c08051001626341c58fcf0b5616c44c1802d08b2283c4c8808b0a161cbc76d4051931e265c4cc90b300a2264a033c64d076e1a6c14c827b0fc61fe4256405188b2481a016c00b131a1c644cb898f0c02146401f89811326496401685ab01b2262402887b303d65122028c1270ca20fdc3fc87e523e612bc22284c70896106c07a8548805b146401f898100a2142c4c8802d171501464c783f70a32430c2db805113222e2c0dd81bf08be247a028c3f70992005c85e403f807e002c000899b1332020c4cb85ad1ee656bc4c2403f8002266c4cb898d070a00fc4c8930d133227f49b187b1105206dc4c7403f8002266c4c683850106019c01f8051132a14141e4830713fa15740f540518a3a00044cd803f0aa20142041c00113361a6c033898a80a3266401f806713161a6c0a8898900a211bc020c461017a0102028c98d132e26142f289e8808305740ef8131039a147422b841d26ca4e4c96680d0807f019c4c5869b131a0ed44cb8709132601044cc864d131e27f43008181007d010635b8083022e26144cb80bd1326019c4c5869b00a211bc4c68709131e0fdc30095b9131202444ca91730082115c20d822d088a1f7441181a7130652c40098178812314140a088488107019c4c5869b00a2265c38486bb109a))) (q (q (ReplayFast.packedGroup 6 0x5ea01bc387005a234c00c402d808200dc005802c80834574016c06f005a00646dc801900820004520838b00b101060068a2c806f0f4c739808c8007000c02290e90136000c02290e90016003401280ab170d000e01b800117d22754038804700a602bc52d805117c211645f18041261a2b5c5ee84c3029e14240648bc10722000a020c03717ce275452d804117ca00045f48709019e01cc2d6943e80a300dc4ea804114b61344092805103ae01cca484053806e2f940298be70b5a00045f4870913aa296c039869c80a7014c23780370142018408d8be080c300dc4ea809714b6075c0208060812f00dc04b4053806e014c04bc4d714b5014e01b800117d201040c18be50e12275402981e915ae074c28583910dc23c1c28c8be280a70004020803717d2060c4ea84e117c2296c09281d700a50186092805381e201463a78bdd019238ca020c0510082042c0574051806e296a020c03714b601045f38051060e014c183803713aa075c5f2800117d21c242d684db00e60fac42b8bc117c24a541fa84172985014e01b89d503ae2f940008be90e1213745f085ad00e6215a028c03700822f9c4ea8a5b03ae2f940008be90e12014426e8be10b5a01cc067885680a300dc0208be714b6033c0f34041806e4c340fc40378082014c02880371342234c56f40378002014c020800d006e025c5c38913122e301490980610145025e01b88d300a500de0208053063e00dc59f87af106e278426d94c280a30e0c020803700a22784ad08bee80a300040298103063e00dc59f87af0ea60144aa189e280a3014c22d81030ece53cc057805100a60c7c01b8b3f014e1eba029c041006e00b453181db00a50186039816b03b6003434d8373094e1ebc3d987ab0ea61d0c3cf8ac901ae03140d781b301860d3418f82b1020e04f2020c09700c2010401b809d0136484c52e809f0145027604b930d015e00dc030871100e6135c18f80b0812f00dc030800115c2025cad08ad8812f00dc03081db00022b848e887b30e861ebc3a995a114ba02560398ac903661a82030c041078a000404a802d03b20c7c96f87af0ea601844d0930d007a02bc4ed810b0619018696f87b30eca0c7c01b8711020601e44ee880f015e116403f89da80a3276c22c89dc80830004020803713c656845f84041805e299457089e3007a2ff412e8bf0806f00dc0008c02806f277c0ed83c5006e01c40238a61013a2b74028836b0736028c34d831f25be1ebc3d587530f2a20dc3cf8061015e042c18682d7277a56445fd82ad1792141488a8bff066a0102030c0150736028c1b58a61261a30040808bfb08b22ffc05e806080a3027456e81df14c21adc01b8097261a14ac60092df0f5e20dc0808bfb09ba484c05e925100a2436c73b836304e5025e35b8643013a2b749368a610d6e0f1404b831f1fc9027690a87b30e8629844ef81db00e6277c6098bec80a716b41908052808b028c022800100e2011c532800b14c60f6c198815114ad0116022800b000230144f18c0300e2011c1ed833107d62f32022c0a3008a002c6008707015200da022c071008e028c005809d13c2075c0068b872b5e2b7c1ed814d06622f2c091853b008a1e9a04ec709014602742f280a90157271c038804707d6553c5bf40a980e2011cad783db060e0cc40a889d115a6075c0818767121e4db45e380af08b22f1204ec70900e2011c05183790d360274ad783db060e0cc40a886bb13a22b4c4258103014f1d4caa1409d814e02bca0880a7015e1c2426e800d138e02745c285ad00e60c9c42b40a781460de434d84d90e121aec4268829109620dc2d6860e814702a456a80a72b5e028a053c0a717b229644e988d3179d02a652c89d301522f3c05388d317b102a64e981d3014e2f640008bdb17ae1c34038804714b20f6c193833102061d9c5df936d17aa172c5e98459015d020e09a80ff0212036c06b80c50105029e4e9800100162f6c0538ad514b200f45e9825d17a1029e5e78bd713a60e2cad08bd0814700345c040a1801a2e0a04dc00d148501c610b807100ee011a038c0710142026c02383a10016020405185272772170404382b51b763794081821a81470a841df40a1a2ba026a038c04700e2003403a89c6813b271c0eb8a4280e300340128071170e011c2d785c1056901c600689c70136011c040836514860ccc03883231be1026e023809b013a16c400c802d03b20ca470e89d6813b026c02380190e22076c32d85b100ea020415a8a5d0652082204dc0190002300c385804713be01d4530832910a22fb2023c09d0032026c55580011672011c4d8806f24262cc4599809f86e6568204ec09b155656bc023409b80022ce44d8809b00321c740f0809d0a06142c2a480af09ba2ccc517825d166d027604d8019001600042e08155220e40c204dc9b103a601bc0008b390e1248548f78b32808f003458e403f813600fc0f280468137005c01f93490b1207942d5809b006212fc11b82230cfe19d422685bd0032109c037813b086e00b40ed8435087211c4144836b06b2227c1018a2e8137005c878403f801a026c00b84b926f210dc21a8439269207940128667027611c4016836b007e5684524409ba6f210dc21c8289258225fa04bcc03070a2f9204ac9e3070a2752048c2c31c0d021e00b808b1596005c045861b0482) (ReplayFast.packedGroup 6 0x1c12010c003066e0cd49a240038006008401f8053006a3fbc04684032806015201ac0170043000c120806d0291000ea5b80910006008400a828700a2030414780710c4a08dc28382628043000c00a82870122005cb1280050b6e16d411b804f02be57942dd897100f5000e01a8091000600841d2846b009d00860088236800716dc0108059000603acb3c403580020dac048803f008607ac536808f0092031c38481a3006a1d0c3f282811592471c9dd8a810806138402340438cb24c2402183a501e6013a021c5b70b6a52bc578910f0085013e01f804e8087005444e9679008601ec1444091800a0902047c08f063e1db2047ca87061229c2046cdf1026e014a042d1690089006600c88648007072400140838372000a03fc019222501ee148818680f3006472540778032167a039c29103e101c650e800280df22ac001406b85220612032c01908e9018e148964080c350640014059a4ca000a02bc0191e79015600c8f5680a700647aa405184a6000a026c2510005012e14e800280930064798404780323ce2022c0191d61010600c8f3a8077006479740398032373201bc0191e5900ce00c8e58805b00647994029849e000a013c0191e6900861008002803b006479b401b997e4d94995804d091a58b42ad80fb0801006600d8019010e008400e801103e618aa010c01100360064043957280374d2400cc019003600da00cc08b003200c400d8011004237dc11485248033007400c402380ee006200ec011003a090401f8023008a005c0208411004e0b1c51540278036410c16690388047004400e8241046e003410b810d004600a49358191068a00a401f801b002200b401380911be100b600d90770586414a013c03f0066005c013800d0b0207d43b787c3005a0b0c7e5843d086241cc836932109ce13a48c8906e805b00fc00d840b031e412a014c017007e003400d8011005a0b0c01488770ede1dcc3b887c30e6e206401c8e0d1b6a384c525803b08fa382c2168e0e807300fc00b841100363dbc347402d8b0e005c01f801b002201949bb8f6d1d5211aa014c01b1fba0b0c7f34027803659c2011c011003a090401f8017007200b42088022803b022c00e80310022009c11d4021803600c4858401d8116007401f801b2161007600e808b004100760458011003a16ac11d85ab004d0076089801d0b56004449690b727710076045801d0043006c0a5401d8116007402380490052103c01040498036015200ec08b0872007421c80110b5608ec00f8289009249dc102829d09ea0cf2024c011008e01241658dbb0022011c01e85ab0476103420a91ff1df90126008801b1bde004401e85ab0476006c206841523fe4152023c0110b5608ec08985ab010e009e7b78026808b00446f982cd1be100e601c801b002237c41688dbc8083006c7f782cd0586411201cc2c305963b32016c01b10aa03547f740298036004416c40278036004403d4021803600440318dc4803b4d24000805701d20eca00dc021003600fc0088041003610e400f801b0b1a12d4013801b004200b4151801d00523ea40234029804200a2016c021003600fc01c80508053006c01f802d005100e602983388043008421c801a8043008400d803f0022090400f858d096a009e01c849b08e1008600d803f0022090411d801d85160bac312858d004e0a8c9d986470d06239c00e860915f1006e00d80310091006e028801b008a0084008823704021deca86821502510086010803100420126045801b0022398c1698e9280734b0c017916c80430144024801b002200e41208017004218948d893951ea203040ad806b24310126028801b0022090400b8085046e167410b86250b0e24a4047804b261200849ca816900920464006846f02ae0b342f38ff68043004410a8023026e37c200dc02100361dea023c25f0031006e010808b00a20084045804707b600840c880870035011e0108011011608dc10080210232011c2378021042e003404380852a6a163c15b8156808f008408c8011004208dc0d08087010a18e40238355093a451ca9a8442808f163c1d94021808e00c401080112ae5014e1758028808f011c028c0110032186c2918488808f009c312801104823d442378217001a179c011ced105a23f9a00dc01b004e06d43128011048246c47a8867f2269008600b80470d1206c4011805100422b1401440218c4a004411d93a9072a0082011c04700a21a2400b802303620044562823e80470144013868926d20a0c00b801b002208ec19893b31552008c214872680a31a2400b80110131011e00b804580220904020c61b003100f6249802f0e8d00de8b382c305a23b2a016c01f035500a61b380198032002c2694019805a003400c8037008201140b5930d005200f40f484c706b601bc0ec91d10f661d0c3d787532b42024c27588e511c2020a01ec01900520dcc02281df008200dc006802d03d200f4023921302b624742f64047968e09745a140298052011600082db0082006403780452b422ac2022c06f003200b40ec91d10f661d0c3d78753012a010601b802d0032010498689bb008a00f466889bc808b000400c83851389010601680190002271470c899d00de07648e887b30eca01bc388831f020601e440789bf1376116403f89bc806f00b400c8001070e00dc4e284db00b6)) (q (ReplayFast.packedGroup 4 0xdc0078017001a001c01f80470092100c208802d007257ec11990e2801f0024001800d001e3dec01b400f810e08e401b8241043a006404286770d020174578803b00f24f3c22a40078006019c18f82fa8007000c00385c100ae05540ee805b142601d401c8003000e170402b888f02a9001e00080030a42003c00a828f0022001c04384392ae5004600a828f0a0e001a007c0070006022c1e1819d0481001e0038003002200c425f4007801e015c003803900ee10540898046800f01141328007007a4cc41a7801d00ca01042158439004e06b40194007801e08bc02b8049081e011c0448491000d00260048046801f00dc1208085002a1fcc578907c8013015c207841500fe0124af580388007000c002c023010200e2001c00300420014004803f046208d42da862b0026003c0e34013814a01f40958118801f00fc00f90a7001e4d948c0400f802604ac08a807300de003a004c0050042002406e88b08013000c01080050012006c6528013066a08ec035835d009a01a2004c005194a0084ab94005800600c40108005116200140048003066a08ec035835d0b4e012c27a4009804255ac01095730042000c19b801f045e2bc4887805f2c8600ac37e844701ee1a0c67d802f006a00a404180611d5a23ec463800909de1ad201ac063279e) (q (ReplayFast.packedGroup 1 0x102004c3db0009001e0058005800a001c018800900ae003c000854100822bfc001c003001a009404380450092120c5d884dd0b5a143a007c689000f) (ReplayFast.packedGroup 0 0x28003277200040039106800700240008017229e044c00380570006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29521 : (runProg 6 (evenMask 217) (s29521,get4 s29521 0) p29521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h88 h90 h100 h102 h104 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29521 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R (R Z7518 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z948,(R (R Z4876 u72 72) u103 103),Z948,Z948⟩,⟨(R Z1817 u103 103),(R Z5506 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2814 63),(R (R Z6803 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z4018 u72 72) u103 103),Z7663,(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1112,(R Z5006 u76 76),Z1112,Z1112⟩,⟨Z2151,(R Z5850 u120 120),Z2151,Z2151⟩,⟨(R u122 Z3109 122),(R (R Z6949 u24 24) u88 88),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u26 Z465 26),Z4308,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1390,(R Z5165 u103 103),Z1390,Z1390⟩,⟨(R Z2347 u111 111),(R Z6194 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3259 127),Z7143,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,(R (R Z4733 u72 72) u76 76),Z702,Z702⟩,⟨(R u26 Z1511 26),Z5315,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2548 49),Z6559,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R Z7261 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R (R Z7543 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z979,(R Z4910 u76 76),Z979,Z979⟩,⟨(R Z1894 u38 38),Z5652,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6830,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z244,(R Z4078 u76 76),Z7720,Z244⟩,⟨Z1174,(R Z5049 u76 76),Z1174,Z1174⟩,⟨Z2184,Z5983,Z2184,Z2184⟩,⟨(R u63 Z3140 63),Z6979,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨(R u26 Z1407 26),Z5196,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2381,Z6282,Z2381,Z2381⟩,⟨Z3318,(R Z7192 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z722,(R Z4753 u72 72),Z722,Z722⟩,⟨Z1540,Z5371,Z1540,Z1540⟩,⟨(R u113 Z2633 113),Z6667,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R (R Z7315 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7576,(R u1 Z45 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4936 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1969 102),(R Z5726 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6874,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨Z300,Z4142,Z7789,Z300⟩,⟨(R u26 Z1289 26),Z5075,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2238 u111 111),Z6042,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3202 u58 58),(R Z7050 u82 82),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z588,Z4530,Z588,Z588⟩,⟨(R (R Z1446 u76 76) u90 90),Z5247,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z6366 u24 24) u88 88),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3395,(R Z7215 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4781 u72 72) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5432,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6738,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3641,(R (R Z7407 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3895 u72 72),Z7634,(R u65 Z126 65)⟩,⟨Z1074,(R (R Z4963 u76 76) u120 120),Z1074,Z1074⟩,⟨Z2121,Z5752,Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z6907 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4221 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,Z5101,Z1356,Z1356⟩,⟨(R u112 Z2274 112),Z6131,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3234 63),Z7097,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4668,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,(R Z5287 u103 103),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6415,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,(R Z7235 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4811 u72 72),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R Z6761 u82 82),Z2755,Z2755⟩,⟨Z3683,(R (R Z7498 u24 24) u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R (R Z7525 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z952,(R Z4887 u72 72),Z952,Z952⟩,⟨(R u36 Z1826 36),Z5592,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u127 Z2850 127),Z6809,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4032 u72 72),Z7679,(R u1 Z201 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5029 u76 76) u103 103),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u122 Z2168 122),Z5862,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3113 122),(R (R Z6954 u24 24) u88 88),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z474,Z4326,Z474,Z474⟩,⟨(R u26 Z1395 26),Z5172,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2358,(R Z6211 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3266 63),Z7165,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R (R Z4738 u72 72) u76 76),Z708,Z708⟩,⟨Z1515,Z5340,Z1515,Z1515⟩,⟨(R u113 Z2570 113),Z6582,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,(R Z7267 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R (R Z7555 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z986,(R Z4919 u76 76),Z986,Z986⟩,⟨(R Z1923 u103 103),(R Z5660 u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2953 113),Z6843,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,(R Z4096 u76 76),Z7738,Z261⟩,⟨(R Z1180 u88 88),Z5057,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2211,Z5994,Z2211,Z2211⟩,⟨(R u127 Z3154 127),Z6999,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4470,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1411,Z5202,Z1411,Z1411⟩,⟨(R u112 Z2386 112),(R (R Z6294 u24 24) u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,(R Z7199 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4765 u72 72) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1547 u90 90),(R Z5395 u103 103),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2645,Z6691,Z2645,Z2645⟩,⟨Z3613,Z7339,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,Z7586,(R u65 Z66 65)⟩,⟨Z1046,(R (R Z4944 u76 76) u103 103),Z1046,Z1046⟩,⟨(R Z2002 u40 40),(R Z5731 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 (R Z3017 u90 90) 122),Z6879,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4162,Z7837,(R u15 Z309 15)⟩,⟨(R u26 Z1294 26),Z5081,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u36 Z2244 36),(R Z6102 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u122 Z3210 122),(R (R Z7068 u24 24) u88 88),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z618,(R Z4544 u120 120),Z618,Z618⟩,⟨Z1465,Z5253,Z1465,Z1465⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z6378 u24 24) u88 88),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3417,(R Z7219 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R Z4787 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),(R Z5440 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),Z6746,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3652,Z7423,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3973 u72 72) u76 76),Z7641,(R u65 Z130 65)⟩,⟨Z1082,(R Z4984 u76 76),Z1082,Z1082⟩,⟨Z2133,(R Z5823 u103 103),Z2133,Z2133⟩,⟨(R Z3092 u58 58),(R Z6912 u82 82),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,Z5125,Z1364,Z1364⟩,⟨Z2300,Z6150,Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z7107,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,(R Z4682 u120 120),Z669,Z669⟩,⟨Z1499,(R Z5295 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6454,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,(R Z7244 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4835 u72 72) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2777 u38 38),Z6775,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3699,(R (R Z7503 u24 24) u88 88),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R (R Z7529 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z966,(R Z4893 u72 72),Z966,Z966⟩,⟨(R u36 Z1833 36),(R Z5605 u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2881 u24 24),Z6815,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4044 u72 72),Z7688,(R u65 Z225 65)⟩,⟨Z1129,(R (R Z5035 u76 76) u103 103),Z1129,Z1129⟩,⟨(R u122 Z2174 122),Z5958,(R u122 Z2174 122),(R u122 Z2174 122)⟩,⟨Z3117,Z6961,Z3117,Z3117⟩⟩,⟨⟨Z492,(R Z4358 u120 120),Z492,Z492⟩,⟨Z1399,Z5177,Z1399,Z1399⟩,⟨(R (R Z2372 u38 38) u48 48),Z6234,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3273 63),(R Z7176 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R (R Z4744 u72 72) u76 76),Z714,Z714⟩,⟨(R u26 Z1519 26),Z5352,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2597 49),Z6595,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3563,(R Z7280 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R Z7561 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z1005,(R Z4924 u76 76),Z1005,Z1005⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5681 u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u122 Z2992 122),Z6848,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z281,(R (R Z4110 u76 76) u120 120),Z7760,Z281⟩,⟨(R u26 Z1241 26),(R Z5065 u103 103),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1425,Z5210,Z1425,Z1425⟩,⟨(R u112 Z2390 112),Z6339,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z734 15),(R Z4769 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1551 u90 90),Z5401,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u36 Z2666 36),(R Z6714 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3617,(R (R Z7398 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7594,Z88⟩,⟨Z1052,(R (R Z4949 u76 76) u120 120),Z1052,Z1052⟩,⟨Z2104,Z5736,Z2104,Z2104⟩,⟨(R u63 Z3037 63),Z6889,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4178 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1302 26),Z5087,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u36 Z2251 36),Z6110,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u122 Z3216 122),(R (R Z7085 u24 24) u88 88),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4626 u103 103),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,Z5261,Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3433,(R Z7225 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z759 15),(R Z4800 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1644,(R Z5446 u103 103),Z1644,Z1644⟩,⟨(R u113 Z2733 113),(R Z6752 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,Z7451,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z158,(R Z3980 u72 72),Z7647,Z158⟩,⟨Z1086,(R Z4990 u76 76),Z1086,Z1086⟩,⟨Z2137,(R (R Z5829 u103 103) u120 120),Z2137,Z2137⟩,⟨Z3096,(R (R Z6932 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z446 65),Z4266,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5136,Z1375,Z1375⟩,⟨Z2338,Z6158,Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z7124,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R Z4698 u120 120),Z689,Z689⟩,⟨Z1503,Z5301,Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6483,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,(R Z7251 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4842 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1756 102),(R Z5487 u103 103),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2788,(R (R Z6794 u24 24) u88 88),Z2788,Z2788⟩,⟨Z3716,(R (R Z7508 u24 24) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R (R Z7535 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z972,(R Z4904 u76 76),Z972,Z972⟩,⟨(R (R u36 Z1844 36) u40 40),Z5636,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6820,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4058 u76 76),Z7700,(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z5041 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u122 Z2178 122),Z5971,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u63 Z3127 63),Z6974,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4366,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1403,(R Z5191 u120 120),Z1403,Z1403⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6255,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7184 u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z718,(R (R Z4749 u72 72) u76 76),Z718,Z718⟩,⟨Z1530,(R Z5365 u103 103),Z1530,Z1530⟩,⟨(R u113 Z2622 113),Z6619,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3574,(R Z7290 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7568,(R u1 Z41 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4930 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5705 u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u122 Z3003 122),Z6853,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u102 Z291 102),Z4122,Z7783,(R u102 Z291 102)⟩,⟨(R Z1282 u90 90),(R Z5070 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2224,Z6019,Z2224,Z2224⟩,⟨Z3186,(R Z7043 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z581,(R Z4521 u103 103),Z581,Z581⟩,⟨(R (R Z1441 u76 76) u90 90),Z5221,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u102 Z2394 102),(R (R Z6358 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3380,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4776 u72 72) u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5409 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6731 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3632,(R (R Z7402 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,Z7625,(R u65 Z115 65)⟩,⟨Z1069,(R Z4954 u76 76),Z1069,Z1069⟩,⟨Z2110,Z5742,Z2110,Z2110⟩,⟨(R u127 Z3051 127),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4194,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z5094 u103 103),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2258,Z6119,Z2258,Z2258⟩,⟨(R u122 Z3222 122),(R (R Z7090 u24 24) u88 88),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4646 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z5266,Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6402,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,(R Z7230 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z764 15),(R Z4806 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1656 u88 88),Z5452,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2744 113),(R Z6756 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3668,(R (R Z7489 u24 24) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z3998 u72 72),Z7655,(R (R Z188 u72 72) u76 76)⟩,⟨Z1096,(R Z5000 u76 76),Z1096,Z1096⟩,⟨Z2143,(R Z5837 u103 103),Z2143,Z2143⟩,⟨(R u122 Z3101 122),Z6941,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4290,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5142,Z1382,Z1382⟩,⟨(R Z2342 u111 111),(R Z6170 u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3253 127),Z7133,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,Z4706,Z694,Z694⟩,⟨(R u26 Z1507 26),(R Z5310 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2542 49),Z6539,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,(R Z7255 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z922,(R Z4852 u72 72),Z922,Z922⟩,⟨Z1791,Z5493,Z1791,Z1791⟩,⟨(R u102 Z2798 102),(R (R Z6798 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3722,(R (R Z7513 u24 24) u88 88),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R (R Z7519 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z949,(R (R Z4877 u72 72) u103 103),Z949,Z949⟩,⟨(R u36 Z1820 36),(R Z5507 u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2815 63),(R (R Z6804 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4026 u72 72),Z7665,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1122,(R (R Z5009 u76 76) u120 120),Z1122,Z1122⟩,⟨Z2154,(R Z5851 u120 120),Z2154,Z2154⟩,⟨(R u122 Z3110 122),(R (R Z6950 u24 24) u88 88),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u26 Z471 26),Z4310,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1392,(R Z5166 u103 103),Z1392,Z1392⟩,⟨Z2348,(R Z6195 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3261 127),Z7159,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z703,(R (R Z4734 u72 72) u76 76),Z703,Z703⟩,⟨(R u26 Z1512 26),Z5316,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2551 49),Z6563,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,(R Z7262 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R (R Z7552 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z980,(R Z4914 u76 76),Z980,Z980⟩,⟨(R Z1896 u38 38),(R Z5655 u103 103),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6834,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z247,(R Z4080 u76 76),Z7727,Z247⟩,⟨(R Z1176 u88 88),(R (R Z5054 u76 76) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z5987,Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6980,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4450,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1408 26),Z5197,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u102 Z2383 102),Z6283,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3319,(R Z7193 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z723,(R Z4756 u72 72),Z723,Z723⟩,⟨Z1541,Z5372,Z1541,Z1541⟩,⟨(R u113 Z2634 113),Z6675,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,(R (R Z7317 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7578,(R u65 Z62 65)⟩,⟨Z1023,(R Z4937 u76 76),Z1023,Z1023⟩,⟨(R u102 Z1975 102),(R Z5727 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u122 (R Z3014 u90 90) 122),Z6875,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u15 Z302 15),Z4146,Z7791,(R u15 Z302 15)⟩,⟨(R u26 Z1290 26),Z5076,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2240 u111 111),(R (R Z6046 u24 24) u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3203 u58 58),(R Z7051 u82 82),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z589,Z4532,Z589,Z589⟩,⟨Z1447,(R Z5250 u103 103),Z1447,Z1447⟩,⟨(R u112 (R u104 Z2495 104) 112),(R (R Z6367 u24 24) u88 88),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3397,(R Z7216 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R Z4782 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5436,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6739,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3642,(R (R Z7408 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3899 u76 76),Z7635,(R u65 Z127 65)⟩,⟨Z1075,(R Z4964 u76 76),Z1075,Z1075⟩,⟨Z2128,(R Z5817 u103 103),Z2128,Z2128⟩,⟨(R u127 Z3063 127),(R Z6908 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4222 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨(R u112 Z2280 112),Z6135,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u63 Z3235 63),Z7098,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4670,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,(R (R Z5289 u103 103) u120 120),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6434,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3455,(R Z7236 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z811,(R Z4812 u72 72),Z811,Z811⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,(R (R Z6765 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3684,(R (R Z7499 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R (R Z7526 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z961,(R Z4888 u72 72),Z961,Z961⟩,⟨(R u36 Z1827 36),(R Z5600 u103 103),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6810,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4038 u72 72) u120 120),Z7680,(R u1 Z212 1)⟩,⟨(R Z1126 u88 88),(R (R Z5030 u76 76) u103 103),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u122 Z2170 122),(R Z5866 u120 120),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3114,(R (R Z6955 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨(R u26 Z475 26),(R Z4338 u103 103),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1396 26),Z5173,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2367,(R Z6215 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3268 63),Z7167,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,(R (R Z4739 u72 72) u76 76),Z709,Z709⟩,⟨Z1516,Z5341,Z1516,Z1516⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6587,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3538,(R Z7268 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R (R Z7557 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z990,(R Z4920 u76 76),Z990,Z990⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5661,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2955 113),Z6844,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4098 u76 76),Z7739,(R Z269 u38 38)⟩,⟨Z1181,Z5058,Z1181,Z1181⟩,⟨Z2212,Z5995,Z2212,Z2212⟩,⟨(R u127 Z3162 127),Z7007,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4482 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,Z5203,Z1412,Z1412⟩,⟨(R u112 Z2387 112),Z6298,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),(R Z4766 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1548 u90 90),Z5397,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2647,Z6695,Z2647,Z2647⟩,⟨Z3614,Z7340,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,Z7588,(R u65 Z68 65)⟩,⟨Z1048,(R Z4945 u76 76),Z1048,Z1048⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨Z3018,Z6881,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4166,Z7840,(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),Z5082,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2245,(R Z6103 u82 82),Z2245,Z2245⟩,⟨Z3212,(R (R Z7082 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z619 15),Z4548,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1469,(R Z5255 u120 120),Z1469,Z1469⟩,⟨(R u49 Z2509 49),(R (R Z6382 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z7221 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),(R Z4792 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,Z5441,Z1629,Z1629⟩,⟨(R u49 Z2719 49),(R Z6748 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3654,Z7424,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3974 u72 72) u76 76),Z7643,Z139⟩,⟨Z1083,(R Z4985 u76 76),Z1083,Z1083⟩,⟨Z2134,(R (R Z5825 u103 103) u120 120),Z2134,Z2134⟩,⟨(R Z3093 u58 58),(R Z6913 u82 82),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4250,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨Z2318,Z6151,Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z7114,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,(R Z4684 u120 120),Z671,Z671⟩,⟨Z1500,Z5296,Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6455,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3462,(R Z7245 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2778 u38 38),Z6776,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3701,(R (R Z7504 u24 24) u88 88),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R (R Z7531 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z967,(R (R Z4901 u72 72) u120 120),Z967,Z967⟩,⟨(R u36 Z1834 36),Z5606,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6816,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4046 u72 72),Z7692,(R u65 Z226 65)⟩,⟨Z1141,(R Z5036 u76 76),Z1141,Z1141⟩,⟨Z2175,Z5959,Z2175,Z2175⟩,⟨Z3122,Z6971,Z3122,Z3122⟩⟩,⟨⟨Z503,Z4361,Z503,Z503⟩,⟨Z1400,Z5181,Z1400,Z1400⟩,⟨(R Z2373 u38 38),Z6242,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3291 127),(R Z7177 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z715,(R (R Z4745 u72 72) u76 76),Z715,Z715⟩,⟨Z1520,(R Z5355 u103 103),Z1520,Z1520⟩,⟨(R u49 Z2608 49),Z6607,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3564,(R Z7284 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R (R Z7562 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1006,(R Z4925 u76 76),Z1006,Z1006⟩,⟨(R u102 Z1957 102),(R Z5690 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u122 Z2994 122),Z6850,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4112 u76 76) u120 120),Z7763,(R u102 Z282 102)⟩,⟨(R u26 Z1242 26),Z5066,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2218,Z6011,Z2218,Z2218⟩,⟨(R u127 Z3166 127),(R Z7040 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4502 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1427,(R Z5214 u103 103),Z1427,Z1427⟩,⟨(R u102 Z2391 102),(R (R Z6350 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3375,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z735 15),(R Z4771 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1552 u90 90),Z5402,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u36 Z2667 36),(R (R Z6717 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3618,(R (R Z7399 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,Z7595,(R u1 Z91 1)⟩,⟨Z1053,(R Z4950 u76 76),Z1053,Z1053⟩,⟨Z2105,Z5737,Z2105,Z2105⟩,⟨(R u127 Z3045 127),Z6891,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4182,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1305 26),Z5089,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2252,(R (R Z6114 u24 24) u88 88),Z2252,Z2252⟩,⟨Z3218,(R (R Z7086 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z634 15),(R Z4630 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,Z5262,Z1479,Z1479⟩,⟨(R u49 Z2517 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3434,(R Z7227 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z760 15),(R Z4801 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1645,Z5448,Z1645,Z1645⟩,⟨(R u113 Z2738 113),(R Z6753 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,Z7459,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3982 u72 72),Z7648,(R u36 Z159 36)⟩,⟨Z1093,(R Z4991 u76 76),Z1093,Z1093⟩,⟨Z2138,(R Z5830 u103 103),Z2138,Z2138⟩,⟨(R Z3097 u58 58),Z6935,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u65 Z447 65),Z4270,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5137,Z1376,Z1376⟩,⟨Z2339,Z6159,Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z7128,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,(R Z4700 u120 120),Z690,Z690⟩,⟨Z1504,Z5302,Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6499,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R Z7252 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4846 u72 72) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1762 u100 100),Z5488,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u102 Z2789 102),(R (R Z6795 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3718,(R (R Z7509 u24 24) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R (R Z7536 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z973,(R Z4905 u76 76),Z973,Z973⟩,⟨Z1871,(R Z5640 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2926 49),Z6824,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4062 u76 76),Z7701,(R u65 Z237 65)⟩,⟨Z1167,(R (R Z5044 u76 76) u120 120),Z1167,Z1167⟩,⟨(R u122 Z2179 122),(R (R Z5974 u24 24) u88 88),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3128 63),Z6976,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4422,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,Z5192,Z1404,Z1404⟩,⟨(R u112 Z2377 112),Z6262,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3297 127),(R Z7185 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z719,(R (R Z4750 u72 72) u76 76),Z719,Z719⟩,⟨Z1534,Z5366,Z1534,Z1534⟩,⟨(R u113 Z2623 113),Z6623,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,Z7296,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7570,(R u1 Z42 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4931 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5706 u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u122 Z3005 122),Z6854,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u102 Z292 102),Z4126,Z7784,(R u102 Z292 102)⟩,⟨(R Z1283 u90 90),Z5071,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,Z6023,Z2230,Z2230⟩,⟨(R Z3199 u58 58),(R Z7045 u82 82),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z585,(R Z4522 u103 103),Z585,Z585⟩,⟨(R Z1442 u90 90),Z5236,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6359 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),(R Z4777 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5415 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2695 u120 120),(R (R Z6734 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3635,(R (R Z7403 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,Z7627,(R u65 Z116 65)⟩,⟨Z1070,(R Z4955 u76 76),Z1070,Z1070⟩,⟨Z2112,(R Z5744 u120 120),Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R Z6904 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4202,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,Z5095,Z1341,Z1341⟩,⟨(R u36 Z2262 36),Z6122,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3227,(R (R Z7091 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z647 79),Z4650,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5267,Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6406,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3445,(R Z7232 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z766 15),(R Z4807 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),Z5453,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6758 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,(R (R Z7490 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4002 u72 72),Z7656,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1098 u24 24),(R Z5001 u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2145,(R Z5840 u120 120),Z2145,Z2145⟩,⟨Z3105,(R (R Z6946 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z455,Z4294,Z455,Z455⟩,⟨Z1383,(R Z5145 u120 120),Z1383,Z1383⟩,⟨(R Z2343 u111 111),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3254 127),Z7134,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,(R Z4722 u120 120),Z695,Z695⟩,⟨Z1508,(R Z5311 u120 120),Z1508,Z1508⟩,⟨(R u49 Z2544 49),Z6547,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3506,(R Z7257 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z935,(R (R Z4856 u72 72) u120 120),Z935,Z935⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5496 u120 120),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u102 Z2799 102),(R (R Z6800 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3733,(R (R Z7514 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,(R (R Z7520 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z950,(R (R Z4878 u72 72) u103 103),Z950,Z950⟩,⟨(R u36 Z1821 36),Z5508,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2826 63),Z6806,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,(R Z4028 u72 72),Z7674,Z194⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5010 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u122 Z2165 122),(R Z5860 u120 120),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z3111 122),(R (R Z6951 u24 24) u88 88),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨Z472,Z4318,Z472,Z472⟩,⟨Z1393,(R Z5167 u103 103),Z1393,Z1393⟩,⟨Z2354,(R Z6199 u82 82),Z2354,Z2354⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7160,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z704,(R (R Z4735 u72 72) u76 76),Z704,Z704⟩,⟨(R u26 Z1513 26),Z5321,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2568 113),Z6571,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3525,(R Z7263 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R (R Z7553 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z984,(R Z4915 u76 76),Z984,Z984⟩,⟨Z1897,Z5656,Z1897,Z1897⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6836,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z249,(R (R Z4090 u76 76) u103 103),Z7733,Z249⟩,⟨(R Z1177 u88 88),(R (R Z5055 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,Z5990,Z2191,Z2191⟩,⟨(R u127 Z3152 127),Z6990,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4458 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1409 26),(R Z5200 u103 103),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2384,Z6286,Z2384,Z2384⟩,⟨Z3320,(R Z7194 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R Z4757 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1542,(R Z5390 u103 103),Z1542,Z1542⟩,⟨(R u113 Z2635 113),Z6679,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3594,(R (R Z7318 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,Z7583,(R u65 Z63 65)⟩,⟨Z1025,(R Z4939 u76 76),Z1025,Z1025⟩,⟨(R Z1998 u40 40),(R (R Z5729 u103 103) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u122 (R Z3015 u90 90) 122),Z6876,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4158 u103 103),Z7792,(R u15 Z305 15)⟩,⟨(R u26 Z1291 26),Z5077,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2241 u111 111),(R (R Z6047 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u122 Z3208 122),(R (R Z7054 u24 24) u88 88),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z590,Z4534,Z590,Z590⟩,⟨Z1452,Z5251,Z1452,Z1452⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R Z6370 u24 24) u88 88),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3399,(R Z7217 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),(R Z4783 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨Z2700,Z6743,Z2700,Z2700⟩,⟨Z3644,(R (R Z7409 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3943 u103 103),Z7638,(R u65 Z128 65)⟩,⟨Z1076,(R Z4965 u76 76),Z1076,Z1076⟩,⟨Z2130,(R Z5818 u103 103),Z2130,Z2130⟩,⟨Z3068,(R Z6909 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),(R Z4223 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1361,Z5120,Z1361,Z1361⟩,⟨(R (R Z2292 u76 76) u100 100),Z6139,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3237 63),Z7102,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4674,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,(R Z5290 u103 103),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6438,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R Z7238 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4827 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5461 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2768,Z6767,Z2768,Z2768⟩,⟨Z3686,(R (R Z7501 u24 24) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R (R Z7527 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z964,(R (R Z4891 u72 72) u120 120),Z964,Z964⟩,⟨(R u36 Z1828 36),Z5601,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2870,Z6813,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4040 u72 72) u120 120),Z7682,(R u1 Z213 1)⟩,⟨(R Z1127 u82 82),(R (R Z5031 u76 76) u103 103),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2171,Z5868,Z2171,Z2171⟩,⟨Z3115,(R (R Z6956 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u26 Z478 26),Z4342,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1397 26),(R Z5175 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6219 u82 82),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3269 63),Z7170,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,(R (R Z4740 u72 72) u76 76),Z710,Z710⟩,⟨(R u26 Z1517 26),(R Z5344 u103 103),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6590,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3540,(R Z7269 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R (R Z7558 u24 24) u88 88),Z35⟩,⟨(R Z996 u24 24),(R Z4921 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5662,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2956 113),Z6845,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4100 u76 76),Z7755,(R Z270 u38 38)⟩,⟨Z1235,Z5061,Z1235,Z1235⟩,⟨Z2214,Z5999,Z2214,Z2214⟩,⟨(R u127 Z3163 127),Z7029,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4486,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1413,(R Z5205 u120 120),Z1413,Z1413⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6315,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3326,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z731 15),(R Z4767 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1549 u90 90),Z5398,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u36 Z2664 36),Z6703,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3615,Z7343,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,Z7592,(R u65 Z70 65)⟩,⟨Z1049,(R Z4946 u76 76),Z1049,Z1049⟩,⟨Z2084,Z5733,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R Z6884 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4168,Z7846,(R u79 Z340 79)⟩,⟨(R u26 Z1299 26),(R Z5085 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2246,Z6106,Z2246,Z2246⟩,⟨(R u122 Z3214 122),(R (R Z7083 u24 24) u88 88),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4550,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,Z5256,Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R (R Z6383 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R Z7223 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4796 u72 72) u120 120),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1630 u24 24),Z5442,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3656,Z7426,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3975 u72 72) u76 76),Z7644,Z141⟩,⟨Z1084,(R (R Z4988 u76 76) u120 120),Z1084,Z1084⟩,⟨Z2135,(R Z5826 u103 103),Z2135,Z2135⟩,⟨(R Z3094 u58 58),(R Z6914 u82 82),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z5131,Z1370,Z1370⟩,⟨Z2319,Z6154,Z2319,Z2319⟩,⟨(R u63 Z3244 63),Z7115,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z684,Z4688,Z684,Z684⟩,⟨(R u26 Z1501 26),Z5297,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2534 113),Z6458,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z7246 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4837 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,(R (R Z5485 u103 103) u120 120),Z1712,Z1712⟩,⟨(R Z2779 u38 38),(R (R Z6779 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3703,(R (R Z7506 u24 24) u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R (R Z7533 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z969,(R (R Z4902 u72 72) u120 120),Z969,Z969⟩,⟨(R u36 Z1838 36),Z5607,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6818,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4050 u76 76),Z7693,(R u65 Z227 65)⟩,⟨Z1142,(R (R Z5039 u76 76) u120 120),Z1142,Z1142⟩,⟨(R u122 Z2176 122),(R Z5963 u82 82),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3124,Z6972,Z3124,Z3124⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4362,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1401,Z5185,Z1401,Z1401⟩,⟨(R (R Z2374 u38 38) u48 48),Z6246,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7180 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z716,(R (R Z4746 u72 72) u76 76),Z716,Z716⟩,⟨Z1528,(R Z5360 u120 120),Z1528,Z1528⟩,⟨(R u49 Z2610 49),Z6611,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3566,(R Z7285 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R (R Z7564 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1016,(R Z4926 u76 76),Z1016,Z1016⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5699 u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u122 Z2997 122),Z6851,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4116 u76 76),Z7766,(R u102 Z283 102)⟩,⟨Z1273,Z5067,Z1273,Z1273⟩,⟨Z2219,Z6015,Z2219,Z2219⟩,⟨Z3175,(R Z7041 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z579,Z4506,Z579,Z579⟩,⟨Z1429,Z5215,Z1429,Z1429⟩,⟨(R u102 Z2392 102),(R (R Z6354 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3376,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z737 15),(R Z4772 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5405 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2682,Z6718,Z2682,Z2682⟩,⟨Z3619,(R (R Z7400 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z7600,(R u1 Z92 1)⟩,⟨Z1058,(R Z4951 u76 76),Z1058,Z1058⟩,⟨Z2108,(R Z5740 u120 120),Z2108,Z2108⟩,⟨(R u127 Z3049 127),(R Z6901 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4186,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R u26 Z1310 26) u58 58),Z5090,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R u36 Z2256 36),(R (R Z6115 u24 24) u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u122 Z3220 122),(R (R Z7087 u24 24) u88 88),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z643,(R (R Z4638 u103 103) u120 120),Z643,Z643⟩,⟨Z1480,Z5263,Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3436,(R Z7228 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z761 15),(R Z4802 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1654 u88 88),Z5449,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2739 113),(R Z6754 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,Z7466,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3986 u72 72),Z7649,(R u36 Z160 36)⟩,⟨Z1094,(R Z4995 u76 76),Z1094,Z1094⟩,⟨Z2140,(R Z5831 u103 103),Z2140,Z2140⟩,⟨(R u122 Z3099 122),Z6936,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4282 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,(R Z5140 u103 103),Z1377,Z1377⟩,⟨Z2340,Z6162,Z2340,Z2340⟩,⟨(R u127 Z3250 127),Z7131,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,Z4702,Z691,Z691⟩,⟨(R u26 Z1505 26),(R Z5304 u120 120),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2538 113),Z6515,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R Z7253 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z887,(R Z4848 u72 72),Z887,Z887⟩,⟨Z1765,(R Z5491 u120 120),Z1765,Z1765⟩,⟨(R u102 Z2796 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3719,(R (R Z7510 u24 24) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R (R Z7537 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z974,(R Z4906 u76 76),Z974,Z974⟩,⟨(R Z1892 u38 38),(R Z5650 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6826,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4070 u76 76),Z7702,(R u65 Z238 65)⟩,⟨Z1168,(R Z5045 u76 76),Z1168,Z1168⟩,⟨(R u122 Z2181 122),(R (R Z5975 u24 24) u88 88),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3137 63),Z6977,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4426,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1405 26),Z5193,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u112 Z2378 112),Z6271,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z720,(R Z4751 u72 72),Z720,Z720⟩,⟨Z1535,Z5367,Z1535,Z1535⟩,⟨(R u113 Z2624 113),Z6659,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3579,(R (R Z7308 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z7573,(R u1 Z43 1)⟩,⟨(R Z1020 u82 82),(R (R Z4934 u76 76) u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5707,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u122 Z3008 122),Z6860,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u102 Z293 102),Z4130,Z7787,(R u102 Z293 102)⟩,⟨(R Z1285 u90 90),Z5072,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2236 u111 111),Z6030,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3200 u58 58),(R Z7047 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z586,(R Z4523 u103 103),Z586,Z586⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5244 u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6362 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3393,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z743 79),(R Z4778 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5416 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6735,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3637,(R (R Z7405 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7630,(R u65 Z117 65)⟩,⟨Z1071,(R (R Z4958 u76 76) u103 103),Z1071,Z1071⟩,⟨Z2113,(R Z5750 u120 120),Z2113,Z2113⟩,⟨(R u127 Z3057 127),(R Z6905 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4206,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1343,(R Z5099 u120 120),Z1343,Z1343⟩,⟨(R u112 Z2269 112),Z6126,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u63 Z3232 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4652,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,(R Z5285 u103 103),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6410,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z7233 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z787 79),(R Z4808 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,(R Z6759 u82 82),Z2750,Z2750⟩,⟨Z3680,(R (R Z7491 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4006 u72 72),Z7657,(R (R Z190 u72 72) u100 100)⟩,⟨Z1110,(R (R Z5004 u76 76) u103 103),Z1110,Z1110⟩,⟨Z2147,Z5841,Z2147,Z2147⟩,⟨Z3106,(R (R Z6947 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z459,(R Z4302 u120 120),Z459,Z459⟩,⟨Z1388,Z5146,Z1388,Z1388⟩,⟨(R Z2344 u111 111),(R Z6182 u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3256 127),Z7140,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z696,(R Z4726 u120 120),Z696,Z696⟩,⟨Z1509,Z5312,Z1509,Z1509⟩,⟨(R u49 Z2545 49),Z6551,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3512,(R Z7259 u82 82),Z3512,Z3512⟩⟩,⟨⟨Z940,(R Z4857 u72 72),Z940,Z940⟩,⟨(R (R Z1813 u100 100) u103 103),Z5498,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2801 u120 120),(R (R Z6801 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3735,(R (R Z7516 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3746,(R (R Z7522 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z951,(R (R Z4886 u72 72) u120 120),Z951,Z951⟩,⟨(R u36 Z1822 36),Z5587,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2847 127),Z6808,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4030 u72 72),Z7676,(R u1 Z200 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5011 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2166,(R Z5861 u120 120),Z2166,Z2166⟩,⟨(R u122 Z3112 122),(R (R Z6953 u24 24) u88 88),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u26 Z473 26),Z4322,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1394,(R Z5170 u103 103),Z1394,Z1394⟩,⟨Z2355,(R Z6203 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3265 63),Z7163,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z705,(R (R Z4736 u72 72) u76 76),Z705,Z705⟩,⟨Z1514,Z5325,Z1514,Z1514⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6579,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3528,(R Z7266 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R (R Z7554 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z985,(R (R Z4918 u76 76) u120 120),Z985,Z985⟩,⟨(R u102 Z1906 102),Z5657,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),Z6839,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,(R (R Z4092 u76 76) u103 103),Z7736,Z258⟩,⟨(R Z1179 u88 88),(R Z5056 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2209,Z5991,Z2209,Z2209⟩,⟨(R u127 Z3153 127),Z6995,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4466,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),Z5201,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6287,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3321,(R Z7197 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z727 15),(R Z4761 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1546,(R (R Z5394 u103 103) u120 120),Z1546,Z1546⟩,⟨(R u113 Z2636 113),Z6683,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,Z7332,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,Z7585,(R u65 Z65 65)⟩,⟨Z1038,(R Z4941 u76 76),Z1038,Z1038⟩,⟨(R Z2001 u40 40),(R Z5730 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6878,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4160 u103 103),Z7794,(R u15 Z308 15)⟩,⟨(R u26 Z1293 26),(R Z5080 u103 103),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨(R u122 Z3209 122),Z7057,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z591,(R Z4542 u120 120),Z591,Z591⟩,⟨Z1464,Z5252,Z1464,Z1464⟩,⟨(R u112 (R u104 Z2498 104) 112),(R (R Z6371 u24 24) u88 88),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3412,(R Z7218 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),(R Z4784 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z5438,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),Z6745,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3645,Z7412,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3963 u120 120),Z7639,(R u65 Z129 65)⟩,⟨Z1081,(R Z4980 u76 76),Z1081,Z1081⟩,⟨Z2131,(R (R Z5820 u103 103) u120 120),Z2131,Z2131⟩,⟨Z3071,(R Z6911 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4230,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,Z5121,Z1363,Z1363⟩,⟨Z2295,Z6147,Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z7104,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4676,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,(R Z5291 u103 103),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6442,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R Z7239 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4831 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2776 u38 38),Z6768,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3697,(R (R Z7502 u24 24) u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R Z7528 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z965,(R Z4892 u72 72),Z965,Z965⟩,⟨(R u36 Z1832 36),Z5602,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2880 u40 40),Z6814,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4042 u72 72),Z7683,(R u65 Z221 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z5033 u76 76) u103 103) u120 120),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u122 Z2172 122),(R Z5872 u120 120),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3116,(R (R Z6957 u24 24) u88 88),Z3116,Z3116⟩⟩,⟨⟨Z481,Z4350,Z481,Z481⟩,⟨(R u26 Z1398 26),Z5176,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6223 u82 82),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3271 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z711,(R (R (R Z4743 u72 72) u76 76) u103 103),Z711,Z711⟩,⟨(R u26 Z1518 26),(R Z5349 u120 120),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2594,Z6591,Z2594,Z2594⟩,⟨Z3542,(R Z7279 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R (R Z7559 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1004,(R Z4922 u76 76),Z1004,Z1004⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5680 u103 103),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2958 113),Z6846,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4104 u76 76),Z7756,(R Z272 u38 38)⟩,⟨(R u26 Z1236 26),Z5062,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2215,Z6007,Z2215,Z2215⟩,⟨(R u127 Z3164 127),Z7034,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4490,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1414,Z5206,Z1414,Z1414⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6335,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3328,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),(R Z4768 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1550,(R Z5400 u120 120),Z1550,Z1550⟩,⟨Z2665,Z6713,Z2665,Z2665⟩,⟨Z3616,Z7350,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3878,Z7593,(R Z87 u82 82)⟩,⟨Z1051,(R Z4947 u76 76),Z1051,Z1051⟩,⟨Z2102,(R Z5735 u120 120),Z2102,Z2102⟩,⟨(R u63 Z3025 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4170,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1300 26),Z5086,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u36 Z2250 36),Z6107,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u122 Z3215 122),(R (R Z7084 u24 24) u88 88),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4622 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R Z5260 u103 103),Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,(R Z7224 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z758,(R Z4797 u72 72),Z758,Z758⟩,⟨(R Z1631 u24 24),Z5443,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6751 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3660,Z7442,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z146,(R Z3978 u72 72),Z7646,Z146⟩,⟨Z1085,(R Z4989 u76 76),Z1085,Z1085⟩,⟨Z2136,(R Z5827 u103 103),Z2136,Z2136⟩,⟨(R Z3095 u58 58),(R Z6915 u82 82),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z441 65),Z4262,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R Z5135 u120 120),Z1371,Z1371⟩,⟨Z2327,Z6155,Z2327,Z2327⟩,⟨(R u63 Z3247 63),Z7116,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,Z4690,Z688,Z688⟩,⟨Z1502,(R Z5300 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2535 113),Z6459,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z7248 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4838 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1737 u38 38),(R Z5486 u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2787 102),(R (R Z6793 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3706,(R (R Z7507 u24 24) u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R (R Z7534 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z970,(R Z4903 u72 72),Z970,Z970⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5635 u120 120),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6819,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4054 u76 76),Z7694,(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z5040 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2177,Z5967,Z2177,Z2177⟩,⟨(R u63 Z3126 63),Z6973,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4363,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1402,(R Z5190 u120 120),Z1402,Z1402⟩,⟨(R u112 Z2375 112),Z6250,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3294 127),(R Z7182 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z717,(R (R (R Z4748 u72 72) u76 76) u120 120),Z717,Z717⟩,⟨Z1529,Z5362,Z1529,Z1529⟩,⟨(R u113 Z2621 113),Z6615,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,(R Z7287 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,Z7567,(R u1 Z40 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4929 u76 76) u103 103),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5700,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u122 Z3002 122),Z6852,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z290,(R Z4118 u76 76),Z7773,Z290⟩,⟨Z1274,Z5068,Z1274,Z1274⟩,⟨Z2223,Z6018,Z2223,Z2223⟩,⟨Z3177,(R Z7042 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z580,Z4510,Z580,Z580⟩,⟨Z1438,Z5216,Z1438,Z1438⟩,⟨Z2393,(R (R Z6355 u24 24) u88 88),Z2393,Z2393⟩,⟨Z3378,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z739 15),(R Z4773 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5406,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2688,Z6729,Z2688,Z2688⟩,⟨Z3620,(R (R Z7401 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,Z7602,(R u1 Z104 1)⟩,⟨Z1064,(R Z4953 u76 76),Z1064,Z1064⟩,⟨Z2109,Z5741,Z2109,Z2109⟩,⟨(R u127 Z3050 127),(R Z6902 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4190,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5091,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u36 Z2257 36),Z6118,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u122 Z3221 122),(R (R Z7089 u24 24) u88 88),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4644 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,(R Z5265 u120 120),Z1481,Z1481⟩,⟨(R u49 Z2522 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3437,(R Z7229 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4805 u72 72) u103 103),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1655,(R Z5451 u120 120),Z1655,Z1655⟩,⟨(R u113 Z2743 113),(R Z6755 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,Z7481,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3990 u72 72),Z7650,(R u36 Z161 36)⟩,⟨Z1095,(R (R Z4999 u76 76) u120 120),Z1095,Z1095⟩,⟨Z2141,(R (R Z5836 u103 103) u120 120),Z2141,Z2141⟩,⟨(R u122 Z3100 122),Z6937,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4286,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z5141,Z1381,Z1381⟩,⟨Z2341,Z6163,Z2341,Z2341⟩,⟨(R u127 Z3252 127),Z7132,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,Z4704,Z692,Z692⟩,⟨(R u26 Z1506 26),Z5306,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2540 113),Z6535,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R Z7254 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z917,(R (R Z4851 u72 72) u103 103),Z917,Z917⟩,⟨(R u36 Z1770 36),Z5492,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2797,(R (R Z6797 u24 24) u88 88),Z2797,Z2797⟩,⟨Z3721,(R (R Z7512 u24 24) u88 88),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R (R Z7541 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z978,(R Z4908 u76 76),Z978,Z978⟩,⟨(R Z1893 u38 38),(R Z5651 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6829,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4074 u76 76),Z7709,(R u65 Z239 65)⟩,⟨Z1171,(R Z5046 u76 76),Z1171,Z1171⟩,⟨(R u122 Z2182 122),Z5979,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3139 63),Z6978,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4438 u103 103),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1406 26),Z5195,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2380,Z6275,Z2380,Z2380⟩,⟨Z3317,(R Z7191 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z721,(R Z4752 u72 72),Z721,Z721⟩,⟨Z1536,(R Z5370 u120 120),Z1536,Z1536⟩,⟨(R u113 Z2632 113),Z6663,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R (R Z7309 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7574,(R u1 Z44 1)⟩,⟨(R Z1021 u88 88),(R Z4935 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5725 u103 103),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u122 Z3012 122),Z6871,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R Z294 u72 72),Z4138,Z7788,(R Z294 u72 72)⟩,⟨(R Z1286 u90 90),Z5073,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2237 u111 111),Z6038,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3201,(R Z7049 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z587,(R Z4524 u103 103),Z587,Z587⟩,⟨(R (R Z1444 u76 76) u90 90),Z5245,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6363 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3394,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),(R Z4779 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5431,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2697 u100 100),Z6737,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3639,(R (R Z7406 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,Z7633,(R u65 Z118 65)⟩,⟨Z1072,(R Z4959 u76 76),Z1072,Z1072⟩,⟨Z2115,(R Z5751 u120 120),Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R Z6906 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4210,Z406,Z406⟩,⟨Z1355,Z5100,Z1355,Z1355⟩,⟨Z2271,Z6130,Z2271,Z2271⟩,⟨(R u63 Z3233 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4662 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,(R Z5286 u103 103),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6411,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R Z7234 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4810 u72 72) u120 120),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R Z6760 u82 82),Z2753,Z2753⟩,⟨Z3682,(R (R Z7496 u24 24) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4008 u72 72),Z7661,(R (R Z191 u76 76) u100 100)⟩,⟨Z1111,(R Z5005 u76 76),Z1111,Z1111⟩,⟨Z2149,Z5842,Z2149,Z2149⟩,⟨(R u122 Z3108 122),(R (R Z6948 u24 24) u88 88),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z463,Z4306,Z463,Z463⟩,⟨Z1389,Z5147,Z1389,Z1389⟩,⟨(R Z2345 u111 111),(R Z6186 u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3257 127),Z7142,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,Z4730,Z697,Z697⟩,⟨Z1510,Z5314,Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6555,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3514,(R Z7260 u82 82),Z3514,Z3514⟩⟩,⟨⟨Z941,(R Z4858 u72 72),Z941,Z941⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5500 u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2806,(R (R Z6802 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3739,(R (R Z7517 u24 24) u88 88),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29521 ok29521)
