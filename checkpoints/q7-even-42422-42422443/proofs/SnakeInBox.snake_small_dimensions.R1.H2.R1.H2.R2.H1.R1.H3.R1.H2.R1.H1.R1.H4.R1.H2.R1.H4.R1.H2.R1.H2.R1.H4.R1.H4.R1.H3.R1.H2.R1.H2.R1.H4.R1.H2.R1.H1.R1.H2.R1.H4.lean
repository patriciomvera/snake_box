import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s25705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043645186436697161744) (lf 57349) (lf 57349)) (node (lf 88859811120685952419553314) (lf 1004396185324437524) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929432590) (lf 747678908983590932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980598971)) (node (node (lf 9731907717) (lf 9298167903037351002136) (lf 9731907717) (lf 9731907717)) (node (lf 892989) (lf 1004423674591936554) (lf 892989) (lf 892989)) (node (lf 51133398278219) (lf 945846087204667428) (lf 51133398278219) (lf 51133398278219)) (lf 3162371)) (node (node (lf 14161207443) (lf 7084369475098456277038) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 122609640210514) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 8707709972986590625834) (lf 1990819) (lf 1990819)) (lf 3178833)) (node (node (lf 88521223348365) (lf 9298167932724164952142) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575929) (lf 738667308461096972) (lf 4362575929) (lf 4362575929)) (node (lf 8855513644349823500462) (lf 9002956971651933814852) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 864791194952532022))) (node (node (node (lf 1597575) (lf 8855446040869469945872) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 860278799299035172) (lf 2751782949) (lf 2751782949)) (node (lf 133605361377491) (lf 81369229623316) (lf 133605361377491) (lf 133605361377491)) (lf 141304224719085)) (node (node (lf 11476787339) (lf 8855274910680699322396) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 12818645048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605853) (lf 8707755005684329529380) (lf 68725718605853) (lf 68725718605853)) (lf 3391773)) (node (node (lf 3691192343) (lf 9150593962542034059310) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 630578721601978376) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547813) (lf 1098976173398753330) (lf 16443547813) (lf 16443547813)) (lf 3342691)) (node (node (lf 1319063) (lf 1004384089891045384) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 9002758782482003574796) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577896691) (lf 1080983768276009050))) (node (node (node (lf 9463472261) (lf 7084306412609045069848) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 105014367158308) (lf 57728185999369) (lf 57728185999369)) (node (lf 5570600981) (lf 8117477200926966628372) (lf 5570600981) (lf 5570600981)) (lf 2105583)) (node (node (lf 1171471) (lf 9150666010240467468316) (lf 1171471) (lf 1171471)) (node (lf 7583637521) (lf 1099000917242314812) (lf 7583637521) (lf 7583637521)) (node (lf 778327) (lf 91266444886054) (lf 778327) (lf 778327)) (lf 3162419)) (node (node (lf 3825410057) (lf 9298239977124063477814) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150620029082) (lf 6936741458422261956616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196226605860028456) (lf 129749620490296) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3539325)) (node (node (lf 6509830173) (lf 1004384090159480844) (lf 6509830173) (lf 6509830173)) (node (lf 1622152) (lf 1062926485121597452) (lf 1622152) (lf 1622152)) (lf 16980549861) (lf 6420169578360718196752))) (node (node (node (lf 13355786375) (lf 8855274908481676066840) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578863022218) (lf 1004418176765280294) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116066455) (lf 747687705076613156) (lf 135804116066455) (lf 135804116066455)) (lf 8658034801)) (node (node (lf 88520417976457) (lf 7896071247040891846696) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 1062958376529264710) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942183) (lf 9002956955159259398182) (lf 942183) (lf 942183)) (lf 3375425)) (node (node (lf 12550627475) (lf 9150566950839874437184) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 990866690986868744) (lf 12685107357) (lf 12685107357)) (node (lf 16175177963) (lf 891816087292264508) (lf 16175177963) (lf 16175177963)) (lf 1080943082922598416)) (node (node (lf 8265006124671490523280) (lf 105012756348940) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13624713357) (lf 1098955282677628940) (lf 13624713357) (lf 13624713357)) (lf 8121131113) (lf 6715398548333900709904)))) (node (node (node (node (lf 548869) (lf 9298023783451228373008) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 1004406080929234964) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092016033906830) (lf 6936741465019331723284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846250171)) (node (node (lf 10268844169) (lf 6420223628153316507676) (lf 10268844169) (lf 10268844169)) (node (lf 7315169293) (lf 1099000916034355242) (lf 7315169293) (lf 7315169293)) (node (lf 138003542139083) (lf 1098968476816965668) (lf 138003542139083) (lf 138003542139083)) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 8855274920576303972398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 122610311299164) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 9002893906963499352106) (lf 7315726437) (lf 7315726437)) (lf 3342673)) (node (node (lf 103914386137229) (lf 8855446079352376918102) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922748) (lf 7453223273088327909388) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584194641) (lf 1062970465587003472) (lf 7584194641) (lf 7584194641)) (lf 1080966176089964602))) (node (node (node (lf 1335443) (lf 9298239956233342550032) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 860290893927120932) (lf 2751782921) (lf 2751782921)) (node (lf 981902380672499858) (lf 1062930883168108564) (lf 981902380672499858) (lf 981902380672499858)) (lf 139104664527037)) (node (node (lf 7453250302387237781643) (lf 8265006121918684200988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 925743) (lf 882810542942093372) (lf 925743) (lf 925743)) (node (lf 8389369885) (lf 8117513238520078680100) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 12282175639) (lf 9298276001523035996206) (lf 12282175639) (lf 12282175639)) (node (lf 66524279021593) (lf 6936642379230459625480) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047274567) (lf 103359462211640) (lf 7047274567) (lf 7047274567)) (lf 3260777)) (node (node (lf 1269911) (lf 860290892048072712) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 7231889365801174908940) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16577880275) (lf 6198790635077291409424))) (node (node (node (lf 10000375941) (lf 9150341748868272947224) (lf 10000375941) (lf 10000375941)) (node (lf 92919873962120) (lf 1099000915631702052) (lf 92919873962120) (lf 92919873962120)) (node (lf 761877) (lf 1098959680724140052) (lf 761877) (lf 761877)) (lf 2056431)) (node (node (lf 11745239183) (lf 7600842277067709333544) (lf 11745239183) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 1004418178778546244) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827031) (lf 7453331373773036159014) (lf 1827031) (lf 1827031)) (lf 3326259)) (node (node (lf 87971199107220) (lf 9150449853951027707962) (lf 87971199107220) (lf 87971199107220)) (node (lf 4362575931) (lf 74773770469384) (lf 4362575931) (lf 4362575931)) (node (lf 16040960235) (lf 1098993765584617528) (lf 16040960235) (lf 16040960235)) (lf 3506559)) (node (node (lf 6509830161) (lf 1004393985764278284) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 7453331359479384997900) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986667575) (lf 8855139796094808195088))) (node (node (node (lf 13355901063) (lf 8855301930079440338968) (lf 13355901063) (lf 13355901063)) (node (lf 352269) (lf 1062954526560845862) (lf 352269) (lf 352269)) (node (lf 1108007568553853078) (lf 7231889378995314442276) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8657838145)) (node (node (lf 87970662170764) (lf 9150449844055423057960) (lf 87970662170764) (lf 87970662170764)) (node (lf 12013838485) (lf 1004423676739420234) (lf 12013838485) (lf 12013838485)) (node (lf 1925349) (lf 1098969576328986662) (lf 1925349) (lf 1925349)) (lf 3227973)) (node (node (lf 14698373275) (lf 9298167925027583557696) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 1062924286098735112) (lf 139101174472861) (lf 139101174472861)) (node (lf 16980517101) (lf 103361072988220) (lf 16980517101) (lf 16980517101)) (lf 1116999919636250640)) (node (node (lf 417827) (lf 1004423672578670604) (lf 417827) (lf 417827)) (node (lf 15906611397) (lf 1098955282677825548) (lf 15906611397) (lf 15906611397)) (lf 140754200477940) (lf 8855220860888101011472)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150512881256066826256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1004413777510744084) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 765693307493105684) (lf 62128917192721) (lf 62128917192721)) (lf 68727329235005)) (node (node (lf 1138699) (lf 7084333436405832597532) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 1004423675128807474) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029609626) (lf 846766895268331556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227913)) (node (node (lf 86321931657363) (lf 8855301942174068244526) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161174) (lf 129757338239080) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693637) (lf 1062942977796407338) (lf 7315693637) (lf 7315693637)) (lf 3473761)) (node (node (lf 6936696433977169445004) (lf 8855446081551400173658) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 738667311682322444) (lf 581699) (lf 581699)) (node (lf 16175186156) (lf 1098993765584797778) (lf 16175186156) (lf 16175186156)) (lf 1080969474624847936))) (node (node (node (lf 1409359877) (lf 7084252369413516525592) (lf 1409359877) (lf 1409359877)) (node (lf 3825541157) (lf 891817740586237988) (lf 3825541157) (lf 3825541157)) (node (lf 761939) (lf 8707709960891962720276) (lf 761939) (lf 761939)) (lf 9445872513900345131196)) (node (node (lf 86321394720907) (lf 8265069172313467502620) (lf 86321394720907) (lf 86321394720907)) (node (lf 532521) (lf 945860937725395004) (lf 532521) (lf 532521)) (node (lf 14832853149) (lf 8707854084876131860516) (lf 14832853149) (lf 14832853149)) (lf 3309861)) (node (node (lf 12282159239) (lf 7600923349557583544374) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 738665109437841416) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 1098981670956531768) (lf 16577781959) (lf 16577781959)) (lf 3285391)) (node (node (lf 1564823) (lf 909832137216704520) (lf 1564823) (lf 1564823)) (node (lf 15503909063) (lf 8707628891700623392780) (lf 15503909063) (lf 15503909063)) (lf 2007157) (lf 7084234350616960499728))) (node (node (node (lf 13221798021) (lf 8264925054926368129048) (lf 13221798021) (lf 13221798021)) (node (lf 3959808043) (lf 105014500982822) (lf 3959808043) (lf 3959808043)) (node (lf 7852499013) (lf 8707854076080038838292) (lf 7852499013) (lf 7852499013)) (lf 2023615)) (node (node (lf 13892968591) (lf 9150368779262130241576) (lf 13892968591) (lf 13892968591)) (node (lf 16308953267) (lf 1062957277017636932) (lf 16308953267) (lf 16308953267)) (node (lf 106390194929471084095471648) (lf 846767996390572070) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277113)) (node (node (lf 1269787) (lf 9298276008120105762874) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 8117414143935113560072) (lf 8389107771) (lf 8389107771)) (node (lf 16040943787) (lf 134148204068920) (lf 16040943787) (lf 16040943787)) (lf 756694357259911184)) (node (node (lf 12953329821) (lf 122604942196748) (lf 12953329821) (lf 12953329821)) (node (lf 13893197963) (lf 846753702739410956) (lf 13893197963) (lf 13893197963)) (lf 16712130743) (lf 6862945479326081286160))) (node (node (node (lf 9740061028098481635332) (lf 8265105198911463276568) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315218469) (lf 1004406082405629994) (lf 7315218469) (lf 7315218469)) (node (lf 8120967255) (lf 765702103586127908) (lf 8120967255) (lf 8120967255)) (lf 17249050817)) (node (node (lf 3422724115) (lf 8265105207707556298792) (lf 3422724115) (lf 3422724115)) (node (lf 16443220133) (lf 1099000918181838922) (lf 16443220133) (lf 16443220133)) (node (lf 1925351) (lf 990885382684344362) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 85837127537679366701088780) (lf 8043744299713359953998) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 6936642381429482881036) (lf 516155) (lf 516155)) (node (lf 7584211023) (lf 990895279094595644) (lf 7584211023) (lf 7584211023)) (lf 864780749122306076)) (node (node (lf 1466531) (lf 1062972117002059788) (lf 1466531) (lf 1466531)) (node (lf 129757137682628) (lf 6936714443421567451156) (lf 129757137682628) (lf 129757137682628)) (lf 17181909236) (lf 8264961079325340647440)))) (node (node (node (node (lf 1335429) (lf 8265123208911926280208) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 105013293416468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107619411) (lf 846758097833099284) (lf 6107619411) (lf 6107619411)) (lf 114852675792889672121417788)) (node (node (lf 9597722763) (lf 7084369465202851627036) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 122608700391480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057755) (lf 8707709969688055742500) (lf 68725987057755) (lf 68725987057755)) (lf 3244301)) (node (node (lf 10537345173) (lf 8855364992568851546158) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 6051162634893771505672) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443613413) (lf 8117414167024857743410) (lf 16443613413) (lf 16443613413)) (lf 3162467)) (node (node (lf 8117414155484147122316) (lf 9298240000213807661152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 6936723446222775697420) (lf 1630403) (lf 1630403)) (lf 1990771) (lf 1008919577168183374))) (node (node (node (lf 4630618117) (lf 9150287705672744402968) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 945860936114782244) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241804357) (lf 882786897804951572) (lf 6241804357) (lf 6241804357)) (lf 9445872510601273245884)) (node (node (lf 9731940485) (lf 9298140883638609985564) (lf 9731940485) (lf 9731940485)) (node (lf 925761) (lf 122608163815484) (lf 925761) (lf 925761)) (node (lf 16980353181) (lf 6936741474914936373286) (lf 16980353181) (lf 16980353181)) (lf 3227943)) (node (node (lf 1253401) (lf 9298023804341949300790) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 6936723444023752441864) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282196226605860044900) (lf 1062957271447273528) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3219847)) (node (node (lf 8191210140627507527822) (lf 105012488110088) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1622212) (lf 882782497342423052) (lf 1622212) (lf 1622212)) (lf 16980549875) (lf 8855121781696298680336))) (node (node (node (lf 4765048839) (lf 7084369463003828371480) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 1004411579695415334) (lf 129205167022219) (lf 129205167022219)) (node (lf 1761367) (lf 747687701855387684) (lf 1761367) (lf 1761367)) (lf 2105473)) (node (node (lf 5435957261) (lf 9150404808059149271080) (lf 5435957261) (lf 5435957261)) (node (lf 102816619585683) (lf 122608834707526) (lf 102816619585683) (lf 102816619585683)) (node (lf 140752589668512) (lf 9002893904764476096550) (lf 140752589668512) (lf 140752589668512)) (lf 3391803)) (node (node (lf 10537361555) (lf 8265105220901695832128) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 882780299124572168) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941613) (lf 882808886426894396) (lf 1941613) (lf 1941613)) (lf 878307490117713936)) (node (node (lf 15100813465) (lf 891817738975625228) (lf 15100813465) (lf 15100813465)) (node (lf 129206509461643) (lf 8707745985290935238668) (lf 129206509461643) (lf 129206509461643)) (lf 16577781943) (lf 8264898028930557345808))) (node (node (node (lf 9731907719) (lf 9150566928849641881624) (lf 9731907719) (lf 9731907719)) (node (lf 499749) (lf 1004411579963850794) (lf 499749) (lf 499749)) (node (lf 794649) (lf 846766893926121508) (lf 794649) (lf 794649)) (lf 17248952545)) (node (node (lf 10403094675) (lf 8855446054063609479208) (lf 10403094675) (lf 10403094675)) (node (lf 134153036513444) (lf 129755190755408) (lf 134153036513444) (lf 134153036513444)) (node (lf 1990891) (lf 846770193803214890) (lf 1990891) (lf 1990891)) (lf 3195211)) (node (node (lf 86322065875085) (lf 8265123242996786741326) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 9002677717688710758412) (lf 1564859) (lf 1564859)) (node (lf 16175194287) (lf 1098981670956892220) (lf 16175194287) (lf 16175194287)) (lf 878307491728326696)) (node (node (lf 15369314469) (lf 1004392886789505044) (lf 15369314469) (lf 15369314469)) (node (lf 129757137633420) (lf 738671709728833556) (lf 129757137633420) (lf 129757137633420)) (lf 8255135803) (lf 8264979093723850162192))))) (node (node (node (node (node (lf 90117) (lf 8265006115321614434320) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1004400583371014164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 8707610881700160389140) (lf 113813078204559) (lf 113813078204559)) (lf 16846315739)) (node (node (lf 10268778629) (lf 9150666008041444212760) (lf 10268778629) (lf 10268778629)) (node (lf 892941) (lf 105014769811498) (lf 892941) (lf 892941)) (node (lf 67626206978123) (lf 990882084149461028) (lf 67626206978123) (lf 67626206978123)) (lf 3187075)) (node (node (lf 12013756563) (lf 8264961095818015064110) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 1062972121699680338) (lf 31339772796967) (lf 31339772796967)) (node (lf 1597603) (lf 9002857878166480322602) (lf 1597603) (lf 1597603)) (lf 3211601)) (node (node (lf 103914654638229) (lf 9150666037728258162766) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 6936714439023520940044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 9003002007648207601732) (lf 1974385) (lf 1974385)) (lf 1080963977066709046))) (node (node (node (lf 1204363) (lf 9150593946049359642640) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1004393987374891044) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953375891) (lf 945837291111645204) (lf 120410953375891) (lf 120410953375891)) (lf 141304224653501)) (node (node (lf 13624270987) (lf 9150422815860589019164) (lf 13624270987) (lf 13624270987)) (node (lf 385065) (lf 129755190755384) (lf 385065) (lf 385065)) (node (lf 8389402717) (lf 8707773020082839044132) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 5838921751) (lf 9298167915131978907694) (lf 5838921751) (lf 5838921751)) (node (lf 35737953443865) (lf 8707493781512778776584) (lf 35737953443865) (lf 35737953443865)) (node (lf 15369543845) (lf 882808885621522488) (lf 15369543845) (lf 15369543845)) (lf 3178857)) (node (node (lf 1319055) (lf 860277697908342792) (lf 1319055) (lf 1319055)) (node (lf 1876165) (lf 6567806579146423091212) (lf 1876165) (lf 1876165)) (lf 16846332147) (lf 1080987066810892384))) (node (node (node (lf 10000343173) (lf 7895963151853741735960) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 1062954526426628132) (lf 92919941079177) (lf 92919941079177)) (node (lf 7852417045) (lf 990873288056635412) (lf 7852417045) (lf 7852417045)) (lf 2105567)) (node (node (lf 5301739535) (lf 9298239962830412316700) (lf 5301739535) (lf 5301739535)) (node (lf 7583834129) (lf 891820491177246788) (lf 7583834129) (lf 7583834129)) (node (lf 778319) (lf 1062940778772758566) (lf 778319) (lf 778319)) (lf 3195187)) (node (node (lf 84122774184073) (lf 7600923351756606799930) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 8707628889501600137224) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925227) (lf 134148203872312) (lf 1925227) (lf 1925227)) (lf 3359103)) (node (node (lf 2214797329) (lf 860277698176778252) (lf 2214797329) (lf 2214797329)) (node (lf 1605768) (lf 1098955282677432332) (lf 1605768) (lf 1605768)) (lf 1135043461982863588) (lf 7084252365015470014480))) (node (node (node (lf 11208351879) (lf 9150422813661565763608) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 1004423674323501094) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951430) (lf 8707610890496253411364) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658034785)) (node (node (lf 720655664502898824) (lf 8043645199630836695080) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685041829) (lf 1062972120894373958) (lf 12685041829) (lf 12685041829)) (node (lf 942187) (lf 8707854085975643488294) (lf 942187) (lf 942187)) (lf 3506497)) (node (node (lf 14698111123) (lf 9298140903429819285568) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 74773770665992) (lf 16980091067) (lf 16980091067)) (node (lf 16980484331) (lf 8707755018878469062716) (lf 16980484331) (lf 16980484331)) (lf 1080953530431176720)) (node (node (lf 303139) (lf 122604942393356) (lf 303139) (lf 303139)) (node (lf 15906611403) (lf 990868890815528972) (lf 15906611403) (lf 15906611403)) (lf 66528306077753) (lf 7084333429808762830864)))) (node (node (node (node (lf 90119) (lf 7896134284241535614992) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 882810540257738772) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192783) (lf 7231889370199221420052) (lf 62128917192783) (lf 62128917192783)) (lf 16846119099)) (node (node (lf 11342585993) (lf 7084306414808068325404) (lf 11342585993) (lf 11342585993)) (node (lf 7315365901) (lf 882810542271004722) (lf 7315365901) (lf 7315365901)) (node (lf 9224371956933029675210) (lf 7231970443788607258660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3350935)) (node (node (lf 1220629) (lf 9150422825756193669166) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1062972122370768988) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852597349) (lf 1062942977796210730) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 121506572181645) (lf 9150593984532266614870) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 738667310071709708) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584161873) (lf 1098999263142838352) (lf 7584161873) (lf 7584161873)) (lf 981890282822516800))) (node (node (node (lf 7158066364012550996100) (lf 9298275985030361579536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1004406082002976804) (lf 7046766631) (lf 7046766631)) (node (lf 1089988771729391762) (lf 1098959680723943444) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 139104664395965)) (node (node (lf 1155085) (lf 8855301932278463594524) (lf 1155085) (lf 1155085)) (node (lf 4362461201) (lf 1004410481660166204) (lf 4362461201) (lf 4362461201)) (node (lf 15101305051) (lf 945846088681275428) (lf 15101305051) (lf 15101305051)) (lf 3178789)) (node (node (lf 14429659287) (lf 7084387493895012302902) (lf 14429659287) (lf 14429659287)) (node (lf 11511056563710617518104) (lf 8117233999950018412552) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7047274535) (lf 990895278289027128) (lf 7047274535) (lf 7047274535)) (lf 3309929)) (node (node (lf 1269903) (lf 882810539452432392) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 7305676342096147333132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846315731) (lf 6420151563962208682000))) (node (node (node (lf 11074117765) (lf 6862972505321892069400) (lf 11074117765) (lf 11074117765)) (node (lf 11342758024) (lf 860280998456541222) (lf 11342758024) (lf 11342758024)) (node (lf 958533) (lf 8117513229723985657876) (lf 958533) (lf 958533)) (lf 2056415)) (node (node (lf 13892722831) (lf 7895990182247599030312) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 1004423676336767044) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827023) (lf 846767994779959334) (lf 1827023) (lf 1827023)) (lf 3359031)) (node (node (lf 84122707067016) (lf 9298023806540972556346) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738222026781) (lf 1062924286098341896) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846266603) (lf 1062970465587003448) (lf 16846266603) (lf 16846266603)) (lf 3539327)) (node (node (lf 6510092321) (lf 860280996711710732) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 846753701128798220) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130803) (lf 9150287701274697891856))) (node (node (node (lf 13356032135) (lf 9150449835259330035736) (lf 13356032135) (lf 13356032135)) (node (lf 892971) (lf 1062972118746890278) (lf 892971) (lf 892971)) (node (lf 794711) (lf 765702101975515172) (lf 794711) (lf 794711)) (lf 17249050873)) (node (node (lf 87970662170760) (lf 9298023796645367906344) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443138213) (lf 111063493050442) (lf 16443138213) (lf 16443138213)) (node (lf 1990885) (lf 846770192461004842) (lf 1990885) (lf 1990885)) (lf 3293509)) (node (node (lf 1286173) (lf 9150666030031676768320) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 6051198665889813790732) (lf 16980091037) (lf 16980091037)) (node (lf 16980484325) (lf 1062952873400860732) (lf 16980484325) (lf 16980484325)) (lf 1080953530968047640)) (node (node (lf 1351843) (lf 105012756545548) (lf 1351843) (lf 1351843)) (node (lf 14832672909) (lf 9003074034455920082956) (lf 14832672909) (lf 14832672909)) (lf 140754200477940) (lf 9150368766067990708240)))) (node (node (node (node (lf 1106053) (lf 8265105194513416765456) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 122605479264276) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890756686) (lf 8707628896098669903892) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 68726792364093)) (node (node (lf 2885787659) (lf 8264925057125391384604) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 105015306682418) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956382669815962) (lf 7748479277853414228004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260681)) (node (node (lf 10268876947) (lf 9150449847353957941294) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220062870) (lf 134153237332072) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315693605) (lf 1098971775352242218) (lf 7315693605) (lf 7315693605)) (lf 3490145)) (node (node (lf 8117288054694580748428) (lf 9298167939321234718810) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 8707601870102859120652) (lf 614467) (lf 614467)) (node (lf 140753663541484) (lf 1098999263142936668) (lf 140753663541484) (lf 140753663541484)) (lf 1080971125838446656))) (node (node (node (lf 2483101701) (lf 8043483061248158040088) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 1004411579561197604) (lf 2751766537) (lf 2751766537)) (node (lf 680005) (lf 9002857866071852417044) (lf 680005) (lf 680005)) (lf 9445872513900345000124)) (node (node (lf 9731940491) (lf 8855364982673246896156) (lf 9731940491) (lf 9731940491)) (node (lf 335889) (lf 1004418178241675324) (lf 335889) (lf 335889)) (node (lf 139103053766813) (lf 1062939679261524004) (lf 139103053766813) (lf 139103053766813)) (lf 3326245)) (node (node (lf 14429642887) (lf 8265006136212335362102) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 6936714436824497684488) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 107757508788280) (lf 16577781927) (lf 16577781927)) (lf 3482023)) (node (node (lf 1826967) (lf 105012487913480) (lf 1826967) (lf 1826967)) (node (lf 15503777927) (lf 9002776796880513089548) (lf 15503777927) (lf 15503777927)) (lf 8389599349) (lf 7600743184681767469072))) (node (node (node (lf 1105927) (lf 8855220865286147522584) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 122606687027238) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241689621) (lf 1062930883168501780) (lf 6241689621) (lf 6241689621)) (lf 1958111)) (node (node (lf 1187857) (lf 9297942731852075089960) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1098986074036666436) (lf 12550824083) (lf 12550824083)) (node (lf 140752589668572) (lf 8707709970787567370278) (lf 140752589668572) (lf 140752589668572)) (lf 3309881)) (node (node (lf 3959660571) (lf 8855365002464456196160) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 846751503716155400) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250155) (lf 1099008059235991608) (lf 16846250155) (lf 16846250155)) (lf 878301992559493136)) (node (node (lf 15100813469) (lf 1004406080392364044) (lf 15100813469) (lf 15100813469)) (node (lf 15772377291) (lf 8707709956493916209164) (lf 15772377291) (lf 15772377291)) (lf 16577880279) (lf 7084306408210998558736))) (node (node (node (lf 9740061028098951421958) (lf 8855401009271242670104) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 4093992973) (lf 882810541734133802) (lf 4093992973) (lf 4093992973)) (node (lf 6510272537) (lf 8707628904894762926116) (lf 6510272537) (lf 6510272537)) (lf 17249018097)) (node (node (lf 5570207763) (lf 8855401018067335692328) (lf 5570207763) (lf 5570207763)) (node (lf 16443220117) (lf 122609640030288) (lf 16443220117) (lf 16443220117)) (node (lf 1990887) (lf 93465468141610) (lf 1990887) (lf 1990887)) (lf 3227975)) (node (node (lf 85837127663781805736280084) (lf 8265105228598277226574) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 8117234002149041668108) (lf 516151) (lf 516151)) (node (lf 16175194347) (lf 8707854098070271393852) (lf 16175194347) (lf 16175194347)) (lf 1080953531236483100)) (node (node (lf 1351717) (lf 1098983321835044876) (lf 1351717) (lf 1351717)) (node (lf 120959836651660) (lf 7231862348601457147924) (lf 120959836651660) (lf 120959836651660)) (lf 2056315) (lf 8855256889685120040976)))) (node (node (node (node (lf 1597573) (lf 8855419019271705673744) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 122605479460884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7718232147) (lf 882786895388934164) (lf 7718232147) (lf 7718232147)) (lf 114852675792886373586534460)) (node (node (lf 10403029131) (lf 8855256896282189807644) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 122608834625592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555816989) (lf 9002857874867945439268) (lf 53332555816989) (lf 53332555816989)) (lf 3326221)) (node (node (lf 10268876933) (lf 9150512897748741242926) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 6272523563778688778248) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676933) (lf 8707709977384637136946) (lf 15906676933) (lf 15906676933)) (lf 3195235)) (node (node (lf 8117414157133615890572) (lf 9298276037806919712880) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 747674509326467084) (lf 1663171) (lf 1663171)) (lf 7852679251) (lf 1080977167783411747))) (node (node (node (lf 2483200005) (lf 9297861658262689251352) (lf 2483200005) (lf 2483200005)) (node (lf 3825541129) (lf 1004418176631062564) (lf 3825541129) (lf 3825541129)) (node (lf 7852499027) (lf 8707745989688981749780) (lf 7852499027) (lf 7852499027)) (lf 115457138689183988937637950)) (node (node (lf 10537279629) (lf 8855446047466539712540) (lf 10537279629) (lf 10537279629)) (node (lf 925713) (lf 1062954528037240892) (lf 925713) (lf 925713)) (node (lf 1135030266232520860) (lf 8707628905994274553894) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326247)) (node (node (lf 31337759285257) (lf 8855364996966898057270) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393259) (lf 747672311913824264) (lf 138001394393259) (lf 138001394393259)) (node (lf 13282160193960349040680) (lf 1098986069003108408) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375485)) (node (node (lf 1318945) (lf 1062954524547579912) (lf 1318945) (lf 1318945)) (node (lf 13289160840) (lf 76971183112204) (lf 13289160840) (lf 13289160840)) (lf 139104933028069) (lf 9150269686876188377104))) (node (node (node (lf 9597689991) (lf 8855256894083166552088) (lf 9597689991) (lf 9597689991)) (node (lf 837765199679471754) (lf 1004413778718703654) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5839151175) (lf 6936723459416915230756) (lf 5839151175) (lf 5839151175)) (lf 8658067577)) (node (node (lf 5435957257) (lf 7084387486198430908456) (lf 5435957257) (lf 5435957257)) (node (lf 133603213631667) (lf 1004418178912763974) (lf 133603213631667) (lf 133603213631667)) (node (lf 843877) (lf 91266445082662) (lf 843877) (lf 843877)) (lf 3506491)) (node (node (lf 10537361547) (lf 8855401031261475225664) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 8707745983091911983112) (lf 8389107741) (lf 8389107741)) (node (lf 8389533805) (lf 882808888037507132) (lf 8389533805) (lf 8389533805)) (lf 927831143100301328)) (node (node (lf 12953329809) (lf 1004411577950584844) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 990868890010124300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577650871) (lf 8855193839290336739344))) (node (node (node (lf 11342520455) (lf 9298140881439586730008) (lf 11342520455) (lf 11342520455)) (node (lf 303117) (lf 909832139498405930) (lf 303117) (lf 303117)) (node (lf 991257) (lf 882795691481956388) (lf 991257) (lf 991257)) (lf 17248952513)) (node (node (lf 12013707411) (lf 9150593959243499175976) (lf 12013707411) (lf 12013707411)) (node (lf 134153036513428) (lf 134155384815696) (lf 134153036513428) (lf 134153036513428)) (node (lf 1925315) (lf 7748479281151949111338) (lf 1925315) (lf 1925315)) (lf 3244363)) (node (node (lf 103914386186389) (lf 9298140911126400680014) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 6125057699778824273932) (lf 1564855) (lf 1564855)) (node (lf 16040943791) (lf 9003074060844199149628) (lf 16040943791) (lf 16040943791)) (lf 1080956280485314600)) (node (node (lf 15369281669) (lf 860278798225293332) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 8707601874500905631764) (lf 1695823) (lf 1695823)) (lf 16980599027) (lf 8855274904083629555728))))) (node (node (node (node (node (lf 155653) (lf 8855301925681393827856) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 122605479067668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998050958) (lf 9002758786880050085908) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846315707)) (node (node (lf 11342520453) (lf 9298239960631389061144) (lf 11342520453) (lf 11342520453)) (node (lf 4093943821) (lf 1062954526829281322) (lf 4093943821) (lf 4093943821)) (node (lf 51133398212635) (lf 90166933258276) (lf 51133398212635) (lf 51133398212635)) (lf 3219847)) (node (node (lf 14161240211) (lf 9150404811357684154414) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 1098993770618060882) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929278100447367282850) (lf 882798992432857130) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244369)) (node (node (lf 121506840682645) (lf 8265123247394833252438) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197728417) (lf 7231862344203410636812) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129722695761) (lf 1062957271447568452) (lf 62129722695761) (lf 62129722695761)) (lf 1080971125167358006))) (node (node (node (lf 1335435) (lf 9298167898639304491024) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 860280998322323492) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605092909203) (lf 990873288056438804) (lf 133605092909203) (lf 133605092909203)) (lf 141304224522429)) (node (node (lf 11476885643) (lf 7600923335263932383260) (lf 11476885643) (lf 11476885643)) (node (lf 532527) (lf 129757338239032) (lf 532527) (lf 532527)) (node (lf 6510321693) (lf 90166933454884) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 10268893331) (lf 9150666020136072118318) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023593) (lf 9002641686692668473352) (lf 66524816023593) (lf 66524816023593)) (node (lf 1099008066820014244) (lf 891816085010481208) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211625)) (node (node (lf 1564833) (lf 1004393985495842824) (lf 1564833) (lf 1564833)) (node (lf 1613957) (lf 765688906225369100) (lf 1613957) (lf 1613957)) (lf 16443662547) (lf 1117024662070427760))) (node (node (node (lf 11074084997) (lf 8264898033328603856920) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 1062972118612672548) (lf 92919873962120) (lf 92919873962120)) (node (lf 761925) (lf 81370840432660) (lf 761925) (lf 761925)) (lf 2105535)) (node (node (lf 9731956875) (lf 9298275991627431346204) (lf 9731956875) (lf 9731956875)) (node (lf 11216124835161132302352) (lf 1004411581708681284) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1843423) (lf 1098969576328593446) (lf 1843423) (lf 1843423)) (lf 3277107)) (node (node (lf 88520954912905) (lf 8265006138411358617658) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 846751500763332616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 990907372917112888) (lf 7315742795) (lf 7315742795)) (lf 3383707)) (node (node (lf 4362346521) (lf 1004392886252634124) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 7231970430594467725324) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 8043483056850111528976))) (node (node (node (lf 13355835527) (lf 7600923333064909127704) (lf 13355835527) (lf 13355835527)) (node (lf 352293) (lf 105014501376038) (lf 352293) (lf 352293)) (node (lf 999917328870719638) (lf 765702100364902436) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658034753)) (node (node (lf 720655664502898824) (lf 8265006128515753967656) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685041813) (lf 1099000917913403462) (lf 12685041813) (lf 12685041813)) (node (lf 106994141370981130044981282) (lf 9003001991155533185062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 12550627467) (lf 8855446067257749012544) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 1062924286098538504) (lf 12953559197) (lf 12953559197)) (node (lf 139104396091621) (lf 909830485801779260) (lf 139104396091621) (lf 139104396091621)) (lf 1080943082922860560)) (node (node (lf 319523) (lf 945860934504169484) (lf 319523) (lf 319523)) (node (lf 14832722061) (lf 9003001976861882023948) (lf 14832722061) (lf 14832722061)) (lf 8121131065) (lf 8043564121643404345360)))) (node (node (node (node (lf 155655) (lf 8265069165716397735952) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 1004410478975811604) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 765693305882492948) (lf 53331750412305) (lf 53331750412305)) (lf 68727329366109)) (node (node (lf 11342651529) (lf 8855193845887406506012) (lf 11342651529) (lf 11342651529)) (node (lf 1433647) (lf 1004410480989077554) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 7305757420083579682852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178761)) (node (node (lf 1946361877) (lf 8043645202929371578414) (lf 1946361877) (lf 1946361877)) (node (lf 855784546461073558) (lf 1099000919389798492) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7047258181) (lf 1098971775352045610) (lf 7047258181) (lf 7047258181)) (lf 3375457)) (node (node (lf 121508719730837) (lf 9298167937122211463254) (lf 121508719730837) (lf 121508719730837)) (node (lf 140750441922720) (lf 7748371178268217606156) (lf 140750441922720) (lf 140750441922720)) (node (lf 140753663541484) (lf 134148204068944) (lf 140753663541484) (lf 140753663541484)) (lf 1008911880586788928))) (node (node (node (lf 1089541) (lf 6420169582758764707864) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 882810541331480612) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 7231970434992514236436) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 139104127525053)) (node (node (lf 1946296333) (lf 9150449837458353291292) (lf 1946296333) (lf 1946296333)) (node (lf 7583834159) (lf 1004411581171810364) (lf 7583834159) (lf 7583834159)) (node (lf 123709890977949) (lf 8707809048879858073636) (lf 123709890977949) (lf 123709890977949)) (lf 3195173)) (node (node (lf 12282159251) (lf 8855274924974350483510) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289750265880) (lf 8707529810309797806088) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6912794663) (lf 103361072824376) (lf 6912794663) (lf 6912794663)) (lf 3342697)) (node (node (lf 1826971) (lf 891817738707189768) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 765688907835981836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16309182643) (lf 6715299469142098378768))) (node (node (node (lf 13221601413) (lf 7084333434206809341976) (lf 13221601413) (lf 13221601413)) (node (lf 11342741640) (lf 860285396503117862) (lf 11342741640) (lf 11342741640)) (node (lf 565269) (lf 9002956945263654748180) (lf 565269) (lf 565269)) (lf 2023663)) (node (node (lf 11745222795) (lf 8264925063722461151272) (lf 11745222795) (lf 11745222795)) (node (lf 12550856883) (lf 107764958167108) (lf 12550856883) (lf 12550856883)) (node (lf 1843297) (lf 7748479278952925855782) (lf 1843297) (lf 1843297)) (lf 3506487)) (node (node (lf 87971199107208) (lf 8855446063959214129210) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723839311931) (lf 7231970428395444469768) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726091) (lf 1098999263142838328) (lf 15906726091) (lf 15906726091)) (lf 878285499884830736)) (node (node (lf 10805813401) (lf 1004396184787566604) (lf 10805813401) (lf 10805813401)) (node (lf 12175328519691862294538) (lf 7748479264659274694668) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712130791) (lf 9297861653864642740240))) (node (node (node (lf 1122313) (lf 7896134288639582126104) (lf 1122313) (lf 1122313)) (node (lf 4093992997) (lf 1098983323579875366) (lf 4093992997) (lf 4093992997)) (node (lf 991319) (lf 7748398213060121411620) (lf 991319) (lf 991319)) (lf 17249050865)) (node (node (lf 87970662154376) (lf 8265069178910537269288) (lf 87970662154376) (lf 87970662154376)) (node (lf 16443138197) (lf 1062960575552520266) (lf 16443138197) (lf 16443138197)) (node (lf 1876163) (lf 882798990016839722) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 15944730714125) (lf 9298239982621621616704) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135012671898730652) (lf 6272559594774731063308) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135039063399416036) (lf 1098981670956695612) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 1080971123154092056)) (node (node (lf 1368227) (lf 122604942589964) (lf 1368227) (lf 1368227)) (node (lf 15906414733) (lf 6272631656766815633428) (lf 15906414733) (lf 15906414733)) (lf 16712122612) (lf 9297942718657935556624)))) (node (node (node (node (lf 1138821) (lf 8855401004873196158992) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1004418175557320724) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513271052884099088) (lf 9002776801278559600660) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 114852675792889672658419772)) (node (node (lf 5033271307) (lf 8855220867485170778140) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 1099000916571226162) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 8117414159328276348964) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 10537312403) (lf 9298023799943902789678) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 134155384815720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564549) (lf 9003074050948594499626) (lf 7852564549) (lf 7852564549)) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 9298239996915272777818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 9002749775282748817420) (lf 680003) (lf 680003)) (node (lf 17181843694) (lf 1099008059235991656) (lf 17181843694) (lf 17181843694)) (lf 1135012670153392192))) (node (node (node (lf 4630585349) (lf 8264843990133075312664) (lf 4630585349) (lf 4630585349)) (node (lf 7046766629) (lf 909832139095752740) (lf 7046766629) (lf 7046766629)) (node (lf 958547) (lf 882786896194338836) (lf 958547) (lf 958547)) (lf 9445872513899808129212)) (node (node (lf 10537246859) (lf 8265123215508996046876) (lf 10537246859) (lf 10537246859)) (node (lf 925737) (lf 1004423675799896124) (lf 925737) (lf 925737)) (node (lf 16980386013) (lf 1098968476817358884) (lf 16980386013) (lf 16980386013)) (lf 3162407)) (node (node (lf 14429905047) (lf 8855301946572114755638) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 738665112659066888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 945863679390810168) (lf 15503777959) (lf 15503777959)) (lf 3252619)) (node (node (lf 1564815) (lf 1004418174752014344) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 6936777489418304241676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104933028083) (lf 7895891089861657165840))) (node (node (node (lf 2617319431) (lf 9297942723055982067736) (lf 2617319431) (lf 2617319431)) (node (lf 129205167055019) (lf 860290894061338662) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852498965) (lf 1098959680724336660) (lf 7852498965) (lf 7852498965)) (lf 1958079)) (node (node (lf 1140957193) (lf 7084369471799921393704) (lf 1140957193) (lf 1140957193)) (node (lf 16308986035) (lf 1099000917779185732) (lf 16308986035) (lf 16308986035)) (node (lf 123709958095008) (lf 882796793409601574) (lf 123709958095008) (lf 123709958095008)) (lf 3326265)) (node (node (lf 6107144219) (lf 9150512907644345892928) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 8707709954294892953608) (lf 4362575901) (lf 4362575901)) (node (lf 15772246187) (lf 7305793462074738245692) (lf 15772246187) (lf 15772246187)) (lf 837759150552727568)) (node (node (lf 10805780625) (lf 882810539720867852) (lf 10805780625) (lf 10805780625)) (node (lf 14698504331) (lf 9002857861673805905932) (lf 14698504331) (lf 14698504331)) (lf 16577880247) (lf 7895963147455695224848))) (node (node (node (lf 9740061028098951421956) (lf 9150548914451132366872) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7315365931) (lf 1004410480452206634) (lf 7315365931) (lf 7315365931)) (node (lf 8120885273) (lf 9002776810074652622884) (lf 8120885273) (lf 8120885273)) (lf 17249018081)) (node (node (lf 5570453523) (lf 9150548923247225389096) (lf 5570453523) (lf 5570453523)) (node (lf 16443023509) (lf 122610311200848) (lf 16443023509) (lf 16443023509)) (node (lf 1892547) (lf 1062942977796014122) (lf 1892547) (lf 1892547)) (lf 3342663)) (node (node (lf 85837127663781805736280076) (lf 8855401038958056620110) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 666609717644263436) (lf 516143) (lf 516143)) (node (lf 16175194343) (lf 9003002003250161090620) (lf 16175194343) (lf 16175194343)) (lf 783718705078321192)) (node (node (lf 10773348921001831055364) (lf 1099000914021089292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129755929673868) (lf 7453223277486374420500) (lf 129755929673868) (lf 129755929673868)) (lf 8389615707) (lf 9150404794865009737744)))) (node (node (node (node (lf 1138823) (lf 9150566924451595370512) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1062972117538930708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7718264915) (lf 891794094777892884) (lf 7718264915) (lf 7718264915)) (lf 139105067180221)) (node (node (lf 11476770955) (lf 8043618171436002656284) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 122609640030264) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389369947) (lf 882795693897973796) (lf 8389369947) (lf 8389369947)) (lf 3457297)) (node (node (lf 10537312389) (lf 8855401021365870575662) (lf 10537312389) (lf 10537312389)) (node (lf 31339772715033) (lf 630578718380752904) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906676901) (lf 882803390479368242) (lf 15906676901) (lf 15906676901)) (lf 3228003)) (node (node (lf 86441664369572614215221262) (lf 860264503768612872) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 747674510937079820) (lf 1728707) (lf 1728707)) (lf 7852679219) (lf 1080977171206242382))) (node (node (node (lf 4630683653) (lf 6420223625954293252120) (lf 4630683653) (lf 4630683653)) (node (lf 7046897705) (lf 990896932388569124) (lf 7046897705) (lf 7046897705)) (node (lf 6241804309) (lf 9002893894868871446548) (lf 6241804309) (lf 6241804309)) (lf 2105595)) (node (node (lf 10537246853) (lf 9150593952646429409308) (lf 10537246853) (lf 10537246853)) (node (lf 4362412049) (lf 1062972120223285308) (lf 4362412049) (lf 4362412049)) (node (lf 794719) (lf 846767993437749286) (lf 794719) (lf 794719)) (lf 3244337)) (node (node (lf 1677893641) (lf 8855446061760190873654) (lf 1677893641) (lf 1677893641)) (node (lf 7010609527555859234970) (lf 8707610875103090622472) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196222757368004648) (lf 115454224498744) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391869)) (node (node (lf 2214830105) (lf 1098983321566609416) (lf 2214830105) (lf 2214830105)) (node (lf 13289160840) (lf 990868890009927692) (lf 13289160840) (lf 13289160840)) (lf 16980582645) (lf 9297843639466133225488))) (node (node (node (lf 10134560903) (lf 9150404799263056248856) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422562) (lf 105014501179430) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804116164807) (lf 747687703466000420) (lf 135804116164807) (lf 135804116164807)) (lf 8658067569)) (node (node (lf 82209907356971112272592904) (lf 8855274917277769089064) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133602945163411) (lf 1004423676470984774) (lf 133602945163411) (lf 133602945163411)) (node (lf 876645) (lf 1062940778772955174) (lf 876645) (lf 876645)) (lf 3522875)) (node (node (lf 12550643867) (lf 8265123235300205346880) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 8117459179931387346952) (lf 12953559227) (lf 12953559227)) (node (lf 13429788193594314408036) (lf 8707746011679214305340) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 1008895936393117712)) (node (node (lf 15100813457) (lf 909832137485139980) (lf 15100813457) (lf 15100813457)) (node (lf 14832722117) (lf 76972793921548) (lf 14832722117) (lf 14832722117)) (lf 9150697582724241866934) (lf 9150341744470226436112))) (node (node (node (lf 84122371432581) (lf 8855446045267516456984) (lf 84122371432581) (lf 84122371432581)) (node (lf 892965) (lf 105014769614890) (lf 892965) (lf 892965)) (node (lf 8120967193) (lf 891802890870915108) (lf 8120967193) (lf 8120967193)) (lf 17248821441)) (node (node (lf 14161191059) (lf 9150666016837537234984) (lf 14161191059) (lf 14161191059)) (node (lf 134152365310100) (lf 1004423677276291154) (lf 134152365310100) (lf 134152365310100)) (node (lf 1925283) (lf 8117414162626811232298) (lf 1925283) (lf 1925283)) (lf 3342667)) (node (node (lf 121506572230805) (lf 8855446074954330406990) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 6272631652368769122316) (lf 1564847) (lf 1564847)) (node (lf 16040911023) (lf 107759119499332) (lf 16040911023) (lf 16040911023)) (lf 1080971124227833896)) (node (node (lf 1026913085091496068) (lf 1004393986301149204) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523139655) (lf 747678905762365460) (lf 44535523139655) (lf 44535523139655)) (lf 16980599019) (lf 9150422809263519252496))))) (node (node (node (node (node (lf 286725) (lf 9150449830861283524624) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 860290892853379092) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978770998018190) (lf 765693304271880212) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846250203)) (node (node (lf 92919001391241) (lf 9298275989428408090648) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315365925) (lf 1098983323848310826) (lf 7315365925) (lf 7315365925)) (node (lf 121510733439179) (lf 1062939679261130788) (lf 121510733439179) (lf 121510733439179)) (lf 3285391)) (node (node (lf 14161436819) (lf 8264979110216524578862) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1099000918718709842) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 8707746001783609655338) (lf 1876069) (lf 1876069)) (lf 3293521)) (node (node (lf 103914654638221) (lf 8855419057754612645974) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115624304800) (lf 7305649320498383061004) (lf 106115624304800) (lf 106115624304800)) (node (lf 7584194665) (lf 1098986069003403332) (lf 7584194665) (lf 7584194665)) (lf 864793393975787578))) (node (node (node (lf 1597579) (lf 9150666003643397701648) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 1004396186398179364) (lf 3825541159) (lf 3825541159)) (node (lf 1089990970954113218) (lf 81370840236052) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 139104664527069)) (node (node (lf 13624500363) (lf 8043645193033766928412) (lf 13624500363) (lf 13624500363)) (node (lf 385041) (lf 134153237332024) (lf 385041) (lf 385041)) (node (lf 68725987057693) (lf 1062939679261327396) (lf 68725987057693) (lf 68725987057693)) (lf 3359007)) (node (node (lf 10268893319) (lf 9298239972726016966702) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 666607515399782408) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 909830483788398648) (lf 1892455) (lf 1892455)) (lf 3228009)) (node (node (lf 1826977) (lf 860280996443275272) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 6936741460621285212172) (lf 1630279) (lf 1630279)) (lf 16443662515) (lf 5756068777307456864272))) (node (node (node (lf 13221568645) (lf 8855193843688383250456) (lf 13221568645) (lf 13221568645)) (node (lf 11342758052) (lf 1098983323445657636) (lf 11342758052) (lf 11342758052)) (node (lf 958557) (lf 1062930883168305172) (lf 958557) (lf 958557)) (lf 2056439)) (node (node (lf 9731956871) (lf 7084333443002902364200) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 107764957970500) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 7231970444888118886438) (lf 1827035) (lf 1827035)) (lf 3309875)) (node (node (lf 720660063086346376) (lf 8855301948771138011194) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548349) (lf 882780298319167496) (lf 1548349) (lf 1548349)) (node (lf 7181262891) (lf 115455700910136) (lf 7181262891) (lf 7181262891)) (lf 3408255)) (node (node (lf 6509830169) (lf 860278797688422412) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 7305757406889440149516) (lf 50033081278475) (lf 50033081278475)) (lf 8121147447) (lf 8264843985735028801552))) (node (node (node (lf 11208417415) (lf 8265006119719660945432) (lf 11208417415) (lf 11208417415)) (node (lf 499755) (lf 122606687420454) (lf 499755) (lf 499755)) (node (lf 1108007568553951382) (lf 6936741473815424745508) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8657969249)) (node (node (lf 79724123619464) (lf 8855301938875533361192) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443220147) (lf 1004418179181199434) (lf 16443220147) (lf 16443220147)) (node (lf 1892581) (lf 1062940778773151782) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 14698111115) (lf 9150593972437638709312) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 8707854069482969071624) (lf 16980123837) (lf 16980123837)) (node (lf 16175177957) (lf 8707773033276978577468) (lf 16175177957) (lf 16175177957)) (lf 1080971122617221136)) (node (node (lf 352291) (lf 1004418175020449804) (lf 352291) (lf 352291)) (node (lf 15906463885) (lf 1062926485121990668) (lf 15906463885) (lf 15906463885)) (lf 8121032761) (lf 8264925050528321617936)))) (node (node (node (node (lf 548871) (lf 8855364976076177129488) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 1004411578487455764) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434513) (lf 8117333085738890510356) (lf 62127843434513) (lf 62127843434513)) (lf 68727329366077)) (node (node (lf 6198790635083801870468) (lf 9297915703657241051164) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154468903) (lf 1004411580500721714) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029675162) (lf 7453331372673524531236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211529)) (node (node (lf 10182728842672787832836) (lf 8265006131814288850990) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220161190) (lf 129755190755432) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047258149) (lf 8707854088174666743850) (lf 7047258149) (lf 7047258149)) (lf 3408225)) (node (node (lf 121508719730829) (lf 9150666042126304673878) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 8117306059743079727116) (lf 565315) (lf 565315)) (node (lf 140753663541484) (lf 1099008059235991632) (lf 140753663541484) (lf 140753663541484)) (lf 1008913531800387648))) (node (node (node (lf 872488965) (lf 6715317487938654404632) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 1004410480049553444) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 846758100785922068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9445872513900345131228)) (node (node (lf 9887580933094851559428) (lf 8043708243428550230044) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583686673) (lf 122608163618876) (lf 7583686673) (lf 7583686673)) (node (lf 16980353243) (lf 990882084955062308) (lf 16980353243) (lf 16980353243)) (lf 3260709)) (node (node (lf 14429642899) (lf 9150422830154240180278) (lf 14429642899) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 6125057697579801018376) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16040911015) (lf 1062952873400696888) (lf 16040911015) (lf 16040911015)) (lf 3244397)) (node (node (lf 1237135) (lf 1004411577682149384) (lf 1237135) (lf 1237135)) (node (lf 14430101703) (lf 765688909446594572) (lf 14430101703) (lf 14430101703)) (lf 9224480056519836713138) (lf 6862873421732043227152))) (node (node (node (lf 11074183301) (lf 7600842268271616311320) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 1004400584578973734) (lf 1400875) (lf 1400875)) (node (lf 958485) (lf 990873288862040084) (lf 958485) (lf 958485)) (lf 2023647)) (node (node (lf 11745222791) (lf 8855220874082240544808) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 122608700686404) (lf 12282388627) (lf 12282388627)) (node (lf 6510321745) (lf 8117414160427787976742) (lf 6510321745) (lf 6510321745)) (lf 3178809)) (node (node (lf 87971199090824) (lf 9298239979323086733370) (lf 87971199090824) (lf 87971199090824)) (node (lf 4094124061) (lf 846751502105542664) (lf 4094124061) (lf 4094124061)) (node (lf 15906726059) (lf 129749620686904) (lf 15906726059) (lf 15906726059)) (lf 734172510832263184)) (node (node (lf 10805813393) (lf 1004400582834143244) (lf 10805813393) (lf 10805813393)) (node (lf 15772278987) (lf 8117414146134136815628) (lf 15772278987) (lf 15772278987)) (lf 16712130775) (lf 6420223621556246741008))) (node (node (node (lf 9740061023700435124228) (lf 8855364980474223640600) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2885984269) (lf 1099000915765919782) (lf 2885984269) (lf 2885984269)) (node (lf 712729) (lf 8117333094534983532580) (lf 712729) (lf 712729)) (lf 17249050849)) (node (node (lf 1204243) (lf 8855364989270316662824) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 1062972121162809418) (lf 12684927125) (lf 12684927125)) (node (lf 1876131) (lf 93463857528874) (lf 1876131) (lf 1876131)) (lf 3162439)) (node (node (lf 51131384569877) (lf 9298276011418640646208) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 666609714423037964) (lf 532543) (lf 532543)) (node (lf 1957999) (lf 8707809062073997606972) (lf 1957999) (lf 1957999)) (lf 837759151358033948)) (node (node (lf 1400995) (lf 1062954524816015372) (lf 1400995) (lf 1400995)) (node (lf 15906611341) (lf 738671706507608084) (lf 15906611341) (lf 15906611341)) (lf 17181909238) (lf 7084369458605781860368)))) (node (node (node (node (lf 1204357) (lf 9150548910053085855760) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1004423673115541524) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513271053890756624) (lf 801722104512135188) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 114852675792889672658288700)) (node (node (lf 5033517067) (lf 9150368772665060474908) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 107764957872184) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510321755) (lf 846766896878944292) (lf 6510321755) (lf 6510321755)) (lf 3326217)) (node (node (lf 86321931657349) (lf 8265069182209072152622) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558569) (lf 1099008066416705644) (lf 35737953558569) (lf 35737953558569)) (node (lf 6778560549) (lf 882803388063350834) (lf 6778560549) (lf 6778560549)) (lf 3539297)) (node (node (lf 8117414157133615939724) (lf 9150666047623862812768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1614019) (lf 6272640659568023879692) (lf 1614019) (lf 1614019)) (lf 17181843692) (lf 1135014321366990912))) (node (node (node (lf 1409392645) (lf 8855139800492854706200) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 105014366961700) (lf 57728185999397) (lf 57728185999397)) (node (lf 679957) (lf 7748515297854340235284) (lf 679957) (lf 679957)) (lf 9335178535360133824700)) (node (node (lf 86321394720901) (lf 8855419025868775440412) (lf 86321394720901) (lf 86321394720901)) (node (lf 532497) (lf 105015977771068) (lf 532497) (lf 532497)) (node (lf 15101304989) (lf 9003074047650059616292) (lf 15101304989) (lf 15101304989)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 9150449851752004452406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399648939) (lf 8707601867903835865096) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108016365720617126) (lf 107759119401016) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3187075)) (node (node (lf 1826959) (lf 1004423672310235144) (lf 1826959) (lf 1826959)) (node (lf 13356277897) (lf 846753699786588172) (lf 13356277897) (lf 13356277897)) (lf 16712114419) (lf 8264825971336519286800))) (node (node (node (lf 4764803079) (lf 6863008534118911098904) (lf 4764803079) (lf 4764803079)) (node (lf 129204361715851) (lf 1004410480183771174) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852302357) (lf 6272640672762163413028) (lf 7852302357) (lf 7852302357)) (lf 9445859000902036996286)) (node (node (lf 44531361882121) (lf 8855256902879259574312) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308920467) (lf 1004413780866187334) (lf 16308920467) (lf 16308920467)) (node (lf 1153045214564941984) (lf 8707745999584586399782) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359035)) (node (node (lf 6107389979) (lf 9298086860234290741312) (lf 6107389979) (lf 6107389979)) (node (lf 8389140541) (lf 9002857859474782650376) (lf 8389140541) (lf 8389140541)) (node (lf 9224444023324234301610) (lf 7453367414664683094076) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 864780748316999696)) (node (node (lf 12953329817) (lf 1004410478438940684) (lf 12953329817) (lf 12953329817)) (node (lf 15772246155) (lf 882782499758440460) (lf 15772246155) (lf 15772246155)) (lf 16577781975) (lf 8043537100045640073232))) (node (node (node (lf 92918464454791) (lf 8265123213309972791320) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315218445) (lf 891817740988891178) (lf 7315218445) (lf 7315218445)) (node (lf 991329) (lf 801730900605157412) (lf 991329) (lf 991329)) (lf 17249018049)) (node (node (lf 10134659219) (lf 8855419032465845207080) (lf 10134659219) (lf 10134659219)) (node (lf 103366039732372) (lf 12818645072) (lf 103366039732372) (lf 103366039732372)) (node (lf 1892515) (lf 7231970447087142141994) (lf 1892515) (lf 1892515)) (lf 3162443)) (node (node (lf 85837127663781805736230924) (lf 9150548944137946316878) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 8707529812508821061644) (lf 1581247) (lf 1581247)) (node (lf 16175194319) (lf 1062952873401057340) (lf 16175194319) (lf 16175194319)) (lf 864783498371137576)) (node (node (lf 11342749829) (lf 860277698713649172) (lf 11342749829) (lf 11342749829)) (node (lf 129757137682572) (lf 8117306064141126238228) (lf 129757137682572) (lf 129757137682572)) (lf 8389615675) (lf 7084387473004291375120)))) (node (node (node (node (lf 1204359) (lf 9298140877041540218896) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1099000914557960212) (lf 1384489) (lf 1384489)) (node (lf 63228026183699) (lf 909808493555810324) (lf 63228026183699) (lf 63228026183699)) (lf 139105067049149)) (node (node (lf 13624254603) (lf 8264979100320919928860) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 122610311200824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869853) (lf 8707745998485074772004) (lf 6241869853) (lf 6241869853)) (lf 3277077)) (node (node (lf 702645114753925252) (lf 8855446057362144362542) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136297) (lf 6936606350433440595976) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443547845) (lf 1062947375842721842) (lf 16443547845) (lf 16443547845)) (lf 3309923)) (node (node (lf 1319067) (lf 860268901815189512) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 8707610877302113878028) (lf 1613893) (lf 1613893)) (lf 7718199347) (lf 1080981569252753494))) (node (node (node (lf 4630814725) (lf 6715371531134182948888) (lf 4630814725) (lf 4630814725)) (node (lf 7046766601) (lf 1004423674189283364) (lf 7046766601) (lf 7046766601)) (node (lf 7852417093) (lf 8117459186528457113620) (lf 7852417093) (lf 7852417093)) (lf 2105591)) (node (node (lf 702640716170477700) (lf 9298167905236374257692) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583834153) (lf 1098983325056270396) (lf 7583834153) (lf 7583834153)) (node (lf 778331) (lf 882796790993584166) (lf 778331) (lf 778331)) (lf 3326257)) (node (node (lf 3825410069) (lf 9150666024534118629430) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 765686707202113544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196226605860044840) (lf 6979977272) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3416479)) (node (node (lf 2214830097) (lf 860268902083624972) (lf 2214830097) (lf 2214830097)) (node (lf 13289160840) (lf 76972793724940) (lf 13289160840) (lf 13289160840)) (lf 16712114405) (lf 6198808649475800924176))) (node (node (node (lf 11208302727) (lf 7084387477402337886232) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 122606687223846) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118211661586583) (lf 8117315080136474017828) (lf 118211661586583) (lf 118211661586583)) (lf 8658067553)) (node (node (lf 79724190736521) (lf 7600923341861002149928) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213598867) (lf 108864469794886) (lf 133603213598867) (lf 133603213598867)) (node (lf 942181) (lf 8707809049979369701414) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 14698127515) (lf 8855419045659984740416) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 8117477194329896861704) (lf 106115557187741) (lf 106115557187741)) (node (lf 139104396091627) (lf 9002893916859104002108) (lf 139104396091627) (lf 139104396091627)) (lf 1008913528579162128)) (node (node (lf 15101075617) (lf 1004413776973873164) (lf 15101075617) (lf 15101075617)) (node (lf 15906463941) (lf 1062926485121794060) (lf 15906463941) (lf 15906463941)) (lf 2039929) (lf 9297915697060171284496))) (node (node (node (lf 92918464454789) (lf 9150593950447406153752) (lf 92918464454789) (lf 92918464454789)) (node (lf 499725) (lf 945860936517435434) (lf 499725) (lf 499725)) (node (lf 1794139) (lf 90165322645540) (lf 1794139) (lf 1794139)) (lf 9482761497348356702400)) (node (node (lf 12013723795) (lf 9298239969427482083368) (lf 12013723795) (lf 12013723795)) (node (lf 134153036398740) (lf 115461539561554) (lf 134153036398740) (lf 134153036398740)) (node (lf 1990851) (lf 846770195413827626) (lf 1990851) (lf 1990851)) (lf 3490127)) (node (node (lf 103914386186381) (lf 9150593980134220103758) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 6567779557548658819084) (lf 1581121) (lf 1581121)) (node (lf 16040714415) (lf 1062957271447371844) (lf 16040714415) (lf 16040714415)) (lf 1008913530592428078)) (node (node (lf 1368103) (lf 860280997248581652) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 6936723450620822208532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980599003) (lf 7896071233846752313360))))))
set_option maxRecDepth 524288 in
private def p25705 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc436847058e6a1c1237dc7350df51af639a86bc8d331cd434c47038e721c0a38cc7370e311a0639b86808c771d2c31d47218e8e18ea38fc7490c751c763a1863a89cb1c74272471b8e36139238cc71909c91aa639084e48d4f1c7c272419d8d520672344c6a70339004634480108d031a04008433586e20cd2200c4c308010f261c983c8879b0e4c1e64e3d8486391271cc3791c79136626284d88647090c1914e3183da38c249bc1ef126d388e1bc8e229c030e7471c4df783b638026e4c5ad1bed36e61be8dc88917148c6dc429b86fa0a6a150c37d05411026265840884b707bc12d425f83de097a12ec1ef04b90f6e263848a87370e6c1ed44078996101a187c37b061d0c4e1bd8312862b0dec18a4427873a109a1a2c37906890cfe1bc833e867b0de419e421b83da086a10bc1ed042d08760f6821c84c307bc130442f873a10ba214c39d085108560f6821488d3132423444678992119a186c37b06190c461bd83109b5f0de46d742e183e20b82131c1ef04c50ed61cc83b4885b0e7421644638992118a232c4c908c90e261bb8388870f0ddc1c34493898e124a247c4c7091d1236263848c8923131c24844d5898a1352269c4c509a5135e26284d69c9b0e647264e2f8a3a37ca70ec39d1c5d140e0f78e1c8043140c010436983a20da26e7c4c91b9d374e1bd8dd29cbb15e42ca4e5b81d6018c10c429d842a086c297829c9c0b03f46e08e0500c939660648e5783aa03aa72ac1d10715394e0eb838a9ca3018c72582189c9f14cc2f5455f8abe15942824e4d80d614d41da4e4b819e03340154e4986f6174409483109c8f0acc15a8804986f10d4227844b186d10ae1ce842a8baf0df40648dc8825704ac2eb4e4583d601147188e4389ce07f2352c6e50d49390615b82b90fb538fe0ea81469c7b180419f4e3b88ee11b44784e2788f611dc2368870907f15d42b98504864b0dec094830c863f0c7c1928841063620fa192c3270642235218fc329063e0c9442c495b92b610644af4d8180be010c04740518a46014261ecc3d086e360242ec63f0c8e18ba215c5ad08550c7618e885c9147389c45683491145175e26485d7076211a2215c1070855218e435834910c524de1cd85550a09008627a802104350d061bc834091b3067c0d481468647011402f808e863b0c74191831911b10c76474831d126d217642e8849062e21aa71cc0fd085938de00d8021011d38d67168e309c670b84015825302ca0d0a718c05f043538be26384c9084d38b6299852f0cad0b260f482c89c5707340a34e29855e244a713c34f06aa2522712c39d01fa10aa711c601068138861ce842a99b31cac34ac70b0d292e8666c803917410d0e1bc83429c3f0de430083429c3b15540538260853f0df414f4e1b86ee07441c34e199c2e2e9c1358bd29c2f0a041338bb09b4f09fc6d34e158a1a14f2709c7cf0fa60ab43ed4e118afa15ec28244d98cf21362707c141027a2dba706c1eb06220872705c0d901b62c7259fcb3f027a301a704c6470c7a17ba703c65d0c2d381609584668dd71c2c375405180a207f26d8c5351b6119f633e84d69c0719f40ef838a9c030324074436986d237fe338838a9bfb076c1c54dfb871e14441d04df98bf619ac32b4de78732132c26483b48d8307746f3414f8cfa053a076c7370d81039e07681a301cd053e26281df09b1052e0a581a1029d37de083842e8d1f1a3c3734df5806a0e82032c39900ca03441da42dd8056049c16e83109be7012c0fe4df1899204cc6f7c02b02b206e26f6c1a5036a03920b8c4bd09a205c46f5c70f0d431cfc35045fd825605322fdc5fd0bf614126f4c1db1bcf032407541fd83d607f210cc1ed043136c60f68db0871b0ddc33b838c9bcb0ddc1c644b38bfe12cc31a4dbf899603446df440587320a7c202806b0769378e37187138e2a1c4a6f0c0491b8200aa0cdc0c903b6038a0ccc199033e066a6efc50f03e91a3e39c868e8be315e42c945ed8be218fc2f64ddd839a05226edc0bf02f206040dc4dd9867206e2397c7350e5d375e0c380e1017d37562c3853a9ba7176c09a83109ba305140a181b89b9f176c09a84668d3f1cc434f4dcd8346068414f864d0625372e2a78505004e09826e4c579053d371e6e3827d04f62c8a6e3cb1905062cda6e2c09d017d165e26284d88b23164432085969b8730641788c2a9a1333b42f18d089b8303e407b81b89b73146c65946b59b721ad26dfc57f080936f61be829c8c7309d463746378c6e18f431c4db58012000c6da46f78252051a35dc4cb08091a2e34586ba8ddf1cdc37b46838d061bba6ddc007000214ac1014db98e6e1c8a37cc3ed194d1bc637886f89b6f04ac0dc46d58d161b52392c00900021b1629483aa8d0b1a1439246878d0e1b12378c6850de136d62a283ca8d6f1ce435b429986fa0a626d9c7370d691cce388869d8e661a72099c12f026600aa093c131025a00aa092c127024a00aa1c5c377071536c6035821a9b5f0d7c0e8838a9b5b1b5c3a2873a80ff01dc03f802a9b5709f413d8265176136a665b82831729369e14182691a01369623c847710eb11ac43a4da38b1616246a74185834206a40cb417d8c8a190c0be8185037136860d181ab032d367e322863d02ba0d026cec5890b1635da6cdc06300ce06e26ccc2ad05861faa6cbc1cb0705) (q (ReplayFast.packedGroup 6 0x3c5a797c26715513cb6796850f0a1a28b2796cacd0a2e2902795ca7304da2aa2794c37906f603ec1704f2794ba28c42948f17043e14ec2c58a369e4b169428c86270b8501c602b80709e4716947124f1980ae04ec0384aa7813a098a536c47508fa204a40bc8170f7611cc41149dd8f5a0c6c3d849d98caa19142ca81b5080e27ac4ec89dd14cb0ff42c5880e94bb0dec1be8a558a6a01ac10e4a5194a2179c2f28b1294a32a842f08aa6949b13c400e821c94430624319492f86f60df41bb890106422132139c273144224bc1398a2114d23a5478c4a4b8b4a170a4fdc37906f6271e08385ad05c124be1328a4a90c725ac190893484e709cc5348a4b14a20de4322837b0ca20ddc53289c713f60bd417482ef14da17ac5268a550bc6228c199892f0232252418c8862938f294452e89c705e20e0452a4a5d94ca09cc5348a4b14a21954322865106ee099c52a82f114ba165453685eb0b16178c4b54f1b900e0a9c4894a6986f20df478d427384e60bbc4fd82f1138f113c5364273938e2954145827314d2292c74ac37906fa3a5278ecf1d03e93c8601f8f1f8e163c7635886eb07413c6e04e825a9e3329a414489c69c0316947004f1786f60df402f82148e3b0dc42fb871c8d971b2c3704f15807e00ec6054f1383de07b414d4f118ce6163a30cc5f70c313c3e16b81091e1b169417e4f0b8cf238d2784c1dd09b13c1e022802a8147028c04c83f49e0b02ec0e781969e07075c1c34e67874e0ef2388c1690c16123a386c0c5018e00aa344c6750d111a760ec867d8cde399a0efc1df0cf91a260e984d6837f07742cb416d837e1c3438886890d3a05b406e4eeb83b60e326d7c29f1d0e19046d74e9986b6094474c402183b603240108eea82eb129c0ba4efd8c7e3c02738c4a706a639c25a4c23d046232ca27dc4fb047e08cc64244fb969208d4598402183b603246fb809d1dfa0a540f78021042237941c3863f06ba098427d80b91e03049c01582cf06213bf614f864107160d7474340219cf637dc04e81ef0192076c77e838b0c7a190414f80211bd2010402f8e31005613c413081611dff0b4c1a04efd9cf637dc04e80c906ba3a1c13084f11c6237a26f0c09d03de378219ac1c106690c1e19081210b8e0c1a77dc28304fa2e4277cc28304fa2e0277bcbc104f6321a77accb304f62f9a6cacef51a9e17946ca4ef58bc2179c6a94ef38a0607bc24980a502c6098427d802a8c37156c30d483b893220ea778c5f51c093bbe0ac8190820b041408081b89ddb39dc09482e502913bae6de86411bc9381e2fa849d1c0d3ba61bc815d03713b9e0ae83429dcb057c1e984909dc718f42ca4ee1881a25524bfc97f132e209c206898292ff3b84208840f12fd3b86411840b10213b7e2bf80d1080d3b760c18dc09db7027475f4ed9811603aa75fc54f04bd0cd60a985f909360cd475f81748423033c108829e9daf010405f4ec98afe3b2276ac299035e0c52769c55304c13b462fa86189d9f0a6412981269d9b0b647254e058cbe3812765ce4b053d3b26068829e9d8f36fc2818e169d8b0f540b384909d87058c0dc4eb79bca18fc3208eb69d831d040ba4ebf8d461b6a738c1530bee39c40ba4ebd8a1a0e8275dc049017d3ae6342871a9d6f081c14f81af0625385e0688e169d6b1a143734eb38086375c0154eb19bae023a757c1ab01d53ab612f825b0aaa39ca755c3ef09ad3aa610882d9005537f633d8dfc9d2f054c74b4ea782b2056c0154ea582c206e274bc3531d2d37fe0ed8dfe9d47174c32b4ea183a219ec1c54e9f8d0a1ab274ec4a70cbe134274dc64906853a660a98e978bee0cd274ac54f04b93a4e13d8bac9b6f13246db4e918cf2377a747c67b0b293a3608b811100553a2e05d8e6e9d1319bc25a8e349d0f0a6414f857b04c13a162b485909d071acc3764e81835e051a73fc127062539f630584929cf7022c6f44e79810e07540714e7782520c4273ac60502c20b7c1a24e7382d21242738c6190e831a943a04e6f8116039a0abc1570bf20cd2736c129062539ae0448e569cd3017c10c4e059c0a1342733c4b509ad39960d580e49cc702ec0744ddf83a6377a730c1690c16124272fc0c91b7939460648e329bc7378c2684e47803a0982722c15302e938d60ee84d69c6715e46de4e178afe36f2702c6190e631cc43874df583b2165a6efc4b709ad376e0e88de49baf016c02e81b89b9b075c6f24dcb833a1c7a6cbc01d011d30f66e280bf019a0a6238bc57905351b7636e87168e970df4702474983e238ca202c37d08091d1e0248dda85bb0dec16e429d83da0a723a2c1ed1c6905c60e081708e8707b4728473f986e30f239ec27f1c2d1ce60f78dca8e6f0ac4723431d863e0c7233ec4c50cf91cd61c78df48e2b06946e646c587221b12385c1e31bbd1bfe0208dd689a312f426843a987220ea21d6c39107590c1e1b98306840b0794102420183ca0802101c1e504050f2e1c983ca83eb078c0fa42cb83d20b2a372c36f1b2d0e0e1b7838287430e3c1d043ab87220eaa1ffc4c307fd1b7637286dc833b1c540ce46a38e2a1a8a36fc7150dfd004636f80108d7f1b7c35f46b38dbe1aca34dc6df0d351a5e36f86968d931b7c36447078e161c1a398c73f0e791b6639f86d88e3b1d1438e46898e8a1a2236bc7450dad1b2e3a286ca8da3) (ReplayFast.packedGroup 6 0x131426481a7099625cc4c4840f1026261e04480e492e3131426484c7099626144c3840b12e127664ec8433137e279a217c0fd085d276622689c0937f132426389be9387169470e49bf81fa10a24ddc39d1b9126e64ed8e4d139120ee0f681eb048d20d61b18e22906720cc41d8834936719cc2f749b19d6a14ea4d5c50d1353179c116853c934f08fc6ea49a3833e399240bca6d102d267e1988260933b0164101415f82be124a497c0950a8a0f2a35cc6bd0d71145628a8a728de329a453946c78a2e00fc1d046ad85961b243544515851e002210bc4f90b85014e4fd8053042e28b451c8515148e0bb422089f68a2b014c10b8a2d13f610fc51c4217842e0b8c17489fb0a2a26fc5038a6904ce27fa28ac44313ca2ac4534826714fd085e17182eb13e62afc534821689bf17ac2f188a284e7099c539421784ce2a1a029c1f31e5a09cc10b8053143227ec2208afe880f00fc78e427380a62b3210bcf2909f20b9410b89d5155209cc1368a72842f0bb44fd821684e70de41be8aa6842f112c2198b0480a7014c01f8009044a3c7a029c9d500120894029870b0076282c53482e51e55014e356868500a5025e1c088e680a700242958225042d002620385150012014c01f899e80a709cc26f800900a6143c363870b0d621bac1d0809714e51b1e13280088a2b09f4004440780a608d400443ad8b0a14ea131c5290369025e1cf80970011085e56381b58b1614ea0d2c2390e15025e13e899e80a709cc004826500a501c61f683bc80a7137c5414009801226cc038400980a6025c00480350d8e09ca004c071012e00240da81a5134506c61fe8db50de21c9204bc00900a600041398a5d148228c44d48a2d012e269a004c07100a6000c1398a5d06f60df478b805f1e62087c10e8a411462149c0048a2d07c228dc51a854507fa26c41e586fb0e4d00261398f311e2e01c452085870a120dec1be805f043a149c2798a5d1462087c02980090002001c01e89f70a761c8c3428683075a11647128a39083610e438d8a3d0a8a0f9451a407180a609cc52e8071148228c45218529036227ac1f389a90a1a28d451b8f1707fa087c392858b0d061c8c29d41b180a601c4521827314ba28c45208655036a19140d289c30072085c516407184e63cc403881b104c6101c01a802f13a9101e4d580391339098e1398f3114ba195432283df1bda165413189b90a2a2672131c27314ba00bc49741b193de00bc4dd4071800609cc52e807107c20fb457c8aed161e2b841fe87250de61bec1e5854709be2a12038c2731e622a4a029c27314ba2a84029821f04c6101c4f58f3113b226ac5618acd03622b4454b872b1d2a1a5403849d984e63cc432a81b50c8a06941f6858d15f203ac58789bb0b16036c4ec49eb945a0fb4521440784c62a8413981b5034a101c79889a381d6268a203c6550c8a15642c78263154209cc52e81b506fa0ddc5208a31145a161c1f08407146e28d41fe8919054a254a4d1c2731e6227ac56689a307c22baa4f5c6550c8a15642c7858713b20df41bb89e1854e0adc48849d986fa0ddc4e5c805054a1fa24d1c65504e629740da83c5081219142ac858f15be26e457b858907fa036c407426380a6098c4d189cb161e0a0c4f549cb84e63cc410f89b30caa19142c781b5034a038c1398a5d15c226ec55189ef0a52015c06a806f0d2e1cb44e5858b15f1272e1bd83770a7e201418d87f2936709cc135828309be272a4d8c5091ba926b6294853a9347098c4e18a43134609dc51249a389be09ca131caa104e6098c4d189a789be28924d1c27314ba19540da8645034a3cc474a80e314e62a0c4d38a77139603541ef840714fa16545328a7a84c72a8413189ad07be09cc79889a2935b09a44ea49a3836a0694071827314ba09a44ce892f93c2036c4ec4515836a195420389ad136626c42c580d907fa203a131caa104e6297432a81b50c8a06945208a31145a270c10bc3df080e28dc51a83fd01271654074858b01b2203a029caa104e629741bc837b06fa085410b8053003a13c41318515148228c45128a2d012e270c049892f07be28dc51a83fd0a8e384a497c37906fa09cc1bd821709e2085400e8263154214545128053148229745188a2d1e2e025c4d18a410caa06d432281a5125e038c2c78b12812f0f841f68a37146a290c2a283fd012e384e36286f10795145628a827296270df41bb823f1c252a861cf827315423cc47968a4107421b9c3428f311e4d2ade15782c310992a86139839f152729741de499f84e6137c13d8265133e272c1f68a84949b169471049bd8d6607d24d4c03f006a268a4cfc26509be29ca497c0d5138506c652e8ac30a522a5c10f81b10a7a14ec2f185871e5d01c6322865100ae01c4037813b125e17ac17a89ff05e2099c503492f82720df41bb82b7054e24bc489451586f60df410a80130a291b1e26f8f31134e267c17886c6933f3cc44de84df1e62269c22b899f05de1b1e13389a88a2b0dec1be8e43042d137e1bc837b06fa0c5e12e8a4d04b506c67998acd0a222c3c0d88e95150506c67998acd0a2a2c4c52e8adf1e6226e401a84df154226e40d88379034a0dec1bb82eb05e20bd45498ab71432051c199813b01e2217c42b82cb062e1b1c34a80709e671424286850b1e5f2b445698e9514e60bc47974f318486))) (q (ReplayFast.packedGroup 6 0xccc00286530c860f941f78a11143a163450983930a8a16140f2871b09ca27aa0f2c4c9099607943cd89fd07fa28d2272c4e50e5e16cc2ae44df8992131c2cd859d142a26ec501441d866600141f782f5066600140c5864b0c86131426384bb05de18c21c7c2410e6a3ad41d643338126270417a89f5137e10d44f3400793b20fa44eb40058c96190c0028007130e001c002833305ea0e3c58b8b0d0c2621ea1c7c38f0c1a184420e438f9616183c1778ab48667001c00286530c86163c315864f05ea17ac0d386431bca0ccc2c38b17154a178c15c896e86670ccc26284c7132a125c4cc433396162c3454f85870bc6266a0f3caef09022c0a003ca17000a28740038a1f0c1a192c321862f012627040f3833309360e3c05d8a1d0c56194c32181a70b1e161c41482b71bca25b21c7ca1d0c56194c321858f0b0e230a199ca1d0c56194c32184c70b1e161c4ca41e7943a18ac3298643098a163c2c38998800f001450e82f105022822002c093000a27041f38e2f1422087c003833303ce287c315864b0c86069c0d6864f05c606545048343140a0e2c26f41e78c56287c2858a010a8e079c1c98a371406167438d8685140a178c29e4333812627041f38a11000e28042a381e7072618ac51b82eb05e2280c5048333138628541f6838f0a1a28321c7c0f50b3e1ab2003c51d0c9606b42a7809d04c2001c1a082eb071d001e2a7809d04c2194c3218363000d0e3e04e8ebf0a9e192c32186331cba15b2002c51d0ca6192c32182ef000a153c17a8633000f16542b64005800a1ce400382ef035a192c1a1862b0c86193c17a82e90bd618cc1f689cd13a627d44e786a513a1001e1f689e8800b0bbc315838f0a1a276431d83e7000e001417a82e90f8a2ba454089e5156a2c3454885470b3a0ccc35647c583e611444d5826715111ce617781ad0c960d0c31586430c9e29d45658aab05ea0ba456a85eb0c662a3454c86a58c220ccc2f189508c7718ac75e89d90dce38bc34282f5043e18ec4f28a9f161a178c70a463b937e114421c8b068127024c440827b0c7609a451382ef141d18ee1348a00831b1a9431d409384f6024c141818d148a09fc20ec2ef1579063620e85b10f8a024c4df84c5098e1ce413f8a2b031a18b425d47398c9606b4327804f05de14740fe82e9068216bc39c8a0f84fe09a453847398ca606dc2a7825d0e72082c14f49ff87fa286220ec7c5012609fc4d5841d05ea28aa4d5ca4910f70bbc560441f8a5601541178202883b063426284c710f503962a7826081af288c7268a328127284406b8a1307fa284c055862b0ca606dc32181a70996024a06bca110f8a18ac50780d701ca283420e83e91439107626584c91c9a27f41db89a100aa08bc0178a07142a079404a8393146e14242a2841d0e460eb4509441d8d02107c38c40e58f8a284406b84cb0992283c72689fd03ca02541c9862b146e143401c83a10dd6039450e85450d4e166470e841d1429039601c850d07421b9c34286ed0d36132c2648e4d13fa28dc26284c7045614f429d80e5097605ac0578a130822103c236897281cb143401c83a10dce1a1451b84cb099239344fe822b0a7a189c2f08a1e81af283c4d58a0d076e2684055862b0ca606dc32181a7098e0fa450980e5143a163406b8585103526ae31584cb0992283c72689fd146e143401c83a10dce1a144d58a048f8b1f144ff8a31142d28de26484cb0a5614a44fe8a359c9a283a518c447143d27fe3e289ff137e10c42238b06936b26d41db8ada890b1324265852b0a52295c7268ac4890712142418dca944b13242658a6f1c9a2b92217c4c9098e10ba4ffc7c5161a26fc21a8afc93cb1324265852b0a5225de5318e4d15b91f163e289e49027153c2b647c5938602ac26284c909960fdc51287c515fa2bd44bb8813076e2b7422d83fd12e5204e57a80ab036e131426481a7098e03944db80d710321064409497795ea02ac0db81b30992069c23c846b08ee25dc56e83b701ca26dc06b814d0f6925de32184c90c9e132c1fe85ef12ed1f164e1862b08622bcc2678af3012a02ac0db84c9034e132c4ff83fd15b639341db8a6101ca26d402a822f005e035c03787c50d22127c34c80ae93ff13140d381ad098e132c4bc849f093a22c44c08629032d1f1626284c713fe1f12512cae708622ba24ffc4a510311f1626281a7035a131c3e28819032e128c314881e93db10c450a49eb8d0a14e2315c9ff13862c043158431161118ae3158ab913d62b3c1f589ed07d20a2c5884a1b88b60ff426284c9099611e44b9462b93fe18ac5848a2505e6286a512c9ff138610f4580462b93fe270c58084c5098e18ac25d818d086e286a50cc0590a5a0eaa505c4c709960ff424088ae940f132426384291c3a007c2798de693ff2c544ff844f14351bee37d892e93ff2c544df8435160127ee274826093ef01846f349eb93d6286c4df84331601279605583f2930f0bbc31a4881898e132c0538555073521ee31584ba90ef132426389ba90e30c4418982d1041e1412419c83310e221dc253887a90e3126c25088809017132426589e5101625d44c3840d102921b626284c9099621b4438840b10e527ce2b4858e93df194c321858e93d7115c2208b1513862c024c3c1b7034e261a405c1b70992069c265840b0822261c40549e5836e) (q (ReplayFast.packedGroup 6 0x269601c83a0934314244d3449989323bc232ecefb1de9186e32e861a82eb07040ba47459e2e1d123a8c2a70ea11a9671386a4901700ec0fa41318262202a4cfc4b11dc926560e08e9c8dcb19a437243ad875a299a4c5c19f035603a24c3c2a505461dda3a8c2a30ea125ee00c801b107d25c6286873489f713ec118823d1669254604e80991b79220633585ee90f716441f680e690eb074c26a47ad864e0c6c3d6486d835206840c9480b841a0c4a39cc23b09f51cbe0e780c703711b262288457189d1ab629582028d53072c0e2887e8d4f106424f8c4a8d4b369443f8da508de262a2d3c5a70b851a1e04e82608c77037c0668eba8b37131c76145478cee373227ac1dd01d1106e1a081a90619079e21b844f089a2b544e18ac8812f079c4e1841b09ea025c0f3854708b6166c0858093000e27a44f783dd13be278c50d880b10d9166e0f181e489eb10c427a81e78a8e270c04b83eb07c2194c32184c909960fb42c681e715ea2bf45748b0b085f16141fe845b12e9079e32986430b1a1314265859b03ce10c4573842f15e5166e21886530c86163426284c716062bcc2c284cf1321151e04b83a7077113de19b831089eb270c20dc41b13cd0eb604b83a70772106c4e483ad07d6298a1d6c41b13920eb452d8097098a132c1f68a6b13de297c217c4cf0b0a0ff44be43ad812e0e9c1d689c90837078c04943ad87c20ee20f1c41b13860eb401d850f03c6110454e82371e39078e20d89c303c610dc564441b875a07cc0f1810b0992131c2268ad508862b241ce8dc905f90eb60f183ad089a113c56a43ad875a078c4e1844d15910eb60f180970882110c5178a5715aa399c1c7c5210e350b1e12181fc83c7078c1f483eb058e0e3c2278437075a270c4fa8289162d0eb64f3828916050b1e329864303c60fa42c683dd0216025c0d984c50992069c32784cb058e270c21b8af3029217bc7138ae707fa260c2c28b02858f0b1c2278a6f0727090c028438f886e28ec22789c31491078e0f189c30892113c58642c7812e0e9c1e041e3889210dc57e40d780623c6204bc09701ae0b1c00240d78992132c06b4097858e024c31d81e50a1e025c35284850992132c4df86a7085e393427a81e3158a001c5718687071e2b620f1c0930c7607944df86a709961324287842f1c9a0e5404b86a50472078c242839f07da0f841c98ae315ae27bc2408ad90a8a25c41d6841b1d7113d6512843b087e2b741f58ac4885f07944df86a7085e10d4512442f83ca26fc35380930c76025c3528485085e295c0038a6b0d0e0e3c52f442f87d610c45314393958a2b741f583e90c760a2457142c7889e10dc354409787262b641c98a590ca6190c0d385950b160b1c556838b085e28cc1218687047a025a217c3930e720b1e1c982c705e228cc24282f303ca00ec36143938996132472683b714ae0e4c22681e48727132c2648e4d058e042c0028007144609f453542c7858e13d426484cb144a10bc1c98e4d076e112c52b442f8992131c2cd859d0d4e372435643938e5e28cc0f18a5900be289428582c709ee13d427984f1090a21d4364809303ca18ec021842f06661a9c56b83950e32151c53c809d005603bc07d83930d591b2639786c9146521d639182350a1612142f0853c8e5f296416384e70e37090c02281fc858f27dc52c82c70d5a21dc353871b14660014121844100a22b1238dc2c70d5a27dc3978a790e360794172826d15591cbe16386ad0d0e08dc28789f714b2017c0f6871b0126079431d804301f6027401583971e422b1238dc2c70d5a21dc21b86a6858f27dc52c805f090a194c0db81b30c9e0b1c188821b043a087c1218a331b7a143c3978a250e3603c401d81f50d56270c353859f072609ec31d439391022b5c1c9809d0f8b03b40f487190596150c4cf471b94b2090c519809303ca18ec04e871b0e7309e4556472f94b2090c2d882fd05f2042c049863b013a1c6e0c4808b1dad1b2601d848515b21b0e2878235036a3a7c0fa46b79b7a0872356c4c909961ab2354ca2513861a9a242c5290a561aa4049863b0d6e1a9c218843313ca0fac24246b78d5226fc0f246ad951e393452746a98366069c08581490a5214ac343813f0c9e190c2f785e7098a21fc26488748d4f13242658a611c9a2b6a352c4c9099626bc72689a48d0f13242658a9b1c9a294a31dc4c9099626e2309cdb30d19001e0f28005012626fc0038a3b138a0fb41f78a2f087228fa2aec09d04bd1396251897a883b08d427240078aba001c20e81e5137e024c315861307d20fb44f4843113cd184e28789bf090a2b2452b8a9905da2a342cf80f506060b2436186870d6e1abc102800103e9001e0f289bf0126157400389e707da2b22003c4cb099239342ae81e5012613140d381ad098e183c00389db13ae27a41ef89e313be0bcc1fe8481032e25e42528a0a8c1f0fb41dc455d883a18ac272c50f080d137e4ec89d6883b08d431541e5800a024c31589c1146e27e428781e5143a0fb4506803f07421b9c3428a13036b143c11a81b48667131c265809f07350796002827d13f1001631580050666107451b81e513860fac50a8a0d0a1a0fbc50e83e5142215141ca852105d6280c50281e90b3e03d435486a70d921bac16487351be60c0c4d0824313f9079620e8a1f083a137c315850b146e) (ReplayFast.packedGroup 6 0x295e488873714ae1b2c32e8a93138a08f40648a1b01d2075438a8a5e94af1cdc320864d0a4217ac1718a57154e0c3c044831c954f193432087371222032432486530e8a0c440d080e894af193432085210bd6284439b8911019203a439b81d503ba2a1c52b8aa185622a264348a8388f2259252bc847147b11f447c406994c607ec3208069091701046f2841b03ae365c37f406983f6298c544804109da13a432a86530e6e244406f80e1143601a4245831f14561a1c04e81b9147a049452f823d044e3182245ca1b0e6e27142458089150616fc508448b94b6190432685eb0a4a284424585e314ad01a6146804109da141c27386550ca6321c642826b18ca271404e8a2b18b206e4115852b026601a463e853b00b21c8c6d986ac9513139c320864d1542379420d8365151226ba552c6490ca61904326874500be3c02550c73701c2037c4888523008213b427386550ca62a8418f8a2b013a06e4099806907712a8e43482b1108d2a8639b864d0c82010427686490ca61d1402f80b31e012a7e49282a7104d2a763ee82bb11f90ca619487b8951f2a3c5e0826919e92a6e5e182831aa52a4e77c8c86951f0a0c1358ba4951b0aec15487e70f5611f43f54a898342012c05f8a1d05c60074188821a9397272c15c82bb05521f8a543cda31a82161c69f4a8591be102c4724a8395060ac419488689507211c19388e69503019c10d4a5f908e239c18c88d69423284415882b512d51b2e3658a5e8d731ab435c82c493b313a42738df713b203a253bca77193d28ce04d8a3294ff3b5c0c783f094fb1a1c1af8dc494f7209c15b896a948b211c47e847511e5283e507865c942f211c23c88f8935f291415d82a9056a1f3a39bca170e6e0ae44d74a599492296453c809d06be3b5a53ccca705062e2a53bc26b18d124464888a7585720aa415a88c694e3291c4418479132d29be435847912cd296e52d8cb29223244447382a5119d29ae035821894cf2cbc1158b348d1f1a3c03a4a6588fa1ee2531c3a30785297e63982691725296e1358c7094b3329c52482830d0e2e2a52bc26b18e9288e0668a2294a714ac20f86b50a751b2e141826b16f919966538a4905060a542ae8b8a838b19940e286ca949f0adc4a9840d12c92926653826b18d5291e23d847710f928ae0d58a2b0531291652287db05461fa2522c2a70566233a520c7b9054e214a51eca3d035e3b3a51ec6550ca619340dc8ecd0629257e4af849d12d927864b282a5123d272e4f089ca92230ac41518910942f285c39b87da80d315fc32a8653076a019400e80689473161c6bf4a37947228da364cc390d92315251cc58b0b12314a51bcc470b0e311251ac5c70242372a519c17f017d01a60348e871bb20a62518c05b1b5d1b2e18386cb0705122e24585e3196d28be320864d0b7e17aa50dca0f143632ca515c339014a3a1a513c21b0531283e2c38a0e944b026c1a24a23813a0a6250ec1a3030e371414c40e3835e038a4ecc0cb0b0126e666c806e8837076c6f241fb83f626e41408c9704d60a041418641071213a4324864d0a4217ac6968bd119fe1a1c04e825f052a334411389d9143a07e4508831b11ae0b3420d4a1d83f2239a4ecc28113b1286e2c48ca4941700d45054a1981b6324250bc2b70566239a505c06f0d1e1cd2500c15d068127662c48d68939f391c14c49b983f635dc4e78cb303f2353c1c0864107121924318827f04ce2f9c68889c519ce089c4dc89cc939f1484659431f81920a620fdc4e903f60a04135831f0a42274c633809d04be0a5412389cf19210c7e0fd826b0502161c27486410c9a17ac18f89d3193631e4633809d0bc608f412f88fd13a30a54123431f8a4607e432686410bd609ac140858707120c7c11e88e711fa0c6c19385e311ae211c6818129138a0c4a18fc26b05020a0c2c384e90a0e348c5db8ceb013a271412f8cbd051a08ac4fe41fb8c820e2427481fb0a4232644e98c8704ce08f41c08c73013a097c14a8247141e239a0fdc641071219342f581fb1932321c65b8267047a0e042f18c7311d225ac1238295142d07ee0fc8a1904ce19243208631071207ec4ec823d1416271467a41fb8a46193432085eb0c9218c41c484ed0caa194c15c82bb05520ad450089d10fa6231c474815d1dce073c06482950682094c0dc80ff03f60b34015812500ba0c7c6618d3914062d2a50cc64d0c8217ac1c48d7b1a5e178c11e81f91421285e15c82a91225284647e82b911d1283e2c58ca6941708ac11e8cc294130324502c1cf01d5280e01a8055083e184e309806e94030ae44e88e5511d60d4446d49fd8a5627f24e7c58b09d2141c4e9826b18ce271404e8c5b04be14ac115828d139e322c4fec53b0e461cac6d986eb1b760e824e7c9d307d60f844e749f78a060fd24f5c9d9056227964b6835b1155276647f835711cd275e01c89b193620e824e9c9d3050209fc5c949d397060a0c64c49c589d2139c4e249d185720aec4e6838b03b61f7c1ad87be939f19243208635192a32642c3826b18ce0274343825f052a316c11589b911fe22342508e7311ed2736475835b111527260e780e2938b0a5410c801d04bd270614a825c937726ec14082671a1526ee6b5826b19f126e605d8e411caa239c4d7c2bb0fa5101603284049357192477149a783e23aa216ec4ff05b9)))) (q (q (ReplayFast.packedGroup 6 0x2af655180690a3a14645178a59153a0ad423e8aa4957310344774ab584f62fa2558c58b19e609946424aad98ea09a45ca4aab85661f22553c2b310412a9615d87d8953b0ad454e4aa38c82106c2c0447388e623d2549c8fd0566209a542c2e105f92a0e5ee85e317c129fe53f8b8104ca2e9253fc27b04d23192531c821054e247a52cc6410c9a17aa52bc2a905761faa4ecc2bb05521f9a2c0c9d90b02296439b8a5701122a8a52bca5912221cdc06480690c82295c03485190c8219342f58a6294fb073c7314a6394c629642c082b1147a2842531ca590e6e2444064858100d2190452b8a8294b316044ec808b011a296452dc7b9056e21a252cc0690a32190432685eb0b0227640458a4f88f629ea515c327063224fa2c0c2b90b021cdc48880c913b201a428c86410c9a295c2f582b511ca0224420847d11d1160615c80690a32190432685e90b02276404682bb0cca11ec3d84581945601a427484e70c82293c2c080c914af13d41f78e34949f077432080cb1d5603a2515c9d900d21464320864d1456293c2f58664949f0aec15c880308fa02343d84a2f840e091a515c08b13b1289e1668834862b06a418a49d980d2146c1e149c583820d3c72249c189220f6c0b18e20937b19a46f186e4933b25ac399c86908fa25921d1c3a305520ae442643a390d20a94429418d8172049a034c4ef0746063403481f30c37022c126452d824e0c44283c103037113de0b4816108590e8e0c6806903e619041d18dab0c36093412384f7052a06846f289ca891f04d418943a3831a087c03484e909ce19042478dcd133a1ccc13c827d04ca0e8c2c0855d148234441fd85070a5a342c37386850e06150423e8412933b0634034848f09d21ccc020827904fa09944ce8d6b14fa342a4cec58b1b3a29f4688448f933a06344e089cb00d2099413e82790747087c1d189bd051a141c4e28297091e293c66949c5997634444fe8d06937b0e8c10f8507052a14b468386ed007e26f24e0c069031a09f41d1821f0a0e101c6bf858b1b0926760c680690e6707cc126452d87461b1c68340dd8e660372245c52d13390636245818d1382076c4ec49c1831a01a44e08069122209f40c6848b00d207cc283828d1b5609ec4e28b9f144e0e8c5ec89fd0cb9289e13d80c90afe03a45ef81dd144d23de0e780e8831b0634245806904ca09f447b80d309d2139c01085810aba0fec68583a3082a341c38186e70d8d23de245818d00d2099413e84e900421574685858b1a21166e0aa8ec11da10636245818d09db19040df418d80d2099413e848b031a08d411082330b3602cc0208ce709da2a922cdcb43138a2cf20c6c069091624440c68a2f14ae099413c888d14b223e406484ed0caa194c05980b90b3628ac0dc8133024a23cc23988468b3702e405980ab09da195432486530c8203ac3a2805f024e00ac0dc859b02c223dc19a88dc94b303845314a578afe099413e82b9056a289c4728a57019213b432a8653016602e452c81ff145606e40928133108211cc4704a599a16271466e4a5789d219340d08d0b138a1a1c19b8cdd062a347c46a83031a8128be488857f051a099413e82791a0227146698221145e23e44468a570c92190431a8d73094e23fa52bc50707d6293e6ae89fd1aed28be6b58a2785722a120c6c0bb091505d625e818d02e91cc63988d9d1ad11cc62c3858b1ad5122e034848b0e622706110827d1b5609ec4e28b9e8fa319046ed4731935e15fc39b86410712053c6f281bb03a20d1c39b835d06ce27042e0827d04f60aec3e887d90fbe199c738461b84f209f413d8bd28917122c0344525894e2654398861a82ef129c4ca8deb02ed122e39b8641071237944d7835d06ca06ec1b383470916053c2bf8525138208c4119827d1695270647787db11fe237444688f904fa1efe20686b18bee129c70245258e6e19041c48de5034219344d781a309d20d74343852506220b94180848b06fe141c1d182b50f7e1ac435786eb0da21b1c4e08589144d270669c8b5b138230ea513c6b10d5e1bac36886c71a662d6461a89c182760caa292c2990caa1494009829c8f7f07d41328f148b830ad415d87be8a4b13a4273852506ca29f405f801d019a289a292c6550c820e2c72a81a31b8a02fc14c801d053907ee7268065053101a632081fb14c601a42e08de5034207e429286cb048e13de27484e70c9a017c14a89c109ee0872292c1f909d20104320841b14fa37941d1852514b6091c37f801d0342053c52c8a2514ae139c32682e7062208742bf85e712fd2896320864d0bdd27464cb888308e6263a2e0c06914c6022c2e0806903f21b2c4e889ca941f0cdc1b647ad814e0fd22e0c06914c6022c0fd8a6300d207e42e0466585720aec40345c19396091c14a8a57141e081c2748a1b0cca02341d18525139615fc3248641145e170417387ad09ae0f940c78a7f144a0db23d6ca4f12fe1eb44024a57990e28761358c64941f061c37f809f004606844e5857f09d6193404683a303c20fc4255842d0772119c72649cf82c201fa247c6550ca628ac0208a1d1bae15fc27684e90c920a6404e8dc514fe00ac0c7839b020a123a034ca6303f613a4320806914ae053c6f2841b0346075c4d789cf135e2a4c2bf865d141e08f447787db11f2103453c49cf808a0c8c047835d139d) (q (ReplayFast.packedGroup 6 0x843208739038e006c0a785790afe19042b7819d117625f44cc88210e2a06f4261865b018624f41c483730b8e04841ae8ae31299185613e827b16ed071e01081c70e2a198415d801b0afe19042b7814f071220343f8834706ce0d7426185c7104a1fe438e855b0bee1cec2d98614838f0ad400d814f154905de19083271269006e2bc801b08f21ac4441417182e20a041338cf482e333ac1358d2e82db369c70c41539df23bda00dc16d056a0ae423b801b109239ec435401b88ee199c15c816d0036140427f85790afe05dc50889550116102c0e38759115a16e407380ab09320d8c4a48153021a05c224cc6490c8218c41f78632838f0ae40bb8477003605b42bc8a110afe2554205808b038e0324324896f0ab62814456835b094e126470289610bee252416a816904960a541a2476784fa0994609474d86c21d323acc36b17c11d4e171824c8e9b0b5450043bb88e223820bbc02102db133425e85790afe19041dd874d14f62a4c4bf8983104e220c6f283890e2a030c0e481d1068e24fc4608373024202b41b3899b02ee265409e816c8e9b0eec2bc86b1899a291a1ddc4cd0af215fc32082bb0d6219944bf87bb1bca0e240e381d1068e1f2c1ae83670ffa0eec41546b185760ae42bf864108fa1ec43d98de50712102c0dd81d10f4e0d1c1ae83670f5e1ef41ddc55b0d61006e3bc801b011601a456e8e11072e0e641dd401b8af201a432087670f2638443b4801b0e9a0aec3c283210ed91d363a983210e99006e00d80270af21d643208de503a202fc1c4857b00d20d741b3826116222a3a3b4c7a505761da23c9c1ef03da0a640d18de50efb1df43b182b70f211df615c82bb0ead1d9e2bc864d0e2a1b3470887598eb21e4c15b87668eb30ae415d87588ef315e40348a9d15ba384401087790f260ac43be4779856a0ae43bc4a9d80d22a742bc873700d2190400c81ef03da00940f5829903460e2c1b28367017e2c443654a9d9c220e641cb8e3707791b360f781ed03e23b522e0c5c10d991f7e54e8a92860f0c1c15a82bb0fbd2c063208b0098d304a473b814705d20932625c3ed0b21311e0898146965f15cc32482d5165d30d60d0846697c302ec25c8f0502b6056403f89a296b737cc0fe804501cd2cbe597833f02ca097a5acc1af01d12cf62ac8590967719041ae8b2f166b067c1c54b2f8ae619241a0834303e20b5412f8027107d2c560d780ea9627190432685bd0bd52c462a4856c961f07b40f8830e961315442ae4b058c82106a580c41b12212bfe16a834095f312dc71a4af7824a37ba577c08b0d812bb61038aec82e312940b84aed85a20c3a1cec39d0732118a575c1f1073a16b42824ae38bee054c6e547159d6e081c38a4ae185a20c4256fc2d11ced0b6e16d834095bb07bc0f6831e95b704cc2344ad98b6a17aa56bc5b714b12b3e320873986ce0e2227dc73909f52b1e5638914910b2b3c15b8a4911092b3e5628a4983b2136230bc61714912b1644282a7121d12be257849091d7022407348d38142097a3a0c741054a0a8c4754741922a0ac4469461784fa2b122fac5f502aa185c0b9c74102e52b1e2d98912958b342c1328ca6957b2b141518abc958b243c15888cc95872144152886695832b0415882a310992b0641e82a510812af615288e495632ac415882a312252ac646882a511d12aae11a822116752a8e5518ca50442336a553ce691cb528d60a98a34954708d41158c5c927708fc114823318c11b2e6d586ca910b200c430c2a50fcd20de3d582a50f611f8e2b385908cc7198c41b82b105461f8a41bc6630f9e0a943e9466385660adc15388c680d301a42c8856700d116061b28ea080d319042c08dcd00d1067655388f880d324ec0ce858100d2147428c864114b2220c20d86410ade1ee452082b3108e28bc1c4814f10b60d1c1ae836706ca21f41b985c710c2221441b866302a617dc0568174927716043208dcd0b02190420d893a951b0ad4154883c927706742c080690a3a1564273864112762a3412682470712053c6f2807b068e0d741b38365037608742bf82bb0f6e1ebc3de87a70f6617dc253840b1c092a360ce893b00d214642c08a590a3a053c5178a8c92770ad415d87a88f7f288c743419d8b02053c0ce46cd95562232183c8ff056620a20cecaa300d2146452c8ab1033a298c23e8a9e833b2ac403485190b022964551851d0c8215fc3df882112fa2a9c4cb81c30986030c47c8a2f048e0e2449e81ff06ba0d941b98121060e253445d86cd02a606723dfc57f156201a428c858114b22a8c28e85590c8212f40e38abd145e09341c4806d068e0d741b383650f7e0dcc090893b104e25fc4c1899b1182030c4ca80ad02da05da49dc0690ab22a8c558857f038e14742c08abd145e19041c4834706ba0d9c1b287bf06422b023dfc7f31276250449687bf11352b0655180690a32160428e8abd145e0934320838906ca0d741238295010a04e42758a7f1dae008c1708abf823e0bf255ecab100d2146452c8aa308fa2a4a46bc32111ad2ac6034851914b22a8c09c8a8d00d2146452c8aa30a3a2af45608ac3048e0a5455882bb10460c843f84ab18a3a2ac455f4ac3856a2a92560c57f1546160403485590c820e241a3835d06ce0d9456081c7057611f43fe882b0d621f2a560c47d12fd2afe63f826519dd) (ReplayFast.packedGroup 6 0x6a42fcdb1077910fe60d8c2b087e308a42dc93b1556299a42bc5110a1a32ca289c50f0a26145c6c242198a5e0862117c22f1405215642a84570882352242acd3b088634d211cc0490ed9088e1118b531666089459c42238446325c1178c5a8447088c11c8cd090a30a94464468f8e6a00d4347465583e219523d9c5ad0f6500ce0198074834b2d546bb8c991aba00d44b88e830349213e1a7892a9097212c454484d94f209f45ef827b14f1212e1a78944906f07ac0fb802a82ef05dc434483194de20b623d882c84df2f4c680826f193120be1aa8349114120b623b8866902f24f418c887c8feb0d541a4889e831b02cc0c647ef961e21c236ec9950dba3a5a3f5c08d04951f4608f82f68cab195401540dd81ba13423d9c10708591866166861906811ebe5758f0c8f4f1e9c4ee832706421fba3d3c8070f760c643fa47978f2e1e9c4b582ab12491e9e6cc8e288f2f1e5c41347a58f4a2adc3d882ad0f551e9643487b90556214a3cbcd99100d1e4e09c88168f1f20c418d882e8f0b217c18d88568eff309c2c58c208cab195432980ff0a0d1de60b289ce8edb03f408f476993a21db43b4887c8edb11f423a89888ed311c4439475f8b0e35a23acc7590b16161c5b2475996c616245b4473b90b60c6c43447219456218a098c1311e011ac635888a881c70684071471d92da22ac1a989468e1f04c416e439d873a2b6a36dc1a116291ac645d82ad11251a8e2888a0a8957195432486530c821a8a013c09b013206e200dc4ab004e006c32086b10af2373439b46b18956009c00d86411b9a198a255c01b004e02242558e59160112ae00d88eb0112196c2c84027803619046fa80270c82006c6e684ab0d620adc15c882708ee13b2358c01b0c82373425586b10576199423b88028d63006c01386411b9a25ac23b89648957006c3208df509551a8e716821c8957006c0438e5909560ae400d80270c8237344f082b9054a009c23b8924895712ac00d80870c8237343518e59121d1a8e00d84ab0d461ac236cc125188e00aa358c01b0c82373423b89128d47021c72c44ab80360a343208dcd004e0aa44b5847713c105ce1718344804f006c5248026824309f468040278c82006c6e68579004e071c09084770fce0adc56241218af20a9423b8ac4804f19340ea808718d215d42bc80871cae031c10e824a8037006c01381210c8205cc20d83a28243006c013812102e62c1456041218d4605ca013c173004e12ac15281210c82106c23d896a8c3306a41884027804e05cc00d86410c321a8e04585910d43039c32dc3ed0785186620d8ab08bef087412345f58046047a2c0cc11182a178c60340279d0a009a2b9c19f1d5d009e0b986410836009a0dec1ab0689009e0b98f09004e12ac1528173003606f423c88a8837b3a2c0cec4791579009e0b98f0900d2006c25582a5004e06742b98575068e0d3c1ad87970f2a252c5978504833b05cc01381bd09560a9400d80690c9211f44b4878d0f1e2af432d84a90b6620fc08685f512ba11d44ac84210116164407383ef033912ae090801b095611ec49244ab82e6006c23d84791e1224821edc1a116b106761f383da82e7006c320817306e61ce42558173054e0aa43dc801b06e61ef42c087a7033a05cc25582a70f76196c15487b900d2006c1b9855116761eba2a8c4a71d32154436d82830d462712255c01b02e60dcc255814f10a112ae03487ab0576214c1b986410e7221542558581105912ae2bb884f081a02b425389950e1e1a844e28b3b10950dce41b82a7056e21320b9c01b0956053c00d84ab02e60dcc15385c788f2208a2a8c35b1d3236b430c4373803604841b984ab02e62a7c3f5814f003601a449489210aa2160444b45518aee246c20680ad094e26543878b3b0d42271448544ab88f6071a1b9c01b159e3a144e541c7838e1fac15b8912838f0a9c152880682e7053c5678027804e006c320847702e6106c2bb82a706ea01a4320856f0c9a20943af875d101a196c41f84c31bb62cec3e38de50ff2068474c85f715c21b643f885c70e4105ce23b81210036190420d8a62804f190439c802682ab2fb41358bfa804f190420d81210036009c19086411bca0684034815502e611f448141738c9a2c3c570883f08fa1dfa013c12100361904013817308fa16044494027804e01a42b781bd02aa15dc59d847d0fce248c48b8903120e196c2fb84c301860dcc51a40278c82071c0b98581004d071e0b58155004f01a4320864d167615446f28389161e06841888ae105c625ec41f8027017e29fa0b9cddb1129055623e891e8243006c09081551d121ac20aac1c70552006c15c864102421ac448a8e3515f212542558ac7112224340de835b021a381c0aa81728aa3154412e41c78c82006c0e346b180360aa415c86b108f2243a358c641038f106c090c5831396295c23e814f13b1006e2bc801b0242071c358886910fa0adc15887b915de211a358c1c70242006c15a82b9057621044338aef0f61198600e80cf1d0d13b64b282b71041071e33084ed0af2071c0908a4e8cc3071c00d8579148e265a0e3c01b02420ae40e384ed08f6259a0e3c12108f61992090c0210242006c2bc81c7029e21f20e3c12100360aec0cec14f0f6d04862bc801b024206740a78996833b008415d81210036053c41141218fa2))) (q (ReplayFast.packedGroup 6 0x292463f477f85ea11343bf4a35945634fc2f28d8d147e329417a844d188928ae1db858b145628d46428d3714930ad42034a35945616242c583b70bca28d464e8d871b0a29242c4858b076e361428c858304ca204c6824a498c5209e46ad4a358bca28ac2c585df149228d2527c951122529262198445149228fc65a4a49947e32ac7928cae947f08c42034a358b12286c5a48406945716242c583b7145636546c282f5089a314a516c2431b6128ae2ef847b1456022c13b4a2b8a3a01140fe801b011a090c2c182a905760ae43d587b105361ce44094a1181b22fa417a8b749417344c17a8c10940b21f46d88e171ba63932501c1d71dda3c0a0ecc89703b2023a500c0c9053d15de065857689a3173c233449b8382126c26849f38a9e1a1a4f4c129150100362ce800c93c30d1c13c89d293bb03545ab49d983ae1bda242c4851c9927562d28487085926de103829e8b3712842cd48798cee394a28bc3270a2d1aa635488791105232615d87ba910f132475146a98d5221fe33685690be120e633689f28d53275443586a9056e1eea354c6a91072032453e46a990f21aa4441487993aa26da354c9d9110e27544358359119221fc25386a90cbe277404580e70156278443c8b3d0b3527860cf859113560fbc1f3849093bb275443582b1109127664ea886b01920ac476c884893ab275401087ba93ab0aec44189d180363a3a464c8c90f760aec4418923056e21aa464c01b0b2623244414593819213d433c8f0b07de164a4dbc2b910d5232657782b51091118623083b4830b06146d081cd1dd223224d0c7211105255e021895692ef01441de494b8cf60e2249cc60515fd241633d8eeb10ab006c2ca481581920c7c6de81b90afa2a023b2c3651c351d862de85ec8de317442f7443f90aa10fa07ac0f512951a065f386518bc62faa322c6470681145e19085b31271145628b850f1a6d141e14f8910854307bc15044859b9e36c222bc37b025a141c1e3c5d106210cce167830c8593068c0cf87bf053e19241a042739d4e0642102c08d0295014e0298ad1050609ac37889d480a7014c74a827280a708145548e950a2a29cc134800903fe091c0298a8b159a0024322837b0ca20df41788a970bd62b4c18185e31209081674a8a73040a275471782651459081674a826914e500362958303045a14f43918db301da081400682c8836f0f1c4db8457147e194c0db8643034e16543408761090a115c51f80511be613a419983f08ec3194c321859508ae28fc1e389b7008a06dc0d3884b0d03090c14f8de50116272a242caf50c56162c32986430b2a06dc26284c9034e27a407480d9104211ac40a43c788ae28fc002803112ee01b44e8862b090a2bd432981b70c86069c26384cb0b2a03ac2c5823f01b6203c3b0876500de206c34686970d021bb439683c712e226845748acb07be2c2a4bbc4c90996015402b897688af115c04b862b044a27642038aca93b327741f689d888af115c4ecc27b13d1115e22b827d07da2c2a22bcacb13b2115c58649d98c56024c4f489d913bb09f458549d9890a0fb45658af5007e1b0a4e8c0f301e22a4443b8afc8b1f19ec2c749cf86fa15f432b49c5907e16524bdc2e71ba512b6256887482cf059c4bd49bd85e20bac1a0499f8ce619b42e1499583b60e1a4c4c81712c9261627785010b8525ee0b1802a89a7165c2e78c34896b19bc25a84d28c0f05a473e46038c06181c28245778aee1aea2fac0190052047a261c0150be913063368592897f012c05f44bd898612fc26084bd130a0ebc4bc48f7816223da4a1c6ef128525a610f840692c30274015495980de1a5c384480b846e202a4abc0fd0055253633c84d28e4f1c14393494b8b3e0b224a2c6710711250e2a283cc8397072c4de493f86f6174432b493d8af2238249dc0690b2924ae556827b04ca2eca494cd9b0439248e33d8e5c92430cec76949178af236e448b829a8b570a6c6de80cf043516a62d585a90cad246e0668dbc922f033413046e98e0a1ba22d1c5a30b42195a08ec115023a392a463c5cd0b9614122afc6771bb501d6339855f0b962b62039c6790b29000603a800100e50ab615688cf0fb60aac47347cf8a9a0e6a156c8c705860ab43e748c7918e0abc3e94117822e04441be8e4b0372056c74649139e2600ac725805f053d243e47487dd058623f2486c22104623302150c1ed054113fe27f85011e1e00aa10bc519042e15b2485c5a5084d241e15b8826920719944b548f189ce13c42b648c98d0e232413048eb8a9615b204bc0970c5507660ec85978cea165a470c6730b2923260528196916f08f41158cbe914b22944a1835312ad0d361a688c284330a5410c48a7894a125c45348ad894a125c45b48578a2e215a11cc18b04711ce6338873891531754570489f8baa2bb244bc675037d224e2ea8ade8e9b18143a6448f8bb6123a43ec53514d521c6303899e890712fc241462785ee18a417e428b8c5a189c17f4277808a212a137c26f04eb09dc1458275050e2df213bc277170609c45d34277851209da23ac8fb11e211d4422473f8e7e30dc22684331899086602f8218880f145c203484b8a3a07f2239c473109211c4421447388fa11ca3fac46f11e10a161428bb084ef09dc1458c668c271fd4425441f883e00bc02a861290cf049471f48639626) (q (ReplayFast.packedGroup 6 0x28dc17a8d8c90b32f9c2c48bdc89a716441fa83f9014e2164467808d10a611ec2378479124a247448f86750b9e134c4ea85e890b321641348c711a0a11342258a0a90b32e741478bae871f0e641c782c903d60114725438f871e0a7a3e9c2f50bd90e3e512801a859332cc030839904d619746388041013a07bc0154227844e0e3c3e9822718c2226c13e82c88fa7089c3e942c9859208ac11a8c62859332cc1108ce6844f0edc164844b044d0b26164822790b2089c1158d3690b322dc66a42c98592113442c823d198a0bd45fe42c9844e08ac164489b843e09dc0bbc7d3071e05dc63042c98592113461342c985ea0b2242ccc0105ea33a242ac67313890e3e113838e907b0a7c6dc882d80d22c423e9c23d071d1f462a7889a8d5708ac5c845a7900611c43ff44ad83460a7a163c053058e023404480830076169c2c88277071e15843f184ac8b4f177c00d8737135e3c0c0eb835d1bca18fc5018db1071e0a7c14d81fd09b303344fd403b8efe014c1638083011202342ef839900761f6c00d8737135e053c78185a711f20d741b28ec70b8223bc056840d177500ee3bf803b00a60b1c0418089011a177c1cc859113a2006c13b8663080e0c9428c85a70ac21364256c5350959169e78989511dae049408c8ddc895b27a425642c78efe050c1638a46884b299441042c7858e177c4e881430b4d0ec61cc83b1025e10922d3c47b08ee2b0a164c44b1aa10b1e2c885a70a3a0b242bc86ab019a0b1c14f46ab8af2165431f85910b4e14740f582c9028601841cc89131e0228b435583b11c4d1c2e2ce82ca8d8714344fe46ab8af20e646dc829b035e01942a7842588ce109428245a78592177c4e8814300a600ec1cc85a70d56087c00d82470a6a1b0c4a889130b2a190c2c88407064a146438583e708091c2e31f812f08ce10944cf46c38b2a190c31f82470a6a297441d808b00c20e6452a8131013e026435d83b51b9e117c01380b503c11aae2d382c90b22050c029803b00c2023c35585d7071e3b6c2038c5918ca0a3c41e847d11991aae1cc81ed10fa36c42bc8e5d12a23bf22d3c2c90b22014c01d877f07321f8c2b084d903da14d428285a7043e101c19285a5086632022d3c061011e0f6c25644d9871e101c5c08c8518b200e4286852b136112b61cc81ed0a6a28ac6d842c98bbe27442c8814300a600ec00c80410086011404280810ac21f8c16484ad071e0acc15884850f620ebc53644ad880e2e0463f80d90fb211f43d4438f82ee31641158c8485930b2417e8aeb076210aa164c3990b4a267c4e24177846a24320a1c5df028619e442a4143829e1334029803b0efe177c164847b08da10cc2268445089621a443984b5028605dc290838f057a101c6418c8104722fba1c7c76b00c20e643dc838f01660f66640895717dd0e3e20386c7046a1b9c69f8703082d0c9664285e119110b262ef847b08da10cc2268445089621cc0a184b502ee148428c815282ef169c2e185a10b4a308c2338d4500860bd4179812f096e1f420a1cc2b1a92353402184b70ed9014e01d8a3f0bce014c2f2814305d20bb465a41438bca014c0a18bf905d631520a1c44d0075014e01d805318ee179469082f5089a305a029c03b00a617940a18177089a30bc1788c5482ef11345fc41438bca050c17a82f3192d050e65a82ef1af1014e315877f00c20e641a3838100a6010c16482f903d605dc0a18227064a14d443e8a051b6208646e98e4d080a3b1c053802b1e0203e432243258bca33a20a1c2f903d62944021810b0c56177c0308399064a023c7818113028605142f287d30056009c5088d8c864b02244ca88e7064a164471783da864b239c18e8591061a147438d417780a6010c01d877f011a0d1c1c085e50866364407e876d1c3620b425681d3085213646e981768593014c0218381068e00ec3bf85df05ea0b241c7808d07b20c92313c2571b790f66700876d1c3612b4416438f85ea36c46e98f23064b10cc65542c98702091c630822706060b24247830f064a29141a9c63f0c9a1652164c34706a62352029c381068e00ec3bf85df00c20bec17b81eb008a148438d83d9089a3004113830306a624d446a808d003621642ca847d0cf224ca01dc77f076e018401d8d370bca361c0298c9d03d6011417a82eb05e2148461c8d1d1ab61c6c09f838119aa0f64113830306a62354046885880a700ec1db8d370bca361c315805300c20e640f982791ab60b9c179827b04ca09f45eb8d051b0a01040f789f3013a14643138edb07ce0d8401586ff102636fc6e2808b0bae037c082848480770edc2f385e11a7600ec17382eb125900ee1db85e70bc234ec164838f076e179c68b85e11a7634cc63d8235146a0bcc60d803b01e21c2c36186ab09c203b4165833104f6099413e8bb919da27cc69c4a358bce0edc496c92d18f50b261db85e70bc234ec6998cbf0a560b2463d86c30076306c179892d84f2348a164c2f505e21484164489b81ca0974050829e85930edc691804503d601841cc828104fe099c0fe8d39177233b40458edb1b8a0b24753846187de06521a9c94507120e1c70d863d0cf6067c44d8341125a0d4c4a043d987320c3418781af024e193429885a108c214141ec86ba945722a4282477f876e28ac3bf8d7d0bce34ca3bfca2b146a17842f38d430efe) (ReplayFast.packedGroup 6 0x2b4253898312fe030c06e474b953e209c00d83871c36068c4608dbd015a0d6c6e28bd304fa2e0a38dcd7d0b123612296c9511dad04d615f8061073204d401c8017004600a404781d7024a14860898148826b36c409a84678cee1bc209acdb1057e053c2c88061026a18fc2ed8de503ae023c0218768826b01846d882bf026a0054501808e826b36c415f814f0b22119c04180430a4204d43b4452181f20afc23380410d9636c418882cd076e27da021c043010603e450d8a87146e08c409f877f1091119e03085351bce36c443e81ed0732023c015812703ae1d2c0a442bf829e0ddc1cc80810116076c20d863f0c82190c33b82bf03da21f46d880c91bee397c4a8852d03e50afe04580890b22089c01c82bf150e11cc097846701fa28dc09f82c710910afe04588fd08ee23e207cc59101f2022c15f8521029e106c33b802110fa089c1568a3d11f9148615f80f901161644163852111fa165e158896a8a43164407c82bf0116022402280610bda148438d822710e50afe54380f90116022415f899500420bbc546813f146d0afe42085970bda2a1c07c808b01120afc09f8a3705de1cc41c082b511d10afe43582bf1091210654380f90116022429082f5146e0bc409f8731132a1c6c1c0822710811cce21282b70e65165e54385e71b2a17942c48d8c857b0af44874117839a045c0a442bd857a0b0415f8806857b209c15e896a81f3164407c873701f20b1c0f585910732023412181f90cca17b42db82f505e2165c5438a370e6204fc1c082bb0f61165e4e58e11053e068c2cb873d95120adc3dc8479104119964818665120d03e61638591076e22dc04682430072008c46480f901f60bbc17a81151d760e1c1c485ed034618f4320829f0682096c54f873d0e6123262c888d5070e0e240d186410cee0a7c46448d58b220bc41b2835d0bda3b5c00d83f50a060a6c464ca9f146e2a1c09f88c8916f0114030808f1e06075c2a382ef029226bc00d81af025236c414f489b913630b42258c32913711342278d5e90df041423ac1f301d111ce2398474875b11dc23588f4871f34d421a8d3a855b022c0448846831710cc2228ca901fa2fda051c2c711f900e6113818b071e028c15682830a1a09f42c58039088a0eb45c78c5f03e627f41478c6e875b0e3c225844d0866028c15682270316143401c858b04fa0a0c1d68dfb000621bc5bd8b95171a2dac29589d51c0214ec5c4847f12861c8a437c38f089a10cc05182ad044e062c13e80390b2207cc135858b0a1a2fb462b8c6d13fa08e414688b6875b1b9c342826b0a7614ac5bd81f318ad0ab60c580a30b1600e41c7850d044e0ab4631852b0a761cac37589a5172607cc639828f13f90ab60c580a30b160e3c28682270d8e1b9c342827b04ca14ec2958b9f03e632ea051c03903160e3c28682270146337429582ad0a7626a454342ad8e561bac44d81f30c2d028e28682270b0e09f462e852b0a761cac375826b18d607cc4d28b8a80730eb41c780390316161c1cc806103d601140158591044e0edc46a886f11fa028c43980890a8e1f4c14c82ac90e7023c44b8a1690df14342c382270a821cac375844b088a10cc2268dfb0e0e0edc046808b11ce27f448e847908d61ee4439840d075e21ba48ec2a7082d243629885cf0769239e4738ba1180a338411c8ce491cf0bd4178828117fd2356113803a807300e40c583ad073201840f5804500560e3c13585e1089a1f4c60682f51a191f4e1db81f30f5900e60c583ad044e0e3c1cc806103d6011401583b711aa00e404e82f1137500e62c3850d0a821cac3758039134a2e6a01cc5870a1a150439586eb0e4636cc1fa80a7074200e43e98dba91ab0e3c1d6844b089a312417782811ad91f4e1478bac875b0e6403081eb008a00ac0c5838f0a1a089c1d68cdd0a561f4c46a853d0e561bac44d809d1a16099c6b582f10896363a46ac5e7150d1f4e0c583ad19ba14ac1c7850d044e14ec39586eb11361f4c2f38d40913714344d28bde8fa70eb466e839900c207ac022802b0b2202745118d0b04ce0a3c6b5892509a70bc42f643ad873201840f580450056062c1c7850d044e162c26983ad1136150439586eb134a2e7c04d80990fa5226e2f38cc28fa700242268433088a300c66f889b19c5134e0c5858b073201840f5804500560e3c28682270a5614ec39586eb134a134c04e89fd07420a3c01e8c1308960bd468a44d3889a112c5bb82f517d50e3e1db80610732134c3e98d0703de07cc5ec827b071e327a3e9c3b709a61f4c1328c9e8fa70edc2698cd7051e062c6bf858b044e1f4c1348bd88fa70e6403081eb008a00ac1db85911446233c04688531a7204fc2f38c3b0fa62492269c18b0b22089c1db80610732161c13e828304d60a042698a77175233dc0f5804505e200ac2f68d09144623f40458a9e89a70edc030839903de07cc5c2838f808a1eb401541f383de01841cc804112c1062e0c581f30cba062c03083990082134c01581ef071d134e04e838f84fa0b261328d108317089c1db838f10b2134c164809d11aa062c6c2826b1a0923562c888b7811a02244d7418b813a005422684450896062c608826b18a5062e08f818b05ea364a44dcdd1047121660308399059207ac78344d389a6286c42c83f5014e226c2c482691a21226e6be844d0896))))) (q (q (q (ReplayFast.packedGroup 6 0xac40dfc4770fb1058e15b883080a70edc00180610a6a379c01c8d81011e00545388053075e1a920a2c80705621f72029c87d0af2165424281351c9a117c6d8863d124607843368a5d05fe05140b184210f9e014a0c5c5c70d51058e1b684f703720a4c1a24145859a0db209ac5190b4a267a01cc39900c207b452e85351bce02040458db110fa032409780030072076c20d8df70c820f9c72f8dbf10de1212097cea7039e06e407480b1024d00e6045887d0192000c01c81dd09aa0fbc0744039811621f40648db10102022403081ed073204bc01c876d098603ec07b8f011b9e0f1c31f864d0b2a050a097c003011609dc6d8808100c204bc09a85d1110104d603080030102022c13b812f10fa36c429a8de703da0e6400d8e5f026a00ac0728161144d050e3b482b508e504d66d8887d0a6a094c05380a51d8e10142428dd30f6617fc1458490825f36c443e81ed073204d42f6801b1cbe04bc6e98dcf020e00ac129836d05fd04d643e80f9019236c429a81ed07321464282856d0baa169471982dd090a029c2bb412f9cbe14d46f383991c9a101476380a7134e0bf2088c487097503e62a4854f1cbd014e25d83f280870ac415c88f8807300ac47b811e80531c7401488a106b2253a014c34b0699009e47c8ab90fb5005e1548911029e2332001c591026a000c00b808b004e0b1c3cb402781f2005c123808d043e081c0138111150d009e00b80f9048e081c0468003026a164402980f902a600a40138023002e02340458003026a16441f286651dae21d43994029804e008c00b808d0116000c2c883b707ea0fc476b84b714e1009e00b8085000600a41db8061073200ac725801b02c5005e001813501f2164400b81d9058e165a00bc017004e36c46e98003026a0edc01c8a87057e113451b82c705ca23a41c087308073000c2c880a2804f005c00181350b22089c24781450b22022418e8a8711fa11ec1564017800604d401480f90b2201841cc8027044e00e41238017004604bc04480431cfe14c41da8ec9122104be01380f9048e000c09a85910289010e2c8831d150e2912013ce4d008636fc013887c80873934097887d1c2e029c20183fb000600a41db80f90b2201841cc804302862a1c0c58769099a06fc63d844d08660f620dfca87046a34dc69f8d4f007e104c3748dfa8287000c09a8591047a08c40a18089028b0b1c15e414381f2286c65283b7193a144c2c88769099a104c38186e70e962162021cdb100c214d46f38a5d000600a42c883b70732050c02182bf0056049c2268a371b8203ec0a2831108e6023c31f81be828723f423688f2825f087c0468027040e044454380030b221da40a186a908de263a088c003026a0edc07c8591007608e44d0405380a62682013c08b043e000c09a859100761e5a001c027076e03e4001808d011608e451281350b22272c4a88ed70e7a040633a8dde804f03e40a9839900c2000c0428029020200ac08880270cea04ba013c5ed073217bc01385bf118d04be09a8a250006023404583b701f2021411c810107320184014802b025e04442c889cb040e11e44c4412f8b221e943e9891a82030edc07c85ed00060234042808b0472044409a80290b2204bc2d2810702020f1c1e685cf0bde19d40a9898908f2296a1e6ca550bda07fc04b8535144a3934202871b1c2d04be0118399025e29542e88130825f04bc2f681ff012e14d45128065080a16dc5128dbd0e3617b211cca1b14920afa001c1350b220f4c00141d9943608c45434003831604446d8887d0bda07fc04b8a2500c2023c0648e5f0006073c22b84748007044443e8a2500c2062c04780c90bda07fc04b8e091b6224fc33a8002831704d42c880890e6d044601480f900c20e6401c8247002e008c0ec818b047204940e68111029108e607c8247144a04d42c8850701f204d41238039002e018404785910471062e01c801701f2091c09a859100c2000c0d181af0316023c11cc0c91221062e29080388007000c014c1ed005200e2001c00303160f3429a8238879b28940018135079904be09784d0847328942f6839910fa36f42aa85ba83172894001818b026a164403083990d7608e41da85cf079a36c478083d381021cda1e6c5910a0d08e62c885350a0d062e1db8399002a008c01c853510fa1d0c0b1c9510f5a36f2013c5350c9a17442e78a5500ca189a001c5ed01f2091c0ff80970a6a297409a808d0116078441d8e09076e0e6400180270cd6070c2f783d70c9a17442e7840514a9000e07c883b01160214046821f1c1217b41db8061073200ac2e585430bbe144c2de86f1080e286c3bf85410e461cac37786eb0742000c01e818b097611fc0b183d309260f341fa823917e91dfe76b865c8e9726942268b9108662fe40c5823919551bc6378827b04fa3b5c5ec46f1993e0a0c76b8b848b9703e41238535107617b41cc85bb8b6e16fc28245138a26215c64f85091939070e2da85bb0a09009e01181c3013e009c04d83f10976124c22f8a4c83870fe41fa83d5097504d607c8061026a091c29a8de7038617b41c6867703461bc42f78a550c9a173c2e584051b7a1c6e2df8936857f1c6c2c58a38838704d4042808d043e0afc0a780f90b2201b439c803b03860aec2e387ba8387209c4418997153e266c0e1865f0e960d941ae88c11d8e) (q (ReplayFast.packedGroup 6 0x6406884b913163c12065c0cb0d7504860f6812102a203440ba866d003209b43c58569096509b60a8817504de1e3400c80d103d607bc2b484b9092e09b2137ce91003107b60a881ed06921d5a0f6c1f103de034471c875503da04843c341ed82ea3a8400c4175803203441b4877c82a303441b4801882430aac06140198032099c13282f8803307c40f780d11c720064012c02504e21e1a012c1f103de034471c80c302420a9c3aa401981a200646ff81ef03d600941a78c6701a2030c15282a904fa1e44091c5691a0104866ff80d0804b0064061802505521dca012c0c31bfa0a943b8401983de034406181eb004a006405f827502421d3c1578773024615a40f581ef050a31ca091c0d103d607bc2b4826e82430d3c23640d1804a00641ac81ed024607b40ba849502a20c5406180d11e16048412884a90edd048627784fd0ada0d640f581ef024103460f68175062a03441388771094e1e32138c2a5018507b61ac82a101a2030c15282a70ead05d60a880d1018605d4152878682eb0d6406181ef04a233f40f681751a0107b60f781eb06b2030c128827d18cd05d61f7846c82a3030c15281ef06b207ac0f6836f02a209c41ac81eb03de05d4090c12118cd05d614780c282a307c40f7833d02ba02ac0688771062a0f343c584a105821e040cf8151067e18f42f9835901860dd40f683ef09ae346467e8ccf0f1a0c14148865f02e90dbe2368359862a03440f881ef06ae0d6c23a83590ee10c5606180d1054a1e5217cc0c303d607b40f78c67051e316a161c98701850b060f881ed03de0cfc19e8647062909c665c8c5b04e2334a150c0bb08d903460f581f105f203444c241cb83420e2a0dec7510185048e05f846c81a3157c0f881eb10f217d417b40c3880611cc0618add0822034420684850ec5030e20180c303da07bc56e8f130e2e0a6432087630346379415c87568187030c06982c1080607b40f78f130e2e0a6432081a310761ddc1c581eb09de009427e81ef0032376c1b380bf0ada1b2a061c4730582100c0de82c306620dfc06884850ef60a8406181c903d607b40f78f13053219342b78649035606bc366878302460c64122808d0ed5048e334836f0dca072c37184950dbe10041ff83a7078a11a4248879f0f4217240918482837b100c16181f103da07bc7898717053219240de878881a303440f681ef0e2e1e72239c473080612143d181ed03de2b7478982990eba19040d182c31bca1e32242c1ed03de1c5a160c40303da07bc38b840301a22b74160848508221d8c206879c890b07b40f58aa28583100c56e84730f460b043ae441188e6100c0688411090a1d72208c47308060344208840f0f311216205875a88eb1e541a8878685431e441a4878881a303442bf82a088e7100c78986411bbe100c56e81ed03de1c5c14c81a3004a006433e80bf03d607bc36584ef09fa15b2237c10d0d4d11b60f581ef080a115e5c1826918cd1016132827b174d100e0f581ed0806091c3ba440383d607b40bb43cd82d20f321fdc6470c7e0d7459a8340810f0bb4043886687e31f743ea84710fb10f661a0833d0aa615721ebc5cd0a6d0f4e24f84a9094a264a1e6c1f103de182c1a243c7823e0bea1dac67707120b8c11c4399859a0bea1c7c38f089610cc6a443978cce102c2b8871f0e26126a1acc15d06790d4e33b8388869b17444d9434b85e20bd40cc43098ce617aa176c39707320ee2172cd631ace0ff46b542dd8af2164a163c35f058d0afe0eb8129057e0c42143c40d0db909b61368639196109b613682871a1d0b4641a860105da18ca163cd9f1ca90ab60e68119032908e62e8831103420e320acc159022a0652113c1cd1dd1045e08b8cab047a320208bc2350462351a051c5190515019664b822b18b5005e00b82210d55005e5ce823516f5000e00b8003007319cc51285948007000c3b08016800700e403280a30e6e000c064883c81472444032c0170072000c1bb8677022e089c4d788f1107a01942e785e9014614642b64227802e069c1c641179dd6005a051c5490a96195a00bc117002e00e411380a283b307644884117847200e42eb801b1d1e045a11cc0170072089c11c82ad11f2053c39b42ad8072089c00b823908ee23f211cc039044e0b1c3ee801b1d1e08e208bc2c71561005e01c82ad022e0ab404485830072089c54682a9002e11f446842ad8b061f7c01c82ad029e089c15d81be857b12b41c542ad8072160c53a81d98e6e045e00d8a0080a70a4c75280e48073045c6d881ed00c20e6401c8083055a0c24780403980a6045c6d8887d007214d40018399064636040ec8923058e0af40728a0505ce17b43ef42bd83da0bfc1c382f70a32068c168828a84330d543e641d9843200e443e85790b2a19e4339858303b1086601c873680a7018401c8db1059a0ab404780411b020c8c50282f704320d741b087370b061654339867900a50ab608b8db1007207b4030839901060b7472482c71e020d4c15e411780c214d46f38db110fa00e452e81ed00060e6400a80cd011e27a413b889305160b1c08b85190bda0b7415e82ad04a638ca16eca0303ae0afe31f8de4855b07b406688930516146415e85790b2a19b4719836d014a374417f428b9c2214142a78dbc83b3076443e423985660adc47441d994e2248c41881630316) (ReplayFast.packedGroup 6 0x141484053800a014a113c005044d04be002812e830b00140c24393800a20521c7c005139d0da600285a8867b00142d14305800a24a2168c005127d0a260028dd0846f0014397422d800a3b72112c00506d10416002810483cf001419e41e5800a375a0f1c0050e8d06e60028e2c836f00143a241b3800a0c120d3c0051b8105360028656821700140dc40f3839a21b40a44097812e11e43fa4097908611ac422409396ba0ff45b0405787fa015c4ac841480b32e641218b1e806f0cdc16686b6800f20d42e14005821607944df80070c5600141cf8037080e089411b8097071d00de085800708660eb2008c4e309c20f2c00583aa800f001c0db81a707d2004421a80110366069c00381b707ba05341db80930ca6190c26484cb15ca2c5c578845b07fa18ac2c6858512e900460d981a7000e06dc1ee83eb029a0edc04981e715ca2c5c4fa8af1160e0e441fe8095137e21dc4978a1f152a03cc37e803703d218ac008805903c5079e0f389bf089e07920f3c1a7000e06dc1ee83eb029a2c0c4f382891476103c1c98a608367024c57d81e703662bca0f3c093086a2bea0d9c9bf089e284a0d3c1e70127024c0d38a990c56025c116814d0c86193c2f7808d05a1069e26284c907f61a92085c10b0366131426481a707f6052435243fb8c86193c2f74093800e06dc4e1814d076e0fac1f483dd0c56025c4f783fb0126103e0a6806d136a2b9c5798b0313fe0ff437d86f28127053400381b713860edc1f583e907ba18ac4f783fb086e024a1fdc4c9099627c44ef89e313ce10bc4ed414d8366190c26284c9034e193c0a685ef0d490eb651d89bf13f1079e0f383ad15aa287c21989bf160d0eb60f3844b086a28344df8ac8871724e415743498f6e1ed423887ba85a313142648e3b075a23ea0cbc0bb1395001e1fd8197087a192c20c8643092a001c31a82f303c906b64568990832f0fec4e184190892192c3218495000e18d41798a14800f0fec4e18007032e2b241f689e70892024a0cbc41907f618a44e180071566065c24a8643034e06b42298a1507160b4426284c70c26125c25288a706922272003c43d000e0fee20c84950c96190c26484c7099618bc20787cf07be008c21483fb160e10e456a43fb88760fea20cc197098a131c1e98419092e127445f4419898e13141e988b9094622d2207c197081e10642188451093e135a20ccaf10876106226bc4c5098e132c45784a512f110c61fe843109ad106657389bf0831135e2238b07140e2b92228c4c5098e132c4588497115d103e2078af3137e2bec20cc45503c9103e21d8afa832f065c20789c3089227b2079c4c9098e03bc0798429160d103e0d381970366190c26284c90c9e05242074197832e04641798643098a1324327840f8bd61a921fdc4511591065e0d6849507f6065c7828643098e128c24b84d51caa0adc4b14197832e2abc1fd840f09be0d5c24e8643098a131c272440f832e12540d381ad032a26fc579419787f612540d381ad032a26fc08581971e0a135c20c8ab3081e190c26284c713260d5c272cddb12b9103e26284cb093a2604412840f133227bc1f68ac908a2001c5834419835a125478283fb09ae131426484c7099613944bc841912e513961fd81ad092a3c140d38197032a135c26f810b098a131c24e843b08722064207899113de0fb40038ad489bf131426484c7131a10644c944d7892e131c26584d5081a139226ac4a3103d0fee24a81a7035a06540cb864b0c8618d41f6864b0c86042c04980071442137a0f7ca2f040e227c0fb81f903de0d6424741cb87f61864188863d039513462b08567055d13361e0890d110112ce0208eb0895f16fc2db82ae895b238456b8332895312a423b8479109112a6422847b11f5061e0c38dc4837b20ec0de43d5896202d41ea83f284bf029c2aa825e87330b4c0154379839a23640c841a9839a06a40c880b1016e049206fc361073101fe00c8379079a01fc07080df05a60bdc1a0864b1b81129e38883e50c0d12862c580db00021a5c396849b8a82136c29f42ed85da2152145c2ed051504be176812e81470bb405141c385da070a247c2ed1d95121e1768956890b0bb4301416785da059a139c2ed04e5120e17689c488eb0bb4489447385da3a9a03ac2ed00e911b617688c6823b0bb408e441185da39fa201c2ed0ca90636176818c88030bb43f743ff85da20da1e6c2ed0ef104c61768130878b0bb436c43a785da1c321bac2ed1e010dbe1768e8c86d30bb46f0435985da384219fc2ed134d0cf61768eb286670bb441f431585da1d22182c2ed1bf10be61768df085830bb42fd412785da049a092c2ed024904ce176813280ff0bb403f402b85da00aa157c2ed0a090aae52b8a9e85430a841328e92854331ac1348b8a84eb09d46d4429185da0df44a88af71dad0a3e1768081149e03a2142c2950d9509d613d827d17d509c6381841484df0c7453f426d8b9e26ca0a8c50102a109462bc89b683f717fc25741f18a1e202a0f7c12d066507b604e892083930bb414680c31c9503760e480dc838b22144e5417584561ae20a8c5d50e1d048e32f855082430d6c29240d186320712012ce1703f500660f781eb0242030c012825118ce0064068827d02450066090817505420062012c1f103de034471c80248243006409080bb0242))) (q (ReplayFast.packedGroup 6 0xdbe00c8ed707560dbc23044339cbe0c7c217c06900362c44297830183861262101c27904ca33fc11a8300806b015401a806f0d1a1a5c6d986ed0406136c39a44058b220f364e5808b12210e9e64783fd19190dee28689b086a7115c133827f16f90d3664b827f172108c602a852b047e00d42868230861b17845ca42e587da322a122c50d13ad08c6529853b054e26e205bc1db01d101de0ea80e880eb1b1c5e24039807201d4126403980ea00e403b899505c901d601c825f00ea09146478077132a08c40458911000615dc6468c9107fa02da122c077132a00e403a8231048a093403a8231007201dc4ca824505cb24440738edb0b21091613d827d04be022c48880030aee02dc06b8edb05c9035e5e48bc707fa2f2a05bc85111bd01de0d4824d035201ec0428077007201d405b8c97048e0b3c4e980d712960e244a2867710260aac28c85e31935035e01c80770352021403d8247059e274c2a7825d1d7e029403a8c97016e272c122812f038e178c06b8c9a80ef06a412681a900f6021413d827d007201d405b8247059e2f445e980770a9e252c1c489450cee15b4155851905b7178c5ea42cf8aba027427882cf04b501de0d489cb007209ec13e8075016e2f445e98ebf0a9e029412e824500ed00e601c861b061a01d401c80b7192e0934123807b05b6179c4a583890cee0aaa16dc9cb00ea0c3451480b705b601da180c301080901de2f381c680730c3403a8c9703522654488803900ed0c36132807504fa3404202823106030fb42038cf680ef06a44ca80b70bce2ac203ac0750c3601da03ac07500ee26544888673003224ec058c2ed0b2a13cc27c807f895e296203ac26704f201d46388077132a244413c8267050201d463980b7070208f40588569139901de03f803900ed0b6e3398e09069a06e410e4077816e0e0403f894b1e36099c13c807500ed05e628683fd0e4a0e8203fc26704f201d405b89cb071219dc15580778bce31c203ac0b70702006403b8ebf1d2a153c00e80a1014a097403f899505b60c3403a8179060101d633986010aca11b40a6857500e90c3603f82db132a01dc75f80a1016e186c00d838110720c063a0835b14fa2244151843885b701fc4ca807701d73b6c737891080ff01dc2a7825d1d7e02940d4807f01d6091600e8179848e2384097c0190c9201a419982db095503ae03f894b00ee153c12e8ebf014a3b6c13f80b7070209e400d8f1b1722178c5ca80d78a32165431e834105aa267a03fc0770a9e3b6c13f8279016e272c1c489450cee15b415585191722178c5ca4077850202dc4f08b49161201dc0d48995025e3c44488407793c2027412d855d09e22c2405b827905022d2412f838100fe05e4069899500ee091459b80eb0026012410e8bfb060204ec06b40eb850209e465189e107020b3c063820d00d6102465080eb03aa329c1fe895512620c8443242cf803200ac10e816105b20f6203bc09d04b600640208077079a0e641ec417993c2027412d801902f23b5c020815d07b201ec1cc4179861a278404e825b0aba13c41408279148602dc00c8245166e0b3c1a9837302762fec75d804902f20f64120842f06090d4e1a980bf024a0574715824106dd0d4e00980490dee0872167c9e1013a096c2ae84f1050209e4521819f0342068c1ec81e317f604ec1b981cd1b8a004c167430d93c2027412d855d09e2386c1c38dc51dae067c009824507b20b3e166821c80ff3c4403f8353139501fe4f0807f049906a6331894b135d04be05b8381132a02c448884c1139902de219827904ce0a0413f8c65190e3b6c5c040b1932a06a4228801906f6073c23580b70162049c18682cf01d601e409742cf859e0e9a235c1cf00320f6c073898b01d20c3403c80810322031407d802a88a3073c4ca8ab10036244455384e709e213cc41c80bb14fa1d0446985c30b6624aa0d4c1cf00320c7408c81a9029110e644582a5111110d63f18b5a846310cc118823d192d10ce63c826504fa09ec6758d2f1db62eda218cb9117162e3c267858b082d10be16c82590055106650782fc881f1c8439d89a087f703a44c58109074d0cb609d823b0d1d04b609681088253068c740411b86f604a408541138226046c0e4432b83aa032408541cb859a0d740e5416584a6059474d8dbc8607146c145424180ce018c0854201848205042f384a0801b014410f800d1aed035e00083030655003606b805104021c8c395872d1b661a5436a8d2f065a2d541218cd3001a30c409f832f054a122c1db8d62801b0bd41748d7b1a36142c006432d8282000415b832e8403014469780d7093608046bd850b0a7a14ac669824316aa0aec15c814100020cbc181c6d10d25080606b82f505d630c468d813f065a1b3c3698db30d2a0fec5aa824319a614ac18182a904010fee09f82bb00010cb615c832e81af179c697405d9aee358c294805d07f6326417a82eb00a230c468d8d2f0bce04fc29e872b0e5a1a5436a80d7065a2d54181824319a50fee6b18d7704f62f4c1f58d7307f61cac3838d6b07c236742678d6707fa104a1fdc529036a35aa02ec21f046a014464c405b8a1e02740208abb00321c8c39686b303e230c402d802b090e03bc07d8d6f1a36167c3e2405b80ba01e402d81e287bb17442f543ad8b9e17ba002c0051d610eae00284b28523) (q (ReplayFast.packedGroup 6 0x8fc2c583e908621c2438386970e56000423d849a802f0e7c1e1400b801e017413f8061170e2e445c5858b13a600e4146800b170a14340138b7b002e122c35a826280172e442948b8b07be0fa45c48b8f07fa133c20987010e0e1a0c377872b0d8a0ea4005845908b60f2c1e48b8d09ba11fc29c890b0619009e02f800f06a600e414a805d04fe2e440308b870a523b7c5c5858b13a6143406880270b2a18f404a82630e461cac34186eb02f22e2405387cf0a060f8c0b4871106f60d04016833f0b5a041c18a409584fe0252068c50d0032087c04282630e461cac34186eb02f22e2405387cf0a060f8c01581690c161c441a084230855009e2c587371c06009c02e827f001e025611e8b8080c3003c02e827f06a6274c01c8003043e2e445c5858b051a0edc5c280610d862dea030c3b7170a000c042821f00c22e445c5858b0a9e0a3400c8293052a14d45c085e70702126c391872d01da1afc16280951d8e0594015816101a226ac77f40d186fa028c0778331172a1c2c1698b7e812b2e445c085e70a6a2e2c04a85951d1e19e449e8ee112cd02561be80950147146405181cb0ad902562258b9480bb003c02e8c5b00ca00e47648b8313a6325c295828d1922162c06c82451916034420f8b3280bb003c1a9803905262e0c4e9854f00ba2ccc0c08c8b0a3600bc06a8c97047e0064648858b07d20f7c64a8dbf191e025402b8c8d0a6a393418183a50ba60ec426784170e121a5c34d8001015e04e409e816b023e2fc20c0cb33192e324406bc50d01aa08fc2c589a50d1e1b9c3428703093611f420b405d801e2e0c4e9803900ba322c64b8c910b1603641ef8dbf01a30edc64883e907be32541d384cf101e2534406405d801e325c01c8b8319221434146858b01b2269437686e70d7e1a1402e89ad09360b1464685df06fe000c103808d0f4e31e202ec23d18f100ce2018340801f00cc13e827900ba334c01c828d001d016e11882bb045d003e13c827d1aee14ac287823504ca340413d8bd31ad6162c0da8a530e462d546d986ad0916003c6b1805b076e1b0c691405d80ba09f413c82650066340401c82931aee08d413d8bd301ae03446ae80d31aee35ac2c88e570d82162c1f58d73099e291c20b87270935034606880d7852a0a4c04e837d0082017c23a80e1044a04146188d6f088235741f5843d1ae50176019859100b903461cf81a480eb02740f1818100ce089202ec03300b901be09b810a80bb09e413e8d771ad6162c28782651a0209ec5e9841d1aba01341f58dc51ae601745aa80db10ea10e202ec3b700de01746bd406f888e35ca01fc0d10fe500ce01c80750af2165431e8203006627cc1108db903560d041f381a3013a175c1f685830a9e09e4146856707de035c7308227049200fc6638d5b169a143c529403f807e1b1c376869704662d4c6688d6901b60154037423386f6149c2958aeb1672332c6678cc9199a036c24087d6844f00640208ed708a2123a110c075007215e42ca863d040600cc2b383ed078606fe149809d13e6153c1be80190082017c015816106820b7c07f82af00a6082c07080bf044e023a06bc279043e0acc11a82331ab635a46b280030d8e358437383fd04e100ce13c827b17a22f2c287827904f600cc5cc8221007201d42c1828d0d862f141ef8bc9173214ac2c1828d0a76294c3918b1f0d0627fc1db8bc6806700cc073808b04f209ec5e8850f179608d401980e700062f1c131872b0dd600e403a82dd01ad00ce13c827b17a2080c01c829303fe01d42bc859517963a3c0df86730cf209441478b1f04f609e411a80db00ea160c2038bc507d22f3c2678803082e208c3f8870901a21a5c019428f807201d4101829304a209ec13c808d176e07d60b187a6837f09e413d8bd1046a00e403a85790b2a2f2c339867903ea2c7c06d81bf0fb907d613c827b1796143c11a8003178e098c39586eb01af00e40018edf04f209ec5e586c7178a0fa41ef8bcf01ae133c476415d803207d203ac03902ba032400c828f107a0a7c034801b06b216d424c8074851f057403a828f0116196a147c20300ea00e40ae8223013a27cc00c80b907da0f9c1de8dbf00d639346d8802b05b2374a119c23504662d4a111c09d13e60a54064837d00320104070828f02c2014c09380ff1502388c478407582ba09ec13c803917a2039c045850f046a2f2c073858b00063b7c5e388ef04c6035c39583df0dd601d20fac83d053e15ac00d83590b6a12620d9c46d0365072e310833c82bb0eac1f683c30756080c1f6827902ba35646ad858b0a1e08d401c828d07ce36fc0e58cc70a5606d4391872d1b661acc6dd81f4839702741f683e71aae3b5c0f98d5507fa386c40782b712a5057613c815d0396088c20342f9870e25140d1883c83970eac101815d12d20fb41de89f30e6e072c6d8415d8756080c04e89f300723b5c0ae836f12d20be2228c0fb03290be676b837d0e6e28c417c436f8756080c4f9809d1dae057401c837d00be25a417cced70e6e07441b741f383e60184020809d1dae0fb42a7837d00320a4c29a8e4d05f2060444d8519014616841d843ab84f209ec5e882030a9e00e45e5858b07562f1428d856d07d20f7c5e78dbf08a22c7c1db80d7096a115e267897c88a309e413d8bcb0b16036c25a8439899e20821d5c41d17a1) (ReplayFast.packedGroup 6 0x65c45540e986b60d3c4b68e1f128d01d601a859104fe0a04133800b019201d45ef8bb117ce02dc074898b01ce162c0e782431c7a27ac0288a2713ed01d606481ff0012002c00c804b00ea090c71e80e116b613a4034895108ea397c093868701df05840854075819239ac01a800b003215cc50486c11bd20f0c29180510416081c03a8e5f01a3006c56b835880eb0f846df800b00a21644140809d07d60154130861300ea154c24880ef0702034445181010cd618d2080c029114a229c2058d8881df184c2c88a87115a352a068c3210f1e0d3c3c240bd817a0e0441840bd8b222a1c538407580ea0ae4427889880eb20bc49a405584aa00e600c81f9071500d6005851d16b6022c07383ed001614745ad808b078500ce04586a0801f007c23a400b8016003c6258032805b00b415b82b311ca0eec474402d828a0fc415885a6804f009c15882b302d100461ab8218801f00e4005802d006a0fb4008800f051a01545998c9918b632441148589192e1424529405587d60fb41468281166e318c37c8cb100aa08a406d8cb30492286c0ba87db099e0d5405d86c1117500d601680750022003c01c828d006a0a045998c8b18b601541148a190d4500d664f8b3718c608a401a80db194d01d60168011001e00e414680751666322c62d8c9101b608a401a407580160fbc01c802d00ea1564008800f04ce03440ae81ab03460a5c05e819504921cdc2e082bd06b619c418340bd82ba01d45118019023a3aea03ac0c902b900b601c802d0192004400580b9017615cc3608e6b00660fb41f083eb001e286c0778c95017a1db42248074817b325464780bd192503be0078a1b0502329c65880ef0eda01d40b784cf117503be6588ca3195a02f62468481035901d60078bfb05022fc2030c09d00ea3aea016c01101de003c0308281194e2cdc06d8cb3143608fc016406180c203bc005800f00720df464c826b18ce0a4c6e2807517e200cc1f584491929018607780110016003c01c828d0092013405e810105022cdc0308c9e82d31f0c1ad880880c30a0465380db1966286c11f89710f921bb41aa806082032ccc6488c8b17e2326406d85110b121f246488b3301b6322c64b823f021a1a3a07fc58b01b62012077c00b07da00ce1e18011801600e400880330b22028e2eb80410e2e36e40d181ab1b8a15e44a889f307de089c029cd9f0b2900ce0198e5101c216442bc8951008211d41be89f300a6058407f80959dc60d02019c7e30b2215e44a8804108ea3b5c1f785950c7a06fc0518e328023002c0208039003202545118033001600e404a80110502003c14680ef194e318c080821f02d2327c6598a1b0d8505a61db83e11942328c032c3fd00c90406005803914463b5c07cce1b0e6d03be01c800b012a288c0208ed707de05740d181590391034600c8c73053601a400d85490afa034204ac0110502002c020800f00720df400c805f012a0324070808b00063b7c077809d044600ac6538ca1020a05a465183fd143623bc158802112a503be01c809500220a04133800b001e00646398e5f01f210ba068c3011621025602f80110502002c020800f00720df400c8095013a371414982950056034403a808d0416081c70d80ef194e286c643840f07020404402896505ee10341698ec712a503be01c80190a9e005c17f409580220a04133800b0082003c01c801918e60254105803d12a211d46de8ed703460fbc0ac403d8c9a1904034801b0a922c440e185ea802300f42c880108067032407080790f7e0a7c01581610c9200ca008c00f0022316c01e8c99192200e41468c970b121424115852b0a761b0c3918c8b1b660edc2458c8c8023003c64b800b00820064007803d193209ac633809d00be00ac01c8293192216241be850901de034c070808b020a000c6498edf191a0e542948169191e0e9c2a2879b082a1c0434186ef00221c620b4c09d0aaa140c253839a81df002c0208019001e00f464c826b18ce027402f802b00720a4c1be8ed700ea2fc417b8107086e324a068c0410e6e023c0e88290807b003c0058039007a325a032c9ff0dea1bcc345870509160acc15a8414807b01041be801900ca00f42bc89510b2a11d431e80d11ca2038404581bf00a6139c0938a8081a315e44a8804108ea3b5c1f78567037e36f4051c1a302b10196648858b051a019462d86c305c900f600c803d01f2022c1118432807b324402083e71b7e00f41c483871c3619040d18dc51b7900f6020809518f2081c046821f07ce323c2c58019081e177c24d83ed0e461cac64586830dd614340bc83a1191a00f40f98bf1144a36f408e863a812b017c39b8f03011d018635f82c4804f27341aa8357111d002e01c80270af2165431f800b127a039c0458003019203a40ea83db09ea017623486a4804f00e400580e70116000c76f80790102003c1a680c901d2073c4c580b706a6009c5c18b8b170e162c4f5805d06aa0ac4446405d970600644a988ab07fa0d3c5c48947014e0e6471140278072002c073808b00063b7c007834d019213d44e9827f1922162c0138c8b07be0fa41d384571929009e007800b01ce022c001827f191a14a4648858b0072032407481d5016e13d45508244802f0df4051400b801e017413f800b1632274c0138017170900b612687da804f09fc5c580db1722)))) (q (q (ReplayFast.packedGroup 6 0x35c424f84d481fb005c005859103fe00cc04d894b003207e4256801b0b2a0a3410380290ad202a407a85910016252c2c18243043e00cc1e183e90bce126c39586950e0e03e45a78b5101b2105c25287ca81f3035400081390f4d03d600c81f9095a16442c1821f17a201645e580db0f4e04e42508001039e1a3434882eb026a03b435e8bb5179a03d418d82c48153006400581f9095a006c2ca894b0486099c13f8381002202a458d80db175902a6104820b0cf218f400c81f9095a16444a5829300aa059405380a51d8e184c45188a5081a2a0c09a8493114e12ec5ed405581f20ffa014c209002e006400581f9095a006c2ca86790c7a18fc2c885610ad2252c2c18243043e026c0198029176e2d146968d2901aa00bc06b8d2307be0fa46df8d271a56015c6928e4d0762133c1ff87c71d8a0f4a014c27f1776382c008c01102d1005e005809b0066005c4e583870712067c0d0863f0c7a19dc155802902da03a402a80a9039e0a0c6bb85e31af502a6140827f0d01015617589bd06220c5a014c0170066272c1c486770c7a18fc00583870346067c781894503ee07e404d8019102615b4478834309f215340548131043a007c1708217078d005e00581f703f2026c10582070412005c70189451e060e1c1c4819f034618f432086771b7a204c02a850307ee12ec779876d138e292c17d40178412081c105800b03f2026c01981ff0012006400b816d05260a5407480fd07fe059412b80a701fe0abc140827f00522f9c0d985b90ca2199207ec09b001603a40b682070416090c01981ff01fa02f428180ff80160fd407f8283001903fe10f8bd117962f4c02c858701fe036c3f9831b0632128207ec28104fe0e045918be701fe2f7a074c1a5050209fc5e04017840e082c00581f90486026c01981ff0012006401e80e9019a05941458dbd09f2204c28180a5002e05840fd866501fa07cc0ca81cf07861a741f482011ae2111c6bc42018bc627746b68d750b1622b441041cf85b62f420cac27f07020f0c34e83e90c26229c5f185e317c903f607e8d2d0bc234c207ec27f177e2c745dd858b105e03fa074c0190416002c01e820903ee090c04d803303fe0ffc07c8dbd0356068c0a883c501d205c2014c38102d20aec01440e9801603a41e183e9032a002c17a80fd039e09a45ea8bcf08762f320e7ccfd1a0610ec67d4161836615b2074c26704fe0e045d78bad0b1603a20a8c15104ce09fc5d240f981ca02f60b08054813700cc005804b013637cc05e87e301f102f603480bf0fc625444d7409b817a073c019809b1c36074e2c889ca8137002c05e81cf009600cc05f8dc50136027c0e941e399fe178c68141d38046007400581f9006616444e58389128a3c0c1c3863f0c7a190433b81a10686155c200821d09e60b8426185c305f505c610182b914b505be6918d2b08a6306205ec1cf0b22002c0258033003201d44a880bf1c360824239802b0416090c08a81e307c20fac6df82ad02b2068c0e98dbd00aa1a1c43880bd02de05c41008a5b028204fc59442019a522d1469580db1042125c40d40bd8066164414080bd099a08641c08200843330a42248d4a8403080c0b5820112be2d9a101c7b1057621a2100c59102d604ec4af8c5083e7103c15d87a683c7002c12183c283a30a9c48041cf835a002a0e5ccf919ee2d0467f8c0901b6070e286832c837f0aec15487c10fda166c3f241b585760aa43e0835b0fd906b6121865a834b2edc1418d2e832b049c134818180b204ec5b84151976e09a46754127968204ec60440338066002c0a8808b024e039a0a8c05116b621f42738e690779049e0058151024e022c36d804b0066006405983e10302083c10688a9059e05d20c0c08b006605e652a83c082a3002c025803301160ef452a8019016605e40a8853503f204c415785db079e39320bcc03301160ef452a800b00960544093806b059e14d400c817583f204c415786470c9a155a093c0190066002c0258035811602cc1f383ed077a2954098864d0bb6032c7264033806a002c019800b01ce262c022824300be000c0288b5b10963b7c274816d01df00641fa83f9014e140c1cd84891dfe00aa019c0ef132a00ca077c04b019207fc004801900a22d6c274806912a2397c34381751c7a038423a812701dd05d600c8573077a01ac6d88375059a1912019c0330b220324735828d01a6006410f808b15de082c10380750ae6282472f816f02e2015428186870aa60f0c1f5849102ea2d4c5a78b4516a2103c2ef849b0e561c1c456841682eb05c42c88175081e177c0bc849b1ae2060417a85bd185e04ec41941819ae218dc6bc895f1066183418c894082f31cac39686950d7e00041628479102d05d60b885911a5605d42d882f50892370a0bacd2b0c6e34c430683d3118505c62c4875e82df35ac5aa8d77040234ba019c0331c5d03a607488aa820316f4335863080eb01a40684035806a164403a8101028b26541e6410180ea00d42c8828104ce039c2b989950202002c0a2899501ce012c2b986db00ea00d42c8828103fe002404e855d059e096c2a98063046e0f644de8e6b05d20e8c1f5863702ba0e044f2816b8eb204ec51b415d9aa6352c22a8c28828b002c073804b0ae601d401a85910502099c1de806b059e2654080c9bb1a2205c42c5838101d2) (q (ReplayFast.packedGroup 6 0x1eac19087e08073096401c40f587fe3bfc12d409b800203fc04d80fd01ea016467f826b1aed03be0058101000203bc0068f031c06087c39c83890496252c33b82ab0076043c3078731148d04860878119055206fc2ad87ec82331f243fd88211052048c3f4410f836a043c153892706b62252087c7c906b620a2080c995001903fe1338281197634445a180591a0d03f65aa826b168103d667b826b1ab903c65aa8283163d03be0258c3c81af2f4402c8bc480cb099c13f8b97175e2c6c02c8ba880b70a0413f8b2317ce2e7c5ec805980b60aa4118400d80020164125840500b2164400640118fe60c64402400d80b20004125808b005203a400c81ef011a07cc07880111d920a3403d800b03ee07e42f685b706b20a7c0d58001012205b400580d7076e0f5c006893705062f2c5e380651791035e1fa855501dd00461c080110576035a078c1010c8e220206bc8ab06b60d3c4b689470c02040204dccb904d6334a048cb990506334a02cc00b03f2000400c80590496022c04680d701361c5c0a884ad0062006c0e382eb0b2a19b404881cf04d2078a076c32708fa2b12018c373095a006c0e38595064e0c8431f830f0061026e000824b0116016400581f9043e00642a7809b1d7e0974052893900720ccc2568595038e037e31f803b0a6d026e0fb80190af2123c48b82d30135035e000824b0116016400581f9043e006405183ed095a071c06ac03b0771029e65c82691731026e38b8db90fa206ac04a4059801607dc000801904960f3402ac03300a70a7c24781ab007b0a6c05e87d105a620d2019c57d007900a65118ed6802f2d041348b1e800300cc00b8001005226bc7508662805300a400080170066386c2c887368053002c0008051002e026c0198019109609dc05680151c361cdc71980e510be1d3410984d08003005c0198e1b0002074c01480010b2100a600581f70412026c00080e9002e386c121803303fe00640148273039a05c40298181050630c409d8b5480a70a0413f8b7702762c8a014c09b0002002c00b820701d2386c01982f5023217b40f94001802e386c0198029139615a4000403183a21e9a000c0170016386c01980291396090c04d81ff00aa00040cc805905d60fa4029803102a1016604d80170332002c70d80330052090c053815100b209a409380d480b3005c0058e1b013600cc0ff805901ae2dc2000c055002e002c70d80330052272c28e809b00320bd4174805302a200041348d0319fe178c25681c68003026c00580170052386c01989cb05d2014c0a8800100ab005c0058e1b006600a44e582430136099c13f805505ea0bac029815116da2c6c09d837906e5015613f8267002e002c70d80330052090c04d80550332029c0a88b6d1636035e09d80d5840a0dca053c2430a9e0fa412e83bd01be295202ac27f04ce005c0058e1b006600a44e5851d043e026c00c811905d20dcc0298151175e2e8c5d981e90b3a01542f181c70ce60f7202ac26704fe2ebc5d9850b1396160c52a8bab0a2e0e4429489ad038e1c8c33985eb0e32150c23640538a9e3afc12e801d02b604bc0294029802e026c01981ff0012082c06b856903fe0024019809b002e002c121820b040e082406b857900321474056828b0b2a24f4719828d1c3607dc02a802908e6029c07880f501aa03f417a80ec81fb386c0c88199039a0fa43d3802e81db090c06a863d0c7e386c08c82e90f4e16bc07683e901f9035606c80d5169d03f669884471a5503d607a8bb681e30064005851d015a0a2c078834b01f30fa41e140f184fe002c70d80f105d2271c0c88199039a0fa407c843e81e309fc31e863f1c360bec2d7811901da0fa407880f98f4e0e0407c894906a225ba07cca8301b62c842f18b2481e32eec5e18bbd1c1618443de847b105503b601183d507e60ef4214845f02f9035e00c800b0a3a02b470d803d1b7a02f42a784b903660614057c66508f605c2056c0190356068c08e8190802f00cc00b81a9002e026c01980af1246380c00585c1128a3c0c1c38389060e0c8c0d186410cee0d6c6de87df017a03a4076835b0016014414180ad16aa35746bb823b01ae178c3ed81210fb103b62f38bd0817b147440940af802e00cc39b8591002e002c054c05104ee0f0a018c00b039609a45e88059178a2dc40e1805901b62f2a017cbb7168a34b469180d71a5100a60b280bd07fd005e00581f9013600cc00c80170b06252c2c884ad0ad2158400d85950c7e18f401481c7012200bc00082690062179c67f4031802e1644014800b0ac200640fc84ad0036165431f863d0486097430c81788003006400581f9095a252c01981c70036165431f821f013607fc02c8bcb039e036c17a82eb16e22ed409d803101e20dcc00081c51cee1a3434985c301ea03b434f8599054a0b2c0878123101100be0058243043e05445db8b451a52097c12e80d5005e349c30c805714aa3492048c011056e0a9c48a835b112100a600b8019001607e4256801b0b2a16442b4894b03ee090c04d803303fe0a341038209005202a407a8269012236f45a081a3019a03541e287a68123002c0ff80330136005c4a5801903f212b400d8595051a081c01485910ad202a407a8209041618f42c18243043e015404880fd16a635a406a802f01f21a441e187050d320fa420b80af1d8a) (ReplayFast.packedGroup 6 0xa34061804b00ea06b4029406f851a030c1be82530672049408540118142004410f80dd00de029e2ef81530cba0dfc00085ed05e6029c09f832f0da21abc39481f11436126a037c247002203743658293050a054c32e824d011a0214104820b0142053c38a861b06fa1d942f386a9027e029c365800106ba0bcc3b684c3023e09d44908261034e03dc2f18ef309f20e140a685c50bba119453883af097a01ba06ec24d0142186c14680c301d2157c06e40e98002006c070c3650a59037e3b482bb0f260d2206ac76702a90286050801102a60354126861b000202340b885ed027e0bcc05340a18c36093406a80df011a05c4000818f0d1211e405040df851a030c06ec0750a59035630d80110cca035406cc65d0bce054a06ac01b049a186c000852d031e1994046817108fa21d405040c190120aec4b640a189da0ae405040ad8bc204f435440a78c2a2dac1418bfa81370ae4418409585c2008c07240118022146c1f6828d0186000406882470416026c04a85ed1c1236f42de83e905ce0bcc0d581a303260d141c6836c81370934008851b0c360fb414680c301a2091c1058a2f011a01ec056828d01860df400081f314fe153c40982af0c3a188c1b58363096a221c0f080c0806f03844f98225006e0bf2008c24d01360354123820704160a340618033011a022c0008011071a157c1b3835d034636f42a784af014d004600080110c5217b2060c37d05260194072810b004604da008c171000217b428c82f3102629fc150801104ca09ec51f8ba8802302d4060858b01b2004206bc293051a030c1be825306c200dc01581e1034e0bf206ac24d0116023404d8247040e02bc056c7650159030609f8b6a816b31c41348b908147028c2f385e5156a32d2056c00106ba0d9c0a78217014e385c49580ad12fe0a82056c5e514fd029e40980e509d6008c2618a8481470c9413d8bbf0bc22f0a050c2bb1005026e126808d0116021410f828d01860fbc04d803312a202fc2af8171000206241b089f30142028c1328407027e302a051c13f17ee11145f940a1814209942038cec814331ec641845317dd026e12680850116000410f801b12a202fc1b280d50cc9025614680c306fa153c14a8160807f00041a382b7057200fa048c7c3100211bc3ff406f85761ff4408881d10461f2c1b885f9072d016e14680c306fa0984099805a80db08b40c1817b00dd019619c80a501c9016e19c810a80630a34061837d0c46158c2b5802f86d20aba013c37d024a0caa00cc1a3035e044c0a3401790c62c42006c673095e002e23685ea80030064018800b001a0144013800100b601140fe80690b1e26544d74001803200c4005800d00a200044258277002a005a013c911086a198a00cc00b00020034018805100320be402d804503fa01a414f81a3070d00660058001001a00c403287370e2e36e42bc81ab01420064022827708ea07f42f884e90c7a3bfc48b401980020034005803100ca1cdc38b8db9014206ac2bc805100b6039449c8095059a000400687371b72002c028805b1096013c09480ad0a3a006443f82ed004e0c7401740658032032414f806906b207f400a80451d0e268c49c4031801a0004005804b1be600c403287e3135d0196006800b00a238bc0258df309d20004018855d013616440a2403991ba233c44688f9024623fa018c06909d20064511829f091e0a6c13080c905a637143f182c70e6d0036018800b03ee07e40068e1b0002092c0458065139616440068e1b0002092c045800b03f207dc0188065139602341b9801900f611cc10f84ad0036071c2ca803b0c7e19e429b803901da0542032c01901a200640328115091d00e675f80390fa100f6614813d169500c60068e1b0002092c045803d139616440068e1b0002092c045803d1396029c0468091001607dc0fc801907de0fb4051803102dd00f6053800b03ee003400c8001049601ec239808d011601b404880ab03f2386c7648a2300ea07bc14f803d08ea03040d181af02b20fac25b84b9096212542c8873102e2226c17581090b4a109c2e183ad0cb202d400882b712ca254c20680dc816b30642268d22814f0004125808b001a386c05381d3014e0a0400581f7001a0064000824b00f611cc045809103f2386c10f828d144601d414f8475034606bc0ac83eb097212c42c880b505d604242d284270b860eb46cf80df0702035c15d896d06a2251a06fcd4f198634e454386c2816b0bec083873e814f0fb40068e1b0002092c045800b03ee006403d8473007a0234133809103f2029c17580b481af1fdc1a88808816b3b6c4e583ef006233c46768453180d029e0058001049607dc006801900f611cc01e8e1b012207e417d80a38496022c4e5807b043e02d42b0802b095a0b5c00d81c7055e037c241403d83ee00640518a2300ea00f423a4091801a04540058001049601ec05a83fe802f3afc00b406580320a7c24781a31ddd005e03280a7002e035c1348cff00b233da02dc00100b603c404880d7050635dc02c8d5c801b00340778e6f1e06380c10f80010e720e24125894b070e18fc31e86410cee01ec0cf81a103460c4c14f82ab007614dc0748151068603f415382bb01eb247c23e885281d3002c127825f017a102407480f5007203f415382bb124e225448c8909050e247a07ec1190552))) (q (q (ReplayFast.packedGroup 6 0x8e14680c30426008a01ec00d006f36c41e04025801a004407387370af21654339807309f612a2011c89309a1004600683ed0022000c1dc4011804615e42ca86730c7e160c1f683e71b7e004400089f3066e003414682fd077a00946dc830f02520c7427d803718b2321463d8059166100de28a8407168e34dc5298cbe804b36c44bd8e4c80470fb4008800113e60cdc409851905f9004600089f306c20cdc04e8065001a0a34061837d1d76032441e82950022165431f80230dfe069c0f340238db60c4442f4011813a00044f983611d76032441e82f311e20f0c14a80c9013a0df40078036801b00442bc8e8f0022164400885690022003438b820b004a00f40118e3300c603340d781ab051a030c000836d023a021427f84d0804b00442b4802480530bbc126402580020a340618011001a38cc011836d023a00440068e33034606ac01283c2804700442c880110af200340118717041638cc066828d0186021423a8e7509a100961f683e90325008e1268011001a1c5c1058e3303560a3406180010a3a05cc2a58605055d0036008887f0019003e009800e801b00444918025011a00442c8800100220094006804504860a340618579091e07e472e863f00e6008c014854f00a60e743524053851a030c1d886a480770a34061825504a60ce4157812509fd0036008859100a6153c0128085002215e4039808d00f6022c14680c3000228bc123820b052600ec14587af001900ee275851905fa035c04a400d848e082c2a78025002215e4039808d0116087c14680c30ace3974006863f0d4a118c01d86a902c6171a029c37d004a022c123829300c2081c1058001010a00442bc8073011a01ec17980d706da01b4136857900e620c415b80a3031500960088923049a000401282ef029500a62bc828d01863c4428e854f08da0bc418440258022397433980110b220004008824d03f2397431e863f0cb2092c149820904160a3406181ef05e20b8c2bc8073049e0df42a78065051616bc1e183c110f60fa41ef84911b7e39341d8845f07fe042c12981bb03ea00041a38831056e0e0c37086d7004a11dc23c86a8804b20640ab87f880230044014803d004a0a34061800105de07e43b280d105e2397c6de812900a500f614680c3048601d414d402f960a397a012c029004a004414680c300020bbc0fc81f701a20bc40f78e5f1b7a068c06680bf005e0e3409480cd017e00f402b828304d62db45d98b1b015a2eba017cdbd0252397c0494029800200a41b28091005e1faa048c00100520d74281814f004200440fb8dc5051a030c0fc80d1004a00bc125829f034606bc1c68de50c7e0fd41db846901bd015e2f68d950d52050409f8b2c805f00940088001005200840fb8dc506ba053c1b382090416090c28181f703f20a340618ec707ee0f0425d8e4d090a3bcc104820b03f20a34061842308420ffc12b82ae80530094008828d0186000417781f901a20bc40f7802f06d6015c121829f140200a40d181af029217b433281f30121015e008800105de00940fb828d018607bc0178057029600041b58dc505e20bbc049c5ed03e600f202bc0010022092c149828d018607e406881f705de015c73c8951010d00f604886a901260a0c01e40939c1e2c72048ca9b01220a0c6ca40918bc22efa02bc02f002207e414680c30002092c10582c101a20df40488625029a08240f782f105c60bbc02b836901260fac73740938bda0efc22e85dc80af15cc737895100ad0246017801103f20a3406180010496082c160802505e218bc337866b013629c202bc3ff0db6042202ac33902fe0db2017c00100220bc4017808b011a014e2f680ae805f000400882f10bda0004008828d018600bc737866500a607bc17882ef004a16cc10281f31535014e06082b7057220a2017c00100220bc42f6802e807f04340b5813b1166024c5af4031946e26244568c51188630fc5958c410062313a019cc27164e308460f8c1d006306c402b402f800200441258209051a030c0fc80d112a20ffc0f6829303fe07bc17881f705c60bbc012837d005e37140c38665031e0d841e281050a0605c40af803f018207cc0ae80e90ab6257a017c24b04162bbc33f828d01860df405d85730db60db40848255005d009600880531cde00c4019800105de147414680c305c607dc3b2836701a20bc40a780bd0ada23ac6de854d0356068c094838d004a0fa42488055012211242278d8b1b26162c538409181da02441e980ee812303c407b4055812220cc02a8b3f027a09a458e40f7982209a45ba402591e200941de40f18b02178c1348b7881df231425188bc81db2dcc1348c0e812333c41348bbc804b06bc0d581c9021204a40a78025084612ec076809114e20aec36485e7031503b602a8091889a113c2248d8280ab2dbc1348c06806300440188033851a030c022824300a900c6008800105e217b400881f700020b8c125820b051a030c019805305de14740488dbd0356068c0d781c9021203b4018836d01f2064a076c34506c623aa048c01100a639bc00081f704960824103820b03fe0a34061803305de14741be854f017a0abc30e86230c5a0d8c1b58031110e3bcc0a5809081d330946a684431a89037645382b911590246332817103e600fc04882bb1c16256c69e40a18bb2175415740538022) (ReplayFast.packedGroup 6 0x5c109800d000e15e471981af001e005200bc017001a001c13b8005002239442bc80730e2e0a340618e3109ce13cc176826f025600b200bc007001a004e001860e8023004c39c800500260044011801a802300140038013005e000414d8011002e38f419182e3057d005e017800101c21b2a008c00d000a001c009802f1b7a068c010838d0fbe09dc066800f051a030c00083650a5a053c6f28a7f0c7e0dd404180170049001e00c892300321ce400c8007000a009c00882bf0a8e276400d80fb1b7a072402780490d95004600c80050046001400d8dbd035e068c0068e5f0fbe00dc00380110031009e0038005105a36f4013800d003220b46f480051b7a068c0d78037001a001c00c838d0fbe0046000814f1bca18fc18882e309f6004200cc01300321642013c1a302261bda00cc005002638cc0d780070e2e084c2bc8211001a005614680c30029004e002800d051a030c39b80751cbd001e00380050026151c00d80191b79004e0068007000a004c39b80191c65004e1be81d500250086478882d0b55001e00280070042008e14680c3071a068c14c8dbd0a5e15ec03f402180020034002800700360a6c6de8db100c60d9c10d8e8f11e200844bb86ca804300040038365000a006c6de80cd001a001c010829b1b6202fc02683bc80430df40ed80138ae60e4a003c005001a0a3406180070e6e1c5c71980630436139c27982ed000a003400387370e2e36c418e801312ee29fa009c00d0e6e01c42c84007800a003414680c306fa00040648e5f063e0a74324806900ce0d640038013046e05fc4e4401390c60db2003c57305aa0d12002c007002600842a381d70036001415f8de50c7e39b4149811b014a040c0418474800b004c00380210a8e006c00680010106008c1b28004804738f40fe835d09b20a7a002c013004202240038547003614b400680050b1e03643ef4021801a004c00380050002009c011801b001e008400d858f0fbe023c02080450076197201bc03d05660ad43dc40278002009c1b28006801f00740074027800200340038013004e38f4022802106ba19840474027804e001c0028037008719740a9823d014d00de01b8027000a1974003800d0036163c3ef803b829e054c11e8024806f009c6fb8006804f004c04e8ed70042001a011c67704720b9c1ee401785660ad41944013800e004c0cd8005001a005c0114025807a004623e80108047164432e8dc7109a08fc0114013800e000400983c3009a0d946e240238b16036c3ed40139bd2001e00380050b21001e0068737000e032403b828d0186027405c8027011215ca003c00d0e6e032453e800d0e6e001c002828d01860df401b850310c6008c10880251d1200041fb861f0c4a004c0a685db0285009639b800110c6140c744824f015607b405c8013004a059c0fd402580020d1c01d82b9056a236c44588e3066a009201dc03b05622672011c00d0e6e03240038001006e218c14f8503000a0df402180e707ee017c30f86250045010e6d880010e6e07b434380b909e213a471881fd0e6e3a241de83eb008619ac2de862e80870c7427d80588077015c0124037800e0d8c00040138cd60b42003c00d0e6e0324000800700260db405d80891391004e0ea80c906fa0ce4037810b017201f40714007801a1cdc0648001000e29f41b64007801a1cdc0648a7d001a1cdc00986410c7e00041298337051a030c003821106220dd40c6808101c5001e0028001066e0ce40098641001a1cdc003803b16b600dc0a9865d109a08f42c58a5e806f0034000833704aa0ce400986410e6e001c01d8b5b019219d4129837d017200dc37f847500b60414253809705620ad44ad8116806f003439b80c9006e0a7a01dc00d0e6e032414f8db109ce16fc718821b12ee011a003c0c90c820a7c1be867f09ea077436081e51c7a38c411284e709e6001c17e4013801a1cdc0648a7d00020cec19c8255066e0a34061837d00a6004c050814d052a0c3a009c00500020cdc12a83390676014c14680c3002611b41c784af0bd5004e006873701920df400d81d9063a010c009824103fa077401d8059804a2a1c02b4053801a1cdc064837d00d2053414f805305a2176c185810b03ba050a02bc84708fa23f2029c00d0e6e0324034829f09ce086c0db8db1077a148c28f8047803e004c55f4043851a030c1be814d053e0284299821a807b1ea415d8846807705dc0db84fa804b010c47240238372086a002c005001a02a200bc0510785005626888a9043500463ec82bb11f10016000800506ce0d7407280cd107a0a5400e8015004201940068e8f11e2204c10d851b0786023c0eb811a800b153c006828d01860df4000800506c6188c2b4861d0ad6039400b801d0fa205340dc80a1043500160008011107a0a5c00680c90e6e068c012800300ca165431f8537000a20f408980c90e6e000406680e50ace033c041803a800b0034001837d008e0012008c025052a0a4c006800300220004032837d007a0a2403b87370ace16540118e3109e60ee41f4899f01e6106201ec00d004a000c02f803d011e011e02383b8807b00f414a85950ce618fc0398025001a000c00883db00b900f6012800d0006204c28d83b8804b13ec008800d01ce1cdc2bc859500e619cc012883d003212a2012c00d0022039c39b8025007a)) (q (ReplayFast.packedGroup 5 0x18fc7348177002a003c1ed80b70626031475f8019054229fc2c588d711f9003e003808b00250026002800701162ac400d891100e611dc55e4007800e164400f8519000a003c0048663003a001c33d81bd0b6e120a00fc009000a003c331801d000e19ec2b381bd0ac2002a00ec007000a003c00489d10cc5006605a826504f62eba004c007049a147400781bd095a006c2ca863f03ee00041258753000a0f040ff800900d614d452a83751c1a374c0d78e4d07a21aea008cac5056e2182007c0e70176001c2c880e7000e241400782c3000a3b6c003800110f615a405980b90ae626ac1b6834505aa0b4c268802b07660ef2007c001000a001c2c880e70ae63b6c2b489ab001e1d4c1a2400f920a0db2006ca4105760aa43d54007800a00340008007135e053c3a9800f057e09341da8dd301bd003e0068005002226ba006c0e7000e00041b28005001a26bc12684bf0132027c0008007001e001400689af049a092c3a983b51ba6006c35d8e4d078100360078007083618fc58781db06ee02cc05c8375001a1042007c3c3009a00040078a33000a26bc055800706ce0d741b2824d097e0f8412582f1003a02641f5821d09e600641558007029e00141bb802303ae37346db86590c7a270400f8119054e11dc48f4023800a001c0a780168043185c50d85890b160b22007c00703b60f0c0268001071a003c2fe802103d6014417780b3010d0086003814f00020d941ae8367000a093427d80390552234446684711195003e00381db078615cc00283eb03be003c0088050801f001c1c68377000a0934007885b0951007e15d82a90fce04840e087c0803319dc7274017802e109415380f4802f0aec15487e708fa1eaa00aca8d108d003e1208214801b15cc1204007800a272c4888e6f000a272c36d80b31222092c0078001001a0bc402581eb000e00d400a820d041e0dd4454817507ca217200ac005122200460bc824a801f00140cb800512220004006824b03f21d4c4e581eb000e0db42b983450c12181415785350781001e00289cb122239bc0038005000202741b1825a800f00144e589110002001c737825f013a07b42ae8b0900aa096c27c8337049a00a41258dd3041a0ffc065812d1c9a0ef41f589c1084d001e00289cb122239bc0028911049600142ae84f909e2000402a8b0914d207b404e800704be272c0698911043e087452a8305003e031c033823703aa077420483a3077a00a41f58ead085a0034178800f0d620374074803f0061003e08683d3146e31440188032801b00141268910800f001407589ca800b00442bc80071d1e0012003c5910021001600280110e2e) (ReplayFast.packedGroup 4 0x28003001200042c889ae800300242c8800b000a003c00383cd0012000426980428017001c0078005079a157c0018ed7013e000404280110cee02340068009037a130c00982f103f229642f5800b0c8e155a009c009002604fc06a400f8012000c002801b001e26bc2c78662801f00242c8800e8027004c67a8265190d004e13e8a1c8023371404e835f04b5003e003808d000e00141e6814f0006005c1554009800200241b38009000600142b489ca8013002400780030ce606f42b380b0801f000c002800900363a3c0e380070cc601cc008808d08fa0dca004c8f1000e001400189af00f60f34000800909a6119c2fb4009800e001400189af011a003423d82aa8007001c0028001001216441e683670006001c00283cd029e001c00283cd016e03141ed81db0116004c004808100020d941ae825b0d96014417182ef07ea0fe408883fa800702ec0598007000a0f3420d863f029e022c00980090006020403c800106ba0dd412d8215001e01441dc400f800a00840bb80388013003c7758008801f001c002808b0012225c044819d1581002600d80010012001c045862306ce003a009c0c305520a8c3bd400f800a16544884009800e022c13b8089000a0024482841b11e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25705 : (runProg 6 (evenMask 217) (s25705,get4 s25705 0) p25705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h44 h86 h88 h90 h92 h100 h102 h104 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z939,Z6112,Z939,Z939⟩,⟨Z2002,(R Z7065 u116 116),Z2002,Z2002⟩,(R u127 Z3154 127)⟩,⟨⟨(R u100 Z180 100),Z5053,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z6336,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2300,(R Z7232 u92 92),Z2300,Z2300⟩,Z3317⟩,⟨⟨(R u65 Z447 65),Z5432,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R Z6664 u116 116),Z1341,Z1341⟩,⟨(R u113 Z2538 113),Z7442,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3689⟩,⟨⟨Z708,Z5834,Z708,Z708⟩,⟨(R u24 Z1617 24),(R Z6905 u92 92),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2855,Z7758,Z2855,Z2855⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4898,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z971 24),Z6170,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2121,(R (R Z7111 u92 92) u104 104),Z2121,Z2121⟩,Z3214⟩,⟨⟨(R u65 Z232 65),Z5135,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z6482 u92 92) u116 116),Z1181,Z1181⟩,⟨Z2358,Z7263,Z2358,Z2358⟩,Z3452⟩,⟨⟨(R u15 Z518 15),Z5504,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R Z6728 u116 116),Z1404,Z1404⟩,⟨(R u113 Z2576 113),(R Z7631 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3774⟩,⟨⟨(R u79 Z743 79),Z5960,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6931,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2940 113),Z4698⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4926,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,(R Z6222 u116 116),Z990,Z990⟩,⟨(R u42 Z2145 42),Z7148,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u127 Z3250 127)⟩,⟨⟨Z300,Z5190,Z300,Z300⟩,⟨(R u24 Z1201 24),Z6532,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7340 u92 92) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3553⟩,⟨⟨(R u44 Z585 44),Z5651,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1496,Z6782,Z1496,Z1496⟩,⟨(R Z2673 u36 36),(R (R Z7671 u92 92) u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3879⟩,⟨⟨(R u15 Z762 15),Z6032,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6980 u92 92),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,(R u90 Z3009 90),Z4753⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4999,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),Z6272,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2235,(R Z7185 u116 116),Z2235,Z2235⟩,(R u63 Z3269 63)⟩,⟨⟨Z390,Z5262,Z390,Z390⟩,⟨Z1287,Z6594,Z1287,Z1287⟩,⟨(R u49 Z2515 49),Z7387,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3614⟩,⟨⟨(R u79 Z656 79),Z5745,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),(R Z6865 u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u102 Z2782 102),(R Z7702 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z4037⟩,⟨⟨Z810,(R Z6074 u104 104),Z810,Z810⟩,⟨(R u102 Z1957 102),(R Z7021 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u44 Z3085 44),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z949,Z6128,Z949,Z949⟩,⟨Z2029,Z7071,Z2029,Z2029⟩,(R u127 Z3165 127)⟩,⟨⟨(R u100 Z185 100),Z5058,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u22 Z1095 22),Z6348,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2329,(R Z7237 u92 92),Z2329,Z2329⟩,Z3327⟩,⟨⟨Z455,Z5451,Z455,Z455⟩,⟨Z1382,(R Z6692 u116 116),Z1382,Z1382⟩,⟨(R u49 Z2542 49),Z7452,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3696⟩,⟨⟨Z714,Z5857,Z714,Z714⟩,⟨(R (R Z1654 u88 88) u92 92),Z6909,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u24 Z2875 24),(R Z7828 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4902,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z976 24),Z6190,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2131 u106 106),(R Z7116 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3221⟩,⟨⟨Z244,Z5144,Z244,Z244⟩,⟨(R u24 (R u22 Z1186 22) 24),Z6494,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R u42 Z2367 42),Z7279,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3465⟩,⟨⟨(R u79 Z544 79),Z5508,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1414,Z6737,Z1414,Z1414⟩,⟨(R u49 Z2597 49),(R (R Z7636 u92 92) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3797⟩,⟨⟨(R u79 Z747 79),Z5986,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),Z6936,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2952 113),Z4734⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4935,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z6232,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z7157 u104 104),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z334 79),Z5214,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),Z6548,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7345,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3561⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5661,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u22 Z1502 22),(R (R Z6826 u92 92) u116 116),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2727 113),(R Z7677 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3885⟩,⟨⟨(R u15 Z767 15),Z6040,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),Z6984,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3037 63),Z4765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5009,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z6286,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨(R Z2240 u108 108),Z7192,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5266,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),Z6616,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2526 113),(R Z7396 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3635⟩,⟨⟨(R u79 Z660 79),Z5749,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,(R Z6881 u116 116),Z1542,Z1542⟩,⟨(R u102 Z2793 102),(R (R Z7715 u104 104) u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z4044⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6088,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1967 102),(R Z7035 u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R (R Z3118 u108 108) u116 116),Z4810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,Z6140,Z960,Z960⟩,⟨Z2050,(R Z7079 u116 116),Z2050,Z2050⟩,Z3196⟩,⟨⟨Z194,Z5091,Z194,Z194⟩,⟨Z1142,Z6436,Z1142,Z1142⟩,⟨Z2345,(R Z7241 u104 104),Z2345,Z2345⟩,Z3353⟩,⟨⟨Z486,Z5461,Z486,Z486⟩,⟨(R Z1390 u92 92),(R Z6704 u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2547 49),(R Z7486 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3761⟩,⟨⟨Z718,Z5863,Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6914 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7841 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4910,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z981 24),Z6198,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z7126,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,Z3225⟩,⟨⟨Z275,Z5168,Z275,Z275⟩,⟨(R u24 (R u22 Z1193 22) 24),Z6510,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨(R u102 Z2383 102),Z7288,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3495⟩,⟨⟨(R u79 Z555 79),Z5600,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z6752 u92 92),Z1447,Z1447⟩,⟨(R u113 Z2634 113),(R Z7642 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3823⟩,⟨⟨(R u79 Z752 79),Z5998,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1799 100),Z6944,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2965,Z4740⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4962,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1025 22),(R Z6246 u92 92),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u42 Z2153 42),Z7168,(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z346 79),Z5220,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),Z6562,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2478,(R Z7350 u116 116),Z2478,Z2478⟩,Z3585⟩,⟨⟨Z618,Z5707,Z618,Z618⟩,⟨(R u22 Z1509 22),Z6835,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2739 113),(R (R Z7686 u92 92) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3982⟩,⟨⟨(R u79 Z787 79),(R Z6056 u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),(R Z6989 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3051 127),Z4772⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5043,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u22 Z1083 22),Z6308,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u44 Z2248 44),(R Z7199 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u1 Z414 1),Z5299,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1332 90),Z6628,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2530 113),(R Z7430 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3644⟩,⟨⟨Z693,Z5823,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6890,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2814 63),(R Z7727 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4146⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6096,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1971 102) u104 104),Z7042,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),Z4834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4894,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z6158 u116 116),Z966,Z966⟩,⟨(R u42 Z2084 42),(R Z7107 u92 92),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3201⟩,⟨⟨(R u65 Z221 65),Z5116,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R Z6456 u92 92),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2351,Z7246,Z2351,Z2351⟩,Z3375⟩,⟨⟨(R u90 Z497 90),Z5485,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1400,Z6714,Z1400,Z1400⟩,⟨(R u113 Z2572 113),Z7584,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3765⟩,⟨⟨Z722,Z5870,Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6921,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2912,Z4634⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4919,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,Z6210,Z986,Z986⟩,⟨(R u42 Z2141 42),(R Z7134 u116 116),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3229⟩,⟨⟨(R u102 Z286 102),Z5186,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z6524 u116 116),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨(R u102 Z2394 102),Z7296,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3501⟩,⟨⟨Z565,Z5607,Z565,Z565⟩,⟨Z1481,Z6768,Z1481,Z1481⟩,⟨(R Z2668 u36 36),(R Z7650 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3868⟩,⟨⟨(R u79 Z757 79),(R Z6018 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z6972 u92 92),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,(R u90 Z2998 90),Z4748⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4980,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,Z6260,Z1069,Z1069⟩,⟨Z2189,(R Z7176 u92 92),Z2189,Z2189⟩,Z3264⟩,⟨⟨(R u24 Z369 24),Z5245,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1273,(R Z6576 u104 104),Z1273,Z1273⟩,⟨(R (R Z2505 u104 104) u108 108),Z7361,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3591⟩,⟨⟨(R u79 Z645 79),Z5739,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R Z6841 u104 104),Z1516,Z1516⟩,⟨Z2753,(R Z7690 u104 104),Z2753,Z2753⟩,Z4008⟩,⟨⟨(R u79 Z791 79),Z6066,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1913,Z6999,Z1913,Z1913⟩,(R u127 Z3062 127),Z4780⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5049,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z6316,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z7227 u92 92),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z437 65),Z5307,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z6646 u104 104),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u113 Z2534 113),(R Z7437 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3663⟩,⟨⟨Z702,Z5828,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6900,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2841 127),(R Z7731 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4212⟩,⟨⟨(R u90 Z905 90),Z6104,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7050 u116 116),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u63 Z3140 63),Z4845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4855,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z6120,Z940,Z940⟩,⟨Z2016,Z7066,Z2016,Z2016⟩,(R u127 Z3162 127)⟩,⟨⟨(R u100 Z182 100),Z5054,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 (R u22 Z1092 22) 24),(R Z6338 u116 116),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2303,(R Z7234 u92 92),Z2303,Z2303⟩,Z3318⟩,⟨⟨(R u65 Z449 65),Z5439,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,Z6668,Z1343,Z1343⟩,⟨(R u113 Z2539 113),Z7443,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3690⟩,⟨⟨Z709,Z5835,Z709,Z709⟩,⟨Z1629,Z6906,Z1629,Z1629⟩,⟨Z2859,Z7765,Z2859,Z2859⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4899,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,Z6172,Z973,Z973⟩,⟨Z2122,(R Z7112 u92 92),Z2122,Z2122⟩,Z3218⟩,⟨⟨(R u65 Z233 65),Z5136,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R Z6486 u92 92),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R u42 Z2360 42),Z7270,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3456⟩,⟨⟨(R u15 Z531 15),Z5505,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1411,Z6729,Z1411,Z1411⟩,⟨(R u113 Z2577 113),(R Z7633 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3793⟩,⟨⟨(R u79 Z744 79),Z5962,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6933,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u113 Z2943 113),Z4710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4931,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,Z6226,Z999,Z999⟩,⟨(R u42 Z2146 42),(R Z7154 u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z309 15),Z5191,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1202 24),Z6534,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7341 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3555⟩,⟨⟨Z593,Z5655,Z593,Z593⟩,⟨Z1497,Z6791,Z1497,Z1497⟩,⟨Z2700,(R (R Z7672 u92 92) u104 104),Z2700,Z2700⟩,Z3880⟩,⟨⟨(R u15 Z763 15),Z6034,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6981 u92 92),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,(R Z3012 u106 106),Z4757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5000,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,Z6280,Z1075,Z1075⟩,⟨(R Z2236 u108 108),Z7186,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z400 u88 88),Z5263,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1319 90),Z6596,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u49 Z2518 49),Z7393,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3618⟩,⟨⟨(R u79 Z657 79),Z5746,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1533 90),(R (R Z6866 u104 104) u116 116),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u102 Z2787 102),Z7703,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z4038⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6076 u104 104),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1958 102),(R Z7031 u116 116),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z3086,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4877,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,Z6130,Z950,Z950⟩,⟨Z2038,Z7072,Z2038,Z2038⟩,(R u127 Z3166 127)⟩,⟨⟨(R u100 Z186 100),Z5062,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u22 Z1096 22),Z6410,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2342,Z7238,Z2342,Z2342⟩,Z3328⟩,⟨⟨Z459,Z5452,Z459,Z459⟩,⟨Z1387,Z6696,Z1387,Z1387⟩,⟨(R u49 Z2543 49),(R Z7472 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3756⟩,⟨⟨Z715,Z5858,Z715,Z715⟩,⟨(R Z1656 u88 88),(R Z6910 u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u24 Z2878 24),(R Z7829 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4903,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z977 24),Z6192,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2133 u106 106),(R Z7117 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3222⟩,⟨⟨Z247,Z5145,Z247,Z247⟩,⟨(R u24 Z1190 24),Z6496,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u102 Z2376 102),(R Z7280 u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3488⟩,⟨⟨(R u79 Z545 79),Z5587,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1415 u26 26),Z6744,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2598 49),(R Z7639 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3799⟩,⟨⟨(R u79 Z748 79),Z5990,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z6937,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2955 113),Z4736⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4954,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z6234,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R u44 (R u42 Z2150 42) 44),Z7159,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z335 79),Z5216,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),Z6556,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7346 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3572⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5662,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1503,(R Z6827 u92 92),Z1503,Z1503⟩,⟨(R u113 Z2731 113),(R Z7683 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3886⟩,⟨⟨(R u15 Z768 15),Z6042,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),(R Z6985 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3045 127),Z4766⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5010,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z6288,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z7195 u104 104),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5267,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),(R Z6618 u116 116),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2527 113),(R Z7423 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3639⟩,⟨⟨Z671,Z5750,Z671,Z671⟩,⟨(R u90 Z1545 90),Z6884,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u102 Z2796 102),(R Z7716 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z4110⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6090 u116 116),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1968 102),Z7036,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R Z3119 u92 92) u116 116),Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4890,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z6144 u104 104),Z961,Z961⟩,⟨(R (R Z2051 u36 36) u38 38),Z7080,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z3197⟩,⟨⟨(R u1 Z200 1),Z5098,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R Z6438 u116 116),Z1167,Z1167⟩,⟨Z2347,Z7242,Z2347,Z2347⟩,Z3355⟩,⟨⟨(R u90 Z488 90),Z5462,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1392 u92 92),(R Z6706 u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2548 49),(R Z7487 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3762⟩,⟨⟨Z719,Z5865,Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6915,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7850 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4916,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z982 24),Z6200,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z7127,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,Z3226⟩,⟨⟨(R u102 Z277 102),Z5169,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z6512,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2384,(R Z7290 u116 116),Z2384,Z2384⟩,Z3496⟩,⟨⟨(R u79 Z556 79),Z5604,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,Z6753,Z1452,Z1452⟩,⟨(R u113 Z2635 113),(R (R Z7645 u92 92) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3830⟩,⟨⟨(R u79 Z753 79),(R Z6002 u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1801 100),Z6945,(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u42 Z2977 42),Z4743⟩⟩,⟨⟨⟨Z88,Z4963,Z88,Z88⟩,⟨Z1063,(R Z6248 u92 92),Z1063,Z1063⟩,⟨(R u42 Z2154 42),(R Z7170 u116 116),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u127 Z3260 127)⟩,⟨⟨Z353,Z5221,Z353,Z353⟩,⟨(R u90 Z1267 90),Z6566,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z7351,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3586⟩,⟨⟨(R u15 Z621 15),Z5729,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R Z6836 u116 116),Z1510,Z1510⟩,⟨(R u113 Z2744 113),(R Z7687 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z4000⟩,⟨⟨(R u79 Z788 79),Z6060,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1905 102),Z6990,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3056 127),Z4773⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5044,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u22 Z1084 22),Z6310,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u44 Z2249 44),Z7200,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z415 1),Z5300,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1333 90),(R Z6632 u104 104),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2531 113),(R (R Z7431 u92 92) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3645⟩,⟨⟨Z694,Z5824,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6897,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2834 127),Z7728,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4178⟩,⟨⟨Z864,Z6098,Z864,Z864⟩,⟨(R (R u102 Z1972 102) u104 104),Z7043,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3124,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4895,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R Z6160 u116 116),Z967,Z967⟩,⟨(R u42 Z2086 42),(R Z7108 u92 92),(R u42 Z2086 42),(R u42 Z2086 42)⟩,Z3203⟩,⟨⟨(R u65 Z225 65),Z5124,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R Z6460 u92 92),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2352,Z7247,Z2352,Z2352⟩,Z3380⟩,⟨⟨(R u90 Z499 90),Z5486,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1401,Z6716,Z1401,Z1401⟩,⟨(R u113 Z2573 113),Z7586,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3767⟩,⟨⟨Z723,Z5872,Z723,Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6925 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2920 49),Z4637⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4920,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z987 24),Z6212,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u42 Z2142 42),Z7135,(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u102 Z288 102),Z5187,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z6526,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R Z2397 u106 106),Z7305,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3506⟩,⟨⟨Z579,Z5629,Z579,Z579⟩,⟨Z1482,(R Z6776 u116 116),Z1482,Z1482⟩,⟨(R Z2670 u36 36),(R Z7651 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3873⟩,⟨⟨Z758,Z6022,Z758,Z758⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z6975 u92 92) u104 104),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,Z3002,Z4749⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4988,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),Z6264,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2191 44),Z7177,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u24 Z372 24),Z5247,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1274,Z6580,Z1274,Z1274⟩,⟨(R u49 Z2509 49),(R (R Z7380 u104 104) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3595⟩,⟨⟨(R u79 Z646 79),Z5740,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1520 22),Z6846,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u22 Z2768 22),(R Z7694 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z4018⟩,⟨⟨(R u79 Z792 79),Z6068,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,(R Z7018 u104 104),Z1923,Z1923⟩,(R u127 Z3063 127),Z4781⟩⟩,⟨⟨⟨(R u100 Z177 100),Z5050,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z6318,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z7228 u92 92),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z440 65),Z5308,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z6652 u104 104),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u113 Z2535 113),Z7438,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3665⟩,⟨⟨Z703,Z5831,Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6901,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2847 127),Z7732,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4242⟩,⟨⟨(R u90 Z910 90),Z6106,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1977,Z7051,Z1977,Z1977⟩,(R u127 Z3151 127),Z4846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4856,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z6124 u92 92),Z941,Z941⟩,⟨(R Z2027 u104 104),Z7067,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u100 Z183 100),Z5055,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u22 Z1093 22),Z6342,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2304,(R (R Z7235 u92 92) u116 116),Z2304,Z2304⟩,Z3320⟩,⟨⟨(R u65 Z450 65),Z5441,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,Z6670,Z1356,Z1356⟩,⟨(R u113 Z2540 113),(R Z7450 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3691⟩,⟨⟨Z710,Z5853,Z710,Z710⟩,⟨Z1648,Z6907,Z1648,Z1648⟩,⟨Z2871,(R Z7766 u116 116),Z2871,Z2871⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4900,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,Z6174,Z974,Z974⟩,⟨Z2125,(R Z7114 u92 92),Z2125,Z2125⟩,Z3219⟩,⟨⟨(R u65 Z237 65),Z5140,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R u22 Z1184 22) 24),(R Z6488 u92 92),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R u42 Z2361 42),(R (R Z7275 u104 104) u116 116),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3458⟩,⟨⟨(R u79 Z539 79),Z5506,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1412,Z6730,Z1412,Z1412⟩,⟨(R Z2593 u116 116),(R Z7634 u92 92),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3794⟩,⟨⟨(R u79 Z745 79),Z5968,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6934 u92 92),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u113 Z2946 113),Z4724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4933,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z6228,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R (R Z7155 u104 104) u116 116),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z328 79),Z5192,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1207 24),Z6536,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7342 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3559⟩,⟨⟨Z602,Z5659,Z602,Z602⟩,⟨Z1499,(R Z6818 u92 92),Z1499,Z1499⟩,⟨(R u49 Z2706 49),(R Z7674 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3881⟩,⟨⟨(R u15 Z764 15),Z6036,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,Z6982,Z1871,Z1871⟩,Z3018,Z4763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5004,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u22 Z1077 22) 24),(R Z6282 u116 116),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨(R Z2237 u108 108),(R Z7190 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z401 u104 104),Z5264,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1320 90),Z6600,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2524 49),Z7394,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u79 Z658 79),Z5747,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1538 90),(R Z6867 u104 104),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2790,(R Z7709 u116 116),Z2790,Z2790⟩,Z4039⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6078,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1959 102),Z7033,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u44 Z3087 44),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z951,Z6132,Z951,Z951⟩,⟨Z2039,(R Z7075 u104 104),Z2039,Z2039⟩,Z3194⟩,⟨⟨(R u100 Z187 100),Z5070,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1129,Z6412,Z1129,Z1129⟩,⟨Z2343,Z7239,Z2343,Z2343⟩,Z3351⟩,⟨⟨(R u42 Z472 42),Z5459,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1388 u92 92),Z6700,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2544 49),(R Z7473 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3758⟩,⟨⟨Z716,Z5859,Z716,Z716⟩,⟨(R (R Z1657 u88 88) u92 92),Z6911,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7831 u104 104) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z4538⟩⟩,⟨⟨⟨Z35,Z4906,Z35,Z35⟩,⟨Z979,Z6194,Z979,Z979⟩,⟨(R Z2134 u106 106),Z7118,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3223⟩,⟨⟨(R u22 Z261 22),Z5146,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u24 Z1191 24),Z6500,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2378,Z7281,Z2378,Z2378⟩,Z3489⟩,⟨⟨(R u79 Z550 79),Z5595,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1418 u26 26),Z6746,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2610 49),(R (R Z7640 u92 92) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3800⟩,⟨⟨(R u79 Z750 79),Z5994,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R Z6939 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2958 113),Z4738⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4955,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z6242,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z7162,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z340 79),Z5218,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),(R Z6558 u116 116),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2454,Z7347,Z2454,Z2454⟩,Z3578⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z5702,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1504,Z6829,Z1504,Z1504⟩,⟨(R u113 Z2732 113),(R Z7684 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3976⟩,⟨⟨(R u79 Z785 79),Z6044,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1896 u38 38),Z6986,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3049 127),Z4767⟩⟩,⟨⟨⟨Z141,Z5030,Z141,Z141⟩,⟨(R u22 Z1081 22),Z6290,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z7196,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5288,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z6622,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2528 113),(R Z7424 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3641⟩,⟨⟨Z676,Z5751,Z676,Z676⟩,⟨(R Z1550 u86 86),Z6886,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2801 u86 86),(R Z7717 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z4112⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6092 u116 116),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1969 102),Z7038,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4891,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,Z6148,Z964,Z964⟩,⟨(R (R Z2053 u36 36) u38 38),Z7081,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3199⟩,⟨⟨(R u1 Z201 1),Z5099,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,Z6448,Z1168,Z1168⟩,⟨Z2348,Z7244,Z2348,Z2348⟩,Z3357⟩,⟨⟨(R u90 Z491 90),Z5463,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1393,(R Z6708 u116 116),Z1393,Z1393⟩,⟨(R u49 Z2549 49),Z7488,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3763⟩,⟨⟨Z720,Z5867,Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6916,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7852 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z4550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4917,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z983 24),Z6202,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z7130 u104 104),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,Z3227⟩,⟨⟨(R u102 Z282 102),Z5183,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z6520,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨(R u102 Z2388 102),(R Z7291 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3498⟩,⟨⟨(R u79 Z557 79),Z5605,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R Z6761 u116 116),Z1471,Z1471⟩,⟨(R u113 Z2636 113),(R Z7646 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3854⟩,⟨⟨(R u79 Z754 79),Z6008,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,Z6960,Z1817,Z1817⟩,Z2992,Z4745⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4965,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1064,Z6250,Z1064,Z1064⟩,⟨(R u42 Z2155 42),(R Z7171 u116 116),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u24 Z365 24),Z5236,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1268 90),Z6568,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7359 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3587⟩,⟨⟨(R u15 Z622 15),Z5730,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1514 22),Z6837,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2745 113),Z7688,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4002⟩,⟨⟨(R u79 Z789 79),Z6062,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1906 102),Z6991,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3057 127),Z4778⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5045,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u22 Z1085 22),Z6312,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u44 Z2252 44),Z7201,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u1 Z426 1),Z5301,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1334 90),(R Z6640 u104 104),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2532 113),(R Z7432 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3651⟩,⟨⟨Z695,Z5825,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6898 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2837 127),Z7729,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4194⟩,⟨⟨(R Z888 u26 26),Z6100,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7045,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u63 Z3127 63),Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4896,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z6164,Z969,Z969⟩,⟨(R u42 Z2089 42),(R Z7109 u92 92),(R u42 Z2089 42),(R u42 Z2089 42)⟩,Z3212⟩,⟨⟨(R u65 Z226 65),Z5133,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R Z6472 u92 92),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2354 42),(R Z7254 u116 116),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3395⟩,⟨⟨(R u90 Z502 90),Z5496,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1402,(R Z6719 u92 92),Z1402,Z1402⟩,⟨(R u113 Z2574 113),(R Z7594 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3769⟩,⟨⟨(R u15 Z741 15),Z5954,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6929 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2921 49),Z4638⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4922,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z988 24),Z6218,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u42 Z2143 42),Z7136,(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u102 Z291 102),Z5188,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1199 24),Z6528,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7332 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3547⟩,⟨⟨(R u44 Z580 44),Z5647,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1494,Z6777,Z1494,Z1494⟩,⟨(R Z2671 u36 36),(R (R Z7667 u92 92) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3874⟩,⟨⟨(R u15 Z759 15),Z6026,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6978 u92 92),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u90 Z3004 90),Z4750⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4989,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),(R Z6266 u104 104),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2229,(R Z7181 u104 104),Z2229,Z2229⟩,(R u63 Z3266 63)⟩,⟨⟨Z375,Z5255,Z375,Z375⟩,⟨Z1277,Z6588,Z1277,Z1277⟩,⟨(R u49 Z2510 49),(R Z7381 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3596⟩,⟨⟨(R u79 Z647 79),Z5743,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1527 90),Z6852,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2774 u38 38),Z7695,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z4034⟩,⟨⟨(R u79 Z793 79),Z6070,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1955 102),(R (R Z7019 u104 104) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3068,Z4782⟩⟩,⟨⟨⟨Z178,Z5051,Z178,Z178⟩,⟨(R u24 (R u22 Z1089 22) 24),(R Z6322 u104 104),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨(R u44 Z2261 44),(R Z7229 u92 92),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z441 65),Z5310,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z6660,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2536 113),Z7440,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3670⟩,⟨⟨Z704,Z5832,Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6902,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2850 127),(R (R Z7751 u104 104) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4244⟩,⟨⟨(R Z913 u86 86),Z6108,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1978,(R Z7056 u92 92),Z1978,Z1978⟩,(R u127 Z3152 127),Z4847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4857,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z948,Z6126,Z948,Z948⟩,⟨(R Z2028 u104 104),(R Z7070 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3164 127)⟩,⟨⟨Z184,Z5056,Z184,Z184⟩,⟨(R u22 Z1094 22),Z6346,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2326,(R Z7236 u92 92),Z2326,Z2326⟩,Z3324⟩,⟨⟨(R u65 Z452 65),Z5450,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,Z6672,Z1366,Z1366⟩,⟨Z2541,Z7451,Z2541,Z2541⟩,Z3694⟩,⟨⟨Z711,Z5854,Z711,Z711⟩,⟨(R (R Z1653 u88 88) u92 92),Z6908,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u24 Z2872 24),(R Z7767 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4901,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z975 24),Z6176,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2130 u106 106),(R (R Z7115 u92 92) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3220⟩,⟨⟨(R u65 Z239 65),Z5143,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R Z6490 u92 92),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2364,(R Z7276 u104 104),Z2364,Z2364⟩,Z3460⟩,⟨⟨(R u79 Z543 79),Z5507,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1413,(R Z6736 u92 92),Z1413,Z1413⟩,⟨Z2594,(R Z7635 u92 92),Z2594,Z2594⟩,Z3795⟩,⟨⟨(R u79 Z746 79),Z5970,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z6935,Z1765,Z1765⟩,(R u113 Z2947 113),Z4733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4934,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z6230,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z7156 u104 104),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z331 79),Z5211,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R Z6542 u104 104),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7343,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3560⟩,⟨⟨(R Z612 u92 92),Z5660,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1500,(R Z6819 u92 92),Z1500,Z1500⟩,⟨(R u49 Z2719 49),(R (R Z7675 u92 92) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3882⟩,⟨⟨(R u15 Z765 15),Z6038,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,Z6983,Z1886,Z1886⟩,(R u63 Z3025 63),Z4764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5008,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u22 Z1078 22) 24),(R Z6284 u116 116),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨(R Z2238 u108 108),Z7191,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5265,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1321 90),Z6608,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2525 113),(R Z7395 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3633⟩,⟨⟨(R u79 Z659 79),Z5748,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1539 90),Z6879,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u102 Z2791 102),Z7710,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z4040⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6080,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1960 102),(R Z7034 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u44 Z3091 44),Z4809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z952,Z6136,Z952,Z952⟩,⟨Z2040,Z7078,Z2040,Z2040⟩,Z3195⟩,⟨⟨Z188,Z5072,Z188,Z188⟩,⟨(R u24 Z1130 24),Z6416,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2344,Z7240,Z2344,Z2344⟩,Z3352⟩,⟨⟨(R Z480 u26 26),Z5460,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1389 u92 92),(R Z6702 u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2545 49),Z7484,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3759⟩,⟨⟨Z717,Z5860,Z717,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6913,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7832 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z4540⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4908,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,Z6196,Z980,Z980⟩,⟨Z2135,(R Z7125 u116 116),Z2135,Z2135⟩,Z3224⟩,⟨⟨(R Z269 u38 38),Z5167,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1192 24),(R Z6508 u104 104),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u102 Z2382 102),(R Z7287 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3493⟩,⟨⟨(R u79 Z551 79),Z5596,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1420 u26 26),Z6748,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2633 113),(R Z7641 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3813⟩,⟨⟨(R u79 Z751 79),Z5996,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1796 100),(R Z6943 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2961,Z4739⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4958,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z6244,Z1023,Z1023⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z7167 u116 116),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z343 79),Z5219,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),(R Z6560 u116 116),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2465 44),Z7349,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3581⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z5706,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u22 Z1508 22),(R Z6832 u104 104),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2733 113),(R (R Z7685 u92 92) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3978⟩,⟨⟨(R u79 Z786 79),Z6052,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1900 102),Z6988,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3050 127),Z4769⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5033,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1082 22),Z6292,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z7198,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,(R u127 Z3293 127)⟩,⟨⟨Z406,Z5289,Z406,Z406⟩,⟨(R u90 Z1331 90),Z6624,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u113 Z2529 113),(R (R Z7427 u92 92) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3642⟩,⟨⟨Z690,Z5752,Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6889 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2806,Z7721,Z2806,Z2806⟩,Z4142⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6094,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1970 102),(R Z7041 u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4892,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,Z6156,Z965,Z965⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7104 u116 116),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3200⟩,⟨⟨(R u1 Z213 1),Z5100,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R Z6454 u92 92),Z1171,Z1171⟩,⟨(R u42 Z2349 42),(R Z7245 u116 116),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3359⟩,⟨⟨Z496,Z5484,Z496,Z496⟩,⟨Z1399,Z6712,Z1399,Z1399⟩,⟨(R u49 Z2551 49),(R Z7568 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3764⟩,⟨⟨Z721,Z5869,Z721,Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6917,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z4552⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4918,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,(R Z6206 u104 104),Z985,Z985⟩,⟨(R u44 (R u42 Z2140 42) 44),Z7131,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,Z3228⟩,⟨⟨Z284,Z5184,Z284,Z284⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z6522 u116 116),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨(R u102 Z2389 102),Z7292,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3500⟩,⟨⟨Z562,Z5606,Z562,Z562⟩,⟨Z1478,Z6762,Z1478,Z1478⟩,⟨(R Z2645 u116 116),(R (R Z7649 u92 92) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3866⟩,⟨⟨(R u79 Z755 79),Z6016,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1848 100),(R Z6971 u92 92),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u90 Z2995 90),Z4747⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4979,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1065,Z6256,Z1065,Z1065⟩,⟨(R u42 Z2156 42),Z7173,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3263 127)⟩,⟨⟨Z366,Z5244,Z366,Z366⟩,⟨(R u90 Z1271 90),Z6572,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2504 u104 104),Z7360,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3589⟩,⟨⟨(R u15 Z634 15),Z5731,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1515 22),Z6838,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2750,Z7689,Z2750,Z2750⟩,Z4006⟩,⟨⟨(R u79 Z790 79),Z6064,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1907 102),(R Z6998 u116 116),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u127 Z3061 127),Z4779⟩⟩,⟨⟨⟨Z173,Z5047,Z173,Z173⟩,⟨(R u22 Z1086 22),Z6314,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z7224 u116 116),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z434 65),Z5304,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z6642 u104 104) u116 116),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u113 Z2533 113),Z7434,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3661⟩,⟨⟨Z697,Z5826,Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6899,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2840 127),(R Z7730 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4210⟩,⟨⟨(R u90 Z904 90),Z6102,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R u102 Z1974 102) u104 104),Z7049,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u63 Z3128 63),Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4897,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z6168,Z970,Z970⟩,⟨Z2102,(R Z7110 u92 92),Z2102,Z2102⟩,Z3213⟩,⟨⟨(R u65 Z227 65),Z5134,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),(R Z6480 u92 92),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2355 42),Z7255,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3417⟩,⟨⟨(R Z507 u106 106),Z5503,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1403,Z6720,Z1403,Z1403⟩,⟨(R u113 Z2575 113),(R Z7616 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3773⟩,⟨⟨(R u79 Z742 79),Z5958,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z6930,Z1712,Z1712⟩,(R u49 Z2932 49),Z4682⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4924,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z989 24),Z6220,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u42 Z2144 42),Z7141,(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z294 u86 86),Z5189,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1200 24),Z6530,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7333 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3551⟩,⟨⟨(R u44 Z581 44),Z5650,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1495,(R Z6781 u92 92),Z1495,Z1495⟩,⟨(R Z2672 u36 36),(R (R (R Z7670 u92 92) u104 104) u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3875⟩,⟨⟨(R u15 Z760 15),Z6030,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z6979 u92 92) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R u90 Z3006 90),Z4751⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4991,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R Z6268 u104 104),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2230,Z7184,Z2230,Z2230⟩,(R u63 Z3267 63)⟩,⟨⟨Z380,Z5260,Z380,Z380⟩,⟨Z1280,(R Z6590 u116 116),Z1280,Z1280⟩,⟨(R u49 Z2511 49),Z7386,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3613⟩,⟨⟨(R u79 Z648 79),Z5744,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z6859,Z1529,Z1529⟩,⟨Z2781,Z7696,Z2781,Z2781⟩,Z4036⟩,⟨⟨(R u79 Z794 79),Z6072,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1956 102),(R Z7020 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3071,Z4783⟩⟩,⟨⟨⟨Z179,Z5052,Z179,Z179⟩,⟨(R u24 (R u22 Z1090 22) 24),Z6326,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2295,(R (R Z7231 u92 92) u104 104),Z2295,Z2295⟩,Z3316⟩,⟨⟨(R u65 Z446 65),Z5311,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z6662 u116 116),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u113 Z2537 113),(R Z7441 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3686⟩,⟨⟨Z705,Z5833,Z705,Z705⟩,⟨Z1606,Z6904,Z1606,Z1606⟩,⟨(R u127 Z2852 127),(R Z7752 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4356⟩,⟨⟨Z917,Z6110,Z917,Z917⟩,⟨Z2001,Z7057,Z2001,Z2001⟩,(R u127 Z3153 127),Z4853⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25705 ok25705)
