import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s39547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 1098989367538040852) (lf 57349)) (node (lf 1319055) (lf 1008913530995081268) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 138553498501216) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1004423675799896124) (lf 15369543845) (lf 15369543845))) (node (node (lf 1188959098322862084) (lf 3473723) (lf 6789203551122010554406) (lf 1188959098322862084)) (node (lf 58827026571307) (lf 136349106503696) (lf 58827026571307) (lf 58827026571307)) (node (lf 1810629) (lf 1135030264822464608) (lf 1810629) (lf 1810629)) (node (lf 16175194343) (lf 6567671468958578475016) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3408241) (lf 9003001997752602951730) (lf 1187857)) (node (lf 64324987412501) (lf 9150395792063801491480) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 846753699987947532) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 882780299124572168) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330428900450345598996) (lf 13087506460) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 1638444) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 1004396186532397094) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599029) (lf 882782498147827724) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1335431) (lf 3375389) (lf 6789167521225479897124) (lf 1335431)) (node (lf 10805813393) (lf 123158725681248) (lf 10805813393) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 123158724870188) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 1044942872669577284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3342663) (lf 891803991053746214) (lf 2885787659)) (node (lf 1351112876580225036) (lf 9297969740255699828752) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1071978770998051014) (lf 9150593986731289870426) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200673872) (lf 909801896485748744) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 720655664502898824) (lf 3187075) (lf 8560199078488010473528) (lf 720655664502898824)) (node (lf 134702591025331) (lf 9298275989428408090648) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711950537) (lf 1098955282677751820) (lf 16711950537) (lf 16711950537)) (node (lf 66528440393833) (lf 9003001974662858768392) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 1597484) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 100067638165556) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555735073) (lf 1004406082405629994) (lf 53332555735073) (lf 53332555735073)) (node (lf 909407) (lf 90165322481684) (lf 909407) (lf 909407)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 6936804524210208047140) (lf 4630814725)) (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 8264961099116549947444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063176) (lf 945866978798223434) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3293523) (lf 8117414162626811232298) (lf 1155085)) (node (lf 1974447) (lf 9298167898639304491024) (lf 1974447) (lf 1974447)) (node (lf 12470512451469747699730) (lf 122610311200831) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846332147) (lf 6789149491433807593480) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004465171) (lf 878287698908119056) (lf 8560199080687033729084) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 981870486713892892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 111057050353684) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 8117306059743079727116) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384602653) (lf 14631329882) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 136351656640566) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 122607492530226) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 846774590507466772) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 882795692287361060) (lf 4765048839)) (node (lf 56628540203047) (lf 6715317483540607893520) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 1135017069743407162) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 990907373118521426) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3408225) (lf 8560118010396182773810) (lf 1171471)) (node (lf 133603213615283) (lf 113259898847256) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810629) (lf 122604673957896) (lf 1810629) (lf 1810629)) (node (lf 13724918087124272316468) (lf 8560090965708674318344) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429659287) (lf 89620398571544) (lf 9003056050843736145988) (lf 14429659287)) (node (lf 1107986675685179542) (lf 7896134290838605381660) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057693) (lf 1004406082002976804) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 8560090967907697573900) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282853224602) (lf 123156241842220) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516155) (lf 16913072252) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 1004418177973239864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 891816085010481172) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548869) (lf 3522833) (lf 134148203872276) (lf 548869)) (node (lf 1826971) (lf 963877534855512118) (lf 1826971) (lf 1826971)) (node (lf 178125514752004) (lf 810743593928343596) (lf 178125514752004) (lf 178125514752004)) (node (lf 7047274567) (lf 1099000917242314812) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499207) (lf 3547567) (lf 7305739406784581795878) (lf 110510650499207)) (node (lf 90068884532266470469812234) (lf 927820693310373904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 8043744299713359953998) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 630578719991365640) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 3506545) (lf 8560136028093227171896) (lf 44531361882121)) (node (lf 31339638464533) (lf 1080973871933161496) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040023) (lf 891789698409218060) (lf 2040023) (lf 2040023)) (node (lf 7986667575) (lf 7748524298456525225992) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893321) (lf 878301993364799516) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 16107044908) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 1004410480183771174) (lf 16980353181) (lf 16980353181)) (node (lf 17249050845) (lf 990868890010124300) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1597579) (lf 3359007) (lf 8117333094534983532580) (lf 1597579)) (node (lf 1319065) (lf 981897981551394894) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 1008919572671741996) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044900) (lf 909835982755938374) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885902347) (lf 3260747) (lf 6936804527508742930474) (lf 2885902347)) (node (lf 61026049777679) (lf 1008916277358231568) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092016033906830) (lf 9150666047623862812768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974505) (lf 1044909887320129544) (lf 1974505) (lf 1974505))) (node (node (lf 3422724115) (lf 3416479) (lf 1098979471933440056) (lf 3422724115)) (node (lf 103916265447589) (lf 100066027552796) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 122606686879764) (lf 1794139) (lf 1794139)) (node (lf 70926621122617) (lf 828739301008375820) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12550627467) (lf 13087703092) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 119858847760436) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450596896) (lf 1004411579963850794) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105583) (lf 828753594659684372) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 828752496758816804) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 1135043458626453624) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15638012103) (lf 1008916279774150708) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621465800) (lf 1044946171204460618) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 8560199070791429079082) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 85772107743256) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 122604673466376) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 6936741458422261956616) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931263069331474) (lf 878300893047848976) (lf 1098981670956695612) (lf 10182836931263069331474)) (node (lf 101717107957927) (lf 7600869292068403839004) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 115455096930324) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018089) (lf 6936723446222775697420) (lf 17249018089) (lf 17249018089))) (node (node (lf 51131384569869) (lf 16107724912) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 117660227125306) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 1044957721042681906) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 1044932977064558612) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 9002893903664964468772) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 8855139796094808195088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698537163) (lf 963883583377424462) (lf 14698537163) (lf 14698537163)) (node (lf 2072811) (lf 1098993765584724050) (lf 2072811) (lf 2072811))) (node (node (lf 5301723143) (lf 3514795) (lf 8117414167024857743410) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 131951596797976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 1004423672310235144) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 828737103596027912) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 878301993096364056) (lf 990907372917112912) (lf 14429642887)) (node (lf 66524279136309) (lf 9298086840443081441308) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567320846489067548) (lf 1004411579561197604) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846250203) (lf 7305739392490930634764) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 136352529055788) (lf 270363) (lf 270363)) (node (lf 1548449) (lf 131955220676686) (lf 1548449) (lf 1548449)) (node (lf 7047258149) (lf 1098979471933562936) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 990895278289027092) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 1099005860212703252) (lf 77978150488493595035746308)) (node (lf 999887088542466190) (lf 927848738104918074) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1646789) (lf 981883680853491756) (lf 1646789) (lf 1646789)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 3260741) (lf 8560118003799113007142) (lf 684626317392527492)) (node (lf 1053944578863022218) (lf 1134986279256424464) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197556295) (lf 9150593980134220103758) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 9002641686692668473352) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512728584) (lf 3277173) (lf 882806687403638840) (lf 10035389081661512728584)) (node (lf 64325524299813) (lf 9298086838244058185752) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711868617) (lf 76972189941772) (lf 16711868617) (lf 16711868617)) (node (lf 16712130743) (lf 9002920909869565952008) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302635278472) (lf 963877533110681628) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 94902964506261946789871642) (lf 100067235512366) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 91265841102886) (lf 778327) (lf 778327)) (node (lf 16980353213) (lf 747687700647411732) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 7231925407792333471780) (lf 1409359877)) (node (lf 1335331) (lf 1008923975214694486) (lf 1335331) (lf 1335331)) (node (lf 118210990497927) (lf 1008926169741606956) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361844068098150) (lf 1004418178912763974) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10403029131) (lf 3490127) (lf 828755795293700138) (lf 10403029131)) (node (lf 11745452199) (lf 8043708236831480463376) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192721) (lf 14965792788) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 6789140484234552836104) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 3383707) (lf 7453367414664683094076) (lf 12013723795)) (node (lf 846777897163571364) (lf 117658213859356) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 51133398212635) (lf 101159298072596) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710259417144) (lf 1044912086343385100) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1286173) (lf 1638563) (lf 1286173) (lf 1286173)) (node (lf 1126003273486450842) (lf 138550545711156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 876645) (lf 1004423674591936554) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 828755793682972692) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3375405) (lf 9002839860469435924516) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 7600743184681767469072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495625) (lf 8855364995867386429492) (lf 13490495625) (lf 13490495625)) (node (lf 8255266891) (lf 115455096930384) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887652997285959254020) (lf 3440987) (lf 1098971775352045610) (lf 9887652997285959254020)) (node (lf 92484965266054652776169490) (lf 8264843990133075312664) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 133605361377491) (lf 1004403881100640264) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 7748398197666958622728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 963877532305375248) (lf 8560181070686570725444) (lf 1237015)) (node (lf 135802102669479) (lf 8855247889082935050268) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 127558314950676) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 7231889365801174908940) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 136351925076026) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 1004410481391730744) (lf 1892547) (lf 1892547)) (node (lf 2105593) (lf 891813885987192852) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 1044925280483409956) (lf 13355901063)) (node (lf 127005875298439) (lf 98965710602256) (lf 127005875298439) (lf 127005875298439)) (node (lf 14698504331) (lf 1135020369217814606) (lf 14698504331) (lf 14698504331)) (node (lf 2072805) (lf 1098999263142862940) (lf 2072805) (lf 2072805))) (node (node (lf 11745239183) (lf 3342691) (lf 7748515314347014651954) (lf 11745239183)) (node (lf 31339638579237) (lf 109961363685400) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617996332616565440534) (lf 1099000913752653832) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028069) (lf 9002839845076273135624) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13745439023113) (lf 963877532842246168) (lf 1099005860212703312) (lf 13745439023113)) (node (lf 11511308765289750364184) (lf 8855419025868775440412) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14832853149) (lf 122606553006116) (lf 14832853149) (lf 14832853149)) (node (lf 2072701) (lf 8560117989505461846028) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 109964250431534) (lf 221207) (lf 221207)) (node (lf 140750106329248) (lf 131955757547606) (lf 140750106329248) (lf 140750106329248)) (node (lf 1908965) (lf 891816086688284732) (lf 1908965) (lf 1908965)) (node (lf 3227913) (lf 909834881834975252) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 6936723459416915230756) (lf 1335429)) (node (lf 2214797329) (lf 1135014320964337722) (lf 2214797329) (lf 2214797329)) (node (lf 1613957) (lf 963870381587218476) (lf 1613957) (lf 1613957)) (node (lf 16040911015) (lf 945863680263340100) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803498022609030) (lf 3211591) (lf 8560136018197622521894) (lf 900803498022609030)) (node (lf 33538124898317) (lf 7600869285471334072336) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 8265123247394833252438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657395039200723048) (lf 828737101985120264) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 88520417976457) (lf 3375481) (lf 891813886658396216) (lf 88520417976457)) (node (lf 93091568007182266614972436) (lf 9298140881439586730008) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1843353) (lf 990868890211549196) (lf 1843353) (lf 1843353)) (node (lf 16577781943) (lf 8117513223126915891208) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644171) (lf 1116999920441557020) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648939) (lf 123156980039726) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 1004423674323501094) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 846766893925957652) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 7748434241857140441124) (lf 2483134469)) (node (lf 417827) (lf 1008926176385433690) (lf 417827) (lf 417827)) (node (lf 8486466157489772093634) (lf 8264952088618760306734) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 1098987168514957382) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3162451) (lf 9002839863767970807850) (lf 11476885643)) (node (lf 16040452263) (lf 9298122862643030704144) (lf 16040452263) (lf 16040452263)) (node (lf 1513271053890756624) (lf 122608163479612) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8255332435) (lf 738665111048454152) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 107212852977692) (lf 8560172059089269456956) (lf 14161436819)) (node (lf 1098981675319574692) (lf 136349911810076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 104576584825608357357961242) (lf 122608163454996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130793) (lf 6789140486433576091660) (lf 16712130793) (lf 16712130793))) (node (node (lf 51129237069837) (lf 14362632278) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 117659958689846) (lf 33539064504365) (lf 33539064504365)) (node (lf 843843) (lf 1004403883919212594) (lf 843843) (lf 843843)) (node (lf 1153058960071049438) (lf 93463857414164) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 4764803079) (lf 3506477) (lf 8560136017098110894116) (lf 4764803079)) (node (lf 1026919682161262724) (lf 9297843639466133225488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 8855419039062914973748) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 127550328922192) (lf 1925323) (lf 1925323))) (node (node (lf 9731940485) (lf 3244381) (lf 7305739413381651562546) (lf 9731940485)) (node (lf 102816619602099) (lf 98966247473176) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007251) (lf 1004411577682149384) (lf 2007251) (lf 2007251)) (node (lf 68727597867061) (lf 6936777487219280986120) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 1135014318145765392) (lf 990899676335702084) (lf 5838921751)) (node (lf 135801968320663) (lf 1008916278163537948) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 765702102982148132) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8560054939110678544396) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638221) (lf 13423370284) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058205) (lf 14631370842) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 1004413779926663224) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 990893079265738772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271623) (lf 3277113) (lf 9003001990056021557284) (lf 13745036271623)) (node (lf 1035927981061849222) (lf 113259361976336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13624713357) (lf 1117012567778066522) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 630578715964833800) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3309929) (lf 9002920932959310135346) (lf 11745222791)) (node (lf 33538661834773) (lf 7600869289869380583448) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577650899) (lf 1004393985764278284) (lf 16577650899) (lf 16577650899)) (node (lf 16980549861) (lf 7748479262460251439112) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188949) (lf 1116999920173121560) (lf 31338296188949) (lf 31338296188949)) (node (lf 136901614297269) (lf 11677319212) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843421) (lf 1044925280483532836) (lf 1843421) (lf 1843421)) (node (lf 14020102025499227619388) (lf 846753701128798220) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 778255) (lf 1135014320159031342) (lf 778255) (lf 778255)) (node (lf 614467) (lf 136354072559706) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 103360469008444) (lf 2007269) (lf 2007269)) (node (lf 3178765) (lf 1098986069003108372) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3440913) (lf 115454224498708) (lf 90117)) (node (lf 1826977) (lf 1080971125033140276) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1044938474623066172) (lf 1892455) (lf 1892455))) (node (node (lf 1188963496369373188) (lf 3506491) (lf 9002812839971183280166) (lf 1188963496369373188)) (node (lf 32438747488267) (lf 138548129792016) (lf 32438747488267) (lf 32438747488267)) (node (lf 1613965) (lf 1117024662405972080) (lf 1613965) (lf 1613965)) (node (lf 16175194319) (lf 6789032397843495747592) (lf 16175194319) (lf 16175194319))) (node (node (lf 9346855575561) (lf 3441009) (lf 9003056040948131495986) (lf 9346855575561)) (node (lf 33538930286629) (lf 9297969744653746339864) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 1004406080392364044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8117450172732132589576) (lf 2023543) (lf 2023543))) (node (node (lf 10330428896601853558792) (lf 107212853051420) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 13825065004) (lf 16711622837) (lf 16711622837)) (node (lf 2072797) (lf 1004400584578973734) (lf 2072797) (lf 2072797)) (node (lf 16980599005) (lf 8117450174931155845132) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1597575) (lf 3391773) (lf 6936741473815424745508) (lf 1597575)) (node (lf 1319069) (lf 131954818441328) (lf 1319069) (lf 1319069)) (node (lf 12027736546106338197510) (lf 131954818023468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1044957722250641476) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3162443) (lf 6789203553321033809962) (lf 5033271307)) (node (lf 1351112876580175884) (lf 8043618164838932889616) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 999912930287337614) (lf 9298167939321234718810) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 74772159561736) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 3219847) (lf 945857082321141816) (lf 1204243)) (node (lf 103915996995749) (lf 10469343260) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101141145) (lf 1099000914021089292) (lf 15101141145) (lf 15101141145)) (node (lf 66528440393785) (lf 738667307118788620) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698127515) (lf 11678277678) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393243) (lf 102266661453876) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695248) (lf 882798991828877354) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138689183988937637950) (lf 990882084149297172) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 7231952429390097743908) (lf 9463472261)) (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 927851486481334324) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621465828) (lf 1004418179181199434) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740152582155) (lf 3342675) (lf 8560136020396645777450) (lf 24740152582155)) (node (lf 16174669969) (lf 9150666003643397701648) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 127558314950719) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662547) (lf 6936723444023752441864) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496389) (lf 10939924496) (lf 945859281344397372) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 1008892084880769052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 122609103093780) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114409) (lf 8560027917512914272268) (lf 16712114409) (lf 16712114409))) (node (node (lf 33537050976269) (lf 15033720928) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 138550679928886) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 1004418177570586674) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 882803388063301652) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3522863) (lf 7748515306650433257508) (lf 9597689991)) (node (lf 10846928735012479320070) (lf 900805697044971536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 8265069188806141919290) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 1004423677276291154) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3440993) (lf 9002839868166017318962) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 117657945423896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2007261) (lf 1004418174752014344) (lf 2007261) (lf 2007261)) (node (lf 13724936101522781798452) (lf 9002812823478508863496) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282159251) (lf 107212584615960) (lf 990900775847329862) (lf 12282159251)) (node (lf 1107986125593821334) (lf 8043708243428550230044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1567320846489067610) (lf 882795693293994020) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 9002812825677532119052) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939724) (lf 123158389325868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 117661569302606) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1004423675531460664) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 909830483788398612) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 90119) (lf 3178773) (lf 990907372917112852) (lf 90119)) (node (lf 1237135) (lf 1008913531129298998) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 837768490630152236) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 891820484734795844) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 3178821) (lf 7453313359374526644262) (lf 84122371432581)) (node (lf 837765199679471754) (lf 981863889644126224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 8265105228598277226574) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 7748263089678137262088) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 9002857885863061717048) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 1135017067461705752) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761433) (lf 1004411577950584844) (lf 1761433) (lf 1761433)) (node (lf 16712130803) (lf 8117459179931387346952) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416393367) (lf 878304192388087836) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487979) (lf 16643981356) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 891803992060379174) (lf 1826911) (lf 1826911)) (node (lf 17249050813) (lf 1044912086343876620) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 8560054952304818077732) (lf 7158066364012550996100)) (node (lf 1319057) (lf 1008919579315667022) (lf 1319057) (lf 1319057)) (node (lf 127007486189767) (lf 1080977167783411756) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044900) (lf 1004413780866187334) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033385995) (lf 3342667) (lf 7231952432688632627242) (lf 5033385995)) (node (lf 11142328850567594852390) (lf 1080973871396290576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192783) (lf 9298240000213807661152) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105585) (lf 1098953083653881864) (lf 2105585) (lf 2105585))) (node (node (lf 5570207763) (lf 3506557) (lf 8560235107285029503032) (lf 5570207763)) (node (lf 134702859493557) (lf 102265050841116) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133398278219) (lf 93464864047124) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 846753699786293260) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 12215148598) (lf 14698111115) (lf 14698111115)) (node (lf 138001260044443) (lf 123157382692916) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821469) (lf 93464864358442) (lf 17248821469) (lf 17248821469)) (node (lf 2105567) (lf 846767993437601812) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 7748461263454904713252) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 5756068777307456864272) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490512009) (lf 1080973873812209716) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621449416) (lf 1044957722653294666) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 9002920928561263624234) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 6641530511643681980440) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309248211) (lf 1004392885984198664) (lf 16309248211) (lf 16309248211)) (node (lf 16846315731) (lf 7231889363602151653384) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182836929063844724740) (lf 109964250185744) (lf 8560235109484052758588) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 7896017197248293535772) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 122609640030228) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185273) (lf 747674509326467084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85835946946058649289785356) (lf 16644333688) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 119859250413626) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 1099000916571226162) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 1098976173398310932) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 891802891542118436) (lf 11208351879)) (node (lf 100617059360903) (lf 9150287701274697891856) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772278987) (lf 981897981886939214) (lf 15772278987) (lf 15772278987)) (node (lf 16980517093) (lf 1099000918718709842) (lf 16980517093) (lf 16980517093))) (node (node (lf 5301985295) (lf 3539297) (lf 8560136024794692288562) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 136349643374616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 1044909887320743944) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549875) (lf 7748461248061741924360) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 878304192119652376) (lf 1044950569250865232) (lf 14429905047)) (node (lf 66524279136281) (lf 8043744272225569259548) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 909817291058266148) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 7453313345080875483148) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 878300895061114926) (lf 270359) (lf 270359)) (node (lf 2105533) (lf 136353267253326) (lf 2105533) (lf 2105533)) (node (lf 7852564549) (lf 1099000916973879352) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 1044938474622779412) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 6272640672762163413028) (lf 1106053)) (node (lf 2214830105) (lf 963877535123947578) (lf 2214830105) (lf 2214830105)) (node (lf 15369576645) (lf 1008905279020367916) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 107757508788287) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 3293509) (lf 9002839861568947552294) (lf 7379382255801213173892)) (node (lf 8633913991695749628042) (lf 900815592649768976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43435743043599) (lf 9298167932724164952142) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 738665108095533064) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512712200) (lf 3309941) (lf 7748515317645549535288) (lf 10035389081661512712200)) (node (lf 64325524299797) (lf 8265123213309972791320) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430052505) (lf 122604942393356) (lf 14430052505) (lf 14430052505)) (node (lf 16577880279) (lf 945830694042075144) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 981891931620196380) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 102266258800686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 122606687223846) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 765702099425329172) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 7305712384087305895972) (lf 2483101701)) (node (lf 303139) (lf 1008923977362178134) (lf 303139) (lf 303139)) (node (lf 127007083520135) (lf 1135026961187029036) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621361844068098148) (lf 990900776048754758) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11476770955) (lf 3211601) (lf 7748461266753439596586) (lf 11476770955)) (node (lf 11745452175) (lf 9150512881256066826256) (lf 11745452175) (lf 11745452175)) (node (lf 1513271053890756686) (lf 122606552866852) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679219) (lf 6936714436824497684488) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 3441023) (lf 882808886426894396) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 119857237147676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 67626072694859) (lf 122607894986772) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710125199416) (lf 1098955282677137420) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 15944730714125) (lf 1638595) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126003273486385306) (lf 102266795671606) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942181) (lf 1044928579018416170) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 846770192460890132) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 7231970443788607258660) (lf 1006706695)) (node (lf 98967120789636) (lf 8043465042451602014224) (lf 98967120789636) (lf 98967120789636)) (node (lf 128106595131529) (lf 9298086853637220974644) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 122609640030288) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997286160605188) (lf 3490139) (lf 8560235099588448108586) (lf 9887652997286160605188)) (node (lf 92487031301390908245950482) (lf 9297861658262689251352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1004406080123928584) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 8117333079141820743688) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 981891930814890000) (lf 909834882237677636) (lf 3691192343)) (node (lf 100617327796375) (lf 900822190524940316) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 134148203995156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615731) (lf 7453250294686092181516) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736230924) (lf 107214061027372) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399665309) (lf 138550948364346) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892515) (lf 891813887665029176) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 909828284765110292) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 1098968476817162276) (lf 13356032135)) (node (lf 819750800901554310) (lf 100065222246416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 981902379933450326) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573144292) (lf 1099000919389798492) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 13892722831) (lf 3178857) (lf 8560172053591711318066) (lf 13892722831)) (node (lf 31339638579221) (lf 1116976278525018136) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672278) (lf 122604941901836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 7231970428395444469768) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759301653) (lf 981891931351760920) (lf 31337759301653) (lf 31337759301653)) (node (lf 1405189058262892568) (lf 8855446047466539712540) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 16980353243) (lf 945846088077295652) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084797) (lf 9002839847275296391180) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 221199) (lf 963877534318641198) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 138552827412566) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1004411581171810364) (lf 16443580645) (lf 16443580645)) (node (lf 3260681) (lf 107757508788244) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 7231871364596804927524) (lf 1597573)) (node (lf 6509830169) (lf 113263121031246) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 109963645501484) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1004418178778546244) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803498022609028) (lf 3227975) (lf 9002857875967457067046) (lf 900803498022609028)) (node (lf 33538124849165) (lf 8043591143241168617488) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929432590) (lf 8855419057754612645974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657386792662138960) (lf 846751500763037704) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731940489) (lf 3424633) (lf 8560181064089500958776) (lf 9731940489)) (node (lf 93091568025198314593222676) (lf 8855446045267516456984) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2040009) (lf 1004423672578670604) (lf 2040009) (lf 2040009)) (node (lf 16577650871) (lf 8560235080896750436360) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 1134992876326117404) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 131953073193006) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 1044957720237375526) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 882795691481792532) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 8117369123332002562084) (lf 4630618117)) (node (lf 1351843) (lf 1080983770423492698) (lf 1351843) (lf 1351843)) (node (lf 7896134315035445444742) (lf 900819992709611566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 1099000917913403462) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3195219) (lf 7231970447087142141994) (lf 13624369291)) (node (lf 131403384971407) (lf 8855419019271705673744) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 122608700391487) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 7748371176069194350600) (lf 8255332403) (lf 8255332403))) (node (node (lf 945853788618670227) (lf 1335363) (lf 9002893916859104002108) (lf 945853788618670227)) (node (lf 1098981675520925860) (lf 138548935098396) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 104576584825608357357895706) (lf 107758515421204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 6936714439023520940044) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888187405) (lf 14362001475) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 119858981978166) (lf 33539064504349) (lf 33539064504349)) (node (lf 843811) (lf 1004406082942500914) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 1044928579017981972) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 9002857874867945439268) (lf 2617368583)) (node (lf 1026919682161262724) (lf 85771570872336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979639883) (lf 8855446060660679245876) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925291) (lf 127558314950736) (lf 1925291) (lf 1925291))) (node (node (lf 10537279629) (lf 3277149) (lf 7453313365971596410930) (lf 10537279629)) (node (lf 100617462112403) (lf 100065759117336) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832787653) (lf 909801897895477256) (lf 14832787653) (lf 14832787653)) (node (lf 13724936103172250681444) (lf 7231925392399170682888) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893331) (lf 878287699444989976) (lf 1044942872669454404) (lf 10268893331)) (node (lf 828762948696850582) (lf 1080973872201596956) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057755) (lf 1004396186398179364) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 6789203536828359393292) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730829) (lf 113262784528428) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091061) (lf 15034024032) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 101161445752888) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 1044936275599491092) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 3309881) (lf 9003056033251550101540) (lf 13745036271621)) (node (lf 1400875) (lf 119856431841296) (lf 1400875) (lf 1400875)) (node (lf 1810635) (lf 1135026966287581274) (lf 1810635) (lf 1810635)) (node (lf 7449960495) (lf 6051162634893771505672) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892706439) (lf 3342697) (lf 1098976173398556722) (lf 13892706439)) (node (lf 64325524299827) (lf 8043591147639215128600) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577650887) (lf 765688908842614796) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461493) (lf 8117414143935113560072) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 12080021548) (lf 12416639129) (lf 12416639129)) (node (lf 16980386013) (lf 1044957720103157796) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 8117414146134136815628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 109964250480692) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 138553095848026) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 122608163618876) (lf 1876165) (lf 1876165)) (node (lf 3244301) (lf 108857020432404) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 120952453726228) (lf 155653)) (node (lf 1269911) (lf 109964250497078) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1044957721713770556) (lf 7449944167) (lf 7449944167))) (node (node (lf 1188963496839159812) (lf 3522875) (lf 6936804525309719674918) (lf 1188963496839159812)) (node (lf 90067113590792198824411146) (lf 810727101253910544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1810573) (lf 1135039060915486832) (lf 1810573) (lf 1810573)) (node (lf 16175194287) (lf 6936606350433440595976) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361898505) (lf 3457393) (lf 7231970454783723536440) (lf 44531361898505)) (node (lf 33538930286613) (lf 900822190256504856) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843415) (lf 882782499154460684) (lf 1843415) (lf 1843415)) (node (lf 8121147479) (lf 8560172030501967134728) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598984) (lf 878297595318222876) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622809) (lf 14362001452) (lf 16711622809) (lf 16711622809)) (node (lf 1810589) (lf 1004403883113906214) (lf 1810589) (lf 1810589)) (node (lf 16980598973) (lf 891789697402585100) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1204363) (lf 3490077) (lf 7231889378995314442276) (lf 1204363)) (node (lf 15100813469) (lf 131954818703472) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 138551887888428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 1098986069003329604) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885804043) (lf 3195211) (lf 6936777505910978658346) (lf 2885804043)) (node (lf 1433647) (lf 927851484065415184) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 9150666044325327929434) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974511) (lf 945830694041583624) (lf 1974511) (lf 1974511))) (node (node (lf 1543675923) (lf 3375485) (lf 990893079265935416) (lf 1543675923)) (node (lf 134702859460787) (lf 95667980976156) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711753881) (lf 122606552645652) (lf 16711753881) (lf 16711753881)) (node (lf 66528440295481) (lf 765688905285664780) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627475) (lf 13087653934) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 13423247412) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 1004410480452206634) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 1044925280483049492) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 7305739405685070168100) (lf 11074084997)) (node (lf 29140078338053) (lf 1135030262339436640) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147973) (lf 963880283500363828) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 990902975072010314) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957888523) (lf 3359063) (lf 9002857878166480322602) (lf 24740957888523)) (node (lf 1974417) (lf 9298239956233342550032) (lf 1974417) (lf 1974417)) (node (lf 14698602707) (lf 1004379691844468744) (lf 14698602707) (lf 14698602707)) (node (lf 16443662515) (lf 7748380183268449107976) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 13087408144) (lf 990895278289190972) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 1134992876326191132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 6375997460) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238713) (lf 6272640659568023879692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237020685) (lf 15033983072) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 13423296570) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925349) (lf 1004423675128807474) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 97861903990804) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 8117450188125295378468) (lf 10134560903)) (node (lf 10847144912193109418018) (lf 7600761199080276983824) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12175328519691862294538) (lf 8265105217603160948794) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517099) (lf 1044950569250971730) (lf 16980517099) (lf 16980517099))) (node (node (lf 5301739535) (lf 3473761) (lf 7231970451485188653106) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 119856968712216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007237) (lf 990866690986729480) (lf 2007237) (lf 2007237)) (node (lf 13724936103172250566708) (lf 6936804508817045258248) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14429642899) (lf 878297595049787416) (lf 1098987168514834502) (lf 14429642899)) (node (lf 1515577) (lf 8265069172313467502620) (lf 1515577) (lf 1515577)) (node (lf 1567305453124927516) (lf 1004410480049553444) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 6936804511016068513804) (lf 16846315739) (lf 16846315739))) (node (node (lf 990895282651873420) (lf 131954482479148) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516143) (lf 119860592590926) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1044936275599548472) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 103359462211604) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 1098993765584617492) (lf 155655)) (node (lf 1826967) (lf 1135014320695902262) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 109963242799148) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499205) (lf 3195205) (lf 828753596270444582) (lf 110510650499205)) (node (lf 1053944579064422562) (lf 1008885487811002384) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806795) (lf 8265123242996786741326) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 8117197971152999383048) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389073414974177288) (lf 3178869) (lf 7305793459875714990136) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 8265069170114444247064) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255881) (lf 909804096918732812) (lf 15101255881) (lf 15101255881)) (node (lf 16712130791) (lf 7748542312855034740744) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780617) (lf 109964250284060) (lf 10805780617) (lf 10805780617)) (node (lf 67624059232299) (lf 16912449580) (lf 67624059232299) (lf 67624059232299)) (node (lf 794719) (lf 1004411579695415334) (lf 794719) (lf 794719)) (node (lf 16980549853) (lf 1098955282677628940) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1089541) (lf 3440927) (lf 6789203550022498926628) (lf 1089541)) (node (lf 15100813457) (lf 1135020368882270286) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986823) (lf 1135020364117164076) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621357445551800420) (lf 108858027147334) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5033517067) (lf 3359055) (lf 7305739408983605051434) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 1117002668415320080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750412305) (lf 9298276029010826690656) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248952553) (lf 6272631650169745866760) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570256915) (lf 3539325) (lf 8560280143281303289912) (lf 5570256915)) (node (lf 134702591025317) (lf 13423050780) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398278171) (lf 122606955347988) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710259515448) (lf 882782497342128140) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698373275) (lf 13087719478) (lf 14698373275) (lf 14698373275)) (node (lf 846779546229620890) (lf 131953475846196) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1153045214564941984) (lf 945849386612178986) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 882796790993436692) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 8117396144929766834212) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 83572547584016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595147913) (lf 7896134304032744914996) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 1098989367538212938) (lf 1925227) (lf 1925227))) (node (node (lf 9887652990688889487364) (lf 3539287) (lf 990885382684540970) (lf 9887652990688889487364)) (node (lf 30240126951443) (lf 900805697581842456) (lf 30240126951443) (lf 30240126951443)) (node (lf 14698569875) (lf 1004393985495842824) (lf 14698569875) (lf 14698569875)) (node (lf 16846315699) (lf 7453250292487068925960) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836931262867980292) (lf 927820693310300176) (lf 8560280145480326545468) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 8043591149838238384156) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 122610311200788) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712016057) (lf 6567806579146423091212) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127663781805736280084) (lf 16644595832) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 123157785346106) (lf 12685107381) (lf 12685107381)) (node (lf 1925351) (lf 1004406083345154104) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 846777889042399252) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 945846087204864036) (lf 13355835527)) (node (lf 127005875364007) (lf 9664036880) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197963) (lf 1008919579651211342) (lf 13893197963) (lf 13893197963)) (node (lf 1974501) (lf 1044956066809110620) (lf 1974501) (lf 1974501))) (node (node (lf 9731956875) (lf 3162467) (lf 9002857882564526833714) (lf 9731956875)) (node (lf 1482805) (lf 138548666662936) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1044957718224109576) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576181) (lf 8117396129536604045320) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026202252887867526) (lf 109964250251288) (lf 1044956066809086032) (lf 7896026202252887867526)) (node (lf 66524279119897) (lf 8265105201110486532124) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810651) (lf 1004413778584485924) (lf 1810651) (lf 1810651)) (node (lf 16846119099) (lf 828739302619283468) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 878301994572759086) (lf 270351) (lf 270351)) (node (lf 1515681) (lf 138552290541646) (lf 1515681) (lf 1515681)) (node (lf 7852564517) (lf 882808887433527356) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 1098981670956531732) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 6567788577942053109796) (lf 1138821)) (node (lf 2214830097) (lf 981891933633462330) (lf 2214830097) (lf 2214830097)) (node (lf 13490495621) (lf 1080962874132037676) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 107758515519556) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 3342661) (lf 7231970444888118886438) (lf 900799099506311300)) (node (lf 33538124898341) (lf 9297942718657935556624) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197556239) (lf 9150666037728258162766) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856913489) (lf 747672307484491784) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956877) (lf 3342709) (lf 8117450199120411656248) (lf 9731956877)) (node (lf 64324987297813) (lf 8855419023669752184856) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843401) (lf 945832893937762316) (lf 1843401) (lf 1843401)) (node (lf 16577880247) (lf 990866690986868744) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 13423198254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 945847187588923430) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 801730896981164052) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 7453286336677250744356) (lf 4630585349)) (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 1080987063388209196) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 1004423676470984774) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3244369) (lf 8117396148228301717546) (lf 13624254603)) (node (lf 16040452267) (lf 9298086833846011674640) (lf 16040452267) (lf 16040452267)) (node (lf 1513262256791076880) (lf 122606687084582) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986896979) (lf 7231862342004387381256) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013756563) (lf 3506559) (lf 7748515319844572790844) (lf 12013756563)) (node (lf 1098981675520925874) (lf 123155772080156) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 50033349713947) (lf 103358321360916) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130805) (lf 6125057699778824273932) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537051025429) (lf 13825761358) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126002723126591642) (lf 13423263798) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 1044957720505810986) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 882798990016725012) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1543577607) (lf 3440941) (lf 846766895268331556) (lf 1543577607)) (node (lf 125356406513826) (lf 8264825971336519286800) (lf 125356406513826) (lf 125356406513826)) (node (lf 15638012041) (lf 8265105214304626065460) (lf 15638012041) (lf 15638012041)) (node (lf 1958123) (lf 120952655151184) (lf 1958123) (lf 1958123))) (node (node (lf 9731940491) (lf 3539291) (lf 6936804531906789441586) (lf 9731940491)) (node (lf 92487031319405306755432466) (lf 10200907800) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810643) (lf 882780300131205128) (lf 1810643) (lf 1810643)) (node (lf 68727597867123) (lf 9002776794681489833992) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 8560199085085080240196) (lf 5838675991)) (node (lf 135801968418983) (lf 927851484870721564) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 134155384815636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615723) (lf 765688907835981836) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914386186381) (lf 107214597963820) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021045) (lf 13826064462) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990891) (lf 1004411580903374904) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 101160438923284) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 8560235096289913225252) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 102264245534736) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 1080981571735781462) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1099005860212703327) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3211625) (lf 9002893911361545863218) (lf 11745222795)) (node (lf 64325255864371) (lf 900815593186639896) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248573974) (lf 1004392886252634124) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114405) (lf 7453331357280361742344) (lf 16712114405) (lf 16712114405))) (node (node (lf 31337759301641) (lf 1008913529116033048) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 9298167905236374257692) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 1004418176631062564) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 7231970430594467725324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778267) (lf 981891932828155950) (lf 778267) (lf 778267)) (node (lf 565315) (lf 123159932829786) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 909830485197799484) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 945863679390810132) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3490073) (lf 747687703466000420) (lf 1138823)) (node (lf 6509830161) (lf 117661167542358) (lf 6509830161) (lf 6509830161)) (node (lf 47834057990151) (lf 1008908577555300396) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 990899676537126980) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3260743) (lf 882796791798988838) (lf 1138699)) (node (lf 11068316684945203691532) (lf 8264952072126085890064) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131405532717255) (lf 9150593984532266614870) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723024) (lf 882780298318872584) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10805715085) (lf 3449251) (lf 9002902921859335503928) (lf 10805715085)) (node (lf 103916265447603) (lf 9150593950447406153752) (lf 103916265447603) (lf 103916265447603)) (node (lf 1646745) (lf 1044912086343999500) (lf 1646745) (lf 1646745)) (node (lf 9150697582724241866934) (lf 9002956938666584981512) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 136351119769646) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 1099000915765919782) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 891802890870751252) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 8560090981101837107236) (lf 2483200005)) (node (lf 1368227) (lf 1117012567442522202) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 8265105211006091182126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 111057050402890) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 3227987) (lf 7453331375972059414570) (lf 13624500363)) (node (lf 1071952929991475342) (lf 9150566924451595370512) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12470512453668972421186) (lf 122608834625599) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7718199347) (lf 8117306057544056471560) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944596496403) (lf 107214463729699) (lf 891816085681651772) (lf 15944596496403)) (node (lf 1499191) (lf 810733698323677212) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 122608700391444) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130745) (lf 7231862344203410636812) (lf 16712130745) (lf 16712130745))) (node (node (lf 51129505521685) (lf 14362894422) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860085) (lf 123157516910646) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 1004410480989077554) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 1098971775351734292) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764852231) (lf 3408175) (lf 7305793448880598712356) (lf 4764852231)) (node (lf 1368103) (lf 6420169578360718196752) (lf 1368103) (lf 1368103)) (node (lf 58829174300683) (lf 9298167918430513791028) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 134148203995216) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246853) (lf 3318163) (lf 828760193340211250) (lf 10537246853)) (node (lf 133602945179827) (lf 102264782405656) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443482323) (lf 1004413776705437704) (lf 16443482323) (lf 16443482323)) (node (lf 112434676557187077582389300) (lf 801715505831755784) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268893319) (lf 10939990040) (lf 1098986069003206724) (lf 10268893319)) (node (lf 1107986675685277862) (lf 1117002669220626460) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555816989) (lf 1004400584444756004) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 6936777489418304241676) (lf 16980599027) (lf 16980599027))) (node (node (lf 846764701413228684) (lf 117660831105068) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16980091037) (lf 16107765872) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 122607895183416) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 1098979471933243412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 3359035) (lf 6789167522324991524902) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 123154966773776) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832722061) (lf 1080987069293920352) (lf 14832722061) (lf 14832722061)) (node (lf 7449731119) (lf 6124949611188743929864) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3285391) (lf 9002956961756329164850) (lf 13892968591)) (node (lf 29140480991253) (lf 8264952076524132401176) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 1004400582834143244) (lf 14430036119) (lf 14430036119)) (node (lf 16980549813) (lf 8560136001704948105224) (lf 16980549813) (lf 16980549813))) (node (node (lf 31338296188937) (lf 10469269532) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622839) (lf 12214255660) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 1098968476817285156) (lf 15101304989) (lf 15101304989)) (node (lf 14020102025499227422780) (lf 8560136003903971360780) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319067) (lf 927848737702264884) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 131956428636256) (lf 1614019) (lf 1614019)) (node (lf 1876133) (lf 945859282216828988) (lf 1876133) (lf 1876133)) (node (lf 3293453) (lf 1098987168514752532) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3490065) (lf 127550328799252) (lf 286725)) (node (lf 1269903) (lf 927848737836482614) (lf 1269903) (lf 1269903)) (node (lf 178127595151426) (lf 138555109113976) (lf 178127595151426) (lf 178127595151426)) (node (lf 7986815079) (lf 1098981670956818492) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122371432583) (lf 3350935) (lf 7231952430489609371686) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 109960826814480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120959836651660) (lf 1135043458961997944) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943823) (lf 7231754255613330292744) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143082815497) (lf 3482023) (lf 846777890384609336) (lf 18143082815497)) (node (lf 64325524332597) (lf 927851484602286104) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761481) (lf 1004410478438940684) (lf 1761481) (lf 1761481)) (node (lf 8121147447) (lf 9002893888271801679880) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345582600) (lf 878300893853155356) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1116994424628740248) (lf 15033172012) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16980353181) (lf 1004406082137194534) (lf 16980353181) (lf 16980353181)) (node (lf 17249050869) (lf 945832893065330700) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1335435) (lf 3522845) (lf 765702101975515172) (lf 1335435)) (node (lf 10805780625) (lf 963883583041880142) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821735768159698950) (lf 981897974504865836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 1099000917779185732) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033287691) (lf 3244363) (lf 9002812842170206535722) (lf 5033287691)) (node (lf 61026049810471) (lf 981894679593959440) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998018190) (lf 9298239996915272777818) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 990866690986377224) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812111379) (lf 3391869) (lf 1044936275599687736) (lf 1812111379)) (node (lf 134702322573477) (lf 98966515908636) (lf 134702322573477) (lf 134702322573477)) (node (lf 1117015867253129368) (lf 91265840758804) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926621122665) (lf 801717702841499660) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111123) (lf 12080930868) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 113261777895476) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 891806191083634730) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105591) (lf 1098968476816801812) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 7453313358275015016484) (lf 13221568645)) (node (lf 55528894341157) (lf 1135030264486920288) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 981894682009878580) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 1004423676739420234) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 24740957921293) (lf 3408215) (lf 882798990822244394) (lf 24740957921293)) (node (lf 16107552912) (lf 9298275985030361579536) (lf 16107552912) (lf 16107552912)) (node (lf 16309215443) (lf 74773166194696) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 6567806576947399835656) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182728842672787832836) (lf 107212047745040) (lf 1044938474622943292) (lf 10182728842672787832836)) (node (lf 93696104730988573316399126) (lf 900818891990007836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003407855819) (lf 14965932052) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114361) (lf 6789149493632830849036) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569877) (lf 16107462768) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 113262180548666) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990885) (lf 1044932977064927282) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 990889780730806292) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 8560172045895129923620) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 8264843985735028801552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 8855419042361449857082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974507) (lf 1044957723190165586) (lf 1974507) (lf 1974507))) (node (node (lf 5301723147) (lf 3490145) (lf 846774591849726002) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 123155503644696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134155184259268) (lf 990866691188293640) (lf 134155184259268) (lf 134155184259268)) (node (lf 139104933028083) (lf 7231952413996934955016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 878300893584719896) (lf 990902974870585418) (lf 12282159239)) (node (lf 31339772813337) (lf 8855364982673246896156) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567320846287716380) (lf 891802892548751396) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846315707) (lf 7231952416195958210572) (lf 16846315707) (lf 16846315707))) (node (node (lf 990895282853224588) (lf 136350381572140) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548473) (lf 123159127523406) (lf 1548473) (lf 1548473)) (node (lf 7047258181) (lf 1044957721445335096) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 945859281344233492) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 1098999263142838292) (lf 155659)) (node (lf 1826959) (lf 109964250529850) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 927840484519739436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 3227973) (lf 8117396146029278461990) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 1080943082922672144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523106831) (lf 8855419053356566134862) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 8559919828922833928200) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728588) (lf 3195253) (lf 7453367412465659838520) (lf 10035389081661512728588)) (node (lf 33538661720085) (lf 8855364980474223640600) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255833) (lf 1004413776973873164) (lf 15101255833) (lf 15101255833)) (node (lf 16712130775) (lf 8117477194329896861704) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393353) (lf 927848736091652124) (lf 12416393353) (lf 12416393353)) (node (lf 67623924949035) (lf 98967723868206) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 1004413778718703654) (lf 778331) (lf 778331)) (node (lf 16980549821) (lf 8560235083095773691916) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 872488965) (lf 3473695) (lf 6936777502612443775012) (lf 872488965)) (node (lf 1843361) (lf 981902379597906006) (lf 1843361) (lf 1843361)) (node (lf 127008023060679) (lf 1008923970718318636) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598311524) (lf 122608834707526) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9597722763) (lf 3457359) (lf 7453313361573549899818) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 1135017066924834832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434513) (lf 9298276037806919712880) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 6567779555349635563528) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 3359103) (lf 9003056044246666379320) (lf 5570453523)) (node (lf 134702859460773) (lf 113260167282716) (lf 134702859460773) (lf 134702859460773)) (node (lf 67626206978123) (lf 122607492284436) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872496543863466164280) (lf 76971182817292) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8043618171440365453450) (lf 12483584058) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126003273486450858) (lf 136351522422836) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 843877) (lf 990885382885965866) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 1098969576328445972) (lf 2056431) (lf 2056431)))) (node (node (node (lf 882795696314450053) (lf 3326251) (lf 8560118002699601379364) (lf 882795696314450053)) (node (lf 10773348927598900822020) (lf 900803498021683216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012101) (lf 8265069185507607035956) (lf 15638012101) (lf 15638012101)) (node (lf 7449960523) (lf 1099000918181838922) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887652997286160605194) (lf 3359067) (lf 1044928579018293290) (lf 9887652997286160605194)) (node (lf 63225610018867) (lf 8043483061248158040088) (lf 63225610018867) (lf 63225610018867)) (node (lf 16309182611) (lf 1004400582565707784) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 765686708812726280) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931263069331460) (lf 927848735286345744) (lf 891820483728162884) (lf 10182836931263069331460)) (node (lf 101717107859607) (lf 8264952078723155656732) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 127550328922132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 6789167508031340363788) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280076) (lf 16912769148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 131953878499386) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 882806688410271800) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 882806686598234132) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 990882084149657636) (lf 11208417415)) (node (lf 127005338427527) (lf 95667175669776) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772377291) (lf 1080977173689270350) (lf 15772377291) (lf 15772377291)) (node (lf 2072817) (lf 1044957723861254236) (lf 2072817) (lf 2072817))) (node (node (lf 9731956871) (lf 3309923) (lf 882803388868755506) (lf 9731956871)) (node (lf 33538930286643) (lf 810731499300421656) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248672326) (lf 1098953083654496264) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662517) (lf 8560117987306438590472) (lf 16443662517) (lf 16443662517))) (node (node (lf 1253401) (lf 963859940656201752) (lf 1098999263142838352) (lf 1253401)) (node (lf 1405154423445291032) (lf 8265123215508996046876) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16980353243) (lf 90166329475108) (lf 16980353243) (lf 16980353243)) (node (lf 9298289549712696230074) (lf 7748461250260765179916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 878304193596047406) (lf 778273) (lf 778273)) (node (lf 2105529) (lf 123159664394326) (lf 2105529) (lf 2105529)) (node (lf 6778560549) (lf 1004410481660166204) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 891820483057057812) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 6789149506826970382372) (lf 1204357)) (node (lf 6509830173) (lf 1116999922454822970) (lf 6509830173) (lf 6509830173)) (node (lf 1876165) (lf 1135006070465789996) (lf 1876165) (lf 1876165)) (node (lf 16040911047) (lf 122608700489796) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803497552822404) (lf 3162439) (lf 846767994779959334) (lf 900803497552822404)) (node (lf 24741897609229) (lf 900818891184701456) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 9298239990318203011150) (lf 61028197523471) (lf 61028197523471)) (node (lf 70926084153425) (lf 765686706262409224) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9731956873) (lf 3252619) (lf 8560172056890246201400) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 9150566928849641881624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2040033) (lf 1004418175020449804) (lf 2040033) (lf 2040033)) (node (lf 16577781975) (lf 1098953083654373384) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 1080971123422527516) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 113261375242286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 1004418176765280294) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 828752495148040212) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 801730898994544676) (lf 1409392645)) (node (lf 352291) (lf 1135024766928781398) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 1135030259721961516) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404873) (lf 1044957722384859206) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3260753) (lf 8560118005998136262698) (lf 11476787339)) (node (lf 11745419407) (lf 8043744265628499492880) (lf 11745419407) (lf 11745419407)) (node (lf 1513271052884099088) (lf 122607895044152) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986896947) (lf 7453223270889304653832) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 3539327) (lf 8117450201319434911804) (lf 14161240211)) (node (lf 1098979476296319140) (lf 131951865233436) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 67626072629275) (lf 103360468844564) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554745) (lf 6567779557548658819084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129237069845) (lf 13826023502) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548349) (lf 113261912113206) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1099000916034355242) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 909820588183601172) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 8117414159328276348964) (lf 2617319431)) (node (lf 125355399856260) (lf 8855121781696298680336) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044945627757707400) (lf 8265123228703135580212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056427) (lf 122610311200848) (lf 2056427) (lf 2056427))) (node (node (lf 10537246859) (lf 3178845) (lf 7231952437086679138354) (lf 10537246859)) (node (lf 92487031319406406267060242) (lf 95667712540696) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1728709) (lf 1004410478170505224) (lf 1728709) (lf 1728709)) (node (lf 68727597867109) (lf 6789203534629336137736) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691175955) (lf 1080971122617221136) (lf 945863679390908484) (lf 3691175955)) (node (lf 135801968418967) (lf 981894680399265820) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956382669815962) (lf 1004393987374891044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 8117333081340843999244) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730843) (lf 107214866432044) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 14362935382) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 909828286174543928) (lf 1925315) (lf 1925315)) (node (lf 2105569) (lf 945857082320945172) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1122313) (lf 3178809) (lf 8560280132286187012132) (lf 1122313)) (node (lf 1035923583015338118) (lf 13422952464) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663173) (lf 1008926176720978010) (lf 1663173) (lf 1663173)) (node (lf 7584211023) (lf 1099005867393450088) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3228009) (lf 9002902918560800620594) (lf 13892706443)) (node (lf 33538661834789) (lf 6862999526919656341528) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134471) (lf 747674510333100044) (lf 14430134471) (lf 14430134471)) (node (lf 16712114357) (lf 846751502105542664) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143619751945) (lf 1080971123154092056) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107974297) (lf 9298239962830412316700) (lf 101717107974297) (lf 101717107974297)) (node (lf 139103053766813) (lf 1004423674189283364) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619420) (lf 7453331359479384997900) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 516111) (lf 1008913530592428078) (lf 516111) (lf 516111)) (node (lf 581699) (lf 131956025983066) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1004413780195098684) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 990899676335603732) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 6567806592340562624548) (lf 1204359)) (node (lf 10805813401) (lf 119860190797914) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504854511682) (lf 113263120072748) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 1004423676336767044) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812045835) (lf 3293511) (lf 8560172046994641551398) (lf 1812045835)) (node (lf 1351112876580225060) (lf 8855247882485865283600) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 113813078204559) (lf 8855446081551400173658) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209296) (lf 891787497707831304) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10805715081) (lf 3506553) (lf 909828285167910968) (lf 10805715081)) (node (lf 101716973740197) (lf 9298167903037351002136) (lf 101716973740197) (lf 101716973740197)) (node (lf 2039961) (lf 1044957718492545036) (lf 2039961) (lf 2039961)) (node (lf 2039929) (lf 8560280116893024223240) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 1335340) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 138550143057966) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313297) (lf 1004403883382341674) (lf 70925010313297) (lf 70925010313297)) (node (lf 974959) (lf 909817289648668692) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 9002812838871671652388) (lf 4630683653)) (node (lf 1400995) (lf 1135026965952036954) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 900819993112264756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 122609103142986) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 846770193803214890) (lf 7453250302387237781643)) (node (lf 1433745) (lf 9150593946049359642640) (lf 1433745) (lf 1433745)) (node (lf 12470404365078690807826) (lf 14965932095) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577896691) (lf 9002749773083725561864) (lf 16577896691) (lf 16577896691))) (node (node (lf 29138736029715) (lf 878285499884830736) (lf 909830484191166524) (lf 29138736029715)) (node (lf 31339772796967) (lf 109961632120860) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 122608834625556) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018101) (lf 738667310071709708) (lf 17249018101) (lf 17249018101))) (node (node (lf 51129505521677) (lf 14631067738) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 131953610063926) (lf 33539064438813) (lf 33539064438813)) (node (lf 876579) (lf 1004411580500721714) (lf 876579) (lf 876579)) (node (lf 8658067553) (lf 828760191729549332) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 7453367401470543560740) (lf 4764917767)) (node (lf 30239724199943) (lf 6641530507245635469328) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519692063694914) (lf 981894682412531770) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 134155384815696) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3375457) (lf 8117396152626348228658) (lf 702640716170477700)) (node (lf 102816485367955) (lf 13423018008) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443400389) (lf 74773166686216) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250681396) (lf 7748434226463977652232) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12282175639) (lf 13087473688) (lf 8560235113882099269700) (lf 12282175639)) (node (lf 1107986675685277846) (lf 1135017067730141212) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605853) (lf 1004403882979688484) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 801717704855011340) (lf 16980599019) (lf 16980599019))) (node (node (lf 990879889489084556) (lf 119859854393388) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1135011022429913244) (lf 16644636792) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1597603) (lf 945857083193573432) (lf 1597603) (lf 1597603)) (node (lf 3227907) (lf 882808885621522452) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9739988966106397196292) (lf 3391803) (lf 6936741474914936373286) (lf 9739988966106397196292)) (node (lf 25841543503883) (lf 131951059927056) (lf 25841543503883) (lf 25841543503883)) (node (lf 1663117) (lf 1117015866312949856) (lf 1663117) (lf 1663117)) (node (lf 16175194347) (lf 6272523563778688778248) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 8560280139982768406578) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 8855247886883911794712) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650839) (lf 1004403881369075724) (lf 16577650839) (lf 16577650839)) (node (lf 16443547829) (lf 9002857859474782650376) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330320810210796666888) (lf 10940022812) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136901614297241) (lf 12482723884) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304989) (lf 1099000915631702052) (lf 15101304989) (lf 15101304989)) (node (lf 14020102025498824769596) (lf 9002857861673805905932) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319063) (lf 981891933230809140) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 136354475212896) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1004418178241675324) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 111056043720724) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p39547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243a8f1c3f723c5095611d82548953166c254428b847e0a2a147c23f051d0a3611f828c8a9f165c2a74475880211d2251c59b094512862cd84a0894f166c2534279847a09e213ac23d04e90a4611f829085c7090417142e784820b9a269c40309a509ce11e8272887f0ffc21f45038b32140a175c24105d50b9612082e485d309041744293847e0a4a220c3ff088110f61ff843c88730ffc21c443b87fe10ea952c683230d155e2cb85568aa7165c2a945518b2e15422aac5970aa916b62ca85aca5170ffc94552438bfa47ba2efc23f2485008e2ef8022a46b08ec91a41e78482079a951c1812543238c40dc91d103509de30f8276905720ac0fd529f807e103a94ed22b081d4a6e095840ca533173c380529790e6232e47488ca90e3247443852958342077212cc27304ea004c2e18258a5271b8420792919126244a947c12908190ace15980b7051d4a364098912a51701cc30f8440a51309043b1875d05d54a1e07c80f500554a1600d85c923214a0e0af835ea50308ec02292590b86464293fc23b0c2a465c0098278a4fb06ac0768210a4f717c43235279842e23ac0e688279112209a93bc227032149d63b183ae8b5316342d452738c2a191a33fc6810cfe1782938c15f06b549be471891b923a246a747cefd1d1e070c754526ba4d649bc0e381c91cf149be75381c31d1949b630a8642a4d73a6c74281c51df549a6158828ca4531804914526790ca222a206c3f5007e052c915840ca4cb100433185e0804717440118278a4c707f410281909d8701140338090909f221c4274e7d9d863a540e18e7ca4c3080c1068190a4bf006c0118090a4bb495c92c525b803e024292cc06704f1495e30e86190f710b4e11c82d2a4ab087c0c852538ec60ec2928c7cd07e1493e2fe9190a49b182402c862f0106492e47c87f591ba1fd2924c23d0c2a09d28d6c22907b60fc242dd1ad10b5491e3b183b2a48b06840f152438cc602f4148523b8f761b643bd425b847617fc193825a851348ec14452418bce18ba142c23701420a1291fc68d0d121782144c23701420a2291ec5e7081948ee42487f8a4731b0436283b4a46f08dc0568288a46308ec918489391ba224a91ac601009a0962919d1c50295204e46e881284a7012412952318092096a917c5f90f1e1c02916c3f5038a47448f4922b912a20564438814a45301348c852278b9a173c3b751898c3e4622912c5f10c2a47ea911c20b057948863eb822f07e1487e3eb85aca43b19e43f5521b8cf20f9407182aca433249c4948900a42f19e434e52158b1a1f1425885a6a427212441a521190ca202a907d1fb0f8e1ee23a5c3ff0b361664220473b8e761d2c3dc520d815a0a1a432c92110c9482e113920981e60482903c13909a50d0e1f18342881700d4205807f240b1fbc4465203806a102a900c3ff00da03f42204277847a01cc15c8276a3e70ffc2cd91f31b2547fe498885aa3fb2384411c929104547ee3af875d0bc147e611e8276a31308f48c451f78be61d1432151f5832e14ea252c59b01fa12928f9c0730881239e47488e6a3e317dc8f7c049232147b63b5867f0f7147ae2cb876d0f71079e367813905cd07960f281fd03cd47a618091e7825205328f2c5e9049d478e3068061084947868bc91df8102477641b87ef92461fba8edc16f01054766003888a880f0fd420351d784660c4414a8250881f0fd4207411983b2046406f51d58b96171414747e18fc2244437151d38e3605ac1af48a391462484445424d807608dc14b85ef049947462f5803f081d473e095814ca39b17b418a8250a397085c0fd85a5105224c446f51c987f61ac409584c2a38f05348e2c83b102323f440851c3903a23a448f51c188aa0262487c5f704a9026e05980de8133026c00980988fcb1ce43a487b88fbb17943f787f50fba1f9448788f9237f1b842db862ea37b46f47f6832d1f9946f619783291fb946ee19783231f9546e63b583aea34f02cc158828e8003182c000862f1083469c4204257847600b42fe8256894b1a3c25251b78b361a3c25451b580e200aa423c59b09491fa63f48846a367211444fc8dd113d46c615882c6a35f1e8c34f892f235b24c447f51ab921a225e49088a28fb717fc8c640078fb6225a000c0070002182c13351a9912e469e49088f2a34b00d40178f809093248442451a3913222928d0c1610421467e43b8370917f1f8445f4009801200048cec6090845466e31788f58fba23d244cc7dd1131466645389171179465e2fb91909087248c42151958476094a425c8431246212a8c9c7c10e59464611d8256a31f2484420518d8476096a8c5c60b0c5d20164728169920e20120b2c16502d200aa0aec16702c600aa0adc15d02b600aa8c4c07304f1461e2cb8469094907de0fb81f30eb20e5c3be918590fa24c449247eb91ca1fac482869ca307031c085518183fe08140f1517f8f561ea41ff8401095145f62f2872b0db545ee100820703c545e6119824ca2ef45e48bd9176a2eb45d48be82ef060640da8bed0e705e241528bdd17b20b60bc48765179a2f20c1c1778303207d45ee17a830b205d45de8bb9179a2f20bec188902ca2f3414417b90e2a2ef410486a82ff221545d686e904905ee441a204c3f5081145ce8b99175005e00cc7915175a2e63a4c01c8e78a2e700c401b803d1cf5) (ReplayFast.packedGroup 6 0x4ea620184010aa14e9e362922ea74b1c241a153a388e206ac2aa539d88d24e729d0c215018e48f29cfc1a704214e763d287a9273715549ccc207108d4e5e41381cea72b20944415393903620a2969c4b125a514ee1cb853b110e220a9c8c2070aa94e3e066938d8ffe22529c5c62f271323d4446538780ca02429c2c663108d4c063b09300a70710442435381885a128a9bfc9050d314bce11787d725e54b663e592d8a6fb17fc12a5319851e0a2c3319318a3ab465412a801523a94dee1168932a6f305542d484f11192238a9bbc42d094d4dd67c49145053641ba9b9c22f25e54dc6112857f26854dbe072810ea6db4cb4207536b8cee039491e5369918a237c2d446c98d921c729a2c19526894d9e0ce819f00554d161e19344a6cb068c0f1482f82d220ba9b1c1a1248d4d8647f869ca6bf146404c535d8e261ee29adc67d09314d6636487b8a6af19f41565245844649129aac62f26a723d441b53518fb220d4128534f81c619e491e534d81c6043a9a5c5610f7e169a9a4c7af07654d1e0ca93458eb20e5a9a1c7d30b594d0632d828ca34316648d0533f84fa0e5a99ed2a508d203ec07b8551099a00aa99dc8ef119213d22c0c7cb0b014ce63b0933783464c0299ac5a926674a840c2533181ba077a995c0c726554b6e3e592daa65f093c996c83f11294cae071827d021e486c994d1ff10014c9e1058190a64b05741b0532381d6126a990c56125c94c7e3b68556a5cb085c25880c7242a4b9447281f302d2043a98ec70902b213d298dc1e707694c660d68554a62f208c4154827904e24b298ac15f06c14c4e30a930ea62310ac2f0530f80ce47e2986c61523f14c2e0c78098a613068c2aa53078c3e10fa982c20702414c0e0cb855f0eae14ea980c4690aa94b9610b92e4a5ff087c0ef52fd88da02fa97dc46909494b5696a869ca5a71ef49699214a5f31d648d3867904fa4b4647f91ff10fa4b4415641f78eb21df40fb892523fe0ab297bc2250afe16b297ac22d25e715e42d652f188d24bbe0d6876d0aa91a8649588e70b491a6e35087970d354bb610b85a6a5d7239c2d452d391c2239448889050efa1e7434e45818b024b4a974c4a5058d4b9e022918ca5cb48548fed1fd039d4b8e2f98646a5c306540e752df8fb2222a96ec22d0b594b6e11692d98af616b295bc045256d4b5e0b488e50b514b5696385a8a5a708942d652a7a54e169a968c1f3072d4b3e0328094a59b1d643be52cb8afa077a964c5a7258f239c48452c5915a2002961c67d055d202630a92588d3f202434f52c1917e224295fc7570a71486690c877ca57b244447052bb8eae1df295cc8931061213e4278832a56f17dc8c652b58bfa0952959c8ed11bd4ac63f388dea55f110422b52ad816e02f4423406580c6019410852ab81b6077a954c7bf0b4a4a9e47089110ef949f63f18830a4d317c4321525d83f623c291ec10f0d3a2026404890aa45b1a0c25352258086037c90fc01d012148362f59292a40717c493651f5808a46528f9c7bf23d315842d251e5910a23aa8f0c1390d9e0ba28e5c58d2395475e11e925c88170fd420551cd806647828d3c7bd242d460e10a9182a33b165c93e4937806a48f249ac23d24d124ce2ca921e926308f4912492f8b3247ca494c3f52405249e01f922c9247194c90649218b1e47d248ec3f72339245e01e91cc920f17b48eb48e98466479208cc0430231237601f91e891a708fc8d342d184720b42124c23304910ab61f282ac850f08dc143446787f2119a2d3c58d0b4d107e1fb841e884b0fdc212434587c60d12134c23504d1099611a826484cf08d41334263846a098a157c3e5055d118e1fc8462868f0f8c1a3434187c60d021c9c3e107250aae1f282aa849f08cc127424b8466092a128c23304a10b5e11c82d685ab08e416a4889807e1022260c3fb098110861fb842088470fdc211442787ee109a25ec3fb097912fe1fd84be8a77163c29d44998b261262416c88910592216444888490eb222443a48639112218a40fc889103d2026444880883f723a40fd482591d22092458c8e91161221e47488d2900f23a4403481d91d22072008c887002120fe443883e8fff221c3ff47f7910e1fda435c88710d51f8e46e87e28ffb23743fe48c191ba2302482c907120922be48388ae90bf241c42f4857920e215a464c91d11912446494892690ff24a443f486d925221b2429c92910a523b649888ec8fcf24c43f348cf9262233a462c931118922b649888ac90fb24c443e486f926221ba47ec8fd1221236e47e88da90f323f443c48d9922e236245ac9171169229e48b88a68ff7245c3fd48b3924622ca2e0c9210b811f6649087d89173248445c47a3926e1e8a478c9350f4523be49987a291db24bc3d145c191da1702419c8f10b8120c647785c083f720c40fd482f905e07ea416c83303f520a641681fa8fcf20a40fd40118fce00423f1c7e300211f7e3ef80108fb31f64008439187c20e421cac3e107290e5e1f083968a73163c29c44ef8b2213ba279c59109e513c62c884f089eb164427a449b8b26126a230c3f908c111961fc846488bf0fe422f44c387f6130a2d2c58d0b49168e2c685a2856708fc1595259847a4962932c23f24c946b61c091ac84a708ec1295215843a485291bc653246d481e3679206a3a30fd48e8490f8476)) (q (ReplayFast.packedGroup 6 0x50fc38f8cf32a3a33fc91c82ed0652546a91cccf32472348c95a8cf52a3f0c541275239840608242cb859b0f1e48bc27185d50d861b1468d81df1a2e33f4a63852b1a1e11d405e923907bd547638f872b1a46547491786af0d861b1468b8cfd02560bcc169836b02955476176832f2a37093c67a53ab911a23d444a87f71116001c30494af29be016431693ab010154662cc859b291e5034a8bcd0b251633e2a8ac03f19e5544e034843aa87f179c2cc859b287e342c945918b19f154463398659090d543e3df877eaa1b1db40d683b2aa171aec3ac82d4a60f01cc98353e3a4de1cb21eac3d524a52b4e9f18b5495a32b3c5698ad0aa1304a435983010296484416a5507880e54169c4862ca60b07f4982550387120a42a80c06104cd53fe3a68646a9fb0ac48fc54b1814652c2a7dc5bd098553ae32d94eaa9f3184c21e54e185365382a7bc5d5052153d618082d4a9e7501423a54f18f5e153aa77d4c71183230443454ed86220a6c12854eb87320a42a74c3130386473aa73c7610a9d53961589362a9c717a48bc54e1861e070c8e38250825b17348fc409f87f604b404f87d8a9bf182402c8422a9531824a5454dd869209e2a6dc60b27795366304862ea9af20540a554d58e364f62a69c04104a1534601c80331d0d533e960840ea99b23f416a88dd07861b8aa65c5ed0d66093c16988651069532608d844b0125531e09786bd09855316a3888f090670b54435883280b708d4052805b0021530e43282d2a98314ac26154bf825200fc0a5921105a552f63f48894a97716dc16954b9a31e099aa5bc17b081901f602b817b00f952d620d84a6a9671cac37054b18a561192a57c60900b218b404084af084552a602c94a8a95b0204925862ca95702b4329848b08c552a62458422a94f182431654a58ffa51fa8d1d1a308c5528e095814aa9434814207549f8a4e1ac438f86e0a93b0c2c127549b806a103c9028080a93313542aa484f8ca6213c91b5497806a225444687f711ea020c1b59240a92b004c8c8549382aa4f4ca48d1c30301523e02c8082a91b1cac5d7548b807a05eca0754898baa1c02a43c8f5287d52160209483a6da093aa40c05902f6020aa3fc0a1019951f61c58c1aa8f7198c05e8292a8f34d4c31654778ca6118a975d2eb10e551d62db84c0a8e717a49aa88e8a3bb47748bc54718b2603ac0fd51c582520bf48e2546f918220f2a36c7e3107951ae01e830902f64712a34c7710dc5519e304841ea8cb13dca31c069087d5186056865308c9517e35784c2a8bb113c3245233a4660942a2dc1c30299516641d88fd0db9515e09c86cf05d50926124945590720332a29c5ff23215146146828b0b8a513e00a9190a89b052c94686e0a897028406848398ff620e294bd29727e947160a591c511d1512630480590849511e01e94458296510e8e2824ea88313943a7543f8c1249029f4c04127d150f657e8afb0ab62c0aa1dd435049d50e647e86e0a86f0944a1ac6e1286723f441d543185ca0b8c2e3942f802e4632a16c6b30dc150ae94b84f4a85301143ed542780ce09caa12c3e10eb223b2637cc6f2847508c63684af1551508e25884ab154931be5558c6f095a31f2a10c041283f101c9969178a6b31b349ac541d9faa44a418a9048a83700f412454198fa64b72a0bc6eb0df248fa9adc0eb26b55056382815509e922be10e80e5115e16a2a09c0db0442078aa08c0330bda0c2ca07c08323ba093aa06c057006a020ca05d205081146d610881332369502638281550f86086c0c08817103a231448f84f50e62106ca03c62308ad50160d6876d0aa51dee3df877aa80703b4077802aa803067c0ce93ff8116021c01553fd832a1d641ca4933845e24ca9fdc71906c54fe63df855b0b4d4dbe10e84ad26dd4fde20884e6a7eb1c240ac8344a7e70f2c13e9346a7e315840e753ef82aa1c1427953ed907e20ca9f5c2c90da60ce29f4c5ef081d4f9e43a88eaa7cb057401582db06bd4f8e2558b5aa7c3085c0cb855d23fb47f42d24397842e0e5a9e8c36b27a14f7e10b8561254d4f761b581530e0e0d125a2d3db186615745a253db8ab615845a053d982d6140a569c55b15a54f5e3ab92a6a7ab086c0c253d38e0a1cb260cc15302aa30629e8c15327a104ce09b813304214f463e1933584364cd29d7c1a107a607729c2c1a104214dde07d868326ed2c860d083b2962f2c842ad8b16992b161499893af0055324617e8fb095870a3c343938495672acc6548ac3095a3252559cab3096212bc6484ab3957e12ac55953cf8d1e03f425353cd833e4bf607b92fca74b05649d2539581664d8a9c5d38b081d4d8e32d828ea6c30f5c9b153398ae64ce2988c20705660eca1cbc1950eb615741cb9395039d4c062c1876108d24c04338854f040e132c33493110945192e47693608c9319242e1864aa797039410a84ad27934d2c402810ea78f1f1410e936aa78b056438481fb10e60d0a417c82f021d4b5e10e92d702214f0e02180dea78316340aa92b10b514ece9d981a705c54efe2fc8700a77b015c13453bb84160d8a9d9c1e727660b929dcc66105214ede0a2821303994ed60c2881d10e54ece3668552a763058c1ad48af893222bc47253af833a077a95ec91110b91dee2d292bd0ef54eb626984e6a75708649b541f784fa07da953c7bf254d) (q (ReplayFast.packedGroup 6 0x392c29a88869243086c3e185a511ab49bc39848878ab216542c5859b0b0616145ba8b691336086c3e185a501d24ac224ac5590b2a166426d816f0e3e1ac42f5840f111622e409584c10a4e1c140aa889111fa225441f8815112e21941fa8cc30b16473c3718213032e1d5c3dd84950e620d940bd836b19da093c169844b1af6372472d8e37163e1eac2ca82030b36122c44391cb189e0c8c1f84887814e017423185bf002112560cb891f1232221c0fd88ed1242029c24a864f08c5234602e87d8910b550473b85eb081e224447e888b10ca225426d8cc30b32162c2cb8e670806481c6e48d510a731acc40a85eb07ea0c0446e81290dc61b8410981972a160b54169855f0a720f0c0a988d111aa21c4442882d27ba016c9a355419cee17ac207889111fa225440a888b10ca0fd426d8cc30b32165caa08e670806481c6e482390d6613547378d510602237409486e1042606dc16995450ac21b8aaa2c5950b32162c2cb859b193232340ac93ef01d2550e4648828aa8339dc2f5840f111622e435884c302563542a9fc71f0a4d510e2e28290a5ff01a43a54e0580ae1f62588c91b10512bde2cc859b2885136e97f84db09ca388a26dd2ff09b6347c5888e4b09b2138c7338d511cde04ac01f852b15ee103c2d985ef098635ec4618253102a0bb40a54af7a5fe13647338b111c96138c737852b1aa200fc0958af70a3e222c44a88b9102a130c0a581470d5e0bb40e3922f1c0954f63f08890a5ff4bfc73784db090a347a97fc55909b6347c2418e231cee16642cb8d5109ce00fc8e88403240e22546e4881502520c040a544db89b64bfc26c8e66a5ff138c7378b111c9614ac57b80c104124bfc2cb8d51038a14745ab544380d2111c21d528d8212122c55844dba88639bc73b85990b2e354401b953d0806481c26d928d1b92388c094953523a154f673b8d51006e399c09584e11c46474444a8815029654ee1768315256a35eaa21d443006e3542a21ce771aa20714a9d8e23245235ec2f683152886053aa9dc1c5124e47446e488951632205473395398256051aa9bc40f265a534a588cd5108fe347c2cc859708022c4473392071b92166c32c847708f611d47118e6f004a249c26986c31ced54d6a6b889496232c4423f8d1e96232c446a8553387120f7aa98c5970b3654be05e866308e9379e36282e8962304ac01b847708f6388c73781c5028e2bfe40884eb91221022248c4ed09d6124c248925c95ef2bdc6a884e31cee1354733812b09c2388c01f91d1112a20540a583151af60c346f38aff16220f24a8d8e04aa4f007406f528d8b32165c9038dc906023542132c36904c92c7e23d8e4a9623138426a84e31aa2388c7338e77007e4744095943e81d3039c07487d895ff2bdc2c18af708f6392c72d8485041e1654101859b16222c7c24584ad1c6e2964585844b02412bde73785950b2e2bfc56882030412078473785950b2e2bfc5688af7251a0caca938d7b0bf22c746a882fd1b9254ae36287470e01549e101820904a6077aa1ec5ff24614a366a88e6f0b2a165c57f8ad1040608240f083d9040639bc2ca859715fe2b4410481df1cee2c7418a83011af637249188b190c02139a58ec5950b2e50f258cc5990b2e547258bc5990b2e166c21c843b0b9a007423a4aff95ee0f9c57f87b10f561e4ca958e051cde166410182090b2e166c6a881e1038e0c3c17c8acf12b635ec6e492071cce19a4295825b1c96005423a4aff95ee1ec43d58aff16031bf43c94aff85da1dc418e878f0652372473b8d511af604a435985ed007a052c57dd28d0dc52bde3d887ab16322c5c3c983db16321ec43d58b170f261ed43a78e771bce39bc661859515f62c043918afd0f862bda57dc30d1aa12bde2c585970b362bec57c855d15960f5c3378af715fe1d6c33b84ab235d2c5e3d587b516321d3c73b8e6f0b2a165ca938b1d162e2bb42ad86d915f52c7658f8afd0db22c72a93ce6f0b2a165ca978ad0963339bc2ca85972a4e54aca988b138dfa2b4656895331626158458c55338aba157c58f5531aa4e54aca97c203041254b61ec81e0aa5739bc2ca82030412165c57e8afb0ab615745818acb0f1e0782a93cde72a6239bca95952d05da379c2ff9526aa5b0bb42ca859715a254b46bd85ff2462347c0e28d50aa5b54bc6f3552b9bce39bca95952d2a6335eca97c3091aa154b617685ff2462347c6a881c5159154ae1768de7040608241ee8e0503c60c0c1298d7aaa4f080c1048d5103be48c4a9355298bd60c34206535781d64d5aa93c3091af55496a8e84e6aa47011412d55218896544a5b5c5990b2e156c2b08b6aa87f48ac0a353ab912a1fdc9d5948ea473347c2f392391a0650fc679803f081e225440a883f299a548c69184e31a36071c0a6830f2a41548e6818313049e5482a66c5990b2e048c09581291a2e33f436784d2a87f347c91c8d030bce1eac101943f008233d4a6683f0a87f0bb468f92391a06179ca918cff081e22544468815107e23d4127943f19ea1cac691832719e633f4094814d038e138c68d552385da48e468185e7299a520c67a54cd85da0cb418f8cf31a4633f401f86b30252103c44588951122219440a94ccaa434ad467a551d8806481aa8dc5fd06520952a8ac045249d48e6a8a85e7081e222c44a888d10ca22e440a883f11ea) (ReplayFast.packedGroup 6 0x1af441951bf8bce101c448888d11fa23d48df41078b2e166c0838dc90cb211d400a8e76a4b70a640e480d09cef493c6924e6fa7124902733cda92516360272dc6b10dc1392e02b91cc9c6f329c2ae8caa9b93041ca988dc9052e34b26e4c10708ee00e402d85e91c6e22542078dc91c2d38de01c805b0bd220fc8bc4dc98b2e041c2cd865908ea027423b803900b617a46e48e238ffa20f48bc4dc996d200e42f480cd1b9251e48bc4dc98b2a166c25784b1185136d614d83110b3d347e2458afa99db4e340684cb195ee35a25b0c60b00ae099a40fc5e7081d14be01c802d0076493c6b244958cb60a4222dc60b0c120b5e6ab928b1ad1041e083805b0b36350c6bd80a308b6138469e85e70076103c445800710ca225c6a3848b08462bec231800d00a234a42de864d0ca634b4158893526c609cc1c48015067a493c16b8d251a5e0e6469c829b170511960c7852688b7041c22d84811a79116e02d8d3f0bce166c2cc928b1a5230c46648057293604246a34157904623842d241078182016c2cc82030412162c2cd84951a9a350c65881df1aaa0fe405185e519da34f401d840f11162254446918f112e1fdc3ff88f51af6116c23285bf0c9e19442978d3f251630c46948cc900ae041c3ec9241010609a40ab87210e561c9c40f81808a5f35546a68d3d0bca00ec207888b112e028c06082030412077c22d84610916351a22dcd7b0bca00ec207889111fa222c00383f9196216642c585970a5614bc6a58403240e34bc11c86b31a3e1c8439385c10c9e116c47888cb16c213bc279805f08452d862ca85990b36322c2ae8b609af716642cd860b0c1234a49458d3e9a3f1acc36d86e10eea0bd417f8d391a66546c6924ced89ae352c29580c1041e080c2cb8d471a3e354469f8af7199204846764d518b2e166c2458c6a9a3f351c060820f0406165c2cd844308a234fc6648121251933b60848aa6998716642cd860b0c12363c9458e2a9867205c0c24107807606fc08380ca903f207c3d14c318b32166ca904b75895a039496b4b698b32166c305860916c736249458e0c96830a5c6d245318a6214bc92e4b1f80ce025a58bc5990b3636749458e3a918733a457b8e34910b16642cd860b0c121f6e6cc928b1c6918a632d86728a6b1f1496a44958182016c10182091a9a350c0ef80a30a6a18a43ed84df1a7a179c01d840f111622543ff80d10392125469c47db9a9a0304101820903be352c29585950b2e2d0461881c927b634e43c78c328c53028c176862911721f6c69285e90072167c41e87fd1126034420781c91a7a34e426f832510d7352c2758d2e8fb718a445c83271a5e13ac26c8d4a8c530bb405187f9106a167c692832f1a720724068803b09ca34f22cfc5e90072094229acd4300b614d441a888b0b3e18a4176832f1a4a00e447446299a9a0304101820903be167c3c785f907be0e2426c8d4b0c5234bc1cc8d2d052e095469246298a5604bc35e94c7118622f443588a705aa52c42d886291a4a0bc41f38d328c534634016804d081e34f22cfc5f90b3d14d62fc85350b3f34e414c829b1a5a349412a865b0bf21ec410483270762513c148453591720304101820903be350c6a68495064a34bc24384df1a9613ae29594c6892b1e3c45c889707be13646a5852b2962531c3298d2f073234b2054c8f50c5101e62ff832f2319016e6a880a916c6388c02d8d1f0076125429a8e6f09b2399c09584eb081e222c44a8897117220543ff84c300f216f46da94b1163d13ae24a80a900b61364733812b16c6388c68f803b0b6613ac261453589c6125226dc5ef29a502a624a80a909c639ba246c01724b502a65b18e2300b6347c01d80a90812225440a84950b32165c2958e670806481c3618dc91aa2134c09481c5002e053417687da815312542cc85970b36392c0548e670d86134c01280ab8cb211d2054ce4b015211ec73740a980b6347ca988db516c6388c01d84091116225440a87ff1aa201e602d8d1f014208dc5b18e2300760fd424a84db038a04ac0a6944b01961f64176829700f235eca148cec80b7396c5b18e23092a354401f84e31cde102444588b9112e1364733812b00b611fc725852b0916130c2de845e80b722142cd85991c6e4a2c6cd82351122236c44588b9112e225426d853502aa2d8c71184951aa200fc2718e6f09b2399c09583f51986162c26185bd0d721ad427a88cd1196016c725845f08ca03a424680ab11e220b42cf82130ac9016e2cd85992516366c11a84db0a6a05545b18e23092a354401f84d91cce04ac1fa8cc30b1654c458b8db50896016c676817700ae20b40548010910b12542718e6f09b2221473345358a6a2d8c71184951aa200fc2718e6f09b2399c095852b097e13ae45f84ea8fb70bf43ed8d7a96c7139424a4b1faa62392a57dc0610c1a108a443c6b115f6473a24ac4951c46120c24a8e23110e347c10182090b2e114427084d71cde399c6a881df038a11dc725852b16ad266e2cb859b091614ac5b14887892a388c67684e11cde347c1078203041235440ef81c51cb60484084841114c5125624a803f1aa12216295853588fe392a24ace770bd6103c44888fd110a1ac46a884952a761b8224ac4db1cee221435885eb081e222c45c8d51025613040aa84bb2a8210141fa8cc309ce125436c814508f6)))) (q (q (ReplayFast.packedGroup 6 0x17a4a4248858c4621ac97f85e9007a093c41e8893110a103c706488581ce05e458c95510682361497f888509ca1ac458b488587fa17a401e824f107623f441a8233163255441fd8d8d047a02942e0864d0bf61784362954a81cf4bfc6c68067041a1ed416480e706be09e22ddc8650472170416a864d2a05039e97f8d8d24b24c3caa780e71ad21d2c58b83010e962c5c2f285ba8e970cb4a1445bb9b1a1acc3b988691126555494f8e0c88b7010c08d809481cf553c01e82fd0bd20a946c680e72a2e0ac46d482970142094441a884910ca0a1c2de877281cf010c6c680672711029631186030c161824052954725fe039c4354341a5fe5572073c60b0c120294aa380e705da180c6c685b908b64b9ca1485c7162e0c341808d85068205e22dcc2fd061205e4aad8d84868336341a482e7003e5372052c62310d6182430580a5162e0d0407382ed0c060c54180845b02f216e400991948b731d2ca6e8d8c82f316642cd9548814b1824305817916d200d465e86070b5e16dc2dc85bb0b32162c2cd8d7b09c6136420788852aa2222c09588b90982130c295852d198654c471b817702e213d4466882d00a61f640528e669c6f182c30484d92aa2138c44285b71af604ac0bc8b69006a16bc207888b1172130c29684c1112a1fdc40a8cbd0c0e162c0a380850106085402a80532a8613d21a0c62310d618243058d851c6e2c5c0bc8b69006a039c17685af061205ec22d85ff09c6136420788852aa2225409588150fee051c0e292312a3105e6304860b02f236141a08e3781ce188c185830d2abd05e6311886b0c0638dc304860b02f20d062728b1682f3039c3048313062a24bc22d40e78c12182c301862302f2039c5b48e371b1a5554aa3834110d555560c784512907011c58f43418c12182c1a08b1701ce2da465e86070c0a16bc2db858b0062520c22d824f106a20f441d88b9102623f499d84d72aa14cee09584c10296130c37086e302aa1c9c3ab933aa907182430580e716d2135caa8860b0c1205e40738b690c0638dc4978341162e16bc1a284e1110938de2cc859b088610e2497cdf3065248d21a2c1c70eea221a1a0c0e709ca2da2073d563007e1824305817906ca32f430385af0b6e16e42dd86030b32162c2cd8341162e103c445889511722054497928b0e9630c40289547068a360c58c83212aa204ac26184c1081a05343ec819702aa13d40bb955501ce550a497d563007e16bc0bc86090c160d0458b840f111621941b286070b6e180c6c6877324b2551c1a28dbf0d8a0c84173801f04f10d1601f840f111622e44328129081a0b4c0b8834510e61364465955109ea13023b9c33d069236fc09482d28683558c01f948308b6182430581790c0e18142d785b70c06080c10492930e4e0d046c6874b186224bc0098051003a551ca4d81010212545c71b80df0b0a07821a0c03f081e224447e86e325260d9465e85990b16166c945877311de21c4ab28dbf06820c7c1a48ba0aacb00fc207888b10ca04a416993dd08191dce2cd85992516165c3ab877317520ca46f94cbd8b32166c65e928b1969520e2d79482aac716bc311928d290a116aab0d433049d557e946845aaabb3634aadc06729b955663f7880caaaf00f40a5554d9be64a2c6c355499b7e4a2c6c141798c1618246c29549163205e4aa3954f00625544095954caaa316642cd8d97251638c2aa7c62310d505e630586091b0a16bc2db87ab0b2a16643da86231af6553caa88179162e1d3c395852708a24a4c5b44179aa9218246bd954f0c1636142d784e516d24db458c8609186238c4aa7812b197a181c2d785b70b7216ec2c5840f081a222c44a817902e622e440a84c30982053427a8197119a20b40749555064e093c22d55558b2a166c62784e30aba2212aa9c043012d5546aa48b190c1230c47188d7b2a9e04ac3058d850b5e05bc0a58811102622444899551162e13942078b68aaa316bc2db94b2aa9f553c01e845aaa9f188c946803f24522da2aa4c60b0c123614301820d0f6a0d7c6bd95491b1a553c018925919b1553e30586091b0a35ecaa48d8d041a1ed41af860324b235ec304860b1b0a55246df81292a8e55360bd86090c1616bc2db94b702962da440984e51226552ea598b16aa93182c2d786030b32166c94584391862360c6668443025205ec2068b68aa8f16642cd8cd9251633326c2c5990b3637549458d84aa2f16642cd9516aa83463c3f6445b8b32166c22d553b81660a3aa90c65b11a5514e2cc859b2a25503e08d8090a68f1fdc450523980ae503a696d2391a0d21ae946810700b633cc69285e91a5a139469e8041081e225441f934710d6093aa27c06700864e2608d818f01214d1e02d8d7b251a34942f48d2d09ca34f4020840f111a23d438f862e90d711fc6a184e51a7a17a4020840f111622e42428d4d10d6224446d8895107e4d1c8bc486b8d861b14435534785da17e491787011a721dc417b83c51a5e159c58c852b1a9534b66aa810719e6016c9468d251a5a120c69e4d2da68e11fc6a183f90bd208cc6bd8041081e222c44a85c1107e19343298d2d01660a4412782ff06224e2469753db8b2e166c05a8474a7130e6469c53478b32165c35886b31a96547469752d7800e478a71bc32923292dde71b8b76a5630124a29528d820e490c6794833825e) (q (ReplayFast.packedGroup 6 0x362431189bb0bce103c44588b9112e2d8c6cb8cbd1c56363c29584c30b7a0d1422f4e2b96c6365c65a86231b1226ec2f3840f1116225c45c8895102a1ffc23f8cbd0b2e166c67c81c5029a0bb42fc8dc91b1e54c432c8d8108ea512c00a8297231a355a6e4c52b29f652c265acb631b2e13942708d990046364c65a84771b1d36a62088b54996b165c2cd848b0a564fdc6354b6396c6135c6c44b6380460fdc31185e71376103c44888fd112a205444588650b32165c20192071b0608e425d8cbd196a162c26a84d91b32367418086b316c535ee0b7953e997b16642cb812b0252365ca8e8d82962f009400b80de937700fc020928d1aad24de11989172426248a2dcc7b10412019c1a494dd04e6173c17283e70b7124be18a8309125e389c6ce95551bd524be17e830905da13946c48dd11b7a0d243a38773831e0e1a300c2730b730ac41d943458916364a0bcc5ff0681039e6f18ce9015300c4a4040238046179458b85e709ca13c2011c0a92a8e188c01182d7251a00c42cc859b0b7218040268937162e138426b955102f205ec6c28773251636641a280e7065246323b9ce35125e0d16189834482f316e401182d7246a16e426b955107fa24dc58b87730c46008c16b928d1af602a4aa3803105da052c405881310ca22e448984c10dc21cac6c2831f02f20b4c0ac8dc8926f13942dcc9bb2aa213644dd95510b3616642dc928b09e20fd40549547126e224447e88951116188c01182d7251a00c46d484d51b3126ee27880a92a8e188c01182d7251a35ec65e8179137638ac58b49bb89c6008c16b85ff09e20fd40549547126e222c0528cbd02f208e435e85c10c9a166c2cc85b9251622543ff881511722194311928d1af600c42cb8d99137613ac0bd81711b1e372423a93db028a0274a8b8d931b1b04240654cbd80460b5c65e83271b19399ea9887b10412165c2cd83b30cb20ba401284749b1b008c9be82d6997b166c2cc85b925160ffc27883f50152551c49b888d1166224447e8895102a222c45c862300460b5c9468d7b006232f42c58b171b521dcc26084c31b1a05dc0b88e672526473c3938721032e4cec27a88cd118a364c41688df0d2a04142d284b89ccf008c16b80a92a8e188c9468d8d02f6399a6c6c4f10c46008c16b928d1af64a5a2dcc4f107ea02a4aa38937112223f444a888b0c46008c16b928d1af600c42dc8b171b5238d426a95510d6238ac0bc8d8d252f10341868e6786263614a8d80e69b1b363405495470c46008c16b928d006205bc0bd8d85063e0d241c3871f25260c4c1f380e69c570fd449b888b1172219418094b7081a05c46e44da9962e205443284f107ea35ec65e85990b16165c2ac84e7080612ec903877302f208e41808b6391ba4a4c20686e305a606dc0de85390ac255122dccd8d09e20fd40549547126e223447a8895102a222c311802305ae4a3401880a50bfe1364aa884e30b7238d44dd817b1b0a0cb48c6801516c605bc1c3834902f12d8e45c85970b3608e435e84eb0b8238ac3268474937735ec206814705da071491895168b73029438f924085af16642cd82d68047188c011886a89e316642cd8b62804735ec0549547006617a42cc859b0b72093c41a883d1076219445c8813112623f4a359445029a36a46c281712516008c0bc8dc92aa226ec27894cb09b22c5a4ddc599137624dc26b8e0c89e34a5c2784dc98d7a0b4c26093f50e1250aa011c59b0b324a2c054954716320d24aa8802307f624dc70684e5162e1dcc37184c30abe138471a4d7b825604a46bd95510d9e05e26d4cd8d0152551c01985e9049e20dc47a883d112651140b780a50b2a1664207862f1b121c7c22185268b730bb418a830f06120bf458b8d8502f21b143a3922f01cf16642cd954c815330c42dc80a50c46399c6e48df3246635a42f480a905da21ac01e92fe815302a4a8b804318623634033811b012202546e48df30b72039c2e78525245d02a69968623020e30c42dc8d8d1b9237cc9198d691cce019c07385cf0b9a08343da922f0e3e4e2405482971b520ac449a827307320df41af543b8b0a077a9c4c30907ce3612054c5e9014a167c0548836a65b188c0838037186216e46e48df3246635a42f48e67014a0bb497fd479049d48ce19794289b9330c407385c32466545c6e483411ad1372607385cf0c4617a46e452339862363403380e70b9e17342e18623008647bc08d8d69012217a40b78d8d10d6234c01e8d7b061e36a414a92329ccf30c42dc80e70b9e17342e186230d2654546b485e9198637cc6e495170086399a6e4cdc91af638da733c5c30b9a330c6f98d8d2a2a35a403385cf0f56080c4358d7b1c6e545c08d8091031e0fc271bc03d29c135ee2cc8597024604ac269955099871e3c33945b981ce174458b8773186216e23b9c5990b2e1ac43599551240e05e22dcc62310d616e46b48b170bca00f418a87731b0a1caca1d47739b1a019c58b85b91ad2330c43283150ee609cc2f280e70b9a02941588da91af655547064d7b807a08cc1fa85c10ca638ac9ed9517052e103c99689169987179441a954f110b00f4a8f45b981ce170c1a0c0452321039e31192ff01ce05e458c83412aa236142dc8d69251a548c58b830d0e5622149148e0c910b1ac42f3803f252516e697f8d8d0c4622142dc886a96d3) (ReplayFast.packedGroup 6 0x2e4147483387f620ca427c3f9109d4f162c893c4a783086c9e054b38bca52ca92dc0a124b5532e17f94caa7af156c9eb51c5807a4712457c4ad115d522e184948aa78f12bc9e353f1842e4fc297cc3c125f1548e3079522a9f704d4a7d4971842e25c2a22c55d2889558e08d93c29b1f00f46c74cc38bf2330aaafc5e7253d53a601b94e8aabb00ec207547187ca51c2998c58526614c861e5932084b308ec12c53d98e364f62aadc03329c5534602094d0a7fb0f0c9fe534b842e4d2a99bc575266d248e11b8922922f08cc48b5551808a465a8d6c7cd2359366e1a28d9aa143182430590a0aa9b179c49454a18bde5282aa5c5e72a93010412752738be61d0c22a9272aa8f183c30887b8a9fb1854a7e55458e0e0d0aaa1cc77154e12b46354ebf86120c3475f553f8f661ebc368867eaa6f01c421d552b840a07fc0ef55238caa17c42f0551f8c2e10f2a8cc06d0421545e11080ef0421540e30582669f93540c88183151f91540e17f82fd202153ee10494f5a6b20ba2a70c59b01e60842a6ec23d07fe187c8fd53d989b24f624b8c55d0b4925be4b789710bc1534e29584eb0ace236445e54c18d0e17829cec56b08d24e742d681fd040215543d78846a96f1ef434e449b81ca12bc33b849aa9430104a9b548181660a428cec227233a4ffc9cfc597273d517e11080db2411516e11183f0a88b065ca075429842e0732a07c217039d4fd63e193d2910f00f418a8886a37f1cac18591bea7b7393ca988db6a7131acc16953698b2a165c63b8b570ac231ea99dc7c304364da49f75233862a0c046ae523182565302903c32105cd36062558c1e925f04ac0948dc28c0316642cb86c309a5039e311886b09ca039c2fc8d811aca17a426c8e1b025600f44978d0729c237bc3c786011aa20bb418482fd1ba254ac6de51c78d8a1c026a8c03d238e093a497c0e71b0213946b2803d09b2386c09585e9068a008c23f8e111aa2335c49792072889354670b84d91c36106c311807708ae138c6a8852b1c3d479e1848b7a9b031394311928d0bfe039c26c80231c3604ac0bc8cd70062479c6e8817b29021fcc408814702960bb49188d070c0307142718e1e8b7348ac0a640e781ce16e46c086010bce188c9c4928d0bfe00fc0959233081e225440a834119a64cec662538981ce16e46c086012a9e179c01f812b081e225440a883f1b1e358467a933b860a516a073c62310d6039c2dc8d810c02179c052803f0256103c44a888d102a20fc47a8d8f0c5e4cec9c45233806a008c2f394a12901039e2dc83651b02180401185e7014a188c9469233007e04ac2078895111a20543fb88f5290218bc66284e301ce07149c4c14706da053299dc4e3265b33d40e28d76a5ff17fc1978254a5630ac41cc930f0b9a0a322dccd810c02179c0528623256201042dc8cff020e04ac20794e1112a22346e6883f11ea09343168d9f0d26484e2fc865b198516e695880410486179c1a286230e8e21ac2078895107e093c176830f05fa484c2dc8cd3274e333a2dcc2ed0b720f9c65e5213a56201042f380230c4621ac2078895107e093c176888d11ea1fdc44580070c02484a958c6010046179c31192b119ea33fc946874b065a00fc662840f1116225444680070fee23d490952b19b02008c2f38623020e00dc095840f112a20549588d5f25fe3344a14923305da516c6e652ff814a179c3118107006e103c44688f50c5e18b43e088950fee222c45c8897000e04ac369807700b2537ca578425293619dc9e980e509c6247c07388b11b921262958c0a50bce188c0838037081e223447a862d0c02479c2ca82030412166c2718d711aee077c0e28b2f09562cd2909c0a50c5e18b43e086d30b2a080c1048059291e52bc212817727a6247c27188e703be16a459a81451755360630085e709b2188c68b8107006e103c44a883f1b02484c6f05297a7a64a4e4628918a427188c08385e709b2479c6ba83e71bfe0c3c14d94d2a3cf17fc19682549b03188c08380370046179c2078895107e1fdc40a80372902338c6c78d75285248cca9182ed1bfe370c0e191e68c03179c26c8d812a9e00fc2078895107e18049588d751b1f0c2412746019b02553c01f85e7081e225441f834509b237849588d75049e0bb417e86011b853606311886b256236046c7520782de2d8a6c7c03f0046179c207888d11ea224446d8895107e205444588b901820d14052862f0c5a1c7c34987c108fe17e46c78d97197a1b1438087710f1a481c184830f275637342dc8cd2a40f35b46bb8ccd0a56159a6cbc5f9245e1e3c6c9c5d50ce5363e23f812b029a093c6b684851aee3334295945f245d3606311886b05da008c2f38405068a106c311812b081a05bc6c08b6308ad36062ca85990dee149a5b1c04316c533e63e193e0999b35dc0e38d60997b32f46ae830f1b7532f617e82f91ac118063d882090d8a0d2417382e507ce007c3004cb587ce334a5b1c067281d26ee158828a868b188c4358023196a362431189bb0bce103c44583451b322d8c6cb84e31b3a1ac423d8d8f112a205444b8865000e32f424285830b0a33e46c994e90146122c6c394df123a118c66680510c9a194c6c0920707be0a3414882ed057e0054206816f0121481e65e8389073253d46c14e2b87320f7a1a2ccb516c615642738023196a))) (q (ReplayFast.packedGroup 6 0x23644475687817615240d75675852e42fa809c5ef290907ae0f58b889e6b3cd414c90129ea359d414a829b1ea15a162f58406801f07140a6800f01955a0e01f80411f41574e0cb819517951fae3e287eb2ba55a0630c8274a5931f14964869cacff0d841754d8198463604610567d8bd201648ef567b8bee55e20f5c1eb170559e65ea8bdb09562f72b3bc227024151de0569476aceb409414c8f3cace70a6c14a8f44ace30a5473f566f84560f6c9284ead85323ab2b36c0a1038a032ab35c15b24ed59a609596678bd6103283dc5eb20f5599630c91f8acc7186415c91f896030f6c58056618c1651cab2fc6b10dc550ae5ff8ae7177a50ac5f7565d9146118a9f6c65327d9596e30796598be21912b2bd4d50a4d595602b91df8066477c1274085925200d4042562b848258aab29c03f24191b7635886dc8493028414b824898bf065c0ca8c5ea5ab1f1410d92d490bf220442f9356a853065c2ae9428aca317a40f454218bde5082b27c35d02d95936ae9964ba58e1a6a155c27d055559264638853054150ae38281552856575aabfd57f0d31591e2428120ac8b120422b564381aa03640ae41e9852e07a2b04d2752c12494ab20c1ff04160482277c70509dd07360e6877cac7f17e48e353e38f864f8a937c7c324de4fd2b1ec205041602fc0ad4395aa8a07c41ca540f904a503ab1dc06104d1470e0aa91c327a547a63dd91e8ac731644382925cac6f0db4add5185a30a4d12b1ac81511f54ed69da95d6ac670c3c80450d59f9a435417e9040ac6324443bb562bac5600aa46ac7c30e0a2352b08c2d92c220ec2213c061084d58be0218092a3bb4774041562d83fe0d82350c5610d4158ae3db81312b9158a60a88360ab83086cae053f187c24fc2b13c61708815266a4c8556ac4b1b14173562381e6128ab10c0ef00e9587e30b8438ac3b170c2e28690816302c40578210ac37004c00a80feac3304d41cd82e2ac2f1974147451388ae144c220561581720842b09c15926355846102835eab1315b42a75185a30a4b329f8c58d2b1225c23cdc6d90f861e6a98dc55d032e472a98cd40526324c6a0abc56102ae4fc2975c65d0519034e10d95ed11c6246c3e1815325d6034c9e8560f8f5e1ea424287928e67183c32246d186ee1cca268c4d10da158362e785d50d21582e1af835d02ce47e2ab2c3af2aca0ec2b04c1a9051d56ee3df81450ac256eaadcd5b91051306660c91caabf71eec10b95fa906708e44195607a5421692b02c4cb08d2153ab01c6550ce558062c281e4abff08f4120835cabfb1974a9d55fb879257eaaddc2130b4a238c470881b104656ec0c055fb8ac21b643cdc79b0b4955e63078642a98300cc8ef955a8a6f1a2ca6044998a6e12624f4c2e10761279e2bf92dc93bb15e49bd49d588060ffc4ee94d513a9034eabc80d293c7090420186cf0bc125864b089630bc127864f389e90bc11e564f089e30bc11cce16e92828e5f1ccc3ca872eabf303fc108523b8ae615523cdc8e311c2246c488872d0f3648ea413c0b7051d073641381ccabef4fcc0ca95f590fe20aaaf9c75907251a8635092ccabe304ac6a853098aee4c22a48d4910e5957be1cc828cabdb1f0c2d455eb804a007c07f55e985b2474a96cc16b06c508be11792d8abcf084c3dd85612a1f1a84a8755e582b213caaf1c791126555e6abc92a2a4f349e42d34a8989622a225dcc15302aa2ee2af0c37d0e9d2a262558a88abb3086c10c8a7caba31f0c6014fc99f925744aec907aabbf0164a249347a68e0202aeecf8b0e563e32aedc0690945576618083152079575e0a99544a5c3085c1df92e0abab054c0c055d38f8a168aae8cfc91f494bae97593dcab9f1824a3955cd8082103aac5c0592b16529aae5c70706d61cc29c9d3930301572609a8210a387470c0c255c7898a149a213c60d084d571609584c0ab8700ccaad805923bd57063e195bf830a470c39655bd82d60d82ad1d4b91069540600f8092a72f1834a804e23826a568a0f5c4ab170d07a601c8e2328fd033e01c8e23019d074e0cb9397257507463a68648830f07440f481d28307061c0f58182ab7707c40e655b990e25512628cc51153e12b462d55b78e9e149aa5fc33f0d6652faadaca7f14f256ce2558a7cab6319241c28098ab5f4bcc29355938162564aad6d481079e026aad5cadf028a2cb2ad4c1ad0769481603991f8810b481404253e38db24f8c2d455a7835a068c1ef55a580e213f421f55a387360ba2ad0c21b0e0e054c3e185a911c6206c438891b2b4155e60189578ab4355140c083010e59567e3f68080ab3b005400e8096ab371c1c0a9925cab331f0c10d85a8aa4f004ca935597a0e60bd481b559586da2deaac9c1d501bd212e4258266913f211444f91e2aafb0054abe559181d22432ac7c39f05214a8e95185a8ab1b2df45c5836b15a9562e9258080ab131d6c959558780ae526aac2c13309a5235646a85a881a71c1c39840cf81a6000c0675583a5724742a7cc44d00d253e2615c4ad185556069028928a4df49bc2d4557f9236240a48cc86f123155f600e8092aaf704c4173557980ae2d84aa08080aaef08840ee5575807e1acc906533582aa4cd2ab9c6b302520b52ab8d18f16c155bea82840eaadb52f4207556b829a003c068556982524e2248cc9190e59559e00e828eaacb) (q (ReplayFast.packedGroup 6 0x163c203888b000e463c44b88d718d211640e584610006002c04e80ad100e31cc6848da7051e234c15295031b1531ce2f18e070b8a31cc68a8dad051e234c15295031b2931ce2e284f7122e4bbc1488d2b062a404a48bc58f0b22163448b48078b26178c2fe84071116001c46b85c50b1e16446b388071ab213dc148828f25de12946444c698bfa163c2c68c691ace38cc9f491bf1122374c46d85630eea0f9c6f84c698bc617f46348c7316de201c0208e0708fe3452403c8071ae533de18a96a698e7163c2c68d6b1c8a4fa48df88911bae236c2b1877507ce37d2634c5e30bfa030401d8e07081e225441f8c6916de121a634cd731b6a46fc6fe83e71bbd2dbe2c785910b1a13dc4808469122f31cc28a8c989203164c2c8858d18d2145464541f58842178c0fa88079aa622fc448840683eb07d42fe84d51ae507d6061842103ea201a412c4d51a29201e2f18041081e222c8c788970b8a164c2c7848508f63434230800b013a02b467d828f05620a94a818cf683eb178c020840f2e12222c44a8897107e072c23d856d0b1e16346a08917018e15e42c28b6e8397164c2c797188187108406185f10bc61e842c9858f03ea07bc3cc858d19d6201c7368929111e222c44a8891111a042444b883f11b622cc68e85630aca12cc6bc86990eea2424480882510a611fc0e58e49122e118405682a0900f178c01a8e0709aa399229ec5930b1e14f472489291116225c23080a3090a3472061c0c30841042e15282c6818735e4b8496ed0be235e49f4888b112a20fc40a889700ee353c3d085930b1e07bc0fc8799122e1a6448488070216460c14b80c3053623746d984611c06371c1cc85df1c9135e62f885fd1af1381e20792c11aa5223e2c9858d096a223c2034de9808a025a6bec45f0ca6368a6a9c6b10b1e164425e4d2180ce53f205ac0b5005533be1168092815f02bc05a884691af164c2c894668843108446b8e24884339346a9803f0b2616442c6842127d2103c6be85af0bce39d422484551c7233bc921841f1a42226c08488b5096910862108de91c9a164c2c8858d111622544468007107e22cc25a8e071cea112422a970c9c0f164c2c88e691afa381c677844b2e21381e6a98e072d4d10866a9803f0b2616342108e750bce103c44a888d107e22cc6c784b51afa39a62fe951519de04248f78d20884339346a9803f0b26164422484551c7233bc02c817b0842228400387f7111601fc9f481092e0e35f2726cd53007e39342f1840f112a20fc2fe8d7d1b1e37a48098e07861e0f9c7034e4d9aa600fc2c9858f0b1a39a4738840911162244446889711b622cc2b28563096607143b886931a4211fc3398e4d0c9a117a734ce691116225c2c9858f08f612147268d212e33028c2304e699aa65c64734803f0b26163c2c8858d081e16c42d785e71cea11ec2428e4d1a42117c45288991166107c25a8e390212184c27b946319dd5c6601f84092e2f4b04b8948d791ae354ab8ac1c50ac95c4e2c78591025612fa46bc5930b1e16342418d21090211dc7388e4d038a028c2b28461112e235ab88d4671c715c3e0039448ae1b33bc71c970b80b21082b84c5930b1a4fa444784b4addb164c2c696ecae0f47c469057058bde561ab81c60b29b60dac31757018d7a0b4ab7fc02f0101525e30580571116525c8c793bcadfb1f142d352ad8d064ab49b155b9896212bc6274125824e049409495b8a8f74baca3d8846adf71b9c3788536adef1c443dc463b80e65bda31ac63b0c6a1782b7cc70f0e9d16b63e986830b5a080425356f5adea0c5417f8fc2adef187c21e44c98806132494353b987424ee2b7acf9b060240c2a1bd35905c91b2e2f694368d8f1b2c36356f38e261ee43658502ade30c546a856ef88aa4c2ab76d3e9111e12cab75c329121d5ba625c888f916a223ab73c6c10d7e1ee20e7c2150796031c0e756058eca5812961c0eb25855b962f88640adc71c3438585e0adc3196ca4056df8fa20e0cb6c56dd8cee12bc34e56db8e0a1cc21bfc37f262958d6b1a814cadb30f64a2d56d78c725b5ab69c7c52da55b5e31e91faadab10a49e756d3843a12c42d446c78d8e1ee2a1ec32f28795a268e896890acd5b461e98b20ad9f03740f256cd8c361ee2b65d5470c815b2611e82bcad8f177c15e406d80da10ea157c6790d3a216c15756c582be0642b61c5d70b9219cab5dd6bb0941200e4648802ad8319e447656bf8b86173433956bd812a018c03484a6ad7710fc0368846ad7301a404a56b7842a0f2c06381d2ad6b195c33956b387b20e04a2d56b18de61d3ab57c0e700b5053e2f7812b288d05260a7800502915ab635481d0ad57184c22686448e7717c42e686570e76190a878c12b025243c2b50c3ff2d41327e64f8cab0abe2dcab54cc010abe2cd2443c5ed110d01f6018807cabaf0dacaeb53238cfa4c8ab53c03311d11b4638a86d0a6131d8498455bd8e3656f2902c61f240914c62c785308923164c24851b587fe46d299ed3a926795a9637e833aacb71a8cb2d56a38dfa0cdab50c6170bc14b5e44590ad25ae41f2b4fc7c30b49092601c8248ad3b3db4858829720915a6e00b801f012d5a6600c8021012d547e034951ead2f183c3485695a0b23df414b90c2ad27177c24356918dfa1ebc3d483db2d1f160c3c9568d80ce5992b45c5632d13) (ReplayFast.packedGroup 6 0x17b4ab0965e8fc339cc3d887ab1c021e4c32d8d1d0fc221aa69dc4831c3d1f861888d190bda345401e824f1aa220ec1e587e09a3b17c435486729a2b04ac0948d149a331acc3588d159b8a2c647314d0d8f7e543a67dc6b10985212e67d85b10b5e212c1434cfba2f233ec41a85b510920a1a682c5e92ab64d4ca6c4cfbab4645e2675cae9166e05145d6439586d20b2c3ac87bb0db20e544928778872b21bc43e83949913158410b877a905f038c41746f58dea1ba42f04c6d8d1a1ee2259c21723f9000e2c8858f0b26000c63684b3191131b6636856b126530be3098438835706ac61740b5808602d2636c58d0006164c636858d0006164c2c885071915335619383b098d71d9461e85548aaf13142a844218aae129a001c00319aa31ac210858f0b1a141c63b442198d611a4262842098d731ac66ac9330007138c0014c9d835a1db41d84c99870a08a41f84c6986ca0fc2632c68b086a129a61ec4010bf235e2617c1a7005529162379588946310ac34584a6922f128425187b30aaf082c281453d8942128c3d793908843153c2a887af2731030e0d6931e80074bcc63485930b22163406184210006322c64984c50ade539a001d2f318d6142c284800318d24bcc283842101861634ae3853d108e128410383ff0aa233ec2b78a448a7b108497995c718d21ebcac44421a5e6245a061d2f30b1e16345fa92f30b2616345f38c690186108442384a1040e13dc2b68550884331a406187af098a5622061d2f318d2030c00184210b26163c2c8858d146632646458a31185e146c64e86d70a7a1ebc29b84cb19aa155c10384a28a7b16442c692f3185e28c42c98c8b0b1e32645198c690186000c21088470942081c221842b19aa14f426585550cae1782617c5910b1a4bcc63485931916129461e858f1932030c0018ceb108e128407b80fb087e1734309856d25de31941498c2f1b6533ae2c8858d1462164c645858f193228cc3d785370996562229ec0c3084211242258cd51c4214f46754cfb8942211c27b8435040e155c3b2c7650ed2178266dc683108d31ae2c8858d17dd31a6634846919b631ac2c885930b1a24cc6454cdb98d214142c684690b262f9a634cc6b18d2336a677c5eb2ab9339e07984a699b7163c2c8858d12663262635c58f0b2216346358cdb0af2326266dc5930b2216342b5846919153356221844b089233ac7108e65006a17ac7034c6b8ada31a628289178b1e16345fa48b78a12191a44ec613094d20960348de88967164c2c7858d0a0a32320fac2b12409030e67d8825096611fc24280030842030c70e8e0f0b26163c2c681f51b46342445488a511b622cc68c40c3890a387423f8e0f0bca164c2c7858d0c9a195c32d845f1b4622a445288bf11b622644598d530aca235c25a8e190362382c08084f7122e34ec06193a31ac6223e02480de896711fc24284210bca000c2c9858f0b1a101c447888b112a22444468101000e22e441f88db1166235c6a984b30d2622747228e291c8215942b184f703621dc433996bf2d6a3474695891719b64e8c67b80df009235aa44ec5930b1a10842f28407111a22cc25986931122236c44588970006163c22f8d090c9a07d43398daf0ee2158a412ccfb113a121c21088251a0a383c0e588a9117e354c26a8e18904b33ec44e848708421794203888b1172354c41288a31ab1227621085e50006164c2c7858d0cb211ec44e840711162244446800711b622cc46b84b30d2631a445b8e3298d310842f28407111622e46a9888d116611ec6348ce719de3982634c5930b1a10842f28407111a22cc25986931122236c32c80030b1e22de68a8562913b108467d847b0cb2000c2c7858d1a0a387444e8e0b18d233546868c6b116d22762c9858f0b1a235c44e889b11b622d468c4c6988f638742c7858d19de38646a988bd11b231a2677c0690896163c2c585910b1a13dc69595130b9e11a424f8c9909a604cc28c801719dd346625985630d2634563b8867299f7120c240847719f5339e68c8d0d19cd33ee67d84209a1b164c2c68d6699f7163c2c684d719f622f46a98d151cc239046a481cb038a22a446d856499f7164c2c785910b1a229c6a08d0d08c2342404e8cfb26c6125425292ef191a14146444d4191b2229c2c7858d03963914b8a8d409afb195c32c854e9af319642f04d73916a226a617c27d185d359e08484b4914700ec0e588a3081d356626a8e409a9f1a943dc4d2b8896519268ec6591a8134262c9858f015a194c2334c738b26163c2c8858d193210a46464b6f8a1a1102483c30d2965000e2fd8002900f01a42238096897b011c22396b8800712f40018421120e201c6f685fd1ac617c47108db5106a225c0e58b6e900f201c5b7c47b1c1d201e2fe8d630bc6201c0e58907890a3412403c8ab107e12146828039293a201a25ec003097a17c471044bd800612f4210480787ce373a25ece1d0b8a164c2c785910b1a201c70c86b1097a22f445388d90aca241c682847f03ea35f470748079c3a201c63988d716de382a639c47f1a0a163c2c6889d18d7236c634c565120f071469d4807890e383c2fe8d630b8a178c69d81f50186368a0fac5930b1e1634a9d9481094a4bbc646851518d5030e01e85930b1e02b423088ab107e363c4838dcf07ce37b2001c421018607d42e285e30b26))))) (q (q (q (ReplayFast.packedGroup 6 0x39262e294889c8f2fa42568bfc8de31b9c37885e09c8b300c1b68bac9c831c3c38d83869c730a3c1458661076138d630d870f088138ce01d938e819b028c0664e298bd6179c8974e258d660b52710c03b1c3f179c305956e9c3b3d0c0e28fa49c3300ec05080cd0ff21ffc4248895050e16c420745b9807e16e42074e0f825216e2587c4ad161d382e34196269c0f0874af64e038d660bd409f4e01a53a05226fec71b25b137d6737954c9a9b35348344df184525b126f6c0bd0cc60a3a6f4c8130291378e17f8311062a3f026efcddf05fa0c3c8764ddf9fda0bdc7e5437f8e220dfa3bfc3c90db21dfa0e9c55f03a532663e88c989baf0a2c07b947a9ba7173c2e386469b9f16649ae4dc786ea09e26e2d35905d536d6358812b2899069e0d384cd0aa1234e15b91f88a03140422041ed87360baa096c5ed29d9044e158812d11a5043608681ed022536ce1f18153105936c610283b09b5f1f0cb0949e98ece27a26d6d6bf24d135de3de92cc90a30a2c14680251aed137e02b84de853b030412980d7053a0a2c42890211f2621f417983929b4f09d413985cd2acd368e1e392d2921703049e3487590ea242a6ccc4b12c9648521dec75904fa1de495e921a872b0ef41ca457783464c242bb847f03c5365614580b72c29362e3e296d3096248726bcc215265535de2e685d505d2582a2bec57d126535ae09797009acf17a41254d638f665a341b04d598076103c9c680ca9aa702ac2434d4d84865bd487a82fd1ff134ee2f785e9222d20e62f3907a819300e412888390191346e2e685c50c85346624588c29a2b17442e4864299d3174c2e58642998308fcb644c6382c65724415c71106bd0b6e16d835a8fc34d9c0ee47df8c1618b23edc74325c504fe305833f0c5e23cc8c7886504d2003416940c5827e35dc062951519d1031609f8d77018a4a3401887db1a2a016c72b87df1c3e0fd42f3954d1116225444680070fee23d4a5787e10046027411a87d88fc3031402d87df1c3e553444688f5112a1fdc445918f000e179c09f8d770fc2012494680310fb6395c1018209293652bc041810100465c0c06f8de307ce07823f0c13f1aee48a472b8d1b021203143ed805b1c3e137e2f3949a818b395c09f8d770bee1f7c70f87e11a3600ec6608ce90212318c44a88150ffe137c12a82ed1a9a345441580c50299330609f95511aed318e3ef8e1f0fc2346c01d840895ef54540904873846e02843ec482b85da0fd409f8d771a2a20ac73985eb1a32474444588951122219440a88fd0296053437081c31c020c8c1948dc51bc60dac9c4482b9a2a0bb409f8d77064e0cbc6e28e010472070c0a6880b0fb21f6caa88ce88fc304fc8f88d768fbf04fc9148d76888b16642cd8445185d1b2e2458bd4827f04fc3ef8d3a8b7712bc61444df819a51fc0518db12a62391a09fc5bb1c3e04fc23b8e46883b12c45f3413f8b76387c09f85ed09ca39ca09fcd1b09be33a42dd8e1f15ee38d46a684e51ce6346409f803922f220ec47e883d102620d445c884901460fdc1198cc10b2a162c2cd8d15062a1f8c71b9447029a1b8c365806100be0174700821303661f9c41581fb11be21fc43991e927ba532c6e293fd163248dc7318db109820e6420e8c628b77346c01c813f0bde507a26fcd1b09be39cc2dd8e470fc211dc70f47e1aa6236c405085ed007204fc3f049bba71e24a22ddc4df1ce617b42dd8d1a903f1aa432245bb814600e409f9179107a1ff42dd44df8fb6137a3efc13f28411f6e2cc859b00ae01643ed44df9a3626ec72395311b62028440f8e1f09be398c1fd87de9377346c1fc80a30fbf1f7c68a8d4c8fbf00e409f82330fbe1fec2dd481f807204fc2f787e1925222543ff85bb819a042472b413f846616ec3f08e1f07ea01042f7881f19d2354c723813f1ab2346c4dd81070146345449492df00a2015cb5794fd1b31356609f9395054a207c67487e11c3e17bc02085bb0562366402b90131252222c44a918f0fee2d8413382630106016c30183670d5247dc6f1413f9aa6391c40f8ce90fc2387c2f7804107ea08cc2cc859b1b6202b43298e57118624a4245888b112a38d43fb928b1b32015c80980830fb204fc6a64d53aa6236c414b847f1a35207e40f8c311c69207e3f08e1f008216ec6a9805b2d5e01846ac8db1052e346c23f881e9ab316ec6a996af00c2016c3f08e1f008254c440fce471cae122c40f91d91239354e3f08e1f1376346c72b847f1c8e122c9f4888b000e225c57d8d990c2a019c8fc9477056236c24ddc5bb052e0a6c6d88e010cb61e3c68e47e189ca16ee73985bb1b620a5c68d87e1062a3532461d65d27d11f868098d3a8b7739cc2f695311c8e1f846a6803d062a16ec68d80a31186387c997955c9187196c18a803d1a2a34642f682331ac654c472383f910ca1f644dd89351b32018402b88c293770e241cc82d51b8916ee7398d4d062a34543f095311c8e0fe468c85ed0166354c6b38dc51ad621942dd82d50c0635641c489bb1b3135ae18a803d0bda358a6b3c0b3062a00f4a988e4707f234642f6823307320a44145864d0b9a0ac46cc8d590b82358e41a824e9ab316642cd80a50c1a016c71a84450871354e0598e1f1aa6371458c84e69aa735347398d151a320c5424a838905aa21a444991d09a935574948965e9a83) (ReplayFast.packedGroup 6 0x1efc2c685db0b92175c2e8821b0b4a237c4b083c3036a278410d85a511c6246c3d3817327ea1cb43838983130b28242838a0493070ffc20194d506ea584450941738f4e0d941b58173130627bcb0889ec93071e9c1f291cb01c203ac8bf8a112c22281a4b0c999130a264c4cb898f07ca1d5cb60494593be260c4ef86d31282258c1db87bf078606d44eb925f12c225144d280e307ca472a4ebc0290bae08ac1f8828f13ae0c841d7496185da0ff40b981711dda3c0c19694a11d791dee2ce89612752377c4b186d30ea21dec1db87af0f4a176c2e485d70ba2260c0da89e10f7e1b4c50a89db07ca269250ac7050e0e27524edc21b0b4a238c48d83ff08021cb41b2817307e2472c10084a913b5263e1ff84030e0a1c1ca3d49618f5e1d443d687bf0b1a0ffc2008403032608141038503095225842b0895b133226144c8898f04360f940aa870513e925861ff87af0802081c25487ad0806081428181fd03261e943a886d30ef60edc3df83f106ea53f42ed85c90bae17444c1896113b630624efc6d3142a277a50bc7a507e128563df859d0b1a0ffc20084030ac24e444ad899901864ea42a7821b1316064c10282070f5a1d443d783e10952140c4c7899102aa1c144fa857b130927d633e94c493bf1efc200840312820f2c516895b01865c224a0c40108061dec3a887570a9e28f44c995e712e50ef63698585142e277c971855b0f7e15ec4fa83d92522079410381a10182036c50a8941078209f41de92d914764cac5144a178f7e285c2d2821d04360f6449f80db03c9285e97187bf11c2244494881a12e0125ae36984e3142e4b8c4b58c691f8d277e971855b13bd31a697180290bae31a42ad857b13ea0f6494881a1142a09f41478fb298d30f647f4496ba5c61efc369900b07824a440d08a1518d225aa805d2e30da63f1e3df85db0b92175c2e8896113be31a610d87570ab65c1a50bc6d30b3a0bb42018a17076e0c941958c691bbe402c7e3812f0ef61d5ca77950a8ef732243bd821b12b531a63df83ff0802100c9d4854f040a1eb43a8850306be32244c8898912b626640aa870506d6086ca484a178f7e16741ff84010806285c7f18fe11a6a3f9c7f485612722256c9d4854f0436064c10282070f5a1d443d7850309522644248898e942f1efc369859d142e377c634895b2e13264c10d87572e0f1694b18d63111c131a63df86d3042e0f2c2d288e112221ddc3ab89de942f1efc1ff84010806030c9d4854f03fa08143d687a50a06285c1e1895b133231a44c84a178f7e285c4b58a1318d31c140aa821b18d25242516c3cb0782262a4acc95928ca28b2b81c3ff080212acb118a1aae031ddc3ac875714295bd61f296ed8af627dab64c6770cf25b16515935313ed5ac61c08330933b16142c1899cace30a6ca50565da0a242e414b8f7293d70f942bd89eaac9708243dc54cf808217bca6784eaaa9317bcaa4563b8e220d72b1bd18f146d58560d083acac2717bcaae48d1814e23429a8c2330072028c9a855f981ca57e44fe935313d557e607180eb129251944fe55ed8f7e055aae4c57b13e1568e24494769b630b641ae835b0f5a36c2ac4c30b2025559e2f5949aaac35604041552d8a56518251bc60d2c75283650694d5146d25062ac85610ab625024edc9db01d6274aa87c9d1135226b44e683692bf553f61f183e513d94d8601485d7051e4d82a65d3e700520ff42c480db1aa551961ff84012c454f9e2b793e6821f087408741f7878207da90ac21d09624b226f1c3ff08024c7a6efd39128ca267268ac3cb2c6d27261b689cc8af70afc2bd494f8ae24b8a2bdcd150af616144a749a19bc6377a4a7c2c1129e15649a9898f132e12bc33b8579134226524dbc35104f1268610e92c88af7532c68a82c10af6253c2ac9353138a268406389c9242a23940b4936f136d53b61ff840302a60554a26ca0b26bb5354519494f929e15e44aa495783fa0fc24a7c55926a6253c16089570cee12ac3f5507984361e6a68acd151289254e83c82fd220125064a092e312a534569ae94ed29960f7416093531a2a14640f280c10a3a53f268ac2c126a651340608d15126653f65128a1b278e288268ad25f1a2a0ff41ff8456a9db146c4d954cb85825b0aa44c22307ba4942a32d465148d51ee4c494d51321519e06393ca98570f0c61554658aba28faa26c40107fa121aa0fce852ce239ea9fed07920760bd482653e78802100ca7353998cee14d29c8d3910abe158451c5391932a156c4c9538f91ca05a49b7538da6e24d7601483fd0036100406f8486a59b0f0c96653538d1e0ffc20080fd09514cbe10281ff03c14cae1ff84010d0612a2994c27d25b14c7e34184a0a5c7068c9d452d9a6de4ca49ab51b781fa46da960cfe31fd214ac7f352bd86fa1c441af835d041a059cb3187b8a53b06740f05291844654b290ec21b23d24f9caeb51fd843e4e128dfc1e5035d46168949073060645228c1c017002a075c0d7512fa25e0c446ef512fa25e3e9c17d8f94a25f0be4189903e8f131e243c187b8a0f711ec4234e7587864612739c7852d7d39c61bd9270872b2f141ca8be09cdb12ac5ea4e698f8e5ac2732c54709cd3536b7a8d4c9cc7195432b87b89cc3054c1b593d49caf02c4afc4e4d9192505261ac3c92c6d30ae3df856123092a3e5478c2b1869)) (q (ReplayFast.packedGroup 6 0x182495c42938cde030a014c01b0a0a145450e401b80361464014851d144100a601480c30526252c2bd89f11b1619bc51242938a3a006a014c0c30036146428e80290cde288409ed703144900a6014801b0a322712014c01b018646b43e1851d27ce00a41fe89fb143e04f44c689d9078a4f84060858328ca354a09ec51d235a27ec01485d70af64d844f883dd141e0a4c4ec827d077242fa00dc0c3003604f418b896687e71f2c96e43bd8f8625c218dc8b9121a597a18cd2a12d3d04f609e80c3062f1bf41fe840302af160c273413d82aa0c5c00d80c327ce27ac4c3813d13fe25241de8a010f8657e498d413d80360c5c4c3870502aa084c18d83bd14024cec3e1893d13d6030c3b883f328ca27f40ab867b063249bc46a8143027a15bc35885e513fe1b8cac8931a877b14544fd431b81860c6c1178a0086370ffc20086b51292588c4fe84ab0b0d0c5e00d80c3062e259c122831b0b0228041de89490d6b12c42c3c66f14050ef61ff84012c46532a18dc0c3062e161c18c858114010c661fe8403043649bc36984e6862f161c1fe84030dfa139a122c3652911006e4af80c30036161c1ee81e50af619bc06d82c6803705541b6870501860ef433d801b04264bcc4ca401b8e0a0db40aa82ed003619ec2bd80290bae0a3c2e4918d0ee2176c1fe85d10806060440b8819103a2314436891f27de50542c184e70da6524c39787c10d6a09141178794848b0ff42008319048e091418b8fb51f6e103c295968a8633100418c831b1f3e0f14a694317848e091414a831707fa1004a5388f311f222e444984eb081e3fc235ac6090b92006c176918d07fa3fdc7d185e7008255ba33dc3fd08061f0c10d949103021b4c40d84e711c61564b4f43bd828a26020ccc3cf2c2905ce1f38fec818717242eb80c30ce5055e4e489a88187066420180c307fa176c2e4870102ae139c2bc81728553031c67c4173858a175c1fe83ff0806347492f817308ae595a0ccc5c90186176c38083fd08060ef20b9c9812a1e2712061c0c302af14744d940c38186055c0b989950332253c51c4199818605cc4ba8a4302ae26541548a410ef6163c33d8a470f7653b4b7a83fd0802100c2c284e70da6121c35a80db12aa066410c8a210a0e28cc396891f119607ec29693ee8ef70d943bbc7d52db11ad63ab858f0f7653b4b7a83fd0802121c06d89550eee066410c892d105a064c94842a9818605cc0ab89950d261614154467b87fe100c382870728990aa6061817302ae26545108a412d92291c52187bb2dea25d41fe840325c6139c2838a390da628cc15487570e0a23bc3d1891b10c61cb41b2836b0af6282c4fb92912db2081410387a722fe0d84515825d258505ce0ab81732d850aa62c8858f145d06d61f295c882e714549b8898c82af030c0ab8a470af205cc9c696c282af030c0ab897514860aa44aa857b13ee519451580eb0cfa06d2154c199036a5b245208de3145619f4b7641b58f76084ca7696f507fe100420181b5147215b49d4854f032608143d687510a0658e451941b58f76084ca7696f507fe100c2c78757032e07ecacd88f114161c149ae419981ca038cb624157836200a400d815701be15e40b9d4192d85055e1fe84010af2121a061c157036a030c0b98199055227020ccc7570ac21efc10b85a511c224440cc83cb0ef906662bd85610eae1efc0cb877b0d6a15843df82170b4a239c2c6857b128e066433d477b8bb617242eb85d113c11ad610b85a511d616344e983e501c6472c6d9815513a919ee16289e48333274c1f28679142a23c20abc1b5018615843df82170b4a23844118173055225cc3ab819702ae0664a14415782ae06661e5896282af1efc10b819902ad0aa61fe84030ada139a0ccc5610f7e085c2d288e11222070c3be40c382e60ff420180c3077a256a061c9cd043606d43df817307fa100c061881b11c616942ac84e6818706d40b983fd07fe100c06194d503320ef410d87bf0b3a0ff41ff8403131e26440aa93d500ee139c29385590b4a238c48d94070e6106660b9836513020f64942833a8187030c1b589ac8187086c3df83fd0806139c2ac85a511c6246c0618e610b0a2622061c21b0f7e163417683f307fa100c43880c305521ad40a987072bae572c9ee81810e5a08e409485e50c16015c01891cf09ce202c2ac918f10ca17042d295030332237c33d94248d6b0ff42018989077b161427342a98d6a1b5439640c390e2232410d82ed27de030c0c081531309030e10d87bf0b1a0ff4201803109ce15642d288df11d60aa4093814d1016219406183bd033626140ccc7072bae389439640c387e6100420180c30ae2262c49c8989033238149ee42a9919e1564018840108064afc1de80c30ae2262c4c78989284a1cc4aeb8db327ba0aa4302812900a6099c0a6881310890ef65178507143d06d61de899d0802100c0da8197032a28fc0618a18836b25ec10d8a490f860ef42ac85a511be25ec0da821b0b1a1dec2bd89f88ef70f943f380e301d625621dec17307fa100c27341b587fe100c0aa8153141905ce4e8857b12d60ef427189df0b3a1004201877b0a9e377c20184010a9e277c3df86d30b1a25041db89450f4e1f540b9897912e6256c4b289770eae25c41e183e50cf2237c47687050e0e260c4b441738faa0edc20184010a9e) (q (ReplayFast.packedGroup 6 0x6ca0b49d580364ffa4e9c01b2801274600d9402939b006c9f249c9803632524e2c01b247d270600d93008cff006c33f4931803624c24dfc01b241d26f600d91fa82bb006c0ae415b8036056a0b2c01b02c900ae00d802a8bc3006c2f049b388d220a24d6c4490c8926a62b5937a934b164438292b304bd268e120823d06ee49c2154c2a9090d26762a98d5293331bdc19b46a1842e1a824cbc2172bd926561e08d76932703cc83d4991876e44ba4c7c7d1257926362f4949c8a03186c28041ed826a07b24c5c761247504b601c812c907317bc41c498986f637c24c3c5e91b1d0b6e0b182da930b15b4b02498381664ee24c0c0031a8925ee0018e1492f3000c66f4977800639624bac0031ca925ce0018d9092e3000c6ed496f800636aa4b6c0031add25ae0018d1092d3000c71e4967800639424b2c0031cb9257e0018e2c92b7006c15282c3250d14e62c7853892930f8cacd400f806e003a4a2c21724f11a863df86a0928315b499e48eb879256ea427c237109d15de1f193c484bf084c8f4423186da56820ccc1990cde042c08089410aee08c41618241047608f411f88eb133e09f483f90a52046097c16589a7129233a486185e923be3b2408d960091d7250416188eb04fa267a475c23103321f344d588eb0aee25144d345778aee08c406d9601046120a607988468f2f090411e815302aa26ac6fe89b88aef250c0cc823129120d9408587c9044615dc4a082c307ca08ec071899f137e09f41dc858f0336269cb5988eb129225744d589cb0432054c0fd882910c20ab43cb88568ba31f142e84951ab320dac42b88e2928b090411d823f214a251481142318462267a085c10b058508c611882c304fa2502118c99f04622506120823f033249d44d7423192fe0efc4a0819904564944118823f0476408c12090a513560dd44d3894585fa3eca118c23f04760efc8118241214a0b2c11889b09283066449dc2c3054a19bc16348418a0e4aba33dd46d2d4d17662af93b68b97000c6fc42cf914e51da154c4d70a9d06662e585d912820662123c1ff07e10736111936483330b0c15282c7133e0734123895b13860904010823d0032250c4e7821d0f7e06644d7895f0552024473889aa8333250c120823f0cf606644df897f018e074a154c2c30482008411f801904fa257c8528091059625444d3424792b2273a0e6c9431362256c4e18241047e267c4e78959039a0bb44a489cb048e26bc33d8199137e0aa44bf4247858608ec11f827d204608c68098944839b1f544cf89cf12b208c44ae895b13861efc10e89b10d260b0c120823b047a08fc4d382cf0e3e18fc0e689af04fa41fc852902321860b2c12394db108218ca0e6c959048208fc33d8199075e0eb44df897f0ea2064c2af814503990b3e4d389cf0586177412085cb047e272c3808d150db225fc862819904c309f44d74231939e24ec16185dd048208ec2e58231047a08fc1148c9912a20fc44e589a70e020dec36c89ab20b643b484d90c504be09840198247059a0b3c140827f24f9258e40289618f7e16a24afc2c3047e0f0413e8ec892b7273c16182a5058e267c9b889330ad615644df894312fe5adc4d887bb0a42272a4acc241047e267c1e583c1135e06644bf4957845249424aac95d24e226aa4a8c24104765ac24a4c24104760e0c4a8469f8f8a19dc34f936e8587268c4aa89570586256425689428587252416189b50956271a4abc9a312ae0afc4a1495792aa268c4ad8949136a0b044cf8957138d256e4aa89a3129208ec11f89b501ca0b044cf89c70f8a19dc4a5895b07ba42fc82a8297278d256e4cf93a112fd25664a489b492af4f1c11d823f05320a6c8134955a5e6270a4a8c6f70665253e06393c69297172c2ec86728f4740dc82482f31f411a5634a87a2929303f43478cc0928f59d47bc4945882242ea4a0c2c50ce524fe3de8778927b0c2c9fe4939848208ec19b467b835a19ea478c469273523be34482bc844b089496548eb86ea5b62462c27d0cf24b4434c48818f5a1e9c1e689570761215e38388711236575c9f5872c85430a8442b888090db17ac01a833f2ada28da431c4f7260d20761d883ad0cc254ea40cd6db252650523e5c7350e7e1ee23cad1d9081d1df66408b590abe31da1ebc3d703c11dee30585e90c5d1b5e01f86d68ed71c3431046d7a87e103a36ac047012918d600d87670ed618d235acf79228a07147f2467b848208fc3b683b48bb715843be45d78bd6103a2e8c21d09624d3a2e4c6730b06121a00dc01b1365168e3d787928037146c00d44998e220d82201c7bf0b4910060719317039d0ffe1e7945a87fb1f341e883f0852700d4ab041b58dae1b54ac1413d8f5a1e4a069c59313e9030eb398f34805346a4a6c401b939a006c014850b137900a6061866f07fe100c14994d50052271400d80c327ce10041fe8917036a04f408087c327ce034cacc85a312e61574a65895a81a7237c45688e312361f0c4b68a051436054c1b595cb27a2161c01880d32bbe4c8a0dac7c30b1a31bc2e4894b11be08744b68a25143e06d45028a1b115a054c383867701ca1f9c24c88ec8b935664703893e8b0f086c95143fd8a0e0a4e00d8293146a00a44e285d70ba217242ed896f04360ff4513857b89564e621fec3ff08024d4cb1189f31b16254218bc5e72abe) (ReplayFast.packedGroup 6 0x386c296812b06421b14a23830f245e37ba0dec00f0e8e0a0c43583e70b42016c208800f19be15642cc85970bf206f46b28ccd0bce101c44888db08be32f4a8e86c5238e1dc47338c690acd117e2088d9116322c420dec00f06ca337c14183e70b4217e42ac820304120784435805b1b0e17a405286d30b32165c2039013111622444468cbd061e225c45c88db11ea547436291c71bfe18b431787711cce04ac6fb92310a5616f42b38563097e117c0de8a489b0f10446f781c7061e2c9a599c55b16651686141805b001e337c176832110d613642d04b118ab235946ae8ccd0bce1cbe203803f1c1d18ce01f8e008b4310446c8892f0bd252146a881c71bdd14b66b291c51b790a0e1f382830892003c26c8cdf0ab2080c10481e10a5a34946ba8d691ae233346c88cbd13361b147338d6c8a5b0a0c28e8b6b0892003c26c87450c461b4c66f83650a5a4fa444580072026508431983c50b4118ce69c8d871bf637cc65e8d1f0d8a399c6fb45a1a8424fa444888db1116001c2f7830f078e34a469f8cc91a8e15a40308afb095a526a296c559040608240f084110b2a162c2cb859b197634f46c48e1b1bde383470b830f038e2ebc5a48b4f15962d34319872f091e16842968b108507112400784d90822337c2ac820304120bb4190832b03c2364411990131a7a362470d8def1b7a383470b803d125e0fec0e386bd00c2266c0a68e11101654c48c788650fb236949cb828305a9364620885591a4a35946ba8ccd02562bfe01f8aff029935de2ca85970efa4da42ae855b16bd003e00786a90ab21ec43d5874d07ce49a43c996be96db04244dd4b6b88aa063c5b54a478b2e1664521951d148e352a5b5c5950b321d342934a3b8b32166c2248c2e909f3844a988da48aef1ac43598d771ae9003e2bb805b1b36337c0078a39014a1564241847f09ce2c6452194851c4e384442783e71bdd213e1db87b1041236f41d886b32dc2369414a838b109d15de66f8d9b001e016c241886b1aca35fc2ac84e72abe2c6444a8d5d102a23741f38ccc801f016c51c85590406082451d800f0aee33d2007c559040608240078d230aef041c0e281df08222cb2007c365001e21ac092c411062a00f4a66824f288e20ec0b788fd09ae16542cc949f1a2d003e02d80a50ab216542cc82030412162c08381c500720c540ef8d51049e00340948127106a20f441d918f10261ff447e950304d2052400783e501c608642bb812516da2dac3724a3b80b628e42ac8d8b1b22389c6838107038a0c542738d51163228ea6c8cd8b00b628e42ac85990b2e573444a883f2a92364469181072a4a29026c8c315020e34b26c5c5591afe359467a8107124e139c6bbcb191ab901e66a9801500f135be669940d1bdd353e2ff86c5285e0b9a6a2c5590b32165ca8e831f246a139a68acccf2a9a36f2688c6a91b59337e2ac85950b32165c2cd92b507060e042938411249e00540248d5299ab016cb578cc1a92e553264ad32d1a4931ae32d8d1c98d335b42958d7498330f8407595f5267d2f8e02b80229603007404a458782aa161a524c4ab24dd291e73583151ae9290e5208d551a4a0bfc6974a41a466372c17e8d7e947f071c6ff4a3d80ae01640114a3b825236f251cc5e50bd235fa51acb191b79150e2a18e648187030c83f8f49052e40624a0c7bd0796176a384c7092bc922060d1894108321bc2123c375110258441af87a5048d28ce3558d4e945f199c33685e0945b0e0cb374a2980864e1a50ac32f19a926ae3ea86c6934710446404029805251224a1c30d02f636d249dc2eb05ce0c94a86431d85d60b9c18e950c8f2f17cc3a291c6855b2d3c2af8c5684c30ab43ce933e8217131421f4027818e4f2200cc93b139e098408589a703321e5c08589a7134626ac4cf894303320b0c1208027047a08fc00c81b1018e037c1e68381135e09f47a68f45067e3d3a130c95d0216269c0cc82610f2f0f644bf4261928608643cb899f0586038c08589a707ca066401380190362031c06f896b079a57dc4d7410b82160d94120823d04c20db41b389cb2c7626aa130c10b06ca25744aa83690a3e272a085ca2d021628540cc82c30faa0f9c1ff899f04c228a2516c0270032037c50a8199048208ec4a1899f12fe031c1f38f391ee60bfc7ad4a2b862a3efa4aac241047a2552514c241047608fc851902105fe42e22ecc1970bb1285650a851b1361285617681990bba48ba319c15302aa18ca0e7c823039d217e13e885f27e515d62ba81a31429289e2f88672944b01c4a8c4a218abe5ada50fc7c525d928763e68b009437409c17883e7216128664fb81de87af06841eb4a1584424aaa509c21f24c60772508c25d24ae1854b574a0fa0b60c048174a0d81f600aa505cbf109562f8a504c55b17b1281e06d9576940b4814252863a940712bcad94a018256130a4ffc7b30f521d3a125c3030495227e06a81208c67227c51b46318c6616bc31849fd8c2e5b324fdd1b3272d1bc62c281a3128211a406e84868037006c37846f580361bd24fcc01b18d502d600d80b48ecb006c3b241ab803606aa3f0c01b0fc127de00d936693eb006cb6b49f380365b8a4f8c01b264927be00d96fa93db006cb3549eb803658aa4f2c01b2c85278600d963c8a6f006c29b49df803646724edc01b2a7d276600d952293af)))) (q (q (ReplayFast.packedGroup 6 0x122c646899a88bf0274208845e8ac7225c45c8dc88a73027420885590412080c0ef824309ca1064007820d0f6a5a6c58f83610a72158c2b3c33706760f341754563813a13942ca8597055a0b9c5214539813a105c20885cf103d0ab615685610ab62d32055c8651ad50276588800f0ab229242738b19015614e422a85670dc202746f58db90bd6158a370c2ed256e290204ec567007e083400787b516320d7c4048455013a372c6ce833f0dc2103c2f795511afd1b8609485990b2e222c44a8865102a0b4c0a586af02de5a6c269409d841a003c3da8b1906be202422a83f70b32165c2f591d1112223f41348d8300c2027409184d30b9e1abc2e386e10e3e191a04ec2691b0608d48e88895102a222c01f87d9029a02740d881c52ac633f2134d1d11116219409482688acf083400787b516320d7c40484551a6635546978d290bd60bd419f85672b9a554469245678d6616642cb888b1122219447e93890dc2048c38f8dd309a514e6055820d001e156452484e716322c442cc82030b2e064463485391a6635546648d2f0bd61acc17a840f241a222c44a889110ca1fdc47e86e30ee233dc9c481230ace134a67bc36b291d14e658c84bb001e16542cb859b0b7a32dc6f58db90bd647443598927060204a457f928f111622544488cff10ca23f423f8ddd0dc614e46ec848b191b158464645bd963216f418682f31b9516f658c85950b32165c2de81230252134c6678dcb0d5e05ec2f591d11c0222440d888fd28d22b422deccf70b7a202c445814b23a235160bd8cf099ef333c6e58cbd82f6599a2dec8650b7a09a635982692ad116f6678817b0b7909a62f591d12cce22441b594388157083400787b50ab229242738b1906be2c441fb85970b36374469e8e271b7a0c3411c812919ee09a466b805902f654240a5838910161f6404e80ab1c22028c0568d072dc23692134c129001e37441868b11101236243068061067e4e24433884304d129265248cbd19ef34f401e80371aca47c46834cbd807600fc0208cf323e23492634cc69007e00d46644c699a7a00c466b4a49997a29246348d64949332f469e84d91c3604ac0078dd10e862c441fb85950b3208cc1848a490a4e05bc930955724e6202c4088d89231e20ec030939728361f64152827f013a4d8c6d24a498612115466b817b149132f66348cbd202633da685d557024624bc19282e699ef1d0c26c85950b3235d4692812b19ee149c0b785bc99ef003c6af84550812332c44a817b29ad32f66348cbd0e8617cc00782ed1a16357c69282f319ee3572685c2ed0e8617cc0078d0b06120bf467b8db89a170bb43a185f3001e34cc1788d2f19ef1e3c8e34cdf99be33dc69983031a7133de184830f1b99337e6af8d25060a358251fd557029204ac51f4ccd9aea528c6924cbd8f56080c00783f098d3003c3d5820316d70fc403cc5590b2e166ca1e8078968316542cb81b1038a2b44375922f04a6340a588ca3b001e37547068b111ad22d0426c87431a7e38c401f812b16d631a444a88150296051c18281c51be650f46854c699476222469f4b6b947616542cc816f02f6149c22a8cd8968328ec706800f1baa156471d85eb09ce34fc58c91d1061a36fc445889102521acc43288fd2cce55a41b586e0962328ec706800f1baa17bc020840f112a20fc6c78d3e959f0bc46b54a49aaae55640544a11807e16f6a9a88888b43171c6c945678baa3472089c6150c89039e0e285b8801f003c08980e70a3610442cc859b2516115c296c61508bb1aa4934411381ce1044007825d0ab22dacb5784e7001e09745b596af01ce019c28e84110976513c08941bd8b9a4c3a089c86b00b6156410782030b2e166c2438d531a5a54c400a809d038a02440808af71472362c5238d5916820322073c00f0ab2165c2cd80e72aaa019c0c7959d2aa6354a073c00f037a039c08984d710d6120c2ac820f0b2a080c104859b03be35dc337812118de397c7298d13038a15643d887ab0b2e35dc3b8879316ae221c23b951b18d1044e00781bd00b6039c2ac852d0bce044c678845d0ac6139c58c8cce88bb06f44354113837a003c073886b00b6179c2038895107e15643d887ab040608242738b190226372c67b8d5d2486077c6bb951b0f25044e02d800f04ba008c2f384071116001ca6f803500b20fdc05285990b2e166c11c81290fb202742b1845d0b821abc269801f022602ac7274113815a028c6db81131a45117604e85970b36193422e84751c9d158e203889111fa225440a83010d66237437181b10ee235da296c1bd00b6003c12e802301ce16542cc8e2719ae179402c852d1aca4a346a280311b7a08e418081290d66158c405890d029635ec370456387ee02942cb859b000e1f642e0891d013a193422e84751c2114b602d852d062a21aa296c033014a16542cc88e928e620f438f87f523b6149a0dec00f0e9a185493d40e784ba1ec43d58a110fb65aba007c5950b32003c0de80e70e8e1192073c0e719be332c6ab81bd001e16542cc84e50e8e149c6b2816f281912fe664953919c5039e00780e700b61d140de845f8d521922073c00f09ca039a141c1c5159d039eaa7800f01ce06f42ca85990e8e149c0b7818f238a0a0c809940d05da0c3c66793a71add0a0e2ca81bd0b32003c3a3852702de1364aa785e919be) (q (ReplayFast.packedGroup 6 0xe646cf83fb007a0c6c66882331ba25734618888b112a37548c7883f00c24e5c8bc827f0021052e04e886b001e1ed4106809d024a5abc12e836100b6051c2f48d8f0612511c41e8123102618044978a3f0d8a342a092c09d00b6051c2f48559024a052c36b8309238a139ca428a3482970274435809d00b6051c2f4800f024a3744ae68895102a01042ac814b09ce2c646dc4125813a003c2ac820304121044435812509061fca092c09d10d6016c0a385e90612261c41e88130292071458984830249051e18d809d001e08343d585950b32080c3da8345028e335c0c8825b88221394adb4147813a117c9468345001e08343da86e12d5e09741b08b1d038a00dc0a3880b231e13944cd844b013a5abc0078dd1008a383451b833f04b636f24cdc09d0dc25abc007834508be4a3458e81c509ca37443da820d04ba0d8401b81471016463ca298b111c1a266c6de4b1d8dc21394370845f0bfe0d148f78d068dc3027422f928d068a016c0078559041a1ed49148dd109ce389c58c830d06be36f43598907121a21943704b138906348a3f9ccff03be07146ee85950b362d646bb866f15a51b86ab4833f0fe5117e1a2809d00b6003c6af8d6509ca35fc241857719ea041c0e28907061a37a44894345868a00fc36b4345813a016c2f3840f112223f422f834516261b84b574b13801e357c04e805b0f5616543da85970e9e35fc395857718f231fc2ad917c868b027402d85e7081e225440a84050636003c2ac820d0f6a4a3458983452d5e139c0a58b19199e0d7c9404b13813a4a3402d85e7081e225440a8405001e15643d585950b321ed412e8b130e9e139c2938b1924c2514c0a58a491b71052e007812902960bcc1808dea9627003c3da820d06c20274946805b0bce103c44a8815028e07140e38b11162636eca1e8cfc9623003c3da820d06c20c9c6a744bf85ce005c12d4147828e0524091812902560bb430096251b85117e04e805b0bce103c44688f5112a205418d80a508be4a342de8b110bfe18bc38f84d9163a380425f82ed25cd2c7604e928d038e06c42ca85970a3a2b4437e8b4096270274946805b0bce103c44a8815001e04a4206814705e60be40e28dcd287a33fa588c09d00b6179c18d800f0ab24fdc58c8887186229246f58db915ef0c049474a49911a23d4445918f014a18bc3958dcb1c76266e19f8a36910f027402d800f19a233c4667872b1c0516f604e928d001e1564b5793f70a3a20442de8cd09023083400787b5013a1564b5793f716320d7c02d87f3a5020d1222fc09d080a0c6c66586e12d5e117c6c546e1801e357c18d8ccb013a016c2f3840f111a23d444a88151116463c052862f0e5630c46bf8d6909b228dc1b48ccc8daf0274435445f813a016c1a2851d16c50c6e04e886b013a003c3d587b50636117c36b86e109b21d3a36bc31b08be2c6404e805b001e10443f98dd11b72179c09486d7081a07140e3830105fa33fc6e68deb287a357a3f9c4110636117c58c803100ee027402d85390fe61fdc40888951a2a04a4179814a8a7300c404180a917c5117e101820d00ee003c0c8809d0506378466a84e51c350c6e101820d00ee003c0c8809d00b602942ac859504121ed42cb84bb05060c6c370871f1cd21bdc6fa84e515a22c746e881df03c20c24a1e8d6486370274101820d00ee003c0c884bb05065abc208831b281a374218dc09d00b6080c1068077001e064425d82832d5e015c01880830fda08d409583fb0fb2104422f852b0a7254c4a358cd51aca3694050831b1a0d1b86101820d00ee003c0c885950b32149a29cc09d001e376466a84e51c21117e007820d040606442cb8ae4863717fc2ac8595040608242cb8049287a0784589918c8507027400785590f5616542cc87b50e9e4fdc293409d801e1564107820d0b2a080c10485970b360274208845f032214e4241847703be048418d86e114922b443378c6f1c7e344c29582828dc30c6c2ac8209013a080c24181df08ee14e422f8a3b19b23374662899b19c10c6e2ac8209013a080c24181df08ee14e451d8d3f1a861b846a3831b110d29262ac8209013a080c24181df08ee14e451d800f02f637546ec8cff1bba266e0e2899a948337ac6a28d548a73027426b8d4b001e378422f8ce302f6080c10681910ab2083c104848303be345c0908e53038a0424525445f813a135c22f8a412aa235d222fc09d09ae139451d800f0a72375471d8d3f1c620c3401e845f1a8114e629c809d09ae156410182090b36120c23b8a4103be345c7218e53038a122c6d44539813a135c29c8d4a9483117c04e847706362904a8a8d6c9483117c18d8a41013a120c208820f0b2a080c2cb859b0a56550c4438af719612906a8a8d70910f14ac2ac8209013a080c24181df0822083c2ca85970b36266caa18af7192914e622f831b013a106473b431b813a11dc24184e51476003c18d8d331a7e35546798d471a860c2c2f6848b0a56028cb2f91ab08c10c6e2ac8209013a080c24181df08ee139451d831b038a221c71d8e4f1336397a18dcd231a1e1ac42f68315063648c222fc09d0906117c04e841914761564101820903be14e4520924f1ad232544cd8d70948355446b6453988ee027222fc45f0906027222fc5390a3e117a370c09d147616542cb859b1a7e11dc6a18d470a56) (ReplayFast.packedGroup 6 0x280490687bb032e5714382840d02e205dc44688b31baa115c65b800f0b16188c3988ddd123e239c0fd85a5020a123c25a420d9bd601e400780c50b2a166426a85271bc234cc270871f0d62594c6e8414b8296146c106820915bd052e106800f018a13840a58209013a09fc02d928d0a722bac3fb872b112a5534713427fa3e2027400780c509c21354106820904b6052c1078203024209fc0848a4c84ff01e46798d071a46533465e425b80f2351c72f8e532cd2385a106c00f018a13840a5809d004605ec520928d1a7a28ec2f58d3f00b2526c6a3810923e233ca0a5c09d19e2083402d872b013a33c400780c509c213546348ce30d62052a106c5f723de331400780c51992135467184e119ae31a404e8cf100f2175c44a881504d253a46678cd30646243a104d26100470834946805b00f2003c062858b08f6546c92184e118d234b410483f50bce138c26a825b147a55344458895112e22e440a827f197237dc7048dff01461ac40958d49239e33ecae296672ca61f643dd8757042606cc95d81710e0a16fc11a892b124a23b42318023092e07ea13fc07903860534497831f2569096e6698cf119c653a4915955e8413080c10481dd041e34b46f78cd70386048470b810914b508368f8820c84b304a457f420d8e9a243c19487b104120c7c1d885f70f6e083c101924f0d52005468d926d05220af409082c6829701e466b920d19e1051e00784e10189041e2708d6480f3041c1f38078820f02740a381071afe38241878d54828f041c0a38d61062a34e2041c03300ae020a0a3c10706220c4c69241078296003c0628107028e137458c8dca828f041c03c814b05da09646e5874b199e051c02d96af041a48d46de420d8f6a083412e8363147a029403c814b1a5e00c417685e72a9a225444687f711ea020c317816f0e3e0e1a12cc2ed121e1ec410482590766041c176827f246a4a3401b831b00b6096c7358db719e2389c1fd812b046e028451e92df2a990c6e17691f484ff1ec410482590766041c176825b04a6348a12dc2ed0bfe096a12cc27f020e0bb4101820904b207740a3805b251a4df412c827b05da4f6c691831b23ea33c218dc1c305da28f401b80a31cd604ac1fd92351c4e5534445897d0fb109fe083807905da003c0628dff1a7238241fd812b04fe1e343cb427f84fe096468195311bee028c03c8d39020e38243a58cd300621b14176805b2d5e029451e82350fc621149de833d097d09fe0838e090bfe0bb43d882090766096a083c147251a0c4c0838d0304b30bb412941078b2e1664083951d028e4a341898dff02561ac41fd805b0bca0294176803704b2368411b80a1063620c43f18a3d04fd0c6e00780c50ca611ec6fb4259828e4a3418982ed04b248d46f74259828e4a3418995311bee028c01b805b0bca0bb494f825904ff47d46694259828e016c51e888b0b2e166403c81072a3a051c94683131bfe04ac1fd82ed0fb208d46cd834905620962083c14b1b760c4c697407980f202746f581071abe0c546994107828e01e4176827f020e09546af410780f202740838dea85070094148427f8bfa01e404e8deb1abe041e18a8107024a33fa12dd42f1bcd052e176814b05f20bdc435890f1a49052e0a5830104b60274704425b82960c0403c825b013a37aa12dc2c9001e0314a8d825a82970b2403c800f018a34e4699814b04b7138c521414badd621aa092c00f090a031203cc079024a051e176890e827f004c8fc412580f20bb402d928d061a0494b5792351c4e557c44a87f723ea0d94520853919e1049603c928d061a016c176809d246a389c8fa8cc119e101e603c809d801e138c062407980f235fc1868d2480f30c241858d54801f04940b78147050601e404e886b09ae003c713830d027d003e092816f0b2a02743da800f0f56051c3a785990a4e052c1418b1910d601e40bd805b0bce557c01f85bd110e30c4524413f824a05bc2ca809d0f6a003c3d581470e9e1664293828309ae052c58c886b00f205ec02d8e2719ae36f42f2872b10221acc09f414b824a05bc0a38283163212ec04e87b5001e1eac3a7807900b6291c19b8a39175e1cac6bf84d7290a389a0a3c125013a21ac03c817b00b60294272814b06ce0dac0a3825b186209fc6b2803d28e509fe04e805b0bce557ca42888d290e35a212dc09d00b6335c5b48cca8297139403c809d00b65abc092886b02f6051c0a58d6519ae17a46c78c31106a58dc706414b828e052c03c809d00b65abc092886b02f6179caaf94851116332c8c78c31146e35a20a5c4e500f2027402d886b024a0294184836d1aca39bcaaf41478f56080c00784e516d501e612d809d10d6016c00781471ba2557c44688f50296179c03c8d5f290a0bb466f82fd274e36e203cc00f09b23784095814700f2003c3da820d013a5abc12e836100b6051c6e8955f112a205401f8dcd038e053417682f91a9e36e212dc09d10d6016c00781471ba2557c44888fd112a20542f3812502de16542cb82831bd62c646dc88dd124e0c0435981b119fe1b8c1569243066d052e38f800f028e374404e805b014a49020a3c12502de027400787ab0b2a16643da825a824b0494272800f0296051c04e805b024a5abc36b91c51b72090c2f485970b3254746f0812b288e337c3da820d04ba0d8436282ed05ca))) (q (ReplayFast.packedGroup 6 0x274401584d301aa24760d58471017d241e483830905e23f12483cfd505fa4372467cf39209a07147cb48cd9896310c2558c489167114c02380970d52222628f8648910f15842ad8b5690d706a40d2802a909f0804993483182be041a155c6790555206677f8109229120564d08a0f1f3120465ee8a7717b6339c736424785b20f3412347f3898a29123f2c95b05791f8e037806b020d1f2e2558a54814f04a435983010bd64744b33888b112a22444328897102a23f4ab482d528ee2374a1686e302a606549a282130f76220c0e981fb014e11823dcc03516d91ede2f2918a8f6b0e9408347b1a7f6058c26947ab860255a23cbc8dd2456175a3c4c76307a21e4a39dc683108e129441347278172041a370c7112bc11b5e3ac83c319111b1e11181a1079e077233dc5f112625ad2300cbe50ab62fb2007c00f135516fe0078a248b7b003c514459b801e27f22ccc00f1465165e00787ca8b2b003ca1b458b801e395a2bbc00f1cc514e600791fc8a5f003c3c444f1801e1f9226ec00f1b29136e0078dc48987003c63644c1801e318a25fc00f2de5125e00794f48927003cb6540b1801e02c2248c00f0d8d123e00796e688bf003c9674445801e1cea20fc00f2ded0b5e007951684ff003caa3425b801e4d62108c00f2369083e00793848267003c0994065801e0192106c00f24ad06ce00791d6828f003c4df4127801e47b2092c00f0f71041e00782108193003c3639584818b129456140a5801e08f43c087870cd2495c2f0409d807200dc7cb407980620424b36405d824e06cc0a6405b8c2634aa011c5b508c5003e0928023001e5454692400f801e2224064400f80b601e402d888b000e049402e8023001e031424b8d7f2d5e11ec6b68d1f186235a203cc0232aa2049404e8d7e80b7008c02d955100b6041c03c812500ba008c00780c50b3611ec6b6848b0889016e092888d11ea041c03c80c91116001c02e800f018a16542cb859b00b602949208727092e32cc23d8d6d091613542c2841f08462f9c5f28d75165e13b424741079862008a03cc125004654546b4405d8192041c011845500b6179c6188e2f197e01dc03c800f018a162c6a3803f08be138c26a840f1cbe394c445889511221ac409580071172205447e84c119f60534483965f09da065c1098185102e233c3f3930300ba124c48e41078192101400780c50b2a1664083852709c613540b7825a824b08340644107813a1c7c00780c509aa351c06480791cbe594c3588e528193051c00780c5090a341c083820f013a389c03c849100b621ac2f28037092e35940928101019237bc13f82971b4a196c15f82d684ff51542cf40c983860a6c06441259c2e04940118c311c1a09fc708848b0b2a166c5f4841d14f1125ea8a80228923008c6188e0d1c2e09fc708848b0b36111622a8bd4824b008c6188e0d1c2e1aa402d95151aca0494683852f04fe3844083848b197601e42ca85970b3619bc2228c290b3e309c6168835107a1efc00387fd123a034402f848f80ba4c6a222c667024a008ca8a8d651a0e083c14b829b1b4a37bc16082d7879a0a3213fc00f08f60312107c0231862383403c800f018a166c13f8455041e310a13fc2d71c2e008c618827f1c190b5e02d809d1c4e008c03b8079001e16542cc859b189e313416b872b1ba2063c57c821b02aa4cccb4f42d780f2166c621851b175d083e1078e1684ff003c062820f891611ec7084107814602844274023820e051c66b820d0045080e3959472820f0274083802300f2003c06284e1202634f4713817b020e008c03c90130bda5044104800d147a0164a23805b09e2111469f4023804634940118ccb020e01e400780c502f602746bf84e109aa3594b348d74820f008c00780c504fe041c011827f1996049467a82d700b628ec6b480591a4a0fd40178cb300f2003c062820f0406166c27184d51afe35d42f585770bae04ac94d965311162254448887302ee22e440a88fd1ab6571426191cf2cbe54c40cb87570f7635b46b8812101461244084894d0fb10b5e692840507ea00bc6598079001e031451e85e7091e05dc27184d5081e35fc6ba888b112a22442bb812b112e22e440a88fd2ca6571426186e3029a21cc39381970eae356ca988d6d01461f642df823508c6124416b427f80f2404c13f440b8212102a13fc27f028e34f213fc27f006608cc0928079001e031423d81471a0e38441fc80a309c613547138e1b0bda04ac71b8def092e016c51e867a892f003c062879108f638441fc80791476383402c9351052e31ac6d2427f801e031413f84e119ad09fe0928cc504fe01e4b098895107e136c14d8cb4891f01e400780c51aca179c94d8d7509ba2c646bf814b1ab9117e03c800f018a4a6c72984dd1632397c0a58dc0881b20dc47a94a6868b171c321431b806651ca13fc0231abe051c6e8820d80f2404a104c0332471008e011800f09aa03120a5c5eb15ed008e011814b1bc20274011814b1bd61ac46688079001e03142c584e11ba234cc63485eb241a175c095888b112a2244206918f1172205447e8177140257140a686e3032e1eec104841b1b0a2064a0a805716c2536c466949b01c636ca104c00f018a01e404e8023029637ac35884e11ba217ac1048cd1041a31a42eb889111fa1b8c699812b112a20540a6888b1172) (q (ReplayFast.packedGroup 6 0x18826ffc30f06223f726fec015243d37ee07f81069bf35434a8e4df7a0be406c82e90611ac240926f9c9a1283937c619b81ed06752c0600a8b009183531c4608d6a86bf0d7c11e835a9bdf173400e91f893e357fc4f84deba09a404c88a42e185c20eba6f4c6c507610b7e16f83ac9bc7340c19c45a78f7e58c42d34cb5996a0492350c3c30d41355613a8d5504e5378611e87ad191206ca6efc39d05c937763f191f899fb068c67e4ddb8ec204926ecc0db2c0133f6b2581a119f937568ff92c29ba7088406d812093ab06944ea46818d021bd21a9c32506a620aa6e8c20d04e9373e6fe920529a937362e685d50e3a049a66bc59b19ad35be2f28a3e98f73bcc882817b1fbd221e4138d6e8efb1df44438b5f0aba31ea6e5cbe117b615845964dc9845a04826e2c09710d606326e1c2971d9137067a08299205136fe14d82951ead36f61d393409b773dd48298297217536e610280bf02b902be05784409b6f0ea409a82ea9b5719ac33286ab0d5227cc61487810b3136a68608f7b052e415a6d2c76d293136860ae802b020e04d41b14d9f88961daa6cec50715f1366e5968adf17c22e944758bda9393590493b42d781b60884b20930502420b5c4e44ce3a60a48246714af980ca2be21bbc2d906ed27964f296409b2b362c809860b202d364e7b78d6b1eb5364614b90a29b17291452180411e71362685b8f71052e413a6c3c03f1e45201e02388069b0b4bd429347178e2e18826c1d0ab1ece0a5c8214d7f9dfe3bcc74d95751db10b3651b82cd11d135eeb74955c9aef010470f4d738bd235ca6bac4e508ad35ce019958a9ae30c948e3413f84aa46542e1813e88eb02ec0d584749adf0a3c05c818d2b39250e01889429adb0bb48094d69a4ce35aa589cd1f09162c4a6b2c11d147216fc2804d618ca602b424591a31a3d357e330828c80ff00d4a05807e9abb1784644825b2c15356e1458c6b09b9355e7c79075052e434a6aac5c32929353e5d88aed06da301a6a5c01326190eae1d5964a9a9301d44fb4b1d891e096c19c470f8e1e05b2263c4c709cd268658e89a1061640226a3c659108d35161b58a7286bf32241af4d4399124a0a69fc00f091e139a69ec6570edd34e605c958e9a6732241b14d2f864a139a696c145175d32ce2478cb29a57139c00784d29a5317c46854a29945249a2692c27f23ed348e5e6875918011cc63e087309a2f1f0c3dd8caa93db036406a89ec96ef17c4b7296bf0f161e1424949c981da27225b8cb770ac2156c5b84d158bde526a627cc4f09b9344e888872b22b915160c6957c87470e8c2a2918293333f548918f6d223e158c892435386a62662687c78f0bf2342e2bb86729a0f04cc2694ce18cc23382681d45709cd33fe3b695a899fb15dc3b74cf7813602cc1e7828a8b7b010cac985bc99eb17e4724867299e719c43348c8899e3123c9df4c6b803a31aa671c5bf088133861d0828c99bf11b44234cdd818e2d42370c7d10dc13366208845699af16fc21f4cd5804a03fa669c7e304e533462838440999f19943e4866b0f0a3336644812499971eb41ce835e9993414481683011f2d33162df843a997f0f6c1e8919504aa0054a214b57a32a09540098b5686ef0ddc9414cbd841a09e265dc217042a29f265cc125041a322413c46d1854a0b0c13686d1145d04ee09d802a996f195c3b385e0996b373c38b85e0996712442734cb1803627fa64ac59b24011d062e6874089a31d942684c8da79e54ba644c7190e2a178263cc5070e391d062ea871c8e6f1cdc3a0812498db196c2f04c6b804a05b2634c125076a096c38e4c63873e02e424a4c4f873e041a626c7850f160492618d6912c0530b67bc9145227e3f942b19142985327cc3a74c27abba3db25f4c72b0bca380a5f2c7930f5a18844de4be389fa115a5b6c0b3103a0a2a5b5c71d0aed2da62fe862896af170c13c49b78c3a26da5a6c1470ce52d0612d83550aee178258fc27913ee05740834525840e08040f044ff8f5a1e943a7435989fe18741ac816d0a4a1c722d7c03500ae16ba58ec9a11f4116be040949b0fda16bca5c4b198d26529a589cd73096d2c462f986c524c92be60b6810695ef04acb784a49a2160c547e6481f903e45220a3c9f3028d14e6021962f2786056c29c4a478f0e123a522c5e72add290e2f395052ab9290618a8f7e947f015c30594ac947b58344ec418d831206340834a3b861a416a3cac7951a3d00262f3848b0012103a51cc11d022a041a51ac0632bb50a26144947e9467081c105813a915f19f445745538356154a514c78504fd289600f84d2941f27ccb48814693fb1d942a7492b9256515a4dfc03710261ff4ab549ab8aa2489a4d1c13102d92686184830d20e5190624c83610c221902442c5ed1109256e32d95ee819b00e406648b38d6250d240fc3151fc91cce12d82e686ff4c541bf86110c8d114e24088b312b6047c22980648cbf153432f44538bea114c39989a10c22207a399c6a70e65268622985f513421ab432486450f8e173468e49a192b6046c4598125134215dc4d18d1c8cbf197c23a49a3803e00743c28763237d268609287610ed234724cdca77095a2f524adc6a912b525f65578c71095a268a4adc453111202624a6c761035d18d631a81248ac704ac0e280370ac6202c0a6492fa3c224ae977951c924f) (ReplayFast.packedGroup 6 0x10ac66a511f85da0f346f58b732532447c5cf827d17a54a6685590132041447e9498561223e2e62949cb2504fa2caa8c6c6a924860b049ca80c10d561a94162869324f60fc4a2d8201090a19bc23f8847251e4a348c68cf1250e0a54824904d208641447cb86010eea071c2949688a51f2e1c5368b8316464f2c5c6518d8d56490c35282c1272a4632946cb3507963002300c601166612b4541518d8d2649ec9438b1d052a28bc821904f0c064634522528987b60f347a448af97162de45c38a6d115e2e0a4d1d127222242347108f6c8f6b268c3da4d459a8a2a02943d0b7215641f4942d18d1c3d4a0e8848ee5220a4214940c0351c3d49f626c833b03cd49ee8209109220a35dc8425279818e265a52ac21514a9499610e82171495348e9c7959897cf2e646918bcd166a2f9c0ca8c18a4c3138c19d525f87962c9a92bd11120264122457c7c3115d3df682290212092405c6b09046966715845994f49973e2f4c5418bed26523002742cf751efa3d246608e849cd31bac37c85e097432cbc9918b24821f043c9b780e3172d05ae7348ba0815f4624136816b015e05728d1c01f234521864309356a48329dc0638b2ca47f19843b751db8582476c8ea4ddd841a37726e4c0f11b91481e31d9206a47739ac17350c3a186437291cc2290faa0fc23a0c2c120521f541ff8ce1051a4bac3a0499b93362f6a919c3eb19c20492918cbdf176a0da45d2522f8d1e46dc07e96c6992b3254477522b895a4f0290fc27f0bc1483e6448360a40f56f421c95370c360d828fed399165d29e653f8a4d14fa29e48fdd5d9273147de280835aa3db2bac5738a4d15922b8470380c7271d47a60638ac8a3971a3c8e551db85820f34a2851b5a36a2b7a8ebc10914ed472e07e82bca38f2ef41b58bfea37f2cb453b8bdb17c24f2c5ea51b5976a0dac5ef4cf995ce2bac5648cf915c937be1588da7048e0a346f7828aa3672b9c5268ac915da519c57051ab95b6293456b8add15922bb457283e3033610026d3c2b11b4d46a6092859b0e39468e00e81af0fc528460068a10a33b4f3c163518d806a00fc74c518ba0460b1a8c1ce6b05d545fe0d785be8dcb0e940d746df882a036402745b38dca16cc36f517d9b065a14b2e4e039c064a2a8a4c5f724d9450e3de8a2091e315b4478513f85824812188c311220d44be1e88ba2a247086c3e1856104be0f2caf392a911ca1cac3ce937e8937126c45688ff2db939a67348aeb06d22b6a734c36d1cd1447e13e8bcca21702cc869c2b52c2d430e89482ff209143067588ef19de20c5474c50b98a6e20a282fd05f174942961628a96a1370f3c15f8add25f22b5a83fc6790a6941ee06394449e073c0c5ef50758c26191282fcadf06ce2ed282ec135076538fe71f8a269493292482050298faa516a812ce6b05d1408e11587d107e1406e29b84a0a0172ffc2588a808a8315042a484869e9b3d3421f4ff7a5121e4a7e3c47b09cd3ede0e289be932326446d04fa3a1ce0bf47f24e6f87824aa264bc3112c65207e40f90549927010c5b187e49583325c7378ac1095e324a737c4ab09622ad24c8c0251cde041a17dc2fb06220bdc87a42fba0d20bec8184815932220527c7ccfd03b93e0e8798d6b22bd3dce7b98f83038e3cb27b9c1c903863fda7abce3d04a13d36913859a9e8b1e1c3c08ccc9e8310ac23585e09c2b081470a4f35894a4a2a587c7cb09622c3a0ecc1d903aa041a791ce6b276132ae2e1929897432ebc5d0836b15b1325e5628cab095a325a1cacbb5072a2f7a628cba318a22eaa781cba506da2b7a73bc5f90aee1e043394e718bd24d548bc4e6f86c606a46f34e6dac4a39ae09a8131020d39a61b38bc09ccf2e2caca8ad48f8f1f1c3a74e65ad564f3a6edc7cd1bb5398eb06848e9cbf47dc3e6878104fd39765388bad09622eaa72cd68d19cd395e29b8ce698a32ec43508b2695333144adc8a9909562a7237ac6f513fd060e0c1821b2c0d38ce719955c9cab2eac5d384ab1759295ea8994630d1620a2528c41f19791f2e52b87cb14a1394e330865d0e6d39463c68cf49c9f1c442bb4e3d808238f2724c7c71851391e3e387929c8745147c481c320091b5e5f08bc517b61b5c5964e3f8b9a17143224d878076361a71ec039007a3cb23a0c74102490d162e783448997132c4fe4e3b8eae2b92067c5e9019d2b4e5698b589c6f12ac3004e318cf24b525b9cb23170e2e343508b7e8ddf138c3778b67987a121a534cb6714d212b45b94a03966e30145fe86a1179d1076ada8e472b6a280c20e45478a6e129a29fc5470a7e121a717c4e3090d38b6913820c9c4f32244f84e2599e65a446264e1ba0623e6c17c90529c2f0c44a504e1583fe07725b8c59d16e10d6603783588c6b1f3c31a40a58ce20292134c30104d11a7e255869e91a30fdc4684e1183321f826f0c7a71bc130c61628c30947b1a8c51e4797807e1e5a02ec03700b924ee362893a913f03b444f42e18ece0b826efc6cd1bbd345e3e08d168fe7085c8f947698ed21fca707c6c5240d1e263e68788945f38345174db78d9a36da280c0710a01383616280189c1319ac33282c500321782702c61d02490a761c4829c8803085420049bb806a26ea069c3e501a5176e3df85da9b5f0f8c6d7477f8f761dfa222c65508892736aff89cc9c0712949024e018cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f9e19c84e71bf2378a5f1ce3d1b0e386a5b2c1e71029278601d8f3e929b29a453384af16c9207e3d687b319691d069e79189239519862cd85e08a03207c64b907306263e82141c275041a1d8c13a827319a6083400e801f1299076e1df83cb18c1056e33083a70506136a093c15b0a3e049a0adc1db024e140410f82c50032498c92a815b03bd076e0938501043e0b1400c92390faa5acc0ed81d7109e49544c491a10e824ad4027847b13c12cfe0d68da48a0319bc2804ae3840e0eb24a1cf4d003a007c8bf4501824e14641628019024e19b433386f70a0248e428e8be1165a48c45ed83cd0d422f12280c9430d52049c16286930a02147453b4027843a009a56dd2411701250e337812708fe030428c82c5109e336c28e91be82c3058425f47d3807e00d474d4727853251fa37bcc89262902de05b872682b7037406b815a8d031cac2f289428a970e6c1ad44cd89f646a20eac1091e65049e09387d326e5049e37b854b099a1aa40ea87cf058a0064b1d84990e22058c3a78de7073a049c34046f1977a2eac1b38ae68a9707542a584cd899a1bdc0ea851b20bd1a06340841e8a9712640ff87cf07e1133637b82c5003207546d586a90f9e1a4c33686671852146c271854b17c2366c5ed84cd1336156c3788bd894eb0e9c91f46f78d5207543e786f70e1b1d3c385870d145d1bde37b81d494e72cfc1e18c1a8c6b1f3c16280190c6a125a4fdca71150629f44758a5a84d309a476e49a3843a100a118ca7315062a045268a7d0f7608c2480ca7d14b62a0c3508a74915f423c5c3423192a208c21d1c9fb15f508c61188a7083ab075445783a28a97449c888908d25023ba21d1c1d507461aa492182c50d26152a1d1c1d5074622be29395bd236922b66f684868747075416286930d520e8c2a5ca770a0314044d143a383aa149cade86a50d562b7c5ed8bdf176a0e8c88890490462404a1d1c2c5090a266c23f84a1196610d451741d583aa0e8c2a586ab0d4a0b1400c816b0cce19b416083e9191233346ae835d06c2173c1ce820b2049152e1d181d50d560b1400c816b0cce19b41f88c892c590e8e4568901115e0cbc2fe824303aa1aa435586a505825b641ed83cd07d2493c00b8013076e115c16280190cce141c5f1816d074610ac5178985196631cc2ac8b7315b6351453780c70a96471a56dcae315b605648d5454b99f20a8c53788592ba6503a1d1c0132c361104083859b244e152c1d193f6915b1aa448088af03aa1aac35282c12db20f6c1e68b73079a0f6cb6c845708360b1400c86670cda2f8c456842b145e1bbc12d8336915b0f6c45691b297c735746448ccd244e0d742b6853f1a5d22b61e683db238e351453780c7251222b43508bc69743082c6dc490183aa1a943558d8b115e1aa416083f128b607fc3378457083628bc301842b0c360d84ac682c50d2646cc8e38d451202180445680c714df2ce41b58b2892033a145d08a4318f522be0ea86a908ae22bc28382c50cde12141db80c10d561a9416096d9079a549c5b98be3083611044808f492366186c2cd95d90ea229bc63491c72c522f9a634c8ad255215845974a6f94de29d453e8a5b04fa30aa5d0cefd213244e47f5817b281922be35481d508ae141c33780c108361aac35282c505820fc4a2d81ff0402549c23f884708824a3c30d91b306c2471c6a288ad17d60dac5db48ad895a4dbc4008169115a23945d093230fe62e7a300cb2f07962fb2280c5010c0204247738e211d8118067418f67006a22bc7a345019dde04247b841d58cde180435286ab1b2a1aa495a869303aa268c22b86670a0231a42c291731a7e44545174c698cda199c95a86931346115c162801907be36f4634801d03524bf48b99115088131a61ef8cf1256a31a25a2cb45170d31a6162801908ae199c3368dbd0d26268c8b9804f1c4e44545178cb71a7e31a423d8207108e4304b2e8d8922fa382444a860b107e405c4428fa8a22b0b14349860308563824860cb8714da423e2568b829c1336245228d829b7b10bc65b8cb48a030fa416086a5255a0acc9198501189d365630083db1b2a493c016860103aa1aac35482c50d260b04b6c83cd23b64a1c5b992931b7a29d40638f471ee222be30588ae9b7b09f45cc86a1173d365635481d50c020bb4355869305825b641e6934116e636246ca8d828c03075435484570c0219bc35586a519e24ad434989a30d561a94160945b0d2649ec4f4917704b628bc16286930c06166c6de90c122e64a1c4578299021229b24f4cb7b24be2ec2300c66f0d4a1aac35481d50582516c1f881fd0c02362c927801526c600b434989e9145e180c9419287115e0a645b94d8b84b6123c19a49e98d26091c4f483ad145e0b243019283250e22bc14c8b8b170e2b545918b8d243a2df2457cf71148a3d9a300c6010d2649ec9a08b7301863d446c4860b1b151806349927b1346115c16289e9145e10ac30d91eb24c2121c26684590c024a344574cd5948e1e042cd8e08899b44548968eed2502423a0eac6a90582115c35586a5231a12141f48cd503aa0f3c1ee96d9099a2f8e2158cb3145d133635286ab19e21aa422b85bf05820b142c5820b17c6140422085991966139c9139025099a593a66ac2c5090a490c9ca84572a4e19bc23f911f19e20f7c977850719664fdc51784d30192) (ReplayFast.packedGroup 6 0xc5a4fcc5f913f1431628e8548951b2a347bf50698622480253ccbf90aba2ffa0f1ca791715067e92281e3033e12526cdcb8d1646366c5c5505b8532512a77ed3410f1218a2726c42d19bd36a647e85b2964342ec14b8f74951f4bbc3b093a309292a36862829720b52a26b0e8a68949332dc59045498a2a1522420c2dd19120d844e29222885b10b48be45498a9217f44208a691b52006454487cd027a1e243c98ddb137a490c163922914912a2642085490bfa19cc32c92432452121a2ddca8f151216ec54648418b0612046d485492a2a5afc9278dad002621026e0cc152d3d36a62a485fd0032493c1639229002e4f3cb6a84a51e8211ec2d0906927ed31e663c8d0a94f32df45c38ad514071f0c4a845498822280c2a482c71c9a1072524c4871aa6177c00a80251bfa1f949018a7894070b1c52485491c9a280c6d44a798c3e115a501c2ed236647b49008a792bb2280c6e083bf018e3bf4242960f1a921e2409e8ddb179a15745e54efd9f02404c79f4da99b520b1a726d6d5094a4bec23d8f489b532e2c5c48ad5170e29b46d496d3279e5b54471841b1c9a2e126e0cb3523fa2cda501cd170c024a349cc89511406091c5df4da997122b545c391fb170535268ac901320dd29be6a48dc11b51245e5378ac8827304e448b4de38a0e378a534c5a32c052536534894d096229a477e894ca3b7337c2204ead9d5a3aca6dfd1e323b255725a5c6690bc1292652496008a9314542a44acb87920f145c645499596152458b92252a4e11fc24184850a0e4fdc83496bf1b5a3364974844095971524524c5070446120c24281e127ee06745a590690b411526b008a490a0e476c9fb84bb0822121c32c92b50a922ebc5658a99058e0fbc1f6846901fa1a3c0644549870e2054a8e91e10696150c2a483ed1b7d0eee1dd8b7ea3b71044b0092b508f6160c8ed89e92435476e8a582c7094a1072524ca4923b62c5c95a831308fe120c24292210a0e4fdc83485a109a64bbc62851db9492121428391db27ed29268f59221256a00642089233247e121c92086710b4604f43c487cd24a2177c09282c704020af4524874104da26f2920cb7b176229c45d68bab26422c9a91fd2b5062548ce0f291eb890211ec91092b50b06161418991eb24370b1c2528a99240344cc8099054a3d70c4c4f450c193ee078a82eca9924ad366e36c8d9a9c87196451342e585ce41741724a499532251c5244b4b84464302565c6b516962d3c99d8aca8d6b1ad472151dba912088c2d090c183c206740d184d2a0d3168c86087cd20d1471e32d82b2a3672bac5f58c0323f62ffa8c2c789092946065ff8bbd06d62b9a8bdc65b2c124d020adc15b02493d565938b7b077e2e8a6a2c65b2682209c91d9608982b086c932413585ce0b9409a9246928f30546a289469bff3d9c8098f389b7f4c4408342bb8576209a6a4cdbf1b51351614d82951ea9305679f902705324152524caef182a304c6a28c0e947745ec8c08d4903c51ede39587b686270c4c183d1b3060e28ec7cc4307860e0c147d34313949237fc82883131f2d207e3d3881e99db00ec676431186224614183830b20a90c468c28311209146fe65b83b2a3670c24181830b1fd9344e689915aa35739ac1714f7babb24992742c6cf062a3a1277dcf7b02123bea8c6d20125160af240cc42b0d161282367c8191efd04e6367813923193b067608c4a92a7254c80751a18a0230b236ac0670da9426625292052131463607b8537108d459e3828155252e13d289dc1c52be143368668037007a3cfa866cfa100723cba35ad13b0d6924de8b3906f219a45bc49b9004a0d332cc2694da5802e540241ccda5107241a42f29066a26f44dc8099056a2ff3ed454c517d81ee129a124cf8920de09248664cdf805603dc66f46c98c361b2205ac0f7016a128a662d4e11989458608481e8a297138c280485ba42e216c90d514184b64eec423513b838e072479744938f021e1c2494fa39f460c3c17b8fc496a32d3c52f84b116a127ee4fd8a4ca27310ac22b511f980e2ffc2b08b389bc7378c9778f48a22b27dc948469d8f821a72875c7c30e5943066ed856f02793cd679a84568f63173ca8e87b0a133128c25080fb2cc937ee3f1834f1bf5423e27b928aa0b352f4a6d4ff1840e08040ee43a986960d341d4964b020d36266c4914a85f30be47d04c71990a32042558c7096cb141c9454b1b94ee2f742588bda961b2d942734ae3833211a42a38ae3244d1f2e3e58b0d095e2c6a7f7c5431e913ed656086d9156538b65d08362995f345c3df87c5195d2836716812481ef03dc5064fada86616ca2d1c7a90b453d3673584da9e93549419c413d8f4e04f277ec4ab14c93bbe21a8716972f19e433b8b969d832a5c2588c489d0b362c7594e838be241d26cdc3c91b3538b610686908e631f04abf87309c43462413b8ccc9c130fd41fd91569bf309fc9344dbd937a1e4a6dcd05321ca0bfc89d4dab8d9a2c821d4c107075240920aec15d06c5369641c85ed0bd245826cdd05b284244ea6cace2d23f1362e79d810920a936268a090eb2272533c82c4d5da0ae528489b4d4584364e62697c1a30aa11276243849d1aa533e613a8cd31b6e083209bc1372d0d20be1f2882e992f0b94b06859498f7583458e4c6993ae3d12630cff31f5a3ed47f88d611fdd)) (q (ReplayFast.packedGroup 6 0x18de82690df225a47147ec42f99f4640dc17c90548c434514802830f20dd06a60d489d48c03415c8748fe9238a453229fcbd90aba2cb223ac55f0ac22fd2219cf7b2bb22b9a1fdc21314a90bee5658b228463186c22041e3968630dc1e18c1c830b179c203416d85f636e20adc5770cc1034e5388ba7095a2eaa053c51b02b6063c05380d3058e0064634415b81a6029c91380d302b61e1c3c080a70032115c163859b08ae1e1c3c085f90dd6141c7348c3d18da380c64a415b814e034c67a83ef18f1034e05383e72189029e35280a70bf2006435586a901a633c43328cd51e8a1dcc22b40d3814e1bf4069844b0d56029c28a848f145e034c1ba807706560c8419682ed0d521b4c1b2818f09c613646fe82c126c6509c31087030f5a056c23f9225036205b48098c6121e200f40a68d51101617a4003915522b6454468f909e82db37dc0b68fa11f3e3e4c7c88d611f3905b657f812b025240e20add363075e141cb00815b11e22dcc537911f15a257645dc95bf2b821eec600415b875e24045b9894714de056c88f8c0115ce2fbc3dd95d92385055609780e681a7029c355848f0d52115c51786030c6e10cc2cd87510cce1aa422b841b0a2a029c26c84e30a3a141c1958321065a0bb4369869306ca00641f682c106ea055423f939501a6037488a40d38182115c20d8b1702da02c42c580df032600b40c281e301a644dc6c48a4520a63bcc8729135226242ec11996a70bd20fec35e93ec81a74a3430084ad15060f2c06941e3a402352411891ed10061804691911e830b14fc5c641558032013cb0084871bda11d41d681e316e62404537815b223e300457386c917dd029e337851502aa029c0c78185070e0f9c35286ab091a5bbc22595150032199c3368c89199a188465b8a2f092e34fc40a858518a10ef660b8c13167a1a846054155814e063c0c28387058237f49b183e70d4a1aac1f6844b2a2a01dc987835106922d8c2e7820d1f1e20543a88baf077a37ec32f81930a0e121c2ac92f30cfa251c3e1815515fa2c0c60a8e0a8f872d245a784ad14bd055664582130f862a7461c8c5d18aa055420047c38f86382c5508b7518a519f660b8a85181e304c3dd8b74877b173c2e18ae3263d0616053818f05820dd46fe936307ce1a94355848d2a2a5bbc1b28b1d06720c7451786a5091a1aaca8a833909b60b04a138dfd26c6112c03b85cd0e2e188438187ad26220eccb68922d032648946a9855925e60ce41648c8b030a2b945648aed0eae19f20c2cbb92bb2061440b881b10de238c1a18b29177a2f041de8bba814f147435480a68f630dd45b540a787ce029a29fcad50f622e2a053c457014e1f5429f82c1240a1a9411183870032199c3368585191207849978363034253ea3d8cb850d931eec8b3453f87ce1b242738507014e24cc95a838708ae0064333866d191244fc29f847f125e20541b1820505822074628453f8032115c333866d227e0e1c64485070d4a166469f853f0f6228ba364c3e708ae11ec2838e030ada145400c80a7070e199c3368c89256a1214027855906ca0b042cc87510d9227ec1d388151292366a4fdc9fb1b36251c4a489db1d0a486a4edcacb078e2cea4a4cbab17622c9c7bd8e0a8d931dbc9a086cd1c59056e2568b2f178e1a845f640a787ce056c053837512921f54364866d0cce121c22b850727ee3fbc2cd89e29293029c19c46c988fe378a0adc0a706ea1f541b283e70d4a115c2ac84850a2a161428383390d922524164841b04b6056c51781e30c6e50ac2568b2f15c22edc5f5921d17d925262cc87511496296a053c66d08ae0dd400c924f24860c7ca8d8013002e276c1f689490b0a029a4a4c7d508ae141c69f93f72352039629f84d2814f0b043ea847b0ab200549b1801308ae141c28a856d18e60394517844105c2122466d80e112022dcc0538b3b15922cd459595d9105d029e0538bd117962f245d98daf179920be3ac8e6e814f0f841df80c71e561b3c7ba8f5d014e3dda072c45718e6005c009816d0c6e166cb0d8751020e064c33e80d316762b245948b2f16622cd43df83e301ca48aa33eccbb149619f44178ae718022e645dc8400905f031c7058aed17da2e7c5dc84ad105d19f656a8b8d16f22e0c5c38b7d17161efc071867d1291292e65d8a8314fa382c53640d394c229745358a4b14ce29940a987c30e0e30540694e0b87964aa24edc9db09ee382a401cae717de2e645ff95d9282a200c9a641e3928e078a5a5c59b169548ce3348e689b37366c5bd52279cbe36b21dcc3c507722caa634c3ef18f217e41c38cf50cd231a263cc3750dfa17e4b5f85a118f144e62bb8a0c991716342c88593191518de31b91388987006c4f984c2827727dc09d4e0584ea5a049138e0499db33b4aae4a33857a28cc3f2442b8856151a911c457240a049a90dcfeb1f323ecc74d8f2b0bd245828fecfe920ae0bf487451fb90f20dc28bec51b218941e63de917c9c1b0db483c48819c1a220207dc0fb270147ae06b93cca3670f3c9224eef8d163bba657c59d195d0aee32e82ba8cbf02ec32f4c6d847e31b2511c019058a288a4e3c019058a271a14ec3b705390d4e1bc8352963f08f458f485786d6215a29cc0190a7130662c98c18836b0fd40da440187ca100269fc7d51a7d2d061208b40a2fb12bc9b5431787ee) (q (ReplayFast.packedGroup 6 0x3d8c5438299249e429c5e0c01514cd2a1e95a832921da3f2c5e0910324863d8c0e18a87058a2a0c5308b22950f490c7b18bcb2452029c5434bcb97723b8c5e4c10921f52f0695a832921da2ee477192431ec648a487a85e7249e005453390a7053202843dc90fa94cf299c9b14bbb8bee184c22494fe9773063c5dd8bb901312eee5dc8451014d2ee608082c5089a440ca8a811b07ce40fc7b182bf21da17a414d8039102a167c41e87fd1126557487a85fb026e51fc8534a5780d2142428f8a5701252dd602195931602046422f487b996a21ea110c221011a02247084b6f89f6335a51dc19914752db614a8b8096d717b41859459049d18fe3e7863f0e192d7e40c8a2e96a71c645174b4987da041a5a1c3cd035d2cf614b90b696533514581c08f22f50ea61d4923a8f931f242f987810cca1a8c523921e91ab079ca0293b28e1f0adcb0d45a98d0a580a2c3c41f0e1d01ee3df821b0b52238c464941512364cec382933511aa161c9fa93e300f61794a53812b2c692bf620880a6882711a4243939b1032104c3b24ae584560482505ca0b17dd25461628319010e07ac4a8431986321f14ae8431997fa1f045ff418184360c640c04acb80ae559a0e0ccd10c36185cb5f852f03812a162228b4c94e708ac904444d858a29cc2268e8294e7021c229811b058a29cc22a86492b3a1ce4542965b09e214bc3b08d52950b0b1422a8e3e950711145134a79858a408cb378dac94e711545394a759c7a361a539c1172cb6129a402d01720a2411482193970bd655b20b9c1731fb911d64028b3518022fbc2628474900b20142b0855d17e613145fd480596622cec2628b32821b20140864a01807245e2299c03323b9119e3288533140246642334301860255ca535c2b11bde4752533c2c1249e005495a832d0bfa12543148a658b061e22530c58903c9297e6118a870962308252ec017003e025252acff70671018e03180fe86a30d4413a4a4b94062ed2520d41f1d5a0a6c6e1495196fa2e2c56a8951170d2866040924b29b1276e7958a411e75205e41c89db1432404c80c80571d651d9e8d5923b03421d9c40b83b29433276ca4d90131d65276e4ed9052941b02cc561494992922f9a4fdcfa11ff6401cb3e8ea293db036c0ee49dfad7e18a43004949886225224edd0952caa3bca0eec221260a07724eacb6f0879274e3c587850cd232d24e4c1af0421262e30d8ce292a7385426e8e15041d023e1a5808f020d25260b29620927b139c27b892e9273096c53a8124920f2894220467d8cfa2e9243dc59b087d21be53c8b38903b45b478a91632cfa41ba40bd53b16da175491d47738f021e1c8d443bb9eaa0ee41dd8b228df341548a38ef72cfa44f232fd133228e3bdc84b8cc1220d18060cc91be8a07085c2bd44b389562eda1d2c57706df1e2c3c28c4d05722832113c199137a391a0e0cddb1aa5023e05c83a529ee4092045c81f0a05021e0458117010e023c0c689b113a5022e04380db06dd021e045811b1312022c08d8086831346e432f40878ee6066404589ed0702022c12987730332022c4f6818b010e022c28f85190a3a142c3b9822702de0b1408a8a3907de2e940c98649038218040c48e6b0e662c342ac867d01822f6c596960f195e12ca300c81509c6180433ecb81078a2cb2300c8150c9206643008bdb17ba372c29f8669095639a437c86eb0ec22f542cd854683830d94280914b0da606243108bdb17be2cb45eb926f038219f23e1d46f298d1dce045811b07ce147404589b113d903c610b907e811703c4045820b022e49da09bd17b0c51022e1629677011604dc0cc80f1010e493c3b9833b0dfa1e8eb5f86ee8ee759dc045924f0a3a04dc28f80f1044e0b149288cf506262e920edc77303b62d7c1e08b528ee729cc61247039a060cd2372c9070f4504de1b78137022e06321b7c0f1139106a6186948c826f14649829515260a03c409b82050a16023c16291ad2d7e518c15f85a11296147c32482ed010e05bc37788391be20cf46b182c502022044866925706de21ec43c88931076103c1279060826f4c140438137058a252c0d4413787a21e443c78487026e139a078c18f01e106a60d483de8d93276c4f44637a60e0af48e5961e81e30e0407842a98bd654f2078d2b5070203c20c4c207031103c607884d909c6482c0438227058a048410380ed133a06463d687a51ced06267358e0e81e314740c585190a16089cb3b80f107ce0dec1f786c8810f062406d82270e0606240c8808f0116021c27089b1143106460c884e12a5506263b9811b0ee6105c0c4808b232106f693881bd06bd09262aa898b2d6906263b981890a16138428c8417058a023c04580870e0613941138117020e0aa4176833b12720cdc6e289df1cd600ac37280bb14ae30c431b8e25058a0404408877d049118de19b833b1be23d343c585a08553023c22987c308ee2e9408b8189044e041c0478087062637cc0b782c5020220443d987af2cc60aa498a96190c6e200e29f8bda8f87023c23b8a568ee7120c11387032c82064231bc953127a18da372c0b90dc91c0e1c092350a3a0e040c7818b0a32142c272822706f60afc1f383ef09061b261628101241204849828ba501da331428088151022325c3d79617076519f67f2914720aa47148734661abf62e3232fc2e10bc1) (ReplayFast.packedGroup 6 0xb140cc922107e21e943d48471179e2e4c5d98bcd02c6086c83f84ab17422f1a238c36524420664162886b048e0ecc5c88bbf177a37b410d907f105212ca1fec1f706da06ac08d8ba30d8e07dc1628e45010e047c1b2836d03560f0c6a78e67164e448c28a8baa878759bc8979250835707dc1b6836503560f0cb379489164d0f0e0d581f706da021c08d82bf023e022404682c508e21d643dd85550786399c7228b8f0cf24be446280030fc10f0e3dd8759057e0b141fe897f166e2c8c59283c30cf223142c687e18e4a1de21fec11b023e022404683fc8aab0edc4ac83c10fc22c8a238c0871a9e2cec1fec3d91c210f0e15f83650236047c044808d058a0f0c49992210ab20f6459b892516490f0e59a8bfd17320f648608559124906ae1b283fd2cde06ac1df83c3171906ae16281f706ca0ff4b3785150632046c15f811f022e0224046850707120dac1b289a5139e30145e18c0117e62e7c0b187050cf200ac9f88bfb03562474238856d1abe15524d2c3e10eb2269c5c48b79170a2e1c33c89a4934f1d640ca89a717fa2e6c12f91e5267d269e8918b9917de19e42c887050ef10ff61c48515010e07dc08f836d058a39144d3816b1cce0d940448bab2246353c92884110b0633cc626878f2cc6139c8f0835c83ef021c15f8365023e0b145e581b107fa0e240fb91f51cce2ebc0a28b9d04fa2f5c6a7925126821e3c7c9830b1f792f5e3b883df17cd07de1fe8bcb03620afc1b282c52cde300c5ce8b8b180e19e43de81f725e6447a1fec2c518062f2c0438365023e045c044808d17ae2ebc4e58bd110d6041c0a88c0b07fa353a605c145042601dc0bf881b11c61fcc5f6c51517fd2f9e67a830697af2f2c10981b1057e0d9408f811701120234b3789cb17a22e7443583cd0cf248841f88bff223e1e943d492c9076212ac7358e4d17d52e866eb8ba082c7009416d8163273e27343d38d94974300ac66f846d1742358a5e5c11b17962f443638b3897970afc1b282c518062e745c58b392912301c3de89250ab224cc5ff855b0aea2fe2492c67903ed1de63ac87c1284a23fc49286990e561de25dcc21b0af52d5e3d78d9e96334c3c92896be95cb0b1457e4a8d98d602da1a8c7ad0f4e08341a84a87a4720b1a542c5611c1524668e8830d1b522242416d229024d209e18f834916ad1aee2838e0284071134864811b1ea600e427290cb0d760f9c10146bba17a046c7a9829b0d6f11445c04203a15e182c18582028d2b08f430a869505720f5234ac61524920df422e440d8bda00cca4e431b8bf25ad4b01873719e90b4600182d305a216dc35b86bb07c20654316882d0d2e1a520dec1bd058d05b62f4807706362a343678f7f026e59545e485fb02d90c6e2f48077012e0b1c080965505e206f41f3965c837b196c4138ae4812f3f2c04b903f21f62c6488181bd2106103477180570bd2522c8718a8700ae17a4a45860b2d4e082418d8835106e463c47a93bd0c5a575c38386971231103604b903f081a010401c90f509063d8a049c069088e024a206c40d1ec6025c81f8b19220617a45dc848321ea4db4542440d9772438c04b903f081a2c648818097207e17a4474883d1126557487a84e109ae440423b90fd21f2158c7e54bc982125c1258cc6a9163243d47e58097207e2d3487183370612113c5d24b4d8e9a517258cc097207e3f2c01e85ef081e225441f8d8f21c6404c543c3e710292a1604b903f21c6261c7e54a1180b25bfa279c06708b50f5635485f1150a11720dec3d5220618540de82b908ba13c4354867a87ab06f415890a7012e40fc1ea8ee31422438c27982971ec612147e5833702f60c2456c808721f60b044998e5c942306f415890a7012e40fc279829507ce43b2279c097207e0f5477181bd0562429c152955b106a212449190f909e611fc7b144f3812e40fc1ea8ee30bd206f415890a7052e280441e87fd16310f5604b903f1772438c1ea840d86123f2a1eacbb9012e0cdc0de82b1214e025c81f83d5056e2dec14a829721da3d8c5b1811b2b2606321ead0e3012e40fc0218f631f960cdc14b91e6813f027c48496dc813f232c0fd809f09e50e7e2f4840d2ab506f60de823d073e3b8c98794270b8617341bd8d42837b2d341ea839f1dc6509c0de86e11cce2ee4871439f87aa440c04b903f240a43dc0de955b2b8620dc0808a10837b06f47b18097207e0a6c14b8a8721da429c1cf83a107d20fac6ee4b4d812e0ce41f38336942323d45084b19812e40fc01c8bc928fd2a1e04b903f052e4d048534a1187aa440c04b903f0bd2481487b8b19058d06f60de8097102a40fc809848321e906f61f390e307aa440c04b903f037a3b8c2f4920521ee0164a458fca837b4c3c5b1942707ce170c0afc15f03790f5630a82750d52117433d898e86f30de44154287847a0b1c15c8b4c812f01fc95a4095812a021c04b407f80fe490c7b1407f85da0f548538287053243b48dd95151dc62a1c871817b245243d487d8109142201fa326c1c502910a1e5e583d5214e17f454390e32a2a493c7718fcb066a00b40bd8287010e2b52143c0a107b619cc32682c7054a0a1c87d884d021252925e5c2c52a2a3b8c5e48a6c87ab196c2fe8a872a2a2f2c8768d39249e37bc9148015024e12541ea862897972a1c1db8334950f4ad419490ed2486)))) (q (q (ReplayFast.packedGroup 6 0x4802155c507058a046c00896bf0b420f9c0cc8451090e30f415f8ded0112047c08b808d0779080e04382c51cd60aac57c969110d616848c140bf80220f9c1f782c5017e080c2d0875d2d1d080e00883e7022e047c04480bf011a080c16684510332160c28383bd85b2139a166c0bf0406046c00883e7044254540cc83ef023e045c044808d059a14541d48815077a21ac1d643a9833239ac17482a710d64d2216cc133124d0b3605f808700220f9ca8a8199023e045c044808d06ea0ce4735918310d6367205fc2c5023600441f38451033202fc3d186fd017f0b140448011010e0afc08d83ef019e0f9c2288199023e045c046831b0f021e3405f802b0266154c16c8d53035717e400883e70332045c0d582cc85b31afc3738da1070d0b36228811b090d02fe162811b00220c6c3c68451017e02ec24340bf858a046c00883e704422c8c18d878d0d6a24cc08b8203017e11b40f5428d83320c847358de707420c6a101c011057e0f9c08f8117058a0a342fc81370d8a080a146c087023e004408d82bf26c602dc1f382211646114408b8089011a0b341a5850705190b36043811f02360afc9b180b702a2196c9a08ded04f654541f38339193a559440a8aef181230443d78213090e264c0cb8c0f28e22182155ce6b09b621ac57c42a784b60ea2146c1991ab62a3443587b51c710a06043880708ee588a101c629026e0c8459440cf936e4c3c73b820c802311440088163089a033c225911a83070a6c17b94a0828300e414b947e819f0044a8a8163019e112c82240cf80220a340b180cf08964362067c0cf00225454146816303064fa4809888d05ee0bfc47a877b0e3e0504225911c8307112c886414185da0b1467a878f21a9033e00882ab02c6112c844401182c60aac0089515202e1134848811b1e8e0404067965120f9033e08d8163055600447a39515202e0a34840908d0836047c08b8089011a0b1410196232116122c5c1829b210a484c84982ff202611c2008c11b02c60a34a8a80111e723d6c06782fd1e51033e00881632a2a046c2288dfe8023106ca8a828d02c6047c08b8089011a113403b80cf21c240b4008810104065944851401180724374030823507ee106c043810121b6588c0518b131a3e122c34b88a111362b843ff883f002222d445380cb11d2050425a84610aba060a067c41b2a2a0a341558163023e045c044808d089a033c101841108360b1414082a724ae45d490990c2854f00e4030823507ee0a9c9f49117221e028c68f88a10fd220fc1668010854f00e44458895000e20fc68f912111d20bf47e94281a092410c01d82a68407196c11f80bd1bda177c01593cf08f604cca7940cf8406040422681632a2a12cc6b080cf209e44840f484771a75033e0678203020211340b182ab2a2a12cc6b080a10c1a08d41fb841b058a59448238659198641442f286b308ee1c9416c803b2aba201444582810b8112ce89396512091080e10181632a2a046c22890211b063244809420382c65454810844d216e17a48588a01106a508400390ab1a3e11dc10140cfaa2a058c22681010966408485b90a90536033c0e18fb0896754540b1844d020212cc8849651208112ce1c584b2851316c414444b385320a3408f8a17075e2dfa16cce330e490a36225828c854f413c8229017208e179c3ca428d854e058c043808d0482022408b811f1cd600ac05e96230966046c22884870cb6545416285850a0e160c2718a8d0aaa1de472a82d9057e0a323bcc2ed1c560c4a2aacdf324ad12ce04682410112021c08b811f1cd600ac05e811b08a2121c05b865b058a4b6c2d5856b0a1a19cc546835712720ad4b0e42a78556058c044808d08a21134043811b059254541538241023e045c735802b09660904735802b089a021c08087250aaa0cf43bc84e915f221ac05d91ab1ada3df23bcc7250ef2413c82290170bce36fa3bccd3b27d207a496b4725a22e410cb2890aa8aab15548279045202e179c51b94bd2ab9155669d93e903d2222c83e9637215912ce79c8f691e9e3d1c7b38d6127d23dac44580bb000e463c8f18a3709d20cf457c447188a2421a153d049211a44647b69127216217a401c806101420a5c8bc884b106a20dc1538007231e23d48f18a370ef6529c9d288750d390f0e19191f485570aac162811f057e2c621d0c86b248d0aae11e8117058a0afc98785c30b9e10ac155439184f2173c8c142ab8c3a17341b796be83ef1c4442883a10732263a0d5cf410a8d058e28d808702360afc1b2811f022e022404682c502c606acb37948924a2399c0b583b707a20cf44aa8ad715d22b645648add032a09f40fb885d05564d5c12e8ae11e462e820fbc85310fe0e44178829e8357058c04382bf023e022404682c515ae2bac5748ad515da0f0c0d58add25f2000c0fb41ab810e2bb457582bf15ae0b145748ad50f8206ac56c86d9076e0f3c56483fd0a2a2b9a1fec2170ac234321e1c087058a2ba456b867915aa25741b2922107e22b9c3d287a90b1a07dc56e886b076609ec6f6882915c24d5c25591ff11fe52da0fbc7c10cf20f043ac87790e4a23120d5c3d9079a2b2456e827d124a30ac2ac893315cd058e1b2811f0112023416281f706da0dac0d583c307fa058c1ec83cd16562f3c5bf8bd3224614545e6416382360afc1b2811f022e) (q (ReplayFast.packedGroup 6 0x40020ded01124523e9c0de955b107a1ff404084831e6611643ca9008837b40449148fa70102120c799807709d60a5c7de82b103791c96051802f0212008cacf439f8bd202043f48ffd073e0a6c0b94533a936002c4dd44eb8d5240442758eab0a663ccc34992431f4e00cc04087250eba120c22b475d8d5240442758eab24863e9c89f80808e4b120c7fc8a450c1211fc5028ffc8a6714cc7d386a920221a4c3ae8faf0c16290c392475d89d63aac80481090d5240442998fa7058a1a4c53591d714da48a495a8fbd1ff2115c17682990bce5574521949b23123fb444585b7001a0cf4a6191ba8a671aa480884eb1d561a4c0409009021235cc3d18ffc89d70b143ae80691ffa13ac299475d80121d747fe87e10a651d76162875d1ff213ae27590088ebb1a4ca8a8fa702da40446bb88051f5d14cea8a8fa71ff205b480885e90d261d74a53439f80b200cc2999179239a34141cf8219106a1f04a49970e8c5f54547d393e9112a1ffc317810102363ccc0a08fbd0d96400415f8dec8c5f18bc3658779200118bea8a8fa727d2222c44b8007008611fc800862f2d723ff2403c4831ff211fc80092431f4e4fa4b82888b1f5e54845028fbd1ffa02b4011480580e6545400480951f4e010c79987e9a0121e8e3d887a320211f8602380948f631aa433d920304ee13c23d1c7a3052e07d47de47a38bd2280441e87fd112655747fc84770f2b40043ca80cd02123aaa365c4590f2a3ebc22c8f332a2a3e9c0048b81052e3ef432d82b30f4602540348a350d963ff23d1d5151f4e3ccc0b6901100122e0414d8fed052e3ef422c8013002a011c0628ff9090e2f546bb879109161a4cb5f843d1ff91e5680080092a2a3e9c0339099012a281400a80431ffa5394799848b1f7a0a5c60f4779aa2a3e9c2758ff920265084a8a8fa708fe3ccc14b829b1f7a3fb42ef8399012e0bc40b9462f8916347ca3b8faf1f7a2c04a7244eb801212f4275857f89063cca275c16d20223ff4a8a8fa70bd200e4240900f08ee4004051848b0132063c26b900d0a56118445588a9114a20fc45f889929c6093c2758afb052e0c4c04b8faf25623ef2004c00908a23fe2004c01102da4044a8a8fa70bd210140538fdd089640247fe8609001218bca53871f0d26431416383e9279e1074a1085231266404c2de836d0afe3ccc8f48a4c8013112c7fe900902da4044a8a8fa70bd223cc47c8007112655740048f3308fe40023aec8f911264fa2392d2291ff11c4e8dd8fec82db05b4aa88fa682db05b422685f10d523994163416d88a63fe42f78041201253e47fe816d2002122c207888b000e225c68f94771f5e34847de416d88a63fe4a7c8ffd008217bc2078895107e222c8c7844d08fe1964799816d1f5e4e5c12682a51bda3ef2143c6a9089a029cad8416d8d5217c430a82872405020601990091f5e182c2f4824300ae1c4c7998109147e5944a6080810d263ef414d87ed0cb63fb48c78267054a57bc0b647139f5e402438984831ff11c4e30580570e262f241338f33054a50846608173272a0a547de47138bd2211444989288dd70bc404b46a3821235ba31bce1d20ed16e66f9899889a31c4c26845b18af2149a2a9d52f0166121a29dc7570ab64aa227ac2070402077a26fc1e51645008e44b800700b2122c011842280db4c1c8e5806d0c6d133e82090132209022e0b2808a899719b47008a2e896b2dc464f44b38faa0b046ca416782ce0d6a251c5c323f1124e5768bc306d6301a238d45b20521ea43f282c687ef1ea4044419b833614ea1decc5b058a2a721dcc129038e16e21d4c5f90f92124a1d0c7a90f661a8c69442bb89420aec25143638e921ce469442ab856a5a5a110c205189d080e1018eb1209e410c26f9016840734eca108ee71c96421a0d5c7cd0111058e22b82bf2409033e04780110a0e02343c587850822115c2cd822b19c5023e20885830f12023400884570836141c23f86710cd2146c047878b0f0a0edc0608583010e058c2cd80ce82c70b0c4cf89af1372272c4ae827d2c925052067c11d022a036c06c80d50bc2132c9fb84cf1391023e3e68583023a04542d187930ec2141c155408d8f9a02342c18411011e033c283851b02c61e143b091f11e92021c1c3808882c70b146fc40cf8022160c20885f1058a112428d8df92af21d846738d530456227a05fc5eb0dc5023e162808f0ba6146c934408f8cd217c400889e519120d8c28d84110b060b146fc87610a0e5492046c931058a146c6fc408984560fc2008c08700220f9c08d82030442023c28a80bf2a2a11441f782bf02c6047c08b8089011a0b14283851b070e2c0c1d480cf0dd639440d584d9051a06643c0855314de030c36983a1128e0cf41628cf31322054418c8e55077221bc5058be30e0a4f4c48f88cb09ea28dc422889308122c8470d43a9810e047c0088117011e080c1f3851b070e141c0cc83ef058a19c4679858314d2376c155c0c927ed080e04780112a2a0f9c0cc83ef023e045c044808d06ea1bf428382030671023ea8a801107ce06641f7811f022e022404682c50b425afc283808f06ea0e0c10187b10ce617e419c408f810e004416285a12a2a0fbc1f3811f022e0224046831b0a360aac1c38815011e0ea2155c011058a0aac2c2847b0a2a545422883e70896588c166ce5513d2) (ReplayFast.packedGroup 6 0xdd45c482ed06ca04041088b7917062e2c5cb8b7d07ca03ac2c987c10d3a054c3838b81055e192c481890911fe1cc4286860b119221c445891ff0c4e2e14aa2935b26ae1c24328838f1065229e4508b8716f624cc27188a587ce1402450c2bf0b3a218244fcb970a69221e4438af090bf2f845e28bd510be2cb2443caf5160e2c2c566885f16092206a5b87bd243109d613a82832d7d21fe14c8b2290eb2f5456f8bb917b5218e8d38b9490c30b140808211170e2de47188b8890bb17ec23b84d713f914fe29f894682630b141719619192e04c4a70475b921e4bfc3e3472580b21c9232ec3251bcd177619e91fa885b021c6c241378f1e04da0cdc75b033508861038220855719741554021804210b2262c5dd0989024e023809290a301ac46942df880a29d20d2c1a505bd0fee10b83fa9097004444f4845889a0262420c44d2381006e162801a900f170c57140af847a02ba377c4e50ddd0d4e1978352900b090442047e985da2c3209cc2410271067e111819e8e2b1c548a040b5808602d22b8c23d1c4110b6009842c89a315cc54744c58b9e1342254c5f91e89084656a808714d9069e0d1857114464ce499b8469273a220464287af1a5e069c63e87e90f7e26cc25d84c5100a2aac63a84a9043a106c108821f26f22c22108ca232662084406b943a8fd3068c2b887e918de4cdc23487af034e461c402c201266203da3f4c2d7022e0ef48c387af266d1d5e3ab8aa68fc3312462188cd095a42923d8c0b7051d0a261448c0c872b0e545d247a382ba0e1a3cac7c10f7a321a3bccb171aa51d7677d91448e4f2f04927401b857e006a389c4f124051b2eb7096928a8f13dc48340f197b62f745ca80f11659006e00d8ded272a18a42fd8547090d1b1e5c78b2715b22eb45d58679042614d22a3c6c70456151a363c65b0022221a34ac0cf0a4d006e00d85830f124d022a9c81f13e6149a2a3c65b0566591a00dc01b0022484c2fc80870cb608fc15986290de61e343c08787026e31b42cd85470aa60ad465a8d848aa70a3c9d184e50aa504de52386c5056a45ea00dc65b047e04dc68e87810f0e09fc00d845c826f0afc32d8695242617e431486f30f0e1e04043823f026e0a3c3628321004a39a4173859b27b235d46c24695a42617e4314878701111a46af192208cab18e4507439784fa0efc1cb462f89c224ca2e9c5fb08ee42e22e4c303202514fe1de80f3010e0044ace8ac30a7d15fe3de89248a7f0ef40438011058a2f6c5ee8b950f8a14fc2e48b2d0afe15b45ec45c98ab21b1c2c48bc5124a2f822bfcbdb15be086c2c18be10eae2a1229fc48714de0794234853e8a67222c0c244eb9e8640ac14c9694897b19543484465858a1f448118d0f0e9d117e59e904e88030f645a143bd80220e7e1629678869f0acca728da701720d3c5a442d19d123b3c14b8eb884c7098c83885e720c1098e2f485ef22b505ce3458173105220640cbc51f013105ce34584a1086a20640b98465094a05cc34588470416080410380e1094210d441488190b9a170c30f85d3241e117c25e86130086098c3498a5d0b9e19bc24393310ada156427185671072297430185cf05ce065c7e495071a99065e5d78b7b032e309c144ca97018e2d1a0cbc003032e30fc6228b471b5e311a0cbcc391882315c1de8b4f18aa31740cb81590801098e2e685c30b9105ce345882910324d7a0b6c5850a49058e2fc86728103179c2994009801202049218f3281030024a8a8eab02da3fe42759009021202048089197002a4ad40b181d51fda05cc7de8a6b26c63ebc15285ae83ab0f6c0dec3631a2105ce1db82991c320a9453c82c682c700240409011256a465c00a95151d564024084816d1ff200d41b2831f237a299c04b8fbd0716028414c82891375020600495151d564024084816d1ff200d4aa688950ffe058c7ee92b5249e46f400a8a670101058e0b68ff900125454755954d111a23d444a87f7111621942f3900902123304a4d808514223ebc005800d00aa014c0be8ffd14d61ee46ac9189256a3ef419e82ed05320b4438940818e4e3ef2004c16d1ff2402404080090c5d02060b68ff920123e9c2f78eab02e63f740b1808127d2404c44582ed06260bc444b8097037a3ccc0848bc903d23ebc7de82b112b506f6242900f08fe40040de83991f7a54b48068507125d06f6b7091e11f7a54b480640819f4e3f740b68ff920260c4c53b81d502da3fe49f488950fee222c44b918f202600642758081202217c45bb81131f5e015c04183671c7e1ce41318c4d054a11fc51e95fd20021224a3b8fbc810305b47fc93e9111a23d444a87f71116225c00385ef00820204a57952108fe3ff47de90012b4618ea0b1cfa71d5605cc7ee816d1ff217bc080816327d2404cb8280852936222c7d7836d001a016445c8ffd10c61ec4983900d202213a4a3a8df482c704047d38eab02da3fe40b1901108923ff402c8d1482c73aac7d3816d0c46058c04041739d5605b48048365037a40441cf80811e6654847de81730202058c403417382da0d940538b6d02e506f6275816d1ff240242f786951f5e015c5e48f332936121408080a712662c6a0b6c1bd089e40240de85f509d61b2c0de816d1d56016423b90010e4a15fa365d0751ff906f62bf81bd1d56402406084770d9640020dec1bd08ee))) (q (ReplayFast.packedGroup 6 0x54540d281710bfa490c9278013051a029c16383750e8231bc5968ff10b0205820d2d229065a0c7c194804d020a490ca8a8727249e0a34053802d05da0dd40d282c70e822e040da8ef725e631ba0dac1c307963a1c7408e910d6608520d2c32d063e0ca40268105248654543939229249e00b417686a905523a3c73e82350c1606940e18e871d0239fc748838b23a2499c18041a5a4d63bfc76c86b308f63bfc7798ec91afe3bd410a8653036905de77f8ef30f2e3b620b8cedd1e023c5c77b8ecf071623749088300820b490c194960102090586b5f8673058e371c4774105a4520ca4921872706960b840b882c5014e19bc0ed86670bfa013418f832d048608ec35286ab0922069418e8161097e207c65a84c5055e2e04596827502a2082c210875118be0f8415e8887020a05dc5528c1915250c76196922902e20d2c35586a509220b14053831d09cd06960b886a50696490c91486ab09220ca439382e1058a029c2e7924f002e005400985fd009a0c7c1968243087e10f426281af058a029c33781db0b9656941a88dcf07060e041f68b81165a09d40838c5f07c2038424f8105090e2abc5568a4f0ab21eec0d243519f8e12921a5c34b02e228bc1629229014e19bc1948727063e0d441c781db07060e041f683ad0552081c777839f08f6336a1c7d229248605c4162834b145e029c1948727063e0e3c21a838307020fb418e839fa686149a1c7ca2f047617f433f866f058a01dc98f84a7100e11ec2348201075e4d0c3be875d12010d460b886670cde34721a5c1710cce19bc68e922902e20b14053866f06962e0459683cb17c10d2e914924f002605c416280a7069610ec517861b09fa05c41629229014e19bc921924f0652013418f832d0486142c2828b81165a0fec160859907da586c3a8810703260d440638d0102090d465578a8515510d2e1a58171145e08ec2fe867f058a48a4053876b0e2e0e04ad7434b82e20aa61ba82a8863b0e0c1c085b0855f05c4a6a82a98582355210ac2a90bad05c60b8924300ee0a320b8c23b063e0ca492192290e4e17f418e804d065a090c0538b81014e09d41f08b2d077e065453b81058b9601dc06382150d9e3dd47ae82a31ef2052c42c810502e207ea13ac0a71789077602c8a18809b54549279243009a077414680a683bb0ca49219515055e077415781b1065203b4a8a9243249e0134393832d001209d474d8ea91cf23a7474b85e501420a646764275865203b4921924f009a1c9c18f82af03620d2cb0a827523ae3f147dc829928f90d2e7958fb31fbe3fac7f280a10bce04246ac42af863e0ca407695150bfa490c393832d001208ec1468375055e2e0418e834b15b63caa1a5cbc5077e2cb218ed2752d7e0622157d24f009a00b42fe823b0d260b043378d55055e3aa474a8e1f1d390abe5c082a703b6062430182af1e620a647dd42af95b6291479642a79e563fac7f286a31f550a361f6920900e909d67938f2507162f12076c6a917761d342fb86492af251740538ce701d907062ef8ded02bb327464640f180d2111c04a40ef80220252075cff112a501d61f783e7003603c40778075058a2e044a392f52cf101d616280752d7e03bc078801b07ce066415f9515256a0c7c2fe81dd0312057203ac0ef01e2006c1f382bf25b6298403a9305248e057203ac1172a2a0ef40758074834b084c9668e75125a09f46d98c3a81d703c400d83e707de0e0c1ba80eb25ba25444a3839f01df104407740eb87ce0fbc078848101de069497a80ea834b120400d8199057e08ac09081dd009e27440d2815d810e0b145ca8bdd1702217c96d887481df03b4078822b058a00444258457024203bc0e040eb877a03c400d83e7128e03aa076c0f107ce066415f822b058a11342228a27147a0f54090861101da14bc6ed8d53058a2d32078c3e703320fbc15f822b010e0b1408a9243090a035406c92dd04ea0a342228a27147a0f5472f813d054e18540ae881501e20e1c31c88cc851b0454115827507de121496e84832486046c1f38199057e0b14146967908ae0abc54482a7102a3952157ce63063606442fc8b4a851b045413a924300e909d6921811b022a0f9c15f82c502020bb41c1828d01e2481413a92030df10a361ba82ed07de121496e80d90906036c06a92430236045400d83e703320afc11582c502020a341908e6b19f229540158a83102e0abc5698d81079631c2157c19912910a361ba838307de121496e84832486046c1f382bf058a0ce463d81910bf2349461882af2cf103c603a83ef090a4b7406c848301b6035408d83e7057e08ac162838306ea31ec14681910bf2349461880f1055f04942668456851b0bb496e801b03320ce47358a55063a00ac6a489490ef909d616282bf07de0d4489c81910cf6481408d822b090a036c2418457051a0dd413a428d8202229440e89fb0423071c5a3407584220f9c00d8947071e0fbc15f8087058a121406d807525ba0d4489c86c70322229203ac21107ce006c4a3811b071e06641f782bf0456021c162848501b6036496e86c7114a0be41578e63032217e4146834d0696056c03a438f84220f9c1f782bf0456021c162838f0036251c24280db25ba1b1a1c7c1990a020be436282a70bf214da157ce6d0a01084615f88610a2a2e02075c8a1114e2e1c16282bf0706) (q (ReplayFast.packedGroup 6 0xc54183cfb1052e3ca216ecc2705ba0c1c39594eb2d390c1e839829729d6434216ed071052e53ac86742d382e6518c98f42bb85725a320e6d4dd0ae105465ed8caf17c22f745ef82d314ee2c6c10e82dd04460aec5e283cf039a5bf447188e5170221c448294b71b465b74431879f0f3a2e945ea85a7048e03f4369872b176a083c0a88343059202e20e6c3cf0ab2156c0e68bd908fe4bba15dc2dd17b60b4c53b821d16362f8415d80c112c21d645ef8bdd17b623844888b810782265449f81cd0db20f645d241cd8ab2156c0e68bd885bb0b4c53b8bdd17c22f6c596932117010b4e5ef8bdd17c22f6c657858d010e2b7c1698b2d0fe630d447188df174a246c15f8b950cf20b741e68247176a46d490e8707037e464a16ecbe1178a1b5c390942485a72f6c1698bc517022f840438adf04360f0429d857517b10b4e0d083cf140d0aee5f08bdd05762e5497c8b8085770afc5ed8a77043a2f745f08b81078241e49eb8bd525f62f62153c30b00110a4e04382c6850f084caea41fb8d4e18d20dfc2c90da602e2078c04701e1040e026923481730ce40268334813f4f3c6f682ba8107040c7f580831d3654547cc85e9013e3cac01c81bf050e3f7c1ea81fb081e50848098fcd11160a5c18982f1231e3ecc2fc81911f8218a4362878718da029405c4287882206fa132c48b154a307c0638b54837f06fc04f8f2b01063a6ca8a8f9902063fac080801b2ca23eca0fdcfdf01063a6ca8a8f99013e3cac01c81031fd61a4c52194211c3e182414b8fab1fc207d47d941bf813e3cacb008ada8173180c7d5859b063a3f841b48a36813f3f9424280831d3611fc7f1811b0086040c7f595151f3217a42418fdf0082103c445918f112e027c05c8fb328ee122cb5c8fe08173020c74d811b02063facb7080b32a424e548e38fab054a14e40289502813f040c2418feb01063a6ca8a8f990bd23f7c020840f111a23d444a883f1116225c8c7847f00860f547e6954b05da0c1c17885f91f821b1404f9521272a31b47d582a50c0609943bd409f9fc606647d9946128ee14a4960848b23c254747f08431085e21ac300408381723cac24180b91e56490c7cc8fdf02063fac04f8fab00ee020a04fc077020602e479592431fd63f7c2f381bf07aa027c23f949b140a01647f041bf80ee3f3405c8f2b2a423ecc08192431f323f9401a8feb0bce34d40cc89292026222c44a888d013e0c1c1788007112e1fdc47a949b010a138c7e094af00aa014c1b6817d1fd21b147f08df50c62187c30386050d2e30f47f1853128c102e60818feb033202e47cc85fd037e3f7c2f38fe502125574445889510ca1fdc1c792b51f9a0bb4660949b14223eac0068fe12312187c19e81fb0cb2178435782dd05a63f020fdc6bb140906fe05c92291f3102e60818243018201dc7f2921b0036471c05c80091fca06fc2fd84771fc61c947f081fb0c5212042d1822f108e05da0fdc103005e030434981f5054d02e67f2810902063fac0df85fb0bd2090c01780c100ee486c05c8fe10e4a11dc7f140b982063fac05c8fab147e1a4c0c88629026e1e1c2cd8c6c8173196c0cc94e50c3e24d405c85e1196e37a20dfc1031fd617a412180c100ee3f7c7f281091792526c7d5921b00b207d47f041758952058a081cfe502061aa42f881bf1e5607ec226847f050e5aac16391b702e907ee35481031fbe06fc79591f11f3210847e6829320263eac1838743240506fe0df8e9b0212040c2108e9b1fbe1aa40de81d1054a16bc7d5867b05721c4a0e8c1ab058d06fe08186a90be2113414396ab058e4f3c0bad2210839040e22784e524523e6400485ed08a63a6c2fd86a902263eac02b84831e56188c69a8d3709c207447f481e51f9a0cec1898b472822312c8ef81b9037e05d4084810303f6242434d42939f3217bc2028e9b00ae06649f490130526222c176918f0d5210847e6831306ce1d0c51b8be71fc211241d4409f9f32027c0418faa813f3a6c04f8f2b02123f9204fcf9927d2223447a888b112e17bca908fb3013e529c1d78fe0813f3ecc23f8fe328ee12bc7f240839d36553444a883f2ab61f4c119888d11ea1fdc4458897231e179c69a8d3700ae387ca6d8b610ef65c1404187c10e0e054c15280e3013e126c2238f2b08fe4e547f194771f65111e084829710b5027e10c87c11116001ca2494df013e4eaa210d6ad07ab029c0088e9b07aa3f8402c81011fbe0e3c68a8f9887ab0f541c78f9887ab3f7c05380111d36006c7d981012e0a4fa47d5888b112a225c3ff81411e560ebe242847f1fd23f8ca9694771fce122484743ad9e563cec1848f6484430ac467083e907d608846ee42ef86060bbc1828f94873f2cdc0638b88871f013495a4351936611a4a78434b840a152a196c9d913fd0ca63958008863f05ec326431d8bce4e2a170c5e72ab90abe10381a301910aa62fc867f0b2d09d615e91cb2a3d076e9f4840f0bce413a0dad2051cb106960bd952882ef10446374171809a47d20b0c2c5010e2ba2082cf81038644ca048c04500d2209403fc01101210136082804d06520c7c19692432a2a1c9c914828d014e06940b086a902ee05c40da82991646585414c80a118360e2c03f8ee11db6179467641b59d0e3a043cb8e9082e33b2c76a87971d8d0586196831f0652013408287272452) (ReplayFast.packedGroup 6 0x68410f9625060e3692132cc6308621154132443184423ea4a8a8f97044a3f3c8e38c632026006c0208fdb060e387c349921305fe1514a754265a38e0634422422588a21adca8a8f9708a63f6c2f48fd5090611dc7948fd3052e0a6c7d88fcd0036471c63186d51f5210c47e8809f1a3e0994003822511e631bc34987de8863063404943079f2e3f549f494211116001c8c7844b1fa2347c9cb8fd3054a11fc6f6830686733f3c01a85ef081e222c3138fb10862090ca10901305da0bfc19c8485004711fc7ea8fd3015a008c49e8fd08c4f1aa421882431f9e17c431487910d96404c1cc82fe8acb01dc7e785651f62088409392128acb4bfc7cb85ef0a5a1cfc39a8d0f00de3f548b08f288a5b14b46b68d968a5b1e3c35286ab1ada33c2218c7430a5a01dc0938d1b19850b3e111843083d3090c302831305fe0bb40f481091e520b3c3198fb0859f042479482cf0aca3f42167d4a909160b3c44d4565890a1164241893c83d3090c3028459001217b418982ff03d21224252895b1f6202b4329916111863ca41eac4831f9d07a6121860500660f547e880090bda0c4c17f82ed0c4e3ca40f48fb1073212542b28025092e0ba43c586ab0b41189e121831305fe189c319c3992dc1189e12184851fb218147d884831f9e0614b82888b1f52225c945952d09ee3f5a282c5051865188630989ac8c3f15b43b74607807600d40208e7a8c0b18141538ef08c0b3ac475f8e928c0318bc0bb45f38036251a157c61f00e62c7a0ebc1d7055d0f5e1eb813c84c3065413e82608b9727cc29745b7966e2cbc52d8b350b6308742bd41478ce219a40a342c38d121a3415282c313fe32c42fc85a88b5f2c9c5bd8a71175a2ec48a18ba887631e941f583b08b4f0cac3c7831a8b272eac5388ba70d3e2eb2086c10d1c0d164647988f910ca224c9f48ff51f862b3c7e742af855e139a2c7c74f09fe1c446e8455f80865ae218ac03d110a20f4409883511720c546a091c90abe473a08cd57d008658bcac9811900c90a9e18482a688df11bc4fe434da45e0b1a120c08707da0afc2c7834d0f9a1b1412085f90f0201d429b81248b1f0c843c786c52af604d41c38e530f6116062138126897b17cc13f8644884f08348fc421f843e0acc4188e6c85270d5430e8279003e136a045c78f0f1a07943c0878707ae04942cc85f901b6120c26c82930b1a022a149c6c50ae20b1a045c7810f0e0f5c09285990bf2037406b82930f1e06643798581097a1bb42138571011512f63c0878707ae04942cc80dd01ae036c149878f03321bcc163822307e20ae43d1408b824a15dc25e859b0116149a149c7810f0e0f5c09285990f1e06644eb829287af0f5c3c7878d03c90f5e3c7878d0a4a163c33786bf0f6606642fc87870cd233cc05280db01ba207c2c8822307ae460ca408a33058d164611180c88b1f1e3c3c6930908fe07922c6c0a7291115c615282c31389159615a92ea8a971e043c387c91bf1000e001925c8a63000c9c9450d800646ba282c0030fcd130600188ec884f1bb437d853686a727bc39b42a98fc609e2138d13f024d072e17f8dfe81ff13fc528406f858a00640e586a900de1b9c3c082a880df0b1400c81cb0e6a1414154806f008603fc28f8b6281ff28bc162801909962d5cb5c406f858a006421385050582490c0e582a9145e11fc24184e3024e488c07f827300d601bca9381d9205103fe84c893304e203fc84c83531336372c3108d4886a742641a983df073a2e944cd86e481ff006406e80d7044600ac07f84c08a0b072c39a84bf8d821662213c7470397120c16287cf0d521c3405381cb24860f9c1c181f9902a2e920e5c7cf0d521c341c182c50d4a1f3c354870d03962c5c1be873283970b1400c86670cda27cc2cc86a90f9e1a94386825b0cde121467e837d1bbe088c0f04003839607e422480030c261f6a0e5c5050396000c4bb8981084e14c20e5c4bf12f2072c4af850d008601a40c794c8897f25c44bb84bf000625b44c08987106a22e4b898530838f179c0bd8305038e18ca25fc0030bfe47bc2864427ae2e55320fcc95f0397000c298842712f6072cb898980839722ec44c81f911ae072c00184bf12ee49cc69344bf897e331a0fcc8bb113212fc4bc81f9117622640e5800312e649cc4bb45398bf21e1c5a5450d9302000c286853189b2259a286c00309c65c4c45e88d912d6163c2c6971512e9141600184e512f5109e272800283f307e4aaf41cb8b261644213400383961414001896512d625a44bd85eb1145072e282800312d625a40e584e112e9072e2c7858d0a1a072a282c00312ca25ac282847712f51416298858f0b1a33bc28288908a6311ec4ba450d9152141646d8565038a260227ec5eb0bae483444685b7233507e68ec88d683df072467640038006259423f848312de25a44bd8d09112e222c8e8898080074e5400d80c100061e842c9858f03de07e43cc850508fe129427e8ab1247a323a282c2c1272913f6b70848525dd12fe2c985912e1512be16281ab0379127e1b2816b07d65b62107c20f2049111e0518022886306841e781e087ab122c1ea442fa32e0cea210c0110dbd069609581a4828f32c40a343d5a9be01649a343af9fa23f543928fd2875333343994343852e248a17fccc905fe002417e809685ff0bfc5154339acba))))) (q (q (q (ReplayFast.packedGroup 6 0x31ba0fac7cd0c3218742e6836f03d208343b1826d038209bc15b81f506760fb41c880b883eb186430e81e90f9a08343b185cd06de09b40e08501057e0ac42978933174e2dec5388bad1756242c4a341c183824ad20f7c5730b1206ba0f4c7810441076e04c804d00220afc1f3959d0236045c03a8ac30a7d02de2bb82b3016e125415a83ab020d07563e285a5258e1a620e0d24f0172005c26d41b9961e1f2a055c0ab2086412c8168d69081d02ae12894a1106a435c055911283071124ad241819cf63a2c74883151cf10506228930a82330b8c6d582e68223401489291691e2a45b4340916e819b04941ce8496819706443c3848f0a7102fe18586ea81675afc2d08b66815b0044146409b876659fa042d18f10ca52ec9de40818d520752034ccd30346381202ac3df2b4e1db49d193188047038c08892c526b5002e7ea80231e52002c1ea4023810a008c7ed810900163f3c22786a908ee3f4c05192291f2e17d401781131f52015cb7f87f10ff605040658fb1003618a42688481045e2a9c7ec855d1551014e2528efc8047002c7e7802308ee3f4a011c00b1f9e48a47cb85e9021211648b083af1f62006c2218a7680171014005869300d23a640298fdb0bce008c494889111fa020479480551f9a159495a832300123efc35980ad1fa6026c7d88cbf16d102b617685fd0cb219cc3b880be8137020479480a1080a01547e6800b00a63f6c0348e990bce008c2b28009256a0c8c7df86b30472493c00989291116225c1fa8653088e118c2e08fd1091212ac301862513aa10f4220851117fd0206921802280ab014c7ed80691d32008c08485e70102561c14c8fa914d63ec2011cf9700aa3ca40298fdb013601a474c93e91116463c0568fb1052a3f34242901305da10142b28022815b01a474c93952a420a945b08fa880ab01a474c80531fb6002c3498055179250848098fb11f520a6ca728fcd017a484c0f48fd280a701a474c800b0d26014c7cb80ad1e5201545e48fb11f52006c8d840ad80a63e5c2f880691d32002c349840501360ce47e682951f6202cc869801b0c52471c0564053a3e217c400586931e52014c8cb8015256a18840de81d503a23f349e782991f620aac24a87cd0ec613c46fc405380d23a6479481090be2002c34992b50c4206f40ea81d1054a4f3c70c8fb1003608bc2dd400b80d210140058f2900a63ec4a9081271f52006c8e3865b0166434c9428fdb1a3a02b6117847f108e1072029c00b1e5210140298f97008202b414a8fcd00d2121474c83391fb6076c445888d202623d417686310e3e14b4011c02305fd02b6029809ba8423e5a042c0691d31014e00592431e51002e0058fdb00d23a6408480531f621aa402a8f97256a06f40ea81d11f9a0a9414c8e1880ab02842f782970f71014e0348e990212002c7ed840500a63e5cb8293e906723ea444a8fcd0c2a1ffc14d81831c2e03347df800916223f4a029c0691d3204240058fdb080a17dc5358255232e3ea40938013002a015c31090d31fa2027c3068b131fa6198c2ef952f056606b43b684f1142a192400485eb125235ec205888b0b3a05bc00383cd084a07046d884e928121ed41158ab2801701a46988e990bce04246bd82e1111a23d444a87f70c625bfc042800b00a601540c0821b1ab206e4298406981363ea4a8a8f9700d217c422684530d525aac7e782c71fa217bc02082a5081e222c8c79396813709940f782bb04ca026c35581f51f6254547cb80ad1e520a5c126821f0e6a510408c8196849b54547cb81f51f623ca415d809b058a09947ed86d51f9e0b8444a883f0499087e14b866f19e2104408cc2ed29423f3a056cfd503ea3ec4a8a8f9708fe2d8c7e98119015a194c7e8848b118613947e7409b83ea3ec403395151f2e0a1404d821f1e5211fc5b18fd521323f4c08c80ad0ca63f4424588c30c023f3a10fc1910bf208f4060829717020bdc65e8ccd0cb2104410f8fce85ef1e1c1f5841119ea3f347e782ed2ce1026e008811b01350a160c880670fa22942132c8090d524c4c901867b05721f4420f4225832e064433982218f0e04920cbc2c50cde1aac678851b032d087e7948297080a3f4c243878d043e21341a19237054a0e248fc856d09665afa10fc5ef11265572034c0691fa907bea8a8f9703ea3ec40f78f29090611fc5b18fcf1faa3f4c08c80ad0ca634647e841f58036539411082b1150e37f20f7d515013a00247cb8fdb0bd207d40f787f9111605042eb81011f9e114436a41ef9fb254547cb82970142019c11e8849112e08947e781ef1f9a087c33886690f161e1465c82b9084d089623b80f11faa3f4ca558fd0843f0a5c05094a119da0bb417f81b107be0e241ce83eb050a0a9421341f5aa2a3e5c14b80a10bd2138423d8fcf1fa60b84a50888b19da0bb4189884903621e44a9992368233112ca8a8f9701e23f3c0fa8fb123123f549f4888b109209dc90282a5010e2974036855f23a6143c7948297050a297c1c486ab0da2125a04dcf29052e2e02034cfdb01363ec41128fcf2a2a3e5c02093e92842222c14b8295112e3ca47e6811b08fe3f4ca3b848909163f442258069023218ec21d8fa90a1e508c70f409b844a3f3ca8a8f97047e006c32d82651f9a404ca1082ed06260bdc14d85f91f7e3ca402180b32a425b8404d8e271f52) (q (ReplayFast.packedGroup 6 0x40a41db87d507fe2f4411182c1173a16141628a81043a301c0ef87591716064c0d1933f17f2054c44140b7833a301c1ee80b703c3036c53040b7833a301c1ee85890f9a1a4c11181e1016e2982137c2b505221d7c09240b7858e16241eb89cb01ba27dc05b82b904de049433889bc833b10c45ce82bf1502087411189cb0872030406e80d720f22fac5ef868f01fa39349e784a5033a0abc235847d03c256b48e5443988622e7415f8a811716088c21c92d31b460f045d793af17a110e611185590ab62fe40d181de88632e2c97c91a717a224240d083cf11ce10c4540808728262bac2ac821b2df910c633c85d1242a03042ac91b2883f0b1460184ab17be2fac008945e88172b945ef43f78a3a2f7a1f1caeb1a5a2ce2032c06500fd0f861e582170ac24b243ce93de87ab139419d43bd80b250421d9c6e10acd0ebe35a81e5128e2c8a1d2c27d07ce42fa05bc7cd07ba022c09e85a3265e149405b82bc850b0c24181808283135afc314818881ef427451b914e817f02fc86140bb8176010401c8f8081772784830409d8c0e534475a802f1e7900ae07b802b0176211a01ec00b013a00f479c40c585be0e948b9845109ca03140168477219a145c52b845313fe128414283ad8f9e1c32062c2df074a45cc22880c526150eae67383bc874b38f479e80371f35008e5bc8a6d170622bc011431d8c120c72130d1ff10fa098217ec2fd074906f635481bc83eb48840fa43a58906404c77342fd8486181400585f9061e0bf47728ed70f1e35c403783918e6a1cfc68540bb8176041a1b4c43d0a2211021a9c71113e10c1e34286832bd5076e04e800b0bce557c44a883f11d240b4467872e82a7239c9fc4119818a01348fa8253051903165c0808702320afc03a8ded01e62834062959d051904661f3808700ea0c1c0cc83ef058a04640c885f902a60e1c1a9831a82a703cc1c18c31094e049458e84cc8233021c1b483e700ea0a0456f8307176a054cb4d807706ca04640ed8383017215f45ef8b2d0592084c9da4119974a0bdc08c881486df11fc4144369860e0f9c1b48bb513da021c56f83e7058a0d9417b83832d222f7c4ee870717b6372c0a8892086d301d4414847f05190d0e9029681094d0c1e1f3808706ea0c1c4f682f6860f0dd403a82bf07ce0c1a19cd69509d60a5414d8f58860f046c1838047067215f429f4339810e0bda183c11b010e5a6cace8199005628d417b847b03c90bde5d2867d2b56020a165c11b01310ace5ed8a0917c10aae0438a8682e715640e284de8127024c1558b81031e0e3c0b980988557024c5ed84870556545483482cb01322b7c08082c5077a086c40884690b462f6429d8be08557024c0cc82ab090e19642fc951505661bdc5da82cb220e3de48a39133240200ec850836906390b2e043923916350acea8a809902020b1400d82b307ee2042159cf7920aa451cb2890be85571d2c049930b170205ce00d82bf0a7d0506189833b1d81024e0a0809309ae1394228848108ee120ca8a92f3050a46820a0c09308a2120424184d709ca11dc162951502820c4c19d82ab25e61f82049c4e5090217ec049868314d1024e228847710521284049850b28c654540b942ab8106441c616830920a90a161de8c6e85071824738427f91662212136c4e51eea3cec1d6901284cb321c63f8b5d2642320a128c30b0e56573a126c4f72a3a278ca2b843908e62cfa0c1c613030508e639584fc81df4164aa6407f80fe0252022c0451d86019c077422183824944100895724421f3400c81f5058e1a3c28d85490bf21e045238221095232d43b993ce8443196c32c909911dd07064ab87cd003217c40e082c70cd2160c110863913ea130c11342218032152c2a441c1a4a208040e0965b1d06129a0e0d22118de17c4089925103fe190431194890f9a5964324965b04fe1d0c3b181c106760c442db8a7116f6031c2c941f58ce207d40f780e100320b1c33489570f9a08844eb87cd12ae494410082c70cd2088400c81ff241e07f415e8a4701963364a8a848d1bfa125492996a505cd088600c8c290a9107d60f7925101c2006410082c70cd2160c4ab87cd18de154c0fa82bd024a07a45f2876308361b2c91484ff06220cec18c8a71174e126c5d641f58d1a39a453440e1810e0afc03a821f0d2259bca44878f256a03841de8df30d8d038603a966f256a087c3c283d10f1e5224348822b057e07bc3e686690ce208841268c2904a25834b5080e10906035406c811508ae389c91d923102630bfc5d240e180360484b2080e103ea04c411c42518ce219a43c7822b010e31344e9855319b2023c4c5424d9bf228f42784239810e093411c8ac9166a2ee4597423984722eac5de8ae7179a1bc41f18153028a084c0ca8530849b05845d68b9b179e2efc5c4827d05960d9c8514239842e227c2bd8e5515c22f1c5db814507c206540a983670a6108864e189c712fe140c4da41f58f1e021cade84990d2907be3e6823d03de0afc03a822b043e52241d28cf3050507be0fa866903dd07d60fa82c683df0b1c15c82b1047a1f3433882210bc226f412d8cb9003a007c11c83e707da1e4c93a81ef0fc508e63e682c70572124411094890b061e243c983e92346539c23b8cb28443123c052421f80ea06aa0fac6190c3a17341b781e9057e14bc49981f522fa) (ReplayFast.packedGroup 6 0x2ca073cb772cb638fc39c8c4c81672e94a8a8b1b1be5024e004809705e60bfa021c087058e008c5808a5d2a2a001c8d6833701020f342d082eb0dc212540498042812b0994556409394ba17ec02386d50b521f92021cb81010e2c041638b752a2a001c021847b094a31bc16e80b68087021c52e85a116ea2c04a8a80070a16139c269810b05ba0fda011c0872a2a001c189833b193248e48628ba4800f001c28c80070046010c272969901320b2c16284e30165010e3c683f326bd008e28a800789ca018404a85f9000e008c4a5960309c618a4059811b008614742468c93058d010e08d804308b629745ba84712a4d008e00384e500c21e1c3c0802308aa12f2030c18f007e0044053403f82320262011c78f01161e34003809509ca008c0e8803f2b3a026416586fd0036045c8e582bd04ea354c04982c32b8e50141dd403f80220882011c78f12ad001e16280190d521a4c04a85f909ca01dc337866702f2039c04c8dfd091a1aac352844b014e123c2658a2f0f5a27cc64486031956138c26c82ed05825b649b19225004610ac209820107e20edc1e68d7108662dcc4808007122e574c0304007801637ac6ff8d8303b6001c5684023890e116426c899d1aa6064c0fe81ad0a5224ec1f883b70866008c4808061007e360a030c917092649e48c0403f85be0554522904e800f00fc204888b000e0fd488d90911bca44ac0308425084608d409584ed01d22bfc0db850481cf1a9428f851d031e19bc36986ab19e25b6491c83cd0dad029635f84be812b02542fc8067014a063c07380870a3a068c28f93be812b029428e80a5010e08f427284f30346025427186ab0165025605280871602068c033809509e617e40c780e724e608f427284e30a161bbc0598487260e173430e820d029a06546a9414d88d24f3c3b7837704e5039e11e85cf033a09e2052c4e301ce1e3c05281ce81cf138c5b1823d09ca02cc26c814d09c6019c03f801529ca00b45b182bb008a49cc11e85f909ca0b143558099091e02940b9865902a632e4301819705da0c9410b85290a9a0b14053869302aa0b041f48cd3067a096407385910c5a08947dd8f31052e3d5a12cc5ef0bd2457c46090f281cf07cc1128f571aae04ac46090ff21e6039c7b04225906a20f44328893081e3e0a0f9d479130d05560058d3b02aa07ca10bc3cd0edd05560aa90d71b06444c7b387c30b3d0556a5093e9111622e40aa8f5b298e3dba0aac297216a428c0aa90b283e7445c7b8845f294105ce27184e516c6121a0a6c4e316c61394243817309c6019c03f802d16c60aec022823d0bf2139432c8de10ce6166434982c50d561b0404c8153014a065c301832505da291479e90651f3640c40e28129029a202c43288b909b2418c35e94c705aa14a41c4876e82e7138c5b182bb008a49cc2fc84e50c6e419c7d284870cb219cc1628099014a065c19282ed04b240f2052cb63057613942fc8487014a19646f08224814b2d8c0f284e50022029c0bc83310d8a0bb4033807f005a37f4a729273047a17e405284870cb230f433986030d2605cc0f98a4520260ce431b8b2283e73d447b98b2282e71394041826d02e60ce45228dba82e705cc6ae41cf8f02019c3c38427057e068e3c780992616255a0cec5d50d8a350a0cdc1db08bd065600c87ad0a9a132c387818c8217006463784690a7a06542e18417090e066c3d793370a9e549c085419b88d2461cb5d82070aad06564c2853711e25afc3b24153891e30f205bc0b725e62ffa071c0b717d9009e013934b03e6073c47040b782a6301c05b8b39032a300c1628a811716031c1e5859d223e0b045ce80e303362f4497082611041066e0ce81951806054c60380b716720b145408b8b018e4f2c5f582c1255a06546018153180e02dc59c82c515022e2c3df8cff033506760ca8c0302a6301c05b8b39058a2a045c580c727962fac3ea8bdf0d061efc12d8a2f144220642348bf8833728845fc419582a6301c05b8b3917160f2c3df859d223e085c1f0900b095608ac5ef8beb10960afc00880f3241228345ce80c101b215fc0e98bd117f226cc2348cff01f627aa0a9cb8b02a616743378c03016e2ce410b81950ab221bc978857b17d506563378c03016e2ce40ca8a8125ca0edc1e28baf235a2f7c37e8548832b054c3e6822b07a2022408c8075057e00440799209141a49d41208a6482a72f445c5866f180602dc59c859d1396054c80584ab04562f7c5f582bf002227045ce920917f203041cb41538b0602dc59c8bd117160efc3378c030b3a0654437876102a64e8c3388baf04aa06745408d79173a066c3378c03016e2ce44a78b8a833b2e2c5e882bf173a0a2c13e83a5217e409c858830b0f1e43420cac0b716722e2c1df81950b3a19bc18c8c03143e4b944a288e11502208c04392e107c603041ed86b483374bec5f541538ec215bc50e40b7971616744e580b7083e2a0480584ad18062f7c5f5840b0faa1a0ca44902905820ffcb6c8c07076e2e745e88dd7175e1d6413e858502a6104c5fc855b033611649c1415384fa40a41db87d52db20b04060829d02a60a841c9415385e2324205bcb8b016e300c162840b0faa2a04a44902905820ffcb6c821d180e0edc5ce8bd1175e09f40a980c101ba33dc129934d100221f450d95f282a702dc601840b2912))) (q (ReplayFast.packedGroup 6 0x1cac783408f8976490c0608deb08ea13bc46388530546477c17e408d858a252c2d080630022104422b85070a36019c2fc8191277e343c1929603217247dc8d4407580ce065c0d54071858a186cb5f8617189a06aa033c01100ce01c4047828c80e301c424280ac80e302b4162847f00ce0e3c210841109ce141c4a585a1003608ac08a807501f60b62033c0670f1e06643c0878700e20834919407180ce00443a3878f033209042fc80870cd21bf41c389e51a65019e2fc806300220b140338199011a0c8433996bf0b42062432c89ed217235d4377850709c6136406a84411afa007c03881af14710236162831a80cf0b140ce4063858a018c03385a701190676195831a811b018c1628445011a3472033c1b30332018c1628445033a019c1a285f1035a49a20d9c063058a06d43a281b3063506d603182c5088a289c2f881b30c72160c11341b3833217c41629269068a06b63098e57043d018e25780630339068e0cc8dbc833b17c4162819bad7e0e84b5a84f124d1065e3c7808e82d7021c0b5418f8d5a1d24936403f831e00fa0cac36b050d02fe86180bf2b2d063604986590822289c0b9404380860bfa049c4a10822146c3d787a9000e37e422b404381260c2c0214173800e115a0afc5fd1a15055e6a5919682ab029c1104153a5f611a44c28b5f058d0536225812682635b545c041178a0e2e02083c3251a0503c65ed8a4b15bd03a613782bc81cb244c409831e81c71cac83940ad815a0462070c3c90bb1034e16280e0819f1e9c14940cd8cb60d3a01ec7ad0079003e2e1800e816b1e3c6b84021803e0082059c5c7098902be162830681570df40fb409980e202ba033c63d0ca9018e3c780ce80c3161c092403d8f4e2dba016c6b908cd008e0cc8a48801f173c2154007800e063c0308451007d001e003800f1082008c04c82c5057e00b437095af2b7a06d498781ef2d7d00b600780230132045c08f969b1082001c016902308ca1f44b7c870b15f207b4b4d9515000e159c5d2905f05fd00b6007802301320b14b4d9515000e00b43d4803d00c616842168583098d018e2b3816b05ce04c201ec2c5050217ec0709602805b003c0118099058a5a6c1659515000e00b423b82810902135c07880e112660eac2d085b90ace05aa016c00f0046026415f803d00360b14b4d82cb2d325454003802d0fae0fac29f8b80805b049401685d50b8e02cc2a9403d81320b14b4d88412a2a001c3d287af09fe02243c285a1005b159c399816b0261008e28d8007001e112c011951506760c4c91080111bfa15243ea82c10d4a40a41f89363244a08042538b7b01a6251a011c023001e00442468dfd00322104a8a800708a220e422583b707d60fa42de803d00ce0aeca72807f005a018c19e86e10a2a141c05a82c1199e4c3c21385c30b9a173c30e875101ca139c2ac856d0b0a053425980cd071202ac21980e31a9e1b649548baa8157002c17f80ab1b06474444588650602364c6c8902c816b141c28a86e107d20fac16393cf056e07bc2d080e9024a0d541ac8337020e45fcad381d7016903a62d086e10cae0394273856d0b0a1dbc1e6917f016b37cc2d7406387d6509c0d99259058239ca01ec03d00460044228844b001e2104a8a80070a36145403183cd07a20e7407482c7279e45fc6f980b50aa903a6007801107d61234352859904b62d4c39940638a2a146c0078011091a00f403183e90b7a0fac6fe801908a2112c4209515000e03a41ed81530d4a096c26d8a2f0e32132a0a9c34d16e6038c20e82dc81d30f7c8f0815680c70fac1ee96d907fe125c17486a50b8e580a01ec00f07d200442de83eb004637f42289515000e0cdc01e81b107fe125428d8063093e002c17f8b7b1b061e5c809902c80c7059c1ad807f040a4cc2021c2f5061a3e5201ec0072a2a003c1f480110b7a008c6fe84510896210419b851b0a2a018c021803d02d6072a031c337092a4d8c04f83d10582018c05a8fb51be502d65d78a990e56344cac4907080c70cdc17f905c807b0cdc021816b00160bfc01e8b7b08be360c8e8819b111622543c88865107e0f7c4748389060240b2021c01906b60d74102820b0f5a1ecc1da82bd07be333c1634023800e003c008848d1bfa0064a8a844b00461f5416086a526c6010c9bb931f094e02d4103820104160fc41db806302a6024c074847b0b59054e12d82e716a60332074ca7116f62eac56c82192cba18fc337847b08d2353c0ef82ad1a19018e32c93770d4a1f5419b83db079a136c33684690966483a021c0072a2a003c420844b08a220e400480230d2603a435282c10faa00442468dfd0032018c28a86670cde19b402180d306760cdc1e6814d07d216f426d84871aa6150c666404386260fa4021414d86760cdc1e6825b09b6187c66640e9a2e244a483991650c1207ca021c2ed0126096c71182e7019a0d5c083402380225454003845108960b1c9e780230a2a1072011cdf320e6404c8ae400f8a3a142c28f851900861a9435482c1010e008c5ba8b0114ba0faca8a800707ee19bc33680e9029a018c4cd818d1be6003c0a9856d280a569c5b982dd066d054e5808a5d08022e92007c00f09ae1504269414d94ba5af4169841908f611a469540e9810e2974b5983ff092e057c1ca40438a32010a059c22f0b41010e04380070086) (q (ReplayFast.packedGroup 6 0x3141c180c314820ce403b8a770cfa387c06a8b211b1503a698f83870a4e10d458e8a2e81c34c7c38a837d145e10d429340df811a266a06cc08d16350356046810309062c6c4cd866708ee120439d8b811b9629ba065c6710196073409e878901d102be75c829b1d1101ee33586650b95012e5a28936804300843ea8381070a1a9406c40218a1601ec06a822907ce0e043ea837b009646541c2851916f62054010929516460b040c58365015e2054352825b026a02dc3308b8680f7062c28e8087261603541c0804b232a0b041f387d506f60e141148ba5102a008494a850b015e2904352825b0a0204d403d91d713b501ae139806b068503561c0804b0a3a0b041f3837b0452021c0c580b101be05b404380b101be46543b381f880971474043930b06f614741f38381070a08a4043850b01aa14640c5804b2486005c3ea8ba501c2383c39987e90d06266c8a540e185822e943ea80dd2486004c070881509c603ac6e6960900f6372c8fe40eb840e005c00a81af254a266c17c40e1a4860b043ea858b0d062e9440a80d98bf2123c337870081ab0e3c20c804e815f13746e687b0815b450c65040a789161182042c33f010a467a047c84108aa2222041c30f220d01ee4f486c905f501a6007806f00ee0f741e782230f9e01ec16086a90d4a020c003812700d2163c38886e909c633f40ef40838d5213941d6407b87ce01de0078223058201bc075800f0a2e01bc95a851b0cde003c1628b81128e266c0d3858500c70acc537402180c61652007c08f180a4bcc5fe800f0ac2035405b87f311c22444010877f175900869798bfd00ee29fc0478c05001e1fcc3508bcf048e2efc471887100422ba403d83650a162fc40ac80d5016e1c1404182c9068e0f34464931d03620e7c15593cb054a0e8a041c229079a0fc419a96b107621bfc1a0926280f7008457492f317fa023c602800f0fe6238c48d887101aa02dcafd8bad0d422f3c2858247079a2fc45df93f5037e4e92010d2f317fa023c602800f0fe6238c48d80d5016e1efc61a8bad0d422f3c12383cd177e1c1c90e836b037e1cb2007c0a7166e035405b92f317fa023c60287bf00ee29fc1ec80ad15d22f740078375009a2efc501885701b2238c5fb855b1345003e03b8a7f01064bcc5fe808f180a02b45748bdd01aa02dc0538b3707b2088c4e396d90f520b1c2838bf100f61074010858502da4f3cb67929d001e476a041c0af00ee029c59b8365058e5b643d487a707b203841118b8901aa02dc0478c0525e62ff453f89c706d62efc1238075179e0f04041817b021a161420e96cf253a4cbc01540e1966e0304b0040a781aa02dc5d680a706da02ba053cb89011e30145d683c701aa02dc36c92f317fa01dc53f821d01c22ba4706855b17ba2fdc06c926f014d0366979807701b103865c4808f180a2eb41e380d5016e01dc53f92f317fa08740708bf70ab61e6a070c0d5016e023c6028bad0db201dc53f92f317fa08742858bf124de2c6c06cc1530839009e2b08026811f023c06ac51b17b9023e04780af95d202b628e8bdc814f141c5f8408f80ee2f74208808f1c8a0f6c0aa408f811e1bf45ee807707b64312047c07702de2f740478ceb001601dc57e8bdc811f10442c64077814e2cdc0478c0502c204045c48077015a2ff43df808d204602dc15f8c3504be2e6c5d688e311be206c438891b10fa4fcc5e78247177e1c1c0ca8e6127ba572c1b590eb028635ba056c0772442145408c40779712029c59b808f180a01dc2ac856112662ff203bc0a7015a023c6028b37079601dc41188e1015e27745fe40af82c2029c59b8213011e100c6024077810e029c1e68ceb175a0afc0b08b370426023c602822b276e03840c381f103262fdc06089a90eda2ff41f383eb186a377405b87f311d6238c1b3881b177e05fc388836100ee5902056c2bf1736023c60280a7166e05841098bcf27e6220c47389dd23e62ff2053cdd9011e0fac1db8c0502c2279c5fe821b0aea14ec5fb408f811e2cdc1ee81e0811f023c5d68b8902c20f140a2808302c2023c5d68145057e2e241e88bcf173609f41f3808f175a05840058e4506ce1bcc5df82a70e2202ac3ad8f92811f59bc046c051023101d6009801d04d627c2038c5c50baa196480d40678bfe02d2031c2e3015e46aa02ac0a700a3018c008841108ae141c033822b00e2338c03380630022104422b80710456212c2838515058a121423f80db01b2380c92180750b4201441f887a70f5227c44148441003e015403180110822115c115806700e2141c23f805107e21ea441484410b7e064c4258e0301b21e9c4f882c500ea252c2d0924301b61214060851b0a2a021c2fc84d9277e19cc23782ed011a023cac689170796124a047c2c5020237ac92b8203096a38dc946408d811e133a02ac7e90ace0b32028c2c500ea168408a806324860044033847f0822141c22b8e0301b2036c242822b10960afc1f5808d00a227c405680551a0e4fda056c22b079a460c19b408f922e46044cb849280a3018c921841108fe004428384571c0601d41f5808d10720edc162894b0b42146c03380b701b6121406080710836145408087ad0f66133441489e506b611046b280510326388c1cd93f705da2dcc25d808f015a0a8c42a88c909de2cc45f7899717e502b680991df1e0a) (ReplayFast.packedGroup 6 0x427419f87ab10d2219c3fa884300fa3c0404880f680570084888804921de0bcc0158f81006e00c4043805d008a5904062805f00c245241bc927e80c300c40158087008a5904780805525fe457402481010042456c68985e5016e07741bc9189229d017e018808715b1012601880550646012415f813e80930154191890f22b600ac01883c31fe6012478091a52c8204047c080212222427402b807d0fda12640f394311c12455c1cc812b10e6431a018c0311fe5012602a8323004244440d4806722b900c602a80310102243a018c0212222015497f915d061a017416382a500563e0401b915b1a261794a8a8f01018a02dc92683730dc2453c43b918900d100ae02a802123e250f4015825307d60f641f4888f2a4e2c5c0588d13016e13fc4ff851f00c100ae1298115023a046c78091f122b600848888055287a45747f9868122ae04cc68980310bca0314926914f061a012411d832321de04a4042909d00e647bc2518277013200ac847405580aa490c7c0405580ba0154046808880ab3fcc010805f1a264574a8a8f01018244448998055020a05ec03b90c705322c8c5098aef2dbe2bca03bd5151e0217f4888805d0c521dc42c1915901ca16ca02fc0c12a2a3c042fe8021222244cc02a805d1fe603140828149032203048d2880f101a1fec3f780a9229e017c04587871646166c14c90c7026e31b202fc62920b6431a02ec02124863e0402e817925fe4df40939133064e3fcc6f781c321de431c1c5829916fe5854591405d8d521a94355924f2a2a344c009812701fe02da02ac3051fe5014e22b8a76805b453c141915a801b4e544564003800e120423b848300420384302917301d2000c01685ed049e20f400680551d9a0a5c0294055a2e617b41278835112e110c02a8b81052e3b4c2b184d71da101567538e970ca652c426b8ea480a73c3c7db8ea0801b196c00d848322e6008430280e901c2000c01685ed049e20dc47a883b11fa110c240847700a618ec26b80f100aa3c4c7758ec5001a1edc78d405580421ac4b2f87711a3a01542b180eb0015015677694b31e3d014e32d848108ee17ec39d8052805b120423b802c8007008430280e1090211dc001802d9e420024788856309ae3c72006c44f0d5234741178c6e8007120c8b980210c0a03a42f6824f106a225c070848108ee135c07880a300063a9c7528ea31d3e14ac053400381460fe42f6824f107a204c41a8897231e08cc010805d001a3bb46728f0b1e2a3c64245812b239e09fc01684630fb223440dd87230e52193c02f8002801b17b40e285631aa226fc03b8f131e12003414d829709163be4768895b054a0ac402a40f19e1e3a8418a8f0c81d752cc75440e980421814070848108ee3adc7498ebd0ac6135c75d40e18906120474684d7030102e683890731be61cac3ee80c280f701ec80340a586760cdc1e6945681374efc0528cf48113243caa880ed01be45242fb91f1232e02e468d83452cf6190c00b861101c203a41638089260a59043d2809a81d3201415e82eb0402285c98840e181be19248cb80151a360a3c15f90c481bf037c28d82c11c7e008481180df0582070206fc7d100420fc40ff808d01be126441587110c2a47e4009801f01c210bc0fd40e18042462a06fcc990042146c422902301be492409382c681bf0084914808d089e0c4c19d8ba481b33b0454c8449279d035600e801500fd033651b95410151032e5598a99129a06e40a2836d00150316780817b1fe5030e75c906b01523e82046c7430d5206f4674854a80f741c48b8916b062a45b203bcd5115ee04a476f4069a31e018e8ad909d16c23c0202ac0a308c611842da852b04ce3b12025c5230a421522010c0210af224cc010c063071e01a4010805507ce03342408483075d008603483e7019a0e3c0318021090a0362010c06907ce0e3c031802106ea0d2417c8ba48043018c0618021071e01a4066808d07ce2e04025807704c60b1c15c83ed07de1d040f796bf0b4209e4154952719fa0b3c06782f9240201ec830906f206e0ee47d0407b852a404c863407780d20f9c066838f00c60362025c021011a0b1c15283e700d203341c780630032120c23b8947213207bcb5f848110ba1394b00804a80d3001c034406f862a3e1a034c06900c600840468055082a110c2408483058e0fb41f393cf14761ad42db40698042003c5ed87c5011a29dc03196d311ca241490b8b95043a0e3c00c83ef07ce15ec29a8b8117aa19d49e784a501fa472c23f865908f611b40cf93750196372a010c06900c600841c7806f016e0f9c1ba807701e101be1c1806980c601a41c7807b00de1d1c1f3850103ca1ad4593407b80c61aac010807700f61a941c783e7018a035206cc947170103160f48cf080f71cf4720852680d31a94010869300f603141c183e705ee0e0c034407b80f60316270805480f70314031807b0d560e3c1f3837519e203562808ba4818b120402a8021070e018c1f3838f01e202da03dc0210d560e3c061808d0032199433587910f061a942cc807b199a32d41c38b1d2352001cb22855281871aa43a680770c91018e031807788220152031c08d13362e0403b80d908d211ec23f866f071e0f9c16092ad00c501de5c080df07ce036435596ad0cce1cec84c803f00421a943378693071e023407080e900de)))) (q (q (ReplayFast.packedGroup 6 0x16cc3579177008a178202ec05f0d5240f2025c05f207a40dc010822f00960ccc8bb8a991d821124049404ba06e1e4481d822f0096025c03084831e6e0f74010902d1f2a5a8c02e81c516a1018681885eb0032017c81e85f10cd217843578771004240b4203889111fa0174371404ba06e40d400c805f207a17c401085cf0c22183c3098c4d2066406c1898333091619bc54c804b1885017e010902d0c46017c03186690ce201948188477045e40dc030801900d201cc724809700ce173c395878b0f0a2acc03bc59b20350186032903109063cdc03184770ce20084816801b048a407c03b878f00c221fc81740778c46034c0109623094a20a490287b3186227fc1ae816a80e7018c01086710cd2188c8168019028e01a404b80670e560f6c02e8bae80d3019481884831e6e40dc031822f08ee017c045878f00c240bc591894d053212948bd901e80cb018c2c1903b0ce219a42f3807700a2006403980650bc21b0c81c840700d204dc445847f203e225ca96903480cb0084816806300e61e1c3c0820d202a3304032407780c601cc045878f205e00840318583207640b47ca96a300ba0842039c02100c61dc4039902c80d3101401080630ee240b4034878f00e7025c39589191f2901a679b802100c6160c81d86710cd240b40cc902f0392019c3c0808b16460a6480f81370d9645ec243853902b9019e0cc8623012e0ccc8bb8e492919018e033805f2d7e16844a58063206e025c7ca8021066e40b40d4804300be188c01089ff0a2e142476088cd0ba65aec2348ce7087e264c51284e680cf018c04b8021205a3e5419b851b0351018e02f85f9206e018c79b848308fe12143149031206a40ec80f85a12d7e019ca96947728c240e4244848b0a52151c8194067912e14ca031c5f900be018c32c867280c713940608e2e80c31e343c7903b039240ba02fc021205a018c0308f370cde40dc240903b08ee40d402f806480c7018479b86ab0d4a008481690310bce0b8444688f500c501960038eae80c71a4c318862d0e56180c04b848f145d018635586a50d260084241847f090a40c481a903b030a222c44b80071d5e049c01a9521148a407c301952d145e124481c405f81461a4c392903300be23dc318872b09ca025a02fc109005e0b1434988b50ff612e425b8d8d0b3a12242b0844312f90176010804305de1e3c8174055808e019201bc08d1f1900c630988b7185d00b629496a91666157459d402b8cde014401082208003001c0008033005a431c0158835231e00c415282b100c500c600d802126c60b1c00e87d50b0100ae019802b20c20084888826300a900060008033004200c43d787a50f5a000401690c7004200ac0f4848f277e0bb401b96e113060e9c1984037806600ac83082631f02136427191571fe644ec8ac40018066456c01590610042444401690c704c61c7c01b800109fe064436085f90d2631b4301862b11f620fc02acd8f1fe500de01090d30d4a442c4ff80bd0bf2121c3c69602800300cc8ad802b20c20084888802d218e471c32d823f00021f449ca93631bda049405d801d108e27cc71a85f9229e09448ae40018002165c8ae4001804244440159061061600b486382b1213a1c7c019915b2cc200b486382b1213a0a94015803304c600048ad4033811a00b4863865b1a3a160c3c486ca805b00b489980370d52011422e802d226600dc3548045000e00ca022c6110c1e3134b5f40339e020084888802b20c200dc046915d081a20ec47e80330e3e0c2c2f685f10d520d8c3a487390ee215dc5b586dd0d66455c4f190ee806f0084888802b20c2456c01b871f008a45741858ff3130e20ec43c805d00aa0084888915b005641847f98987107623f401b871f04c601148ae830b04fe455c0f3942d21dd015602a80212222456c01590611fe6261c41d8879008a457418580370e3e017619e8371000e031202ac045004200ac8889061006e1c7c131915d06163fcc13f80a522ad01167f980212222456c0159061130e20dc47a802d22661e3c2fc80370e3e0e443498630806f02dc0109111005641840169133006e17e405a90ef05e2456c26c9157025e3fcc4c38835107a21944098d6b06d6555a01bc0210063344c05b402d804244440159061052a0c0c01b915d005a1dc4018915b1a263eb46b34031805a00dc01091110056418418180310d521dc48ae8021222200ac830808f1e023eb42064031805a00c42c19158806300ac8308295006e45742f6802122221aa4125883d0ffa20d44248e13171200c48a9847f1f0202ec92d4031a46e248c1c68679006100b60159061006e0a540168f81090a01148ac404980a24312022c02b00420edc8889061060645743ba833b182d00b60159061052a00dc8ae812d106a2124016923722a620f43fe8039008900b61c4802d0056418401b915d025a20f43fe8835112e028401c8295076e00845c480d124b651fc0d89159244211ec0f19153242a19dca3b402d8056418401b915d025a20dc47a80390bda008414a86930d52456c689802d0c56182c89f909c808b11ec92d9158806f00dc01583b704f6138c1d74037805641840109111060602348ad82951ace20d444b847f22a612148ac94610a5613648ab40318e461ca4395850c80573fcc02490ef0062021c08080550042444497f915d0056) (q (ReplayFast.packedGroup 6 0x2b2202ac08715cd011e01f966f256900fe00d8087007e2bb40d5966f15b21e3c4d0403f810e00fc5648ad500b60f845738047090a24ca023c08715aa016c1f08ae7045a0f2c00392091b9224cc5cb85590ad638ec440403f810e2b5400d805b048a2bb406d909b0be5006e0288b81000e3ba4080801b2092019c241800108fe17bcac3949b211a016450291188037006c85880071dd20b140809229007e490c000908d002e015c14c910725fe039c714949a807f0afc00382c5027e08acb3792432d7e21440904011807e018c00881190236047c023844d2452021c06a969b290601fc5c080550be6019c032835302ce0d2c05b865d05b9018e01f922900a2006c24182d1170100fe0288021007e018c0438ee9236a019481140638022046c08c806317020194a8a806680cb2e0402d808720be46d415f8a2d079a0192033c01b2d39018e008811b00d100fe01f806700c501a65c095150be5019e008837500b62e0415f82472cde01965ca8bc525f22f82031c001007e018c0288b8080c7013477b82ed20263ae400d8ecf0532490c01b404d85da404c75c804d065e0c8c7748f1704d23a8a01fc03f00c601441f38ee907d60afc0438ba517022e5478180ab1d9e09f45e283ff2b563a8a01fc063058a00448fa83eb174a00fc6cb8e4f1985018e0318011023647d42f98b8080c7008404390231dd20144781405b858a003a025ca6309622d6a020c03100c500e619d833707a6041a017c039005e3ae201fc8a51be500de0188017804200dc0338f6d0e3e00fc74480171e7e01041848f2e8083005c79f804b0bde101405d80650412093c7a5883b0bba462201fc0171e7e0194025844b1e5e00fc7b68309008213640a78f868083005c79f8309009617bc20280bb00ca3e340208db51f16016c7c340679f0a00dc38f80171e7e0194033808d0e9a3e347b683bd1d12147c42040679f0a3e2c02580171e7e17bc20280bb00ca49340038e88806f00dc0348649002e3cfc05b8067009501a600b8f3f0096112405b806780423db4613852d0b923de201bc007009610147c280171e7e02ec0328e89291e1fdc44a93e8802f095c0338f8d00d200dc00b8f6d1f1608e40254069802e3db41868f2e80cf012c01b8f8b0bce01949be8f2f05da4a6c26c8f86802f013401b8f8b00ca012c9be817104aa46547978f8d1d12171c00b806702960cf41738f5e806f03b401b8157006e02347c6804b1e5e18542fb8065057249fc0c7814b16823d7a01bc0371e963cbc7b685f700d20cf40358e89019a3e14309818308921264323406b8bee11541bf884080d33d2c2fb806906823a22034c04b00ca3db4797806b1ebe17dc0348f8700de3e143098449049901be2f59581015101ae18694be80d33db4797830d009617ac032929a80cf012c8e880ef11163d2c43288270f563d7a032c00700c901060258f8d0082263441e889323a23cba032c0211d123db40bd8f2e80973e042728f81009648a479f404b9f1a3cbc7c084e109ae01bc7c4403d806217f4a884025804a1de2018c067058a00f4018806508fe012a032c0690042001c0938073090e1f5403292f3058a266c01e40658cce19bc3368031058a006434193cf094e01ac234820104160192039c2c5007a00c423d804ba63e012a038c757155d01a601e803108ee4c7c162804ba5e6266a01ec6ab009600f40188683094e082c10093cf058a0064038931f0cda19bc234806b00cb0084666835f0d9a34f466583f080970084018803d263e11dc0344045a0e208e4839403d800e019c35286ab0042012c91482c50cde120c270804504b629dc01e8adb2a5613d43bb8223041d012e354804a80a7030c824404b804200c422b812704ba0b145ea80530cde2f8401e8adb26e22f6c10e89610582237c6ea8b94807b2f8497982c117b6043c10e8962806300f4010804b0d561a94010803d0c76001c0938667090211dc26b9207006219bc416804504b628bc2cd8db70aa21dbc1ce83d48097112c2218064806301cc95a803d009617c422480308097001c01e866f058a0084032844309ae1204903804525e623544cd8df300960442032c065024d01ce01e866f00421394032812708961a9435595130a1233c2032cb650c7500f6003913f0d0601cc355866f058a00640108127105a17ec270847700ba199c66d825b040e080410585e100ca00f41f88361086a0e7449589aa80e70084221827080d3001c093406788221aa40b98021029a1044354913f02e5019603b85e080c70184117841116350186317922909ca17ec23b805d2d7e19ccb018021082210640bb96bb028204e427d83eb0aed017e54f8cdd1711017620880458042139419b80451749012e5d88bab0ab62ea2022c4e50042010a01dc03b00a2011481884831e6e017c81e844d1d5e17c41628113202a015c00d901f206e0404b7f87f109021fec81d80791f29011602f903d0076113475780510be20b140899015011a025c0808aca8077017c81e86a90be2066c02f903d011a012c32c809700ba1dc400c805f207a11fc23b8f37206200ec2f585d7112223f4022871f00c21e2c5144061812e008402f903d0ee2017402584772062160c81d847f1e6e00ec2eb889111b622543ff9037205e0ccc8bb925b0392407c2b4917b0b3a0362025c05d009501162f880210db6) (ReplayFast.packedGroup 6 0x232446f8021004a014c2ed8d0d0a7620bc3ce87530eaa1b4c037805700c601443f581d501c6505489183cd00c20c5c88240538062345c042807f00ca019c1f2907f0cf21c14a0a80a90982106c0c68070808703140188d170b4a23940b488e11046238c46480410086014c03f806500ce50542bd841b279e0202029c53b00b1010e06392e520f64dbc6478c9b162a03f434794b528290106062803117122e1c02084b1242a1e749538b8c808301ac29d8086807f0bb404d801a806f32b465480ad00f9006e00a800b00620634214801b0092025c1f483eb01fa4bec34784a5019211ec9fb40258126016c29d808e8037146c00ac031002a2e9401f92f3006202da00ac5f90722026a006cc81096201e2005c00b006200349799678801b0034018800b0042145428e851b0195003600a800d0062002c02080210b0a1454283851d0a3607ac05d80bd013e33d4060836d079e1b2c00d965d08fe139c497804280370034005804104a600f200ac0310016145472a400d845e00c4077800b801600941ee8025002a002c029866900ba1e143c58771001a4ad4010801b090602d400080e12d06404c2aa90730472085483886af0141006e005802500a61e444998031006e006c02f405d8ce2009600a800b001a4ad401080250be217ec00080532d06404c83980f109fa41c2029c0150016003401fc021256a37ca012c0150016003495a80211be6002c00a92b5001a0084012848100021354003803ba02641248398fa120da069475c40258062002c00a83eb1a1619cc32c802509f224ba012c0150016003449993f700b900363c7803e8017002c018800d0a360122006d2b50042002c188922100b9002e95a8015006217e4362819109c600fc06f84e5004a15c400683af0076002a012c03f0cd2022c3c384e3006206442fc80ed01c22354012403f806206442fc96030b2e58fa01dc483011a05ca005d2b5011a120c1318001002a008401d8407112a1fdc01f800700ba014c1428083001500ee01881910d8a17e4010920701be18a41724015a56a00ec00a80910b560224242803725ee03aa048c9330075022601086e48077008495a86e5006200ea02ec031001e024462485b1188500ee00d800e802b005401885070a364a2c208920302e5005695a80150062003c28a851b0036365c17c401580ba00548fa84550002008405f9257202600ec839901d17d241c200dcba7011216c45d5401580ba008400080150892243c05f9257202600ec8398eb9203a21b4835401580ba00c422b841b020617f412991950026005400d80b302be5afc289836907d60302059c01b006200843e380490f221e143c58c4d019a589c059849c8207008401880bf174e003c044849b0f7a1f145d886911755017691a805c820300c42d040ff894a025a07dc0210402494207bc0f1012900e62c2803881e700c433996031a8d009e0138be0801300c4373878101be039a002cdf30012401480390031f42179472d890d122a22e441f88e92a960014866800119f611e42958ffe81e3012c83840e38652002a025c0e320910046008804a808300440204071802201c2030c01100c10096008802480bf004402f40ef8022107200cc0190275025600880948197004406540ed803205d2075c011051103a6008810a81cf00448ce40e580220702070c0190751037e00c853881b7006419640d98032217206ac01108e1034e00c887a81a3006472440cd8032056a062c01107f5030e0088dc0818300442a440bd802206e205dc0111f6902de0088b1a816b004458b40b180323d02057c0191cd102ae00895268153004456040a780222532052c01913f1028e00c84c8814300644ec409f80222aca04ec0191379026600c8164812f0044163409380222a82048c011152d023e0088a9c81130044538408780222a42042c011152902060088ab480ff004452c407d80222afa03cc011155d01de0088aa880e7004453e406f80222ada035c011151501a60088ac680cf0044562406580222ae2031c0111575016e0088a9a80b3004453d40578022294a028c011154500be0088abc80330064008c021005e0042016c02d17f62ccc5fa402f858a014407380df0c910046003802f058a2774008805114e659e2017c9dd00a200bc5ed405583a63002017c01113ba0b14007805500a22cb406080870f8a59e4017805727c22f6428495c70ada0d4202bcb8100aa2cb41db83cb03562f82017c05100220b144d889dd2cf2021c293802f06dd015602a89dd00220b1407980512cf101560038dd2808f09e438d89cc805f1a1c34586f4804f004453b8b2d17b6009c5c0402b846608dc14f4017804200c402382c72442015c32d91c7056a005c04f88470836177c23b8db1005e2c6c015816322f900be1528021244200c400782ed005e29b45c38b7d2da6238c464931d02622e12017c0210002098c04e8058802f0084023805700620b1c1529221001e0bb420e81f500aa005c314802f0bc617ec00080598cbe103c80980af111641c4ab8901c80af00840189221058e003c8e5841d128e01565368b830b622e1a023c02100a20b140088007045648849049678807f0084910401b89f608c2008c021057e00fc00d805b00a200445ca817d20fe4bcc5ed403f807e08ec00382d7010e277456a804700b6021c02a8aed07c2))) (q (ReplayFast.packedGroup 5 0x59e401340058006002401885fd0ce61964b0184a08007008c0108005000600c42088009002600aca8e84e708f603fc0108023000a000c0128449082200d2012c02100460014001841100260024015951d09ce156428d803100920fac1db96bf0a3a00f4176818d005a17c422a926d1a161c7416d8025014e00ec019402d8042008c0028003082205ca002c3d90675000e0038023007a002400980310042000c23d848124c20f341f583e92d7e38fc01b89430a4e036cb5d802e8007008c01e80130006120c05a93ac8007001c011803d05da0024009803100420cec01583cd07d60fa4a8e8e3f006e250c273852708ee018438f83b300f6266405c8005024651ac0014023800e17e401880092c065afc31484e509c600f40108097007e00b41ec822328b6079400e816d00460cc43d380d7057a2c7c03a9182805b0024009802c807f00c404b800902c6196427284e305da00c425280ef1a9100f60048100806f08a4010802b109e26248c1401d81ba013a004c009002e1e3c00e84110f1619c4334858300621e243658097279e07348e5401d802e00c400e80fd012d007600b8031003a007e3478096803b00243c2878b0f1e005c33886690b0600c425380d3003a025c8c2806c8013005c00f80fb0ce219a401085830012034411385a31139007e010801f12ae149a00fc01701f619a40188049146202ba00bc00b0062008400b40138062008404b801325f6002c00bc3db01ca07d2009c031012e004c97d800a802715b400f8411002e00c42b680370ce635f400983eb1a16580c1e68629012e19641248207057a033c26c802a806f007c2088031012e4bec2fc85f1006b0bb4018802101de00fa00fc03100260f642b680e9004d005e2fe91ef0079004e018856d0042004ca868c9d280a091c5b4927c802715b401896bf0042004c00380d92cb2168401a852724c600da009c031012e15b497d8411002e4bbc2088031012e4becb5f8007037a00c404b8021090e05cc3658f350882004c00f80d50155005e018847f0cb2390c33981730bfa001c9458016807f000492b96832026011201bc0a513121c0a01ac56d00421f441f881fd014a1b8406c8702805f0bb40038031004259e4000804d202600d4835907101e20c72015c021066e006a012c0c5006201040128037195e16944708823005600bc29d806880574b9483d8ca4804b010406280311a2e009403980c700560154651402b8062345c5108bf4804b00c468b8041018a168401f80210b4a238441188530086009406392e520f60a8c9708c59194e090c63383fd048e1b4c2b34025818a00c468b85a511c2214c015891111c6) (q (ReplayFast.packedGroup 4 0x54001850b0a12001c0048031001e02543ca80170186238448881510062003c00380092c9a3664008800d00e2250200bc0070012320463b8b59144201da00ac0071005004e08b8002800f002400280030062008400383d3034257a44ef85fb0bf217f401c40078062025c2c280070017141c00140078012004c00582b70572001c01896bf000a000c0108015002e178c2fc85f10bfa007400c84a7086e47ac0234019800e0014176800309d200c401096790c7600048098eb920e241ac0258028802f001c004800505da000c01880210ce6044c07986592cf2121c00091ef01ba035c92b8d490132404c0ec8eb920e23e840e39200802b120c1ec81e4802700c431485fb0d95002e002802100161ea4b6c400b80060084ade8005057a081c10081df02da120c06e80f501f2082c05181070031002600286fd004200141ed925104021f3433885830006068c6328016800b000c0028031001619a42838671001210d404e84370f9a007c06940098062039c0054005801600c400a84290319000e0018009002a00c42d0800b000a063405886292c065afc0094005800600242fc801a8007000c018800916d217f4b0196bf0ce619640028013812e12948c64005800600141ec85fd23de5802002c003001200140de922902e5001600280090062) (ReplayFast.packedGroup 1 0x979800b000200c40048e3e8003002c004803100265afc003800505da000c0108509001a1da42b6867301b203a42fc85fd0002404c07b400d8026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39547 : (runProg 6 (evenMask 217) (s39547,get4 s39547 0) p39547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h20 h36 h74 h84 h86 h88 h96 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s39547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R Z7151 u74 74),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4408,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5309 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),Z6520,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3594,Z7320,(R (R Z164 u20 20) u36 36)⟩,⟨Z1027,(R (R Z4782 u20 20) u84 84),Z1027,Z1027⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5785 u36 36),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u127 Z2837 127),Z6718,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3827,Z7629,Z353⟩,⟨Z1298,Z4977,Z1298,Z1298⟩,⟨Z2235,Z6057,Z2235,Z2235⟩,⟨Z3013,(R Z6841 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4124 u20 20) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1432 96),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2390,Z6236,Z2390,Z2390⟩,⟨(R u118 Z3208 118),(R Z6994 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3451,Z7190,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4576 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1787 u36 36),(R (R Z5378 u36 36) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,Z6559,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3651,(R Z7363 u104 104),(R u1 Z200 1)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4825,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2024 u104 104),Z5864,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z6740 u74 74),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R Z401 u104 104),Z3866,Z7664,(R Z401 u104 104)⟩,⟨Z1318,Z5056,Z1318,Z1318⟩,⟨(R u108 Z2285 108),Z6099,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3073,Z6880,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4192 u20 20) u84 84) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R (R Z5222 u20 20) u84 84),Z1482,Z1482⟩,⟨Z2469,Z6308,Z2469,Z2469⟩,⟨(R u63 Z3244 63),(R (R Z7046 u74 74) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7227,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4712,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z5517,Z1817,Z1817⟩,⟨Z2694,Z6607,Z2694,Z2694⟩⟩,⟨⟨Z247,Z3704,Z7440,Z247⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4900,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2107 u42 42),Z5938,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2943 113),Z6767,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z465,Z3980,Z7709,Z465⟩,⟨Z1363,(R Z5083 u86 86),Z1363,Z1363⟩,⟨Z2328,(R Z6139 u74 74),Z2328,Z2328⟩,⟨Z3110,Z6913,Z3110,Z3110⟩⟩,⟨⟨Z687,(R (R Z4236 u20 20) u84 84),Z687,Z687⟩,⟨Z1509,(R (R Z5245 u20 20) u84 84),Z1509,Z1509⟩,⟨(R u49 Z2524 49),(R Z6424 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z7096 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R Z7250 u104 104),(R u1 Z104 1)⟩,⟨Z935,Z4755,Z935,Z935⟩,⟨(R Z1893 u38 38),(R Z5671 u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6659,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3759,Z7575,Z300⟩,⟨Z1268,(R (R Z4929 u20 20) u84 84),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6004 u104 104),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z2989 u42 42),Z6815,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4058 u86 86),Z7767,(R u79 Z545 79)⟩,⟨(R Z1392 u95 95),Z5166,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2364,Z6192,Z2364,Z2364⟩,⟨(R u127 Z3153 127),Z6968,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4298 u86 86),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5276 u20 20) u36 36) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6472,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z7119 u74 74),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3399,(R (R Z7157 u74 74) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),Z4448,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5313 u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2597 49),Z6532,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z174,Z3620,Z7334,Z174⟩,⟨Z1048,(R Z4791 u86 86),Z1048,Z1048⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6724 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,Z3831,Z7640,Z366⟩,⟨Z1302,(R Z5018 u36 36),Z1302,Z1302⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6067,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3037 63),Z6850,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4140,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1447,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1447,Z1447⟩,⟨(R u102 Z2394 102),Z6256,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u118 Z3217 118),(R Z7018 u104 104),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7198,(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4632,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1796,(R Z5393 u86 86),Z1796,Z1796⟩,⟨(R Z2668 u36 36),Z6571,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3666,Z7423,(R u1 Z211 1)⟩,⟨Z1148,(R Z4864 u36 36),Z1148,Z1148⟩,⟨Z2029,Z5869,Z2029,Z2029⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6745 u74 74),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R Z7672 u104 104),(R u1 Z414 1)⟩,⟨Z1325,(R (R Z5060 u20 20) u84 84),Z1325,Z1325⟩,⟨Z2295,(R Z6108 u74 74),Z2295,Z2295⟩,⟨Z3084,(R Z6889 u74 74),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4200 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,(R (R Z5230 u20 20) u84 84),Z1492,Z1492⟩,⟨(R Z2479 u44 44),Z6316,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7056 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R Z7231 u104 104),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),Z4732,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1852 108),(R Z5547 u36 36),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2698 u84 84),Z6619,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z268,Z3719,Z7465,Z268⟩,⟨Z1235,(R (R Z4904 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u106 Z2113 106),(R Z5960 u74 74),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2953 113),Z6782,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3996,(R Z7717 u104 104),(R Z482 u42 42)⟩,⟨Z1369,Z5107,Z1369,Z1369⟩,⟨Z2339,(R Z6147 u74 74),Z2339,Z2339⟩,⟨(R u108 Z3114 108),Z6921,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z691,(R (R Z4244 u20 20) u84 84),Z691,Z691⟩,⟨Z1519,(R (R Z5252 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z6440,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R Z7104 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,Z7256,(R u65 Z118 65)⟩,⟨(R Z941 u20 20),Z4765,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5762 u36 36),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6671,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3763,Z7584,(R u15 Z318 15)⟩,⟨Z1286,(R (R Z4934 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨(R u106 Z2994 106),(R Z6822 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4072,(R Z7819 u104 104),(R u79 Z556 79)⟩,⟨Z1398,Z5171,Z1398,Z1398⟩,⟨(R (R Z2374 u38 38) u42 42),Z6200,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),Z6973,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4308 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5289 u20 20) u84 84),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2545 49),Z6491,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R Z7124 u74 74),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R Z7171 u74 74),(R u1 Z18 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4484,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5335 u86 86),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3637,Z7340,(R Z188 u84 84)⟩,⟨(R Z1074 u86 86),(R Z4798 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1989,Z5833,Z1989,Z1989⟩,⟨Z2855,Z6730,Z2855,Z2855⟩⟩,⟨⟨(R Z378 u24 24),Z3847,(R Z7645 u104 104),(R Z378 u24 24)⟩,⟨Z1306,Z5035,Z1306,Z1306⟩,⟨(R u108 Z2276 108),(R Z6075 u104 104),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3051 127),Z6862,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4168,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1468,(R (R Z5209 u20 20) u84 84),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6267 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3223 118),(R Z7037 u74 74),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7217,(R u1 Z37 1)⟩,⟨Z811,Z4678,Z811,Z811⟩,⟨Z1800,(R Z5408 u86 86),Z1800,Z1800⟩,⟨(R (R Z2672 u20 20) u36 36),Z6580,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R Z7427 u104 104),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),Z4878,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2050,(R Z5882 u74 74),Z2050,Z2050⟩,⟨(R u49 Z2920 49),Z6752,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7689,(R u65 Z446 65)⟩,⟨(R Z1335 u74 74),(R (R Z5067 u20 20) u84 84),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2304,(R Z6121 u74 74),Z2304,Z2304⟩,⟨(R Z3096 u44 44),(R Z6898 u74 74),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z671,(R (R (R Z4214 u20 20) u36 36) u84 84),Z671,Z671⟩,⟨(R Z1496 u95 95),(R (R Z5234 u20 20) u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2510 49),Z6336,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R Z7070 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z7237,Z88⟩,⟨Z889,Z4743,Z889,Z889⟩,⟨(R u108 Z1859 108),Z5563,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2717 49),(R Z6631 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3737,(R Z7473 u104 104),(R Z272 u38 38)⟩,⟨Z1256,Z4917,Z1256,Z1256⟩,⟨Z2121,Z5984,Z2121,Z2121⟩,⟨Z2961,Z6787,Z2961,Z2961⟩⟩,⟨⟨Z512,Z4028,Z7738,Z512⟩,⟨Z1376,Z5112,Z1376,Z1376⟩,⟨Z2343,(R Z6160 u74 74),Z2343,Z2343⟩,⟨Z3124,Z6936,Z3124,Z3124⟩⟩,⟨⟨Z696,(R (R Z4252 u20 20) u84 84),Z696,Z696⟩,⟨(R u96 Z1530 96),(R (R Z5256 u20 20) u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2532 113),Z6456,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7109 u74 74),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R Z7275 u104 104),(R u65 Z129 65)⟩,⟨Z963,(R (R Z4770 u20 20) u84 84),Z963,Z963⟩,⟨(R u102 Z1906 102),(R Z5767 u36 36),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6699,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3774,Z7591,(R u79 Z334 79)⟩,⟨Z1290,(R (R Z4942 u36 36) u86 86),Z1290,Z1290⟩,⟨(R Z2211 u44 44),Z6028,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3002,Z6828,Z3002,Z3002⟩⟩,⟨⟨Z567,Z4100,(R Z7831 u104 104),Z567⟩,⟨(R Z1418 u20 20),Z5184,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u106 Z2381 106),(R Z6208 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3177,Z6979,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R Z4332 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5300 u20 20) u84 84),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6499,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3353,(R Z7129 u74 74),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z7177,(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z4512,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5346 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2633 113),Z6547,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3644,Z7350,(R Z192 u84 84)⟩,⟨Z1084,Z4818,Z1084,Z1084⟩,⟨Z2001,Z5853,Z2001,Z2001⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6736 u74 74),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z390,Z3858,(R Z7653 u104 104),Z390⟩,⟨Z1312,Z5050,Z1312,Z1312⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6087,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3062 127),Z6870,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4184,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1478,(R (R Z5218 u20 20) u84 84),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6280,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7042 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7221,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4696,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1812,Z5427,Z1812,Z1812⟩,⟨Z2681,Z6599,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z7433,(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z4893,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5910,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),(R Z6757 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3902,Z7694,(R u65 Z452 65)⟩,⟨(R Z1339 u74 74),(R (R Z5071 u20 20) u84 84),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2318,(R Z6128 u74 74),Z2318,Z2318⟩,⟨(R u108 Z3105 108),Z6905,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z680,(R (R Z4230 u20 20) u84 84),Z680,Z680⟩,⟨Z1505,(R (R Z5241 u20 20) u84 84),Z1505,Z1505⟩,⟨(R u49 Z2516 49),Z6404,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7075 u74 74) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3533,Z7245,(R u1 Z92 1)⟩,⟨(R Z914 u84 84),Z4750,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1871,Z5578,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6643 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u102 Z286 102),Z3745,Z7569,(R u102 Z286 102)⟩,⟨Z1262,(R (R Z4923 u20 20) u84 84),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5996,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2978,Z6807,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z531 15),Z4048,(R Z7750 u104 104),(R u15 Z531 15)⟩,⟨Z1387,(R Z5153 u36 36),Z1387,Z1387⟩,⟨Z2348,Z6175,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6943,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z711,(R (R Z4276 u36 36) u86 86),Z711,Z711⟩,⟨(R u96 Z1538 96),(R (R (R Z5272 u20 20) u36 36) u84 84),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2536 113),Z6464,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R Z7114 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z146,Z3585,Z7289,Z146⟩,⟨(R Z967 u84 84),(R (R Z4776 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1957 102),(R Z5781 u36 36),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),(R Z6713 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,Z7611,(R u79 Z343 79)⟩,⟨Z1294,Z4971,Z1294,Z1294⟩,⟨(R u108 Z2218 108),Z6040,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z3008 106),Z6833,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z577,Z4116,Z577,Z577⟩,⟨Z1424,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1424,Z1424⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6223,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3199 u54 54),(R Z6985 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z739 15),Z4368,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5305 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6507 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3372,(R Z7136 u74 74),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,(R (R Z7152 u74 74) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4412,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5310 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6523,Z2594,Z2594⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3595,Z7331,(R (R Z165 u20 20) u36 36)⟩,⟨Z1037,(R (R Z4783 u20 20) u84 84),Z1037,Z1037⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z5786 u36 36),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u127 Z2840 127),Z6719,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z354,Z3828,Z7631,Z354⟩,⟨Z1299,Z4978,Z1299,Z1299⟩,⟨Z2241,Z6060,Z2241,Z2241⟩,⟨Z3018,Z6844,Z3018,Z3018⟩⟩,⟨⟨(R Z589 u44 44),(R Z4128 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 Z1433 96),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6244,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u118 Z3211 118),Z6997,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3452,Z7191,(R u65 Z27 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4578 u36 36),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1788 u36 36),(R (R Z5379 u36 36) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z6560,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3661,Z7411,(R u1 Z201 1)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4844,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z2025 u104 104),Z5865,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 Z2886 118),(R (R Z6741 u74 74) u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z406,Z3868,(R Z7667 u104 104),Z406⟩,⟨Z1319,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1319,Z1319⟩,⟨(R u108 Z2286 108),Z6100,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3075,(R Z6884 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4194 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1483,(R (R Z5223 u20 20) u84 84),Z1483,Z1483⟩,⟨(R Z2475 u44 44),Z6311,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3247 63),(R Z7049 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z7228,(R u65 Z62 65)⟩,⟨Z864,Z4716,Z864,Z864⟩,⟨(R u108 Z1846 108),(R Z5543 u36 36),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2695 u84 84),Z6608,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z250,Z3706,Z7441,Z250⟩,⟨(R u88 Z1218 88),Z4901,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),Z5942,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2946 113),Z6768,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z470,(R (R Z3982 u20 20) u84 84),(R Z7712 u104 104),Z470⟩,⟨Z1364,(R Z5084 u86 86),Z1364,Z1364⟩,⟨Z2329,(R Z6140 u74 74),Z2329,Z2329⟩,⟨(R u108 Z3111 108),Z6914,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z688,(R (R Z4238 u20 20) u84 84),Z688,Z688⟩,⟨Z1510,(R (R Z5246 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6428,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z7097 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3543,Z7251,(R u65 Z115 65)⟩,⟨(R Z938 u20 20),(R Z4758 u36 36),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1894 u38 38),Z5683,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6660,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3760,Z7577,(R u15 Z308 15)⟩,⟨Z1282,(R (R Z4931 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6008,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z2990 u42 42),Z6817,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4060 u86 86),(R Z7778 u104 104),(R u79 Z550 79)⟩,⟨(R Z1393 u95 95),Z5167,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6195,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),Z6970,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z721,(R Z4300 u86 86),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5286 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6480,Z2541,Z2541⟩,⟨Z3325,(R Z7120 u74 74),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7159 u74 74),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4456,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5328 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),Z6535,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z178,Z3632,Z7335,Z178⟩,⟨(R Z1070 u86 86),(R Z4794 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,Z5824,Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6725,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3832,Z7642,(R Z374 u24 24)⟩,⟨Z1303,(R Z5020 u36 36),Z1303,Z1303⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6068,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3045 127),Z6852,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4144,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1452,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1452,Z1452⟩,⟨Z2401,Z6259,Z2401,Z2401⟩,⟨(R u118 Z3218 118),(R Z7019 u104 104),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7199,(R u65 Z34 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4636,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1797,(R Z5394 u86 86),Z1797,Z1797⟩,⟨(R Z2669 u20 20),Z6572,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z212 1),Z3670,Z7424,(R u1 Z212 1)⟩,⟨(R Z1151 u24 24),(R Z4865 u36 36),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2038,Z5870,Z2038,Z2038⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6747 u74 74),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,Z7675,(R u1 Z415 1)⟩,⟨Z1327,(R (R Z5061 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2300,(R Z6111 u74 74),Z2300,Z2300⟩,⟨Z3086,(R Z6890 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4202 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1493,(R (R Z5231 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u108 Z2492 108),(R Z6323 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3251 127),(R Z7057 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,Z7232,(R u65 Z68 65)⟩,⟨(R Z886 u20 20),Z4733,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u108 Z1853 108),(R Z5548 u36 36),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2699 u84 84),Z6620,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R Z269 u38 38),Z3722,Z7467,(R Z269 u38 38)⟩,⟨Z1236,Z4907,Z1236,Z1236⟩,⟨(R u106 Z2115 106),Z5964,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2955 113),Z6783,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4012 u36 36),Z7720,(R Z483 u42 42)⟩,⟨Z1370,Z5109,Z1370,Z1370⟩,⟨Z2340,(R Z6148 u74 74),Z2340,Z2340⟩,⟨Z3115,(R Z6925 u104 104),Z3115,Z3115⟩⟩,⟨⟨Z692,(R (R Z4246 u20 20) u84 84),Z692,Z692⟩,⟨Z1520,(R (R Z5253 u20 20) u84 84),Z1520,Z1520⟩,⟨(R u113 Z2529 113),Z6448,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),(R Z7106 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,(R Z7258 u104 104),(R u65 Z126 65)⟩,⟨Z960,Z4766,Z960,Z960⟩,⟨(R u102 Z1900 102),(R Z5763 u36 36),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u118 Z2790 118),Z6672,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3764,Z7585,(R u15 Z320 15)⟩,⟨Z1287,(R (R Z4935 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2203,Z6019,Z2203,Z2203⟩,⟨(R u106 Z2997 106),Z6823,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4076,(R Z7820 u104 104),(R u79 Z557 79)⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨(R u102 Z2376 102),Z6203,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3165 127),Z6974,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4316,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5290 u20 20) u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2549 49),Z6492,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3335,(R Z7125 u74 74),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z7173,(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4492,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1750 102),(R Z5336 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2623 113),(R Z6541 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z189,Z3639,Z7342,Z189⟩,⟨Z1075,(R Z4803 u36 36),Z1075,Z1075⟩,⟨Z1990,Z5834,Z1990,Z1990⟩,⟨Z2859,(R Z6731 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R Z379 u24 24),Z3848,Z7646,(R Z379 u24 24)⟩,⟨Z1307,Z5047,Z1307,Z1307⟩,⟨(R u108 Z2277 108),(R Z6076 u104 104),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3056 127),(R Z6863 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4172,Z618,Z618⟩,⟨Z1469,(R (R Z5210 u20 20) u84 84),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6268 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,(R Z7038 u74 74),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z7218,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4680,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1801,(R Z5411 u86 86),Z1801,Z1801⟩,⟨(R (R Z2673 u20 20) u36 36),Z6587,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3690,Z7428,(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),Z4881,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5886,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),Z6753,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R Z7690 u104 104),(R u65 Z447 65)⟩,⟨Z1336,(R (R Z5068 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2312,(R Z6124 u74 74),Z2312,Z2312⟩,⟨(R Z3097 u44 44),(R Z6900 u74 74),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z676,(R (R (R Z4216 u20 20) u36 36) u84 84),Z676,Z676⟩,⟨(R Z1497 u95 95),(R (R Z5235 u20 20) u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2511 49),Z6339,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z7071 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z7238,(R u1 Z89 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4746,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1860,Z5565,Z1860,Z1860⟩,⟨(R u49 Z2719 49),(R Z6632 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3739,Z7476,(R Z273 u38 38)⟩,⟨Z1259,Z4920,Z1259,Z1259⟩,⟨Z2135,Z5988,Z2135,Z2135⟩,⟨Z2965,Z6789,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),Z4032,(R Z7741 u104 104),(R u15 Z518 15)⟩,⟨Z1381,(R Z5128 u36 36),Z1381,Z1381⟩,⟨Z2344,(R Z6167 u74 74),Z2344,Z2344⟩,⟨(R u63 Z3125 63),Z6938,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z697,(R Z4256 u86 86),Z697,Z697⟩,⟨Z1532,(R (R Z5257 u20 20) u84 84),Z1532,Z1532⟩,⟨(R u113 Z2533 113),Z6459,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R Z7110 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R Z7277 u104 104),(R u65 Z130 65)⟩,⟨(R Z964 u84 84),(R (R Z4771 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,(R Z5774 u36 36),Z1911,Z1911⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6700,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3793,Z7594,(R u79 Z335 79)⟩,⟨Z1291,(R Z4950 u86 86),Z1291,Z1291⟩,⟨(R Z2212 u44 44),(R Z6032 u74 74),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3003 106),Z6829,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z568,Z4104,Z568,Z568⟩,⟨(R (R Z1420 u20 20) u32 32),Z5187,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u102 Z2382 102),Z6211,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3184,Z6981,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z732 15),Z4348,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,(R (R Z5302 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2569 113),Z6500,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3355,(R (R Z7130 u74 74) u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z7178,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4560 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R (R Z5353 u36 36) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6548,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3645,Z7352,(R Z193 u84 84)⟩,⟨Z1093,Z4821,Z1093,Z1093⟩,⟨Z2002,Z5854,Z2002,Z2002⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6737 u74 74),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z391 88),Z3860,Z7657,(R u88 Z391 88)⟩,⟨Z1314,Z5051,Z1314,Z1314⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6088,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3063 127),Z6871,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4185,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,(R (R Z5219 u20 20) u84 84),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6284,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7043 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,Z7223,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4700,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1813,(R Z5433 u36 36),Z1813,Z1813⟩,⟨Z2684,Z6600,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3699,Z7434,(R u65 Z238 65)⟩,⟨Z1171,Z4895,Z1171,Z1171⟩,⟨Z2083,Z5914,Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z6758,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z3907 u20 20) u84 84),Z7696,(R Z455 u74 74)⟩,⟨(R Z1340 u74 74),(R (R Z5072 u20 20) u84 84),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2319,(R Z6131 u74 74),Z2319,Z2319⟩,⟨Z3106,Z6906,Z3106,Z3106⟩⟩,⟨⟨Z682,(R (R Z4231 u20 20) u84 84),Z682,Z682⟩,⟨Z1506,(R (R Z5242 u20 20) u84 84),Z1506,Z1506⟩,⟨(R u49 Z2517 49),Z6408,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),(R Z7079 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,Z7247,(R u1 Z100 1)⟩,⟨(R Z915 u86 86),(R (R Z4751 u20 20) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1885,Z5581,Z1885,Z1885⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6644 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u102 Z288 102),Z3746,Z7570,(R u102 Z288 102)⟩,⟨Z1264,(R (R Z4924 u20 20) u84 84),Z1264,Z1264⟩,⟨(R u106 Z2167 106),Z5999,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2986 u42 42),Z6808,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),Z4052,(R Z7751 u104 104),(R u79 Z539 79)⟩,⟨(R Z1388 u95 95),(R Z5154 u36 36),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2351,Z6176,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6959,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z717,(R Z4284 u86 86),Z717,Z717⟩,⟨(R u96 Z1539 96),(R (R (R Z5273 u20 20) u36 36) u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2537 113),(R Z6467 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z7115 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z152,Z3586,Z7291,Z152⟩,⟨Z1023,(R (R Z4779 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5782 u36 36),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u63 Z2821 63),Z6714,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3800,(R Z7617 u104 104),(R u79 Z344 79)⟩,⟨Z1295,Z4974,Z1295,Z1295⟩,⟨(R u108 Z2223 108),Z6043,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3009,Z6835,Z3009,Z3009⟩⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,⟨(R u96 Z1426 96),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2386 106),Z6224,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3200,Z6988,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),(R Z4384 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5306 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6508 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3375,(R (R Z7138 u74 74) u104 104),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R (R Z7154 u74 74) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z4432 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R (R Z5311 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z6524,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3596,Z7332,(R (R Z167 u20 20) u36 36)⟩,⟨Z1044,(R Z4785 u86 86),Z1044,Z1044⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5787 u36 36),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u127 Z2841 127),Z6720,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z360,Z3829,Z7633,Z360⟩,⟨Z1300,(R Z4992 u36 36),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6063,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3024 63),Z6845,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4132,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1439 96),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6248,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u118 Z3212 118),(R Z7002 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7192,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z4580 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1789 u36 36),(R (R Z5381 u36 36) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,Z6567,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z206 1),Z3663,Z7412,(R u1 Z206 1)⟩,⟨Z1129,(R Z4860 u36 36),Z1129,Z1129⟩,⟨(R Z2027 u104 104),Z5866,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6742 u74 74),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R Z7669 u104 104),(R u1 Z408 1)⟩,⟨Z1321,(R (R Z5058 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u108 Z2288 108),(R Z6104 u74 74),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3080,(R Z6886 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4196 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1490,Z1490⟩,⟨(R Z2477 u44 44),Z6312,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R Z7050 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7229,(R u65 Z64 65)⟩,⟨Z881,Z4718,Z881,Z881⟩,⟨Z1847,(R Z5545 u36 36),Z1847,Z1847⟩,⟨(R Z2696 u84 84),Z6615,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z255,Z3716,Z7443,Z255⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4902,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2110 106),Z5956,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2947 113),Z6773,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z471,(R (R Z3984 u20 20) u84 84),(R Z7714 u104 104),Z471⟩,⟨Z1366,(R Z5087 u86 86),Z1366,Z1366⟩,⟨Z2331,(R (R Z6143 u74 74) u104 104),Z2331,Z2331⟩,⟨Z3112,Z6917,Z3112,Z3112⟩⟩,⟨⟨Z689,(R (R Z4240 u20 20) u84 84),Z689,Z689⟩,⟨Z1517,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1517,Z1517⟩,⟨(R u113 Z2526 113),Z6436,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R (R Z7100 u74 74) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,Z7253,(R u65 Z116 65)⟩,⟨(R Z939 u20 20),Z4760,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1896 u38 38),Z5694,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u118 Z2781 118),Z6663,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3761,Z7578,(R u15 Z309 15)⟩,⟨Z1283,(R (R Z4932 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6013,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z2991 u42 42),Z6818,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),Z4064,(R Z7781 u104 104),(R u79 Z551 79)⟩,⟨Z1394,Z5168,Z1394,Z1394⟩,⟨(R (R Z2370 u38 38) u42 42),Z6196,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),Z6971,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4304 u86 86),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5287 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6481,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R Z7121 u74 74) u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7162 u74 74),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4468,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5330 u36 36) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z180,Z3633,(R Z7336 u104 104),Z180⟩,⟨(R Z1071 u86 86),(R Z4795 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1980,Z5828,Z1980,Z1980⟩,⟨(R u127 Z2850 127),Z6727,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3842,Z7643,(R Z376 u24 24)⟩,⟨Z1304,Z5032,Z1304,Z1304⟩,⟨(R u108 Z2273 108),Z6071,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3049 127),Z6857,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4152 u36 36),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1456,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6260,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u118 Z3220 118),(R Z7021 u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7215,Z35⟩,⟨(R u79 Z793 79),Z4648,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1798,(R Z5396 u86 86),Z1798,Z1798⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6575 u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3680,Z7425,(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z4866 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2039,Z5871,Z2039,Z2039⟩,⟨(R u88 Z2903 88),Z6749,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z424 1),Z3879,Z7682,(R u1 Z424 1)⟩,⟨Z1329,(R (R (R Z5063 u20 20) u36 36) u84 84),Z1329,Z1329⟩,⟨Z2302,(R Z6112 u74 74),Z2302,Z2302⟩,⟨(R Z3094 u44 44),(R Z6891 u74 74),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4204 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1494 u95 95),(R (R Z5232 u20 20) u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2504 u104 104),Z6327,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3253 127),(R Z7058 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7234,(R u65 Z71 65)⟩,⟨(R Z887 u20 20),(R (R Z4734 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1854,Z5560,Z1854,Z1854⟩,⟨Z2700,Z6627,Z2700,Z2700⟩⟩,⟨⟨(R Z270 u38 38),Z3724,(R Z7470 u104 104),(R Z270 u38 38)⟩,⟨Z1238,(R Z4911 u36 36),Z1238,Z1238⟩,⟨(R u106 Z2116 106),Z5968,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2956 113),Z6785,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4017,Z7727,(R Z484 u42 42)⟩,⟨Z1371,Z5110,Z1371,Z1371⟩,⟨Z2341,(R Z6156 u74 74),Z2341,Z2341⟩,⟨(R u108 Z3117 108),Z6933,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z694,(R (R Z4248 u20 20) u84 84),Z694,Z694⟩,⟨(R u96 Z1527 96),(R (R Z5254 u20 20) u84 84),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2530 113),Z6452,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7107 u74 74),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R Z7272 u104 104),(R u65 Z127 65)⟩,⟨Z961,(R (R (R Z4768 u20 20) u84 84) u86 86),Z961,Z961⟩,⟨(R u102 Z1901 102),(R Z5764 u36 36),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6691,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3765,Z7587,(R u79 Z328 79)⟩,⟨Z1288,(R (R Z4936 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2204,Z6020,Z2204,Z2204⟩,⟨Z2998,Z6825,Z2998,Z2998⟩⟩,⟨⟨Z562,(R Z4084 u36 36),(R Z7827 u104 104),Z562⟩,⟨Z1410,Z5179,Z1410,Z1410⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6204,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3166 127),(R Z6975 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4320,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5291 u20 20) u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2550 49),Z6495,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,(R Z7127 u74 74),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z7175,(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4496,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1751 102),(R Z5337 u86 86),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2624 113),(R Z6543 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3641,Z7343,(R Z190 u84 84)⟩,⟨Z1081,Z4812,Z1081,Z1081⟩,⟨Z1993,Z5835,Z1993,Z1993⟩,⟨Z2865,(R Z6732 u74 74),Z2865,Z2865⟩⟩,⟨⟨(R u88 Z382 88),Z3849,Z7648,(R u88 Z382 88)⟩,⟨Z1308,Z5048,Z1308,Z1308⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6079,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6865 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4176,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,(R (R (R Z5212 u20 20) u36 36) u84 84),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6271,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7040 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7219,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4684,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5412 u86 86),Z1808,Z1808⟩,⟨Z2678,Z6588,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3691,Z7430,(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),Z4882,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5890,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),Z6754,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7691,(R u65 Z449 65)⟩,⟨(R Z1337 u74 74),(R (R Z5069 u20 20) u84 84),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2313,(R Z6125 u74 74),Z2313,Z2313⟩,⟨(R u108 Z3100 108),Z6901,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z677,(R (R Z4222 u20 20) u84 84),Z677,Z677⟩,⟨(R Z1499 u95 95),(R (R (R Z5237 u20 20) u36 36) u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2514 49),Z6340,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R Z7072 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3530,(R Z7241 u104 104),(R u1 Z90 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4747,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u108 Z1864 108),Z5573,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6639 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u102 Z277 102),Z3741,Z7567,(R u102 Z277 102)⟩,⟨Z1260,(R (R (R Z4921 u20 20) u84 84) u86 86),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5991,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2966,Z6792,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z519 15),Z4036,Z7745,(R u15 Z519 15)⟩,⟨Z1382,(R Z5149 u36 36),Z1382,Z1382⟩,⟨Z2345,(R Z6168 u74 74),Z2345,Z2345⟩,⟨(R u63 Z3126 63),(R Z6939 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z705,(R Z4264 u86 86),Z705,Z705⟩,⟨Z1533,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1533,Z1533⟩,⟨(R u113 Z2534 113),Z6460,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7111 u74 74) u104 104),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3579,Z7280,Z139⟩,⟨(R Z965 u84 84),(R (R Z4772 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,(R Z5776 u36 36),Z1923,Z1923⟩,⟨Z2806,Z6707,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3794,Z7596,(R u79 Z340 79)⟩,⟨Z1292,(R Z4956 u36 36),Z1292,Z1292⟩,⟨(R Z2214 u44 44),Z6036,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3005 106),Z6831,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z573,Z4108,Z573,Z573⟩,⟨(R u96 Z1421 96),Z5189,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u102 Z2383 102),Z6212,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3196,Z6982,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z734 15),Z4352,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5303 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6503,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R Z7131 u74 74),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3437,(R Z7181 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4568 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1783,(R Z5359 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6555,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3647,(R Z7355 u104 104),Z194⟩,⟨(R Z1097 u24 24),Z4822,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2015,Z5858,Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6738 u74 74),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z393 88),Z3861,Z7659,(R u88 Z393 88)⟩,⟨Z1315,Z5052,Z1315,Z1315⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6091,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3068,Z6873,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),Z4188,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,(R (R Z5220 u20 20) u84 84),Z1480,Z1480⟩,⟨Z2454,Z6292,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R Z7044 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z7224,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4704,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1814,Z5495,Z1814,Z1814⟩,⟨Z2687,(R Z6603 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z239 65),Z3701,Z7436,(R u65 Z239 65)⟩,⟨(R Z1181 u95 95),Z4896,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2104 u42 42),Z5918,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2932 49),Z6760,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z460,Z3918,(R Z7698 u104 104),Z460⟩,⟨Z1341,(R Z5074 u86 86),Z1341,Z1341⟩,⟨Z2326,(R Z6132 u74 74),Z2326,Z2326⟩,⟨(R u108 Z3107 108),Z6907,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z684,(R (R Z4232 u20 20) u84 84),Z684,Z684⟩,⟨Z1507,(R (R Z5243 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z6412,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z7081 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3538,Z7248,(R u1 Z101 1)⟩,⟨Z917,Z4753,Z917,Z917⟩,⟨Z1887,Z5583,Z1887,Z1887⟩,⟨(R u113 Z2739 113),(R Z6651 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3756,(R Z7571 u104 104),(R u102 Z291 102)⟩,⟨Z1265,(R (R Z4925 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u106 Z2168 106),Z6000,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2987,(R Z6811 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4054 u20 20) u84 84),(R Z7753 u104 104),(R u79 Z543 79)⟩,⟨(R Z1389 u95 95),(R Z5155 u36 36),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2352,Z6184,Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6960,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4292 u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1542 96),(R (R (R Z5274 u20 20) u36 36) u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2538 113),(R Z6468 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z7117 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3589,Z7295,(R Z162 u20 20)⟩,⟨Z1025,(R (R Z4780 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u102 Z1959 102),(R Z5783 u36 36),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2826 63),Z6715,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,Z7622,(R u79 Z346 79)⟩,⟨Z1296,Z4975,Z1296,Z1296⟩,⟨(R u108 Z2224 108),Z6052,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u106 Z3010 106),Z6836,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z582,(R (R Z4121 u20 20) u84 84),Z582,Z582⟩,⟨(R u96 Z1427 96),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2387 106),Z6231,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3201 u54 54),Z6989,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z742 79),Z4392,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5307 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6511,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3378,(R Z7144 u74 74),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3397,(R (R Z7155 u74 74) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z748 79),Z4440,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5312 u20 20) u84 84),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2596 49),Z6531,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z172,Z3613,Z7333,Z172⟩,⟨Z1046,(R (R Z4789 u36 36) u86 86),Z1046,Z1046⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5788 u36 36),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2846 127),Z6721,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z364,Z3830,(R Z7636 u104 104),Z364⟩,⟨Z1301,(R Z5013 u36 36),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6064,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3025 63),Z6847,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4136,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1444 u84 84),(R (R (R Z5204 u20 20) u84 84) u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2393 106),Z6252,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u118 Z3214 118),(R Z7016 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R Z7195 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z789 79),Z4628,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1791,(R Z5392 u86 86),Z1791,Z1791⟩,⟨Z2658,Z6568,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z207 1),Z3665,Z7422,(R u1 Z207 1)⟩,⟨Z1142,(R Z4863 u36 36),Z1142,Z1142⟩,⟨(R Z2028 u104 104),Z5867,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2892 88),(R Z6744 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3874,(R Z7670 u104 104),(R u1 Z411 1)⟩,⟨Z1323,(R (R Z5059 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u108 Z2293 108),(R Z6107 u74 74),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3082,(R Z6888 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4198 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R (R Z5227 u20 20) u84 84),Z1491,Z1491⟩,⟨Z2478,Z6315,Z2478,Z2478⟩,⟨(R u127 Z3249 127),(R Z7052 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,Z7230,(R u65 Z65 65)⟩,⟨Z882,Z4720,Z882,Z882⟩,⟨Z1848,(R Z5546 u36 36),Z1848,Z1848⟩,⟨(R Z2697 u84 84),Z6616,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z261,Z3718,(R Z7446 u104 104),Z261⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4903,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2112 106),(R Z5959 u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2952 113),Z6780,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z481 u42 42),(R Z3988 u86 86),(R Z7715 u104 104),(R Z481 u42 42)⟩,⟨Z1367,(R Z5105 u36 36),Z1367,Z1367⟩,⟨Z2338,(R (R Z6144 u74 74) u104 104),Z2338,Z2338⟩,⟨(R u108 Z3113 108),Z6920,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z690,(R (R Z4242 u20 20) u84 84),Z690,Z690⟩,⟨Z1518,(R (R Z5250 u20 20) u84 84),Z1518,Z1518⟩,⟨(R u113 Z2527 113),Z6439,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R Z7103 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,Z7254,(R u65 Z117 65)⟩,⟨(R Z940 u20 20),Z4764,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z5699,Z1897,Z1897⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6664,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3762,(R Z7581 u104 104),(R u15 Z315 15)⟩,⟨Z1285,(R (R Z4933 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6015,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z2992,Z6819,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),Z4068,(R Z7799 u104 104),(R u79 Z555 79)⟩,⟨Z1397,Z5169,Z1397,Z1397⟩,⟨(R (R Z2373 u38 38) u42 42),Z6199,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),Z6972,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4306 u86 86),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5288 u20 20) u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2544 49),Z6484,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z7122 u74 74),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,(R Z7169 u74 74),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R Z4476 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5332 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z185,Z3635,Z7339,Z185⟩,⟨(R Z1072 u86 86),(R Z4796 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1984,Z5829,Z1984,Z1984⟩,⟨(R u127 Z2852 127),Z6728,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3843,Z7644,(R Z377 u24 24)⟩,⟨Z1305,Z5033,Z1305,Z1305⟩,⟨(R u108 Z2275 108),Z6072,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3050 127),Z6859,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4160,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1465,(R (R Z5208 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6264,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u118 Z3221 118),Z7024,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,Z7216,(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4676,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1799,(R Z5404 u86 86),Z1799,Z1799⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6576 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,Z7426,(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z4867 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2040,Z5872,Z2040,Z2040⟩,⟨Z2912,Z6751,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z3880,Z7686,(R u1 Z426 1)⟩,⟨Z1332,(R (R Z5065 u20 20) u84 84),Z1332,Z1332⟩,⟨Z2303,(R Z6120 u74 74),Z2303,Z2303⟩,⟨(R Z3095 u44 44),(R (R Z6894 u74 74) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z669,(R (R Z4206 u20 20) u84 84),Z669,Z669⟩,⟨(R Z1495 u95 95),(R (R Z5233 u20 20) u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2509 49),Z6335,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R Z7067 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3525,Z7235,(R Z87 u74 74)⟩,⟨(R Z888 u20 20),(R Z4741 u36 36),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 Z1858 108),Z5562,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2712 49),Z6628,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3733,(R Z7471 u104 104),(R Z271 u38 38)⟩,⟨Z1239,Z4916,Z1239,Z1239⟩,⟨(R u106 Z2119 106),Z5980,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2958 113),(R Z6786 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z485 u42 42),Z4020,(R Z7734 u104 104),(R Z485 u42 42)⟩,⟨Z1375,Z5111,Z1375,Z1375⟩,⟨Z2342,(R Z6159 u74 74),Z2342,Z2342⟩,⟨Z3119,Z6934,Z3119,Z3119⟩⟩,⟨⟨Z695,(R (R Z4250 u20 20) u84 84),Z695,Z695⟩,⟨(R u96 Z1529 96),(R (R Z5255 u20 20) u84 84),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2531 113),Z6455,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z7108 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R Z7274 u104 104),(R u65 Z128 65)⟩,⟨Z962,(R (R Z4769 u20 20) u84 84),Z962,Z962⟩,⟨(R u102 Z1905 102),(R Z5765 u36 36),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6692,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R Z7590 u104 104),(R u79 Z331 79)⟩,⟨Z1289,(R Z4938 u86 86),Z1289,Z1289⟩,⟨(R Z2210 u44 44),Z6027,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z3001 106),Z6826,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z565,Z4098,(R Z7829 u104 104),Z565⟩,⟨(R (R Z1415 u20 20) u32 32),Z5183,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u106 Z2380 106),(R Z6207 u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3175,Z6976,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),Z4324,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5299 u20 20) u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2551 49),Z6496,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R Z7128 u74 74),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,Z7176,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4508,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5339 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2632 113),(R Z6544 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3642,(R Z7346 u104 104),(R Z191 u84 84)⟩,⟨Z1082,(R Z4816 u36 36),Z1082,Z1082⟩,⟨Z1996,Z5836,Z1996,Z1996⟩,⟨Z2876,(R Z6733 u74 74),Z2876,Z2876⟩⟩,⟨⟨(R u88 Z385 88),Z3854,Z7649,(R u88 Z385 88)⟩,⟨Z1311,Z5049,Z1311,Z1311⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6080,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6868 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4180,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R (R Z5214 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6272,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7041 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7220 u104 104),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4692,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5414 u86 86),Z1809,Z1809⟩,⟨Z2679,Z6592,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z232 65),Z3692,Z7431,(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),Z4889,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5906,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2927 49),Z6756,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7693,(R u65 Z450 65)⟩,⟨(R Z1338 u74 74),(R (R Z5070 u20 20) u84 84),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2315,(R Z6127 u74 74),Z2315,Z2315⟩,⟨Z3101,Z6904,Z3101,Z3101⟩⟩,⟨⟨Z678,(R (R Z4224 u20 20) u84 84),Z678,Z678⟩,⟨Z1500,(R (R Z5239 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6348,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R Z7074 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,Z7244,(R u1 Z91 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4748,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1867 u104 104),Z5577,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6640 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u102 Z282 102),Z3742,Z7568,(R u102 Z282 102)⟩,⟨Z1261,(R (R Z4922 u20 20) u84 84),Z1261,Z1261⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5992,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2976,Z6806,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z524 15),Z4040,(R Z7748 u104 104),(R u15 Z524 15)⟩,⟨Z1383,(R Z5152 u36 36),Z1383,Z1383⟩,⟨Z2347,Z6172,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6942,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z707,(R Z4268 u86 86),Z707,Z707⟩,⟨Z1536,(R (R (R Z5271 u20 20) u36 36) u84 84),Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z6463,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7112 u74 74),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3581,Z7287,Z141⟩,⟨(R Z966 u84 84),(R (R (R Z4774 u20 20) u36 36) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5779 u36 36),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u63 Z2814 63),Z6708,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3795,Z7604,(R u79 Z341 79)⟩,⟨Z1293,Z4967,Z1293,Z1293⟩,⟨(R u108 Z2217 108),Z6039,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3007 106),(R Z6832 u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z576,Z4112,Z576,Z576⟩,⟨Z1423,Z5191,Z1423,Z1423⟩,⟨Z2384,Z6220,Z2384,Z2384⟩,⟨(R Z3198 u54 54),Z6984,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z738 15),Z4356,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5304 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),Z6504,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3359,(R Z7133 u74 74),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,Z7189,(R u65 Z25 65)⟩,⟨(R u79 Z785 79),(R Z4572 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1786 u36 36),(R (R Z5374 u36 36) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),Z6556,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3649,Z7359,(R u1 Z199 1)⟩,⟨(R (R Z1098 u24 24) u54 54),Z4823,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2016,Z5863,Z2016,Z2016⟩,⟨(R Z2884 u24 24),(R Z6739 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z396 88),Z3863,(R Z7660 u104 104),(R u88 Z396 88)⟩,⟨Z1316,Z5053,Z1316,Z1316⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6092,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3071,Z6878,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R (R Z5221 u20 20) u84 84),Z1481,Z1481⟩,⟨Z2468,Z6304,Z2468,Z2468⟩,⟨(R u63 Z3241 63),(R Z7045 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z7226,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4708,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1815,(R Z5511 u36 36),Z1815,Z1815⟩,⟨Z2690,(R Z6604 u104 104),Z2690,Z2690⟩⟩,⟨⟨Z244,Z3703,(R Z7437 u104 104),Z244⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4899,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2105 u42 42),(R Z5926 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2940 113),Z6763,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z462,Z3976,(R Z7705 u104 104),Z462⟩,⟨Z1343,(R (R Z5078 u36 36) u86 86),Z1343,Z1343⟩,⟨Z2327,(R Z6136 u74 74),Z2327,Z2327⟩,⟨(R u108 Z3109 108),(R Z6910 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z686,(R (R Z4234 u20 20) u84 84),Z686,Z686⟩,⟨Z1508,(R (R Z5244 u20 20) u84 84),Z1508,Z1508⟩,⟨(R u49 Z2520 49),Z6416,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3267 63),(R Z7095 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,Z7249,(R u1 Z103 1)⟩,⟨Z934,Z4754,Z934,Z934⟩,⟨(R Z1892 u38 38),(R Z5667 u36 36),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6652 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3758,Z7574,(R Z294 u86 86)⟩,⟨Z1267,(R (R (R Z4927 u20 20) u36 36) u84 84),Z1267,Z1267⟩,⟨(R u106 Z2170 106),(R Z6003 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2988 u42 42),Z6812,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4056 u20 20) u84 84),Z7756,(R u79 Z544 79)⟩,⟨(R Z1390 u95 95),(R Z5156 u36 36),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2358,Z6188,Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z6964 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4296 u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1551 u86 86),(R (R (R Z5275 u20 20) u36 36) u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2539 113),Z6471,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3321,(R Z7118 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3591,Z7296,(R Z163 u36 36)⟩,⟨Z1026,(R (R Z4781 u20 20) u84 84),Z1026,Z1026⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5784 u36 36),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u127 Z2834 127),Z6716,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3826,Z7627,Z349⟩,⟨Z1297,Z4976,Z1297,Z1297⟩,⟨(R u108 Z2225 108),Z6056,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z3011 106),Z6838,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4122 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1430,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1430,Z1430⟩,⟨(R u102 Z2389 102),Z6232,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3203 u54 54),Z6991,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z743 79),Z4404,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5308 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),Z6512,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3380,(R (R Z7145 u74 74) u104 104),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39547 ok39547)
