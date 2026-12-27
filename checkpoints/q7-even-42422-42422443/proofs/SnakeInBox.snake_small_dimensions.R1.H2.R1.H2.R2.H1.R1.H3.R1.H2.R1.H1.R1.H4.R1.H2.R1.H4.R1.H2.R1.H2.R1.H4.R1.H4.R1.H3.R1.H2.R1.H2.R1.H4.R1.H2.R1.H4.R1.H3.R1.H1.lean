import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s34630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 9002749779680795328532) (lf 57349)) (node (lf 270359) (lf 6862873421732043227152) (lf 909835981346619452) (lf 270359)) (node (lf 118211393151111) (lf 981897974504915022) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960523) (lf 122608700391484) (lf 7449960523) (lf 7449960523))) (node (node (lf 1677860873) (lf 3440987) (lf 9002920916466635718676) (lf 1677860873)) (node (lf 1035927981061849222) (lf 9298140877041540218896) (lf 1044956066809086032) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 860288693024784392) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 127556167467088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143082815497) (lf 878285499884830736) (lf 9003001990056021557284) (lf 18143082815497)) (node (lf 11289920815357025861650) (lf 9298239960631389061144) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 1004396185324437524) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 7453223270889304653832) (lf 16980599019) (lf 16980599019))) (node (node (lf 7896026202252887867526) (lf 878307492936286266) (lf 945853783786094642) (lf 7896026202252887867526)) (node (lf 33539064487963) (lf 9298140893534214635566) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990885) (lf 1004400584578973734) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 6051198665889813790732) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597575) (lf 3277117) (lf 8117333085738890510356) (lf 1597575)) (node (lf 1564827) (lf 8043483056850111528976) (lf 1098999263142838332) (lf 1564827)) (node (lf 58829979607051) (lf 9298167932724164952142) (lf 58829979607051) (lf 58829979607051)) (node (lf 1639378441600868452) (lf 107757508788287) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5033385995) (lf 3228003) (lf 7231871364596804927524) (lf 5033385995)) (node (lf 7046897701) (lf 783709903683698712) (lf 7046897701) (lf 7046897701)) (node (lf 64327672045651) (lf 122604673957896) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114405) (lf 1099000918718709842) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 878297595049787416) (lf 91266713354278) (lf 1543675923)) (node (lf 12416491669) (lf 7600923335263932383260) (lf 12416491669) (lf 12416491669)) (node (lf 68725987057749) (lf 122605479264276) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 801715504489578504) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10805780629) (lf 1080969471201902627) (lf 1098976173398556722) (lf 10805780629)) (node (lf 1423205656265465884) (lf 1080963973643927606) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047258181) (lf 1099000915765919782) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 7231871351402665394188) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 7231952420594004721684) (lf 4630814725)) (node (lf 6510092321) (lf 7896026197850478526480) (lf 990899676335702084) (lf 6510092321)) (node (lf 120959836651660) (lf 8265123247394833252438) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040911055) (lf 909835982755938374) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 828752498637864996) (lf 1206980094170578948)) (node (lf 8633913991695749628042) (lf 7600923333064909127704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672326) (lf 860277698176778252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781943) (lf 6567671468958578475016) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 9003001991155533185062) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8043744272225569259548) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 1004400584444756004) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754468896988) (lf 882780298319200264) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12550643867) (lf 119859854393428) (lf 101162318004280) (lf 12550643867)) (node (lf 140750441922720) (lf 8265105217603160948794) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047274567) (lf 1099000916034355242) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 990868890009960460) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3293521) (lf 1098959680723976212) (lf 4764852231)) (node (lf 1368227) (lf 7896134284241535614992) (lf 1098987168514834502) (lf 1368227)) (node (lf 1071978770998050958) (lf 127558314950719) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17181843688) (lf 111057050402890) (lf 17181843688) (lf 17181843688))) (node (node (lf 5301723143) (lf 3416479) (lf 8560172045895129923620) (lf 5301723143)) (node (lf 1071961176664260750) (lf 1008889885857841176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2040033) (lf 1004418175020449804) (lf 2040033) (lf 2040033)) (node (lf 141303956283625) (lf 666607515668217864) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312389) (lf 963877534318641198) (lf 7453367404769078444074) (lf 10537312389)) (node (lf 8120705081) (lf 864786791604420654) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 122606553006116) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 9002893888271801679880) (lf 2056415) (lf 2056415))) (node (node (lf 85837127537679366701088780) (lf 1008926174237950042) (lf 945857084065988664) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 1116998268757901376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642343) (lf 1004410481391730744) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 1098955282677628940) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548869) (lf 3326259) (lf 7231871355800711905300) (lf 548869)) (node (lf 516123) (lf 7895891089861657165840) (lf 111056043720764) (lf 516123)) (node (lf 13356277897) (lf 1135020364117213262) (lf 13356277897) (lf 13356277897)) (node (lf 109412288176133265261412394) (lf 14965932092) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731907717) (lf 3244381) (lf 81371108868116) (lf 9731907717)) (node (lf 2617548809) (lf 9150666003643397701648) (lf 1099005860212703312) (lf 2617548809)) (node (lf 102158438020455122562727954) (lf 122604673794056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415253) (lf 7248535632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44532435656713) (lf 878304191582781456) (lf 6789167522324991524902) (lf 44532435656713)) (node (lf 12550824083) (lf 8264925057125391384604) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 81368088805396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 738665112927502344) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 981891933633462330) (lf 1098976173398392882) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 9298239972726016966702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 122606687060006) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 7231790286609372577804) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3440961) (lf 6789203541226405904404) (lf 1597587)) (node (lf 1564815) (lf 9297861653864642740240) (lf 891820483728162884) (lf 1564815)) (node (lf 12175328519691862294538) (lf 1008923970718318676) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 990899676537126980) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3211625) (lf 8560036937906308562980) (lf 11476770955)) (node (lf 860169) (lf 7084369463003828371480) (lf 860169) (lf 860169)) (node (lf 64327135158293) (lf 1004423672310235144) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 122610311331932) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422773267) (lf 927848735823216664) (lf 8560172046994641551398) (lf 3422773267)) (node (lf 101167016476820) (lf 8855301932278463594524) (lf 101167016476820) (lf 101167016476820)) (node (lf 12839492374438441861204) (lf 1004423673115541524) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 801715507710803976) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805780617) (lf 1135014321366990912) (lf 990889781804892210) (lf 10805780617)) (node (lf 516143) (lf 8855419040162426601526) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 1004410480452206634) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 7453286323483111211020) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 8117396136133673811988) (lf 10000375941)) (node (lf 15100813469) (lf 8855274904083629555728) (lf 8117513256112264724548) (lf 15100813469)) (node (lf 1695823) (lf 8855446079352376918102) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 945864779774967878) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155211) (lf 3309941) (lf 909817289648865316) (lf 1155211)) (node (lf 1392780) (lf 8265006119719660945432) (lf 1392780) (lf 1392780)) (node (lf 14430134471) (lf 1004393985764278284) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 7305541231908302716936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46730922074117) (lf 927848736091652124) (lf 801734197529428010) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 8855446047466539712540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 122606552842276) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 945830694041911304) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 131948912214051) (lf 7748515317645549535288) (lf 12550627467)) (node (lf 581699) (lf 9298239979323086733370) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1004410480989077554) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 7748515293456293724172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 7748515297854340235284) (lf 10134560903)) (node (lf 1315106069256880132) (lf 9150512881256066826256) (lf 1044946171204337738) (lf 1315106069256880132)) (node (lf 53331750412305) (lf 630578720997998600) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332435) (lf 990902975072010314) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 3359103) (lf 909817290051633188) (lf 11745239183)) (node (lf 925743) (lf 8043744270026546003992) (lf 925743) (lf 925743)) (node (lf 1794139) (lf 1044912086343999500) (lf 1794139) (lf 1794139)) (node (lf 17249018089) (lf 666607517010395144) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838675991) (lf 1116999921649516590) (lf 9002893906963499352106) (lf 5838675991)) (node (lf 12416639129) (lf 9150449847353957941294) (lf 12416639129) (lf 12416639129)) (node (lf 15101304993) (lf 990882084351082532) (lf 15101304993) (lf 15101304993)) (node (lf 2023615) (lf 945830694042075144) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230805) (lf 1135026965952036954) (lf 9003002001051137835064) (lf 121506572230805)) (node (lf 47834057990151) (lf 8855401031261475225664) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 122607895183416) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 9003001976861882023948) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 747678909252026388) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 9150269686876188377104) (lf 120952453726268) (lf 86441664369572614215221262)) (node (lf 1908933) (lf 9150548944137946316878) (lf 1908933) (lf 1908933)) (node (lf 16846250155) (lf 127556167467068) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3408225) (lf 9002956945263654748180) (lf 1138699)) (node (lf 860199) (lf 7084252369413516525592) (lf 9003056058540317540434) (lf 860199)) (node (lf 133605092909203) (lf 891817738707189768) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329300565) (lf 990907373118521426) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88520417976457) (lf 963877532305375248) (lf 828753594928267302) (lf 88520417976457)) (node (lf 133603213598867) (lf 819740899725983772) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 882810540257738772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 7231871349203642138632) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428896601853558792) (lf 1135014320964337722) (lf 882803390747803698) (lf 10330428896601853558792)) (node (lf 1126004372998078634) (lf 864791189650931766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925315) (lf 1004413778718703654) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 7748299120674179547148) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 7453286327881157722132) (lf 1409359877)) (node (lf 2214830097) (lf 7600842263873569800208) (lf 9002902928456405270596) (lf 2214830097)) (node (lf 15772377291) (lf 1080983764853276756) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 1044942872669577284) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3178861) (lf 7231925407792333471780) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 8855256894083166552088) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135043605) (lf 105012488142856) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 127558314983528) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 107212584943640) (lf 8560199068592405823526) (lf 10403094675)) (node (lf 134152365310100) (lf 8043708243428550230044) (lf 134152365310100) (lf 134152365310100)) (node (lf 15101305051) (lf 81371108728852) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672121417788) (lf 7305739390291907379208) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 981897981551394894) (lf 1098976173398786098) (lf 1269787)) (node (lf 1564847) (lf 8265006138411358617658) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 122606955659306) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 9002812825677532119052) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 882786895388966932) (lf 13221798021)) (node (lf 15100813457) (lf 864770298930003984) (lf 8560280149878373056580) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 9150593986731289870426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186193) (lf 1044943978019749958) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10537246853) (lf 3424633) (lf 1044925280483246116) (lf 10537246853)) (node (lf 3154468903) (lf 927825091759816728) (lf 3154468903) (lf 3154468903)) (node (lf 14430036119) (lf 882810539720867852) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 8559919828922833928200) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981046451145187346) (lf 1008913529384468508) (lf 7231952432688632627242) (lf 10182981046451145187346)) (node (lf 1515577) (lf 9298275991627431346204) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 891817740586237988) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 1098953083654209544) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 138551552344148) (lf 9002893914660080746552) (lf 1286173)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1004418177570586674) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 9002893890470824935436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 9002893894868871446548) (lf 13355835527)) (node (lf 3691372583) (lf 1008885487811330064) (lf 8560280153176907939914) (lf 3691372583)) (node (lf 1513262256791076880) (lf 1004384089891045384) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846332147) (lf 111063493083210) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 3506559) (lf 990882084149657636) (lf 11745222791)) (node (lf 532497) (lf 8265123213309972791320) (lf 532497) (lf 532497)) (node (lf 67626072694859) (lf 122604942622732) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 666607518889443336) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 927848737836482614) (lf 9003001993354556440618) (lf 10268893331)) (node (lf 136901614297241) (lf 981880382318870574) (lf 136901614297241) (lf 136901614297241)) (node (lf 876647) (lf 105014367191076) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 8117513223126915891208) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 1135030262339436640) (lf 891820483057057852) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 9298140903429819285568) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 1044940129259290680) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 6789140490831622602772) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 765693304540315668) (lf 1597573)) (node (lf 1564833) (lf 7084252365015470014480) (lf 1044950569250865212) (lf 1564833)) (node (lf 127556637982856) (lf 9150566958536455831630) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788193594314408036) (lf 891820484734795844) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3514795) (lf 9003056024455457079316) (lf 5033271307)) (node (lf 466981) (lf 8855139800492854706200) (lf 1098999263142969436) (lf 466981)) (node (lf 1089988771729391762) (lf 909801897895477256) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798484) (lf 115455969452114) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 87970662170764) (lf 1080971122617221136) (lf 828753598149492774) (lf 87970662170764)) (node (lf 16443187379) (lf 8264979100320919928860) (lf 16443187379) (lf 16443187379)) (node (lf 53332555816989) (lf 1004411578487455764) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 6789167505832317108232) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893333) (lf 107215269298240) (lf 8560199075189475590194) (lf 10268893333)) (node (lf 68723839311931) (lf 9150449851752004452406) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 1044957720237375526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 6125057699778824273932) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 8560090972305744085012) (lf 2483134469)) (node (lf 4362346521) (lf 8855220860888101011472) (lf 8560199085085080240196) (lf 4362346521)) (node (lf 13624713357) (lf 1135030259721961556) (lf 13624713357) (lf 13624713357)) (node (lf 16175194319) (lf 122608700719172) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887580933094851559428) (lf 3309933) (lf 7231952429390097743908) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 837753099212242968) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 1099000913752653832) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 134148204101727) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1008913529116033048) (lf 1098969576328790054) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1008892084881096732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 860278799299035172) (lf 14832853149) (lf 14832853149)) (node (lf 140754468946164) (lf 8117396129536604045320) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 6107127819) (lf 1117005970372755534) (lf 101160438956088) (lf 6107127819)) (node (lf 141300197695649) (lf 8855364999165921312826) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369543845) (lf 1044957720505810986) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 882782497342455820) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 945837291111677972) (lf 1543577607)) (node (lf 319523) (lf 8855301925681393827856) (lf 9003056050843736145988) (lf 319523)) (node (lf 131405532717199) (lf 9298240000213807661152) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541480) (lf 108858899685446) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140973575) (lf 3187075) (lf 7453367401470543560740) (lf 1140973575)) (node (lf 131403384971431) (lf 8855364980474223640600) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950551) (lf 1004411577950584844) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554793) (lf 6124985639985762959368) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268876947) (lf 878301994572759086) (lf 882798990016872490) (lf 10268876947)) (node (lf 3825655833) (lf 8264979110216524578862) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 909817291058266148) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 7748515291257270468616) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 1080981565829988387) (lf 1044936275599687736) (lf 33537050976269)) (node (lf 1459221260487139394) (lf 963875879145603136) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577781927) (lf 1099000916571226162) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 8560199054298754662412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 9002902902068126203924) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 8265105194513416765456) (lf 1098989367538319434) (lf 127005875298439)) (node (lf 50033618231379) (lf 860278797419986952) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 115455096930384) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 13086916643) (lf 8117513238520078680100) (lf 1187857)) (node (lf 1369155863667130384) (lf 8855446045267516456984) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 104576584825608357357895706) (lf 738671709124853780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 6789140484234552836104) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 7231952437086679138354) (lf 14429642899)) (node (lf 136902151184537) (lf 1135002771931168814) (lf 136902151184537) (lf 136902151184537)) (node (lf 876579) (lf 1098968476817285156) (lf 876579) (lf 876579)) (node (lf 8658067553) (lf 9003001974662858768392) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084564) (lf 1135043458626453624) (lf 990899676335603772) (lf 990879889489084564)) (node (lf 13893165191) (lf 9150666030031676768320) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 122607895412792) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 738671708118220820) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 6567788569145960087572) (lf 90117)) (node (lf 778273) (lf 7084234350616960499728) (lf 108857020432444) (lf 778273)) (node (lf 8486466157489704943750) (lf 1008919572671791182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 108858027065404) (lf 7449960491) (lf 7449960491))) (node (node (lf 9739988966106397196292) (lf 3490139) (lf 945837291111841812) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 8855446040869469945872) (lf 120953527566416) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 1004403881100640264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 127550328922192) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 878287698908119056) (lf 1044925280752042020) (lf 1140957193)) (node (lf 12550856883) (lf 9298275989428408090648) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 1004400583371014164) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 738665111048454152) (lf 16980599003) (lf 16980599003))) (node (node (lf 1253401) (lf 927848738104918074) (lf 990889780730888242) (lf 1253401)) (node (lf 67624059232307) (lf 8855446057362144362542) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876163) (lf 860288695038050342) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 6567707499954620760076) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1204363) (lf 3326269) (lf 8560054943508725055508) (lf 1204363)) (node (lf 1826971) (lf 8264843985735028801552) (lf 127550597431356) (lf 1826971)) (node (lf 12175328519692063694914) (lf 9150666037728258162766) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 107758515519556) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3309923) (lf 7453232293481722200100) (lf 5033517067)) (node (lf 7046733833) (lf 8264925054926368129048) (lf 7046733833) (lf 7046733833)) (node (lf 51132995624981) (lf 945830694914506760) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549861) (lf 1044956066809110620) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 1098969576328626214) (lf 3422724115)) (node (lf 16443187365) (lf 864776895999770652) (lf 16443187365) (lf 16443187365)) (node (lf 53332555767837) (lf 945837291984273428) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 7231925392399170682888) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 101715094446217) (lf 1080969471201927232) (lf 945853785531105330) (lf 101715094446217)) (node (lf 532543) (lf 8043744286519220420662) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 1004403883382341674) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 8560036924712169029644) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 7305739396888977145876) (lf 9463472261)) (node (lf 10805813401) (lf 8855256889685120040976) (lf 1044942872669454404) (lf 10805813401)) (node (lf 13557596300) (lf 8855419057754612645974) (lf 13557596300) (lf 13557596300)) (node (lf 16040911023) (lf 1004413780866187334) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206980094371930116) (lf 3178869) (lf 9002839860469435924516) (lf 1206980094371930116)) (node (lf 11476967565) (lf 864774696976515096) (lf 11476967565) (lf 11476967565)) (node (lf 12617996332616565440534) (lf 738667311078342668) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577650871) (lf 6789032397843495747592) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 878301993364799516) (lf 1044926380263669798) (lf 1220629)) (node (lf 100617327796375) (lf 8265105201110486532124) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 860288694903832612) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 891787497708158984) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 123151745450019) (lf 1098979471933276216) (lf 14698127515)) (node (lf 1153027620231119008) (lf 8265123232001670463546) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 1004403883919212594) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 1044912086343712780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764917767) (lf 3342673) (lf 7305793440084505690132) (lf 4764917767)) (node (lf 1400995) (lf 8043708236831480463376) (lf 9002956972751445442630) (lf 1400995)) (node (lf 1071978770998018190) (lf 127556167467103) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 122609103142986) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 3441021) (lf 882795694166409252) (lf 5301985295)) (node (lf 1071961176664227982) (lf 1080947480969510936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843353) (lf 1004423672578670604) (lf 1843353) (lf 1843353)) (node (lf 17249018101) (lf 7231790284410349322248) (lf 17249018101) (lf 17249018101))) (node (node (lf 702645114753925252) (lf 981891932828155950) (lf 882798990822244394) (lf 702645114753925252)) (node (lf 66524816023577) (lf 7896071250339426730030) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 945860936114782244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056383) (lf 891787500258377736) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 1008926176385433690) (lf 9002956965054864048184) (lf 85837127663781805736280084)) (node (lf 1876165) (lf 1135012667535818816) (lf 1876165) (lf 1876165)) (node (lf 8121032807) (lf 1004411580903374904) (lf 8121032807) (lf 8121032807)) (node (lf 3359007) (lf 9002956940865608237068) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 747678907372978196) (lf 90119)) (node (lf 778267) (lf 8043465042451602014224) (lf 1044946171204288572) (lf 778267)) (node (lf 1908935) (lf 8043744299713359953998) (lf 1908935) (lf 1908935)) (node (lf 16040943819) (lf 115455096930364) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268778629) (lf 3277149) (lf 1098959680724140052) (lf 10268778629)) (node (lf 7046750245) (lf 9298239956233342550032) (lf 134148204101712) (lf 7046750245)) (node (lf 102158438020456222074355730) (lf 882810539452432392) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867109) (lf 14966161488) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5435957257) (lf 878307490117713936) (lf 8560054953404329705510) (lf 5435957257)) (node (lf 16308986035) (lf 8855220867485170778140) (lf 16308986035) (lf 16308986035)) (node (lf 8191345281055680184474) (lf 81370236289044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 9002749773083725561864) (lf 16846250203) (lf 16846250203))) (node (node (lf 84626873552489231146975240) (lf 1008913531397734458) (lf 7453367409167124955186) (lf 84626873552489231146975240)) (node (lf 94905178124557991190806554) (lf 7084387493895012302902) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892547) (lf 882810541465698342) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 7305577262904345001996) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 801722101559345172) (lf 7158066364012550996100)) (node (lf 1826959) (lf 6715398548333900709904) (lf 7748524331441874059332) (lf 1826959)) (node (lf 14698537163) (lf 1080981565829988436) (lf 14698537163) (lf 14698537163)) (node (lf 7449960527) (lf 1004423676336767044) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624254603) (lf 3260777) (lf 747687705345048612) (lf 13624254603)) (node (lf 7046897673) (lf 7600878297068635340824) (lf 7046897673) (lf 7046897673)) (node (lf 64327672045637) (lf 1044940126038065160) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 1099000919389798492) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 83568521142296) (lf 882796793678037030) (lf 5570256915)) (node (lf 134152768077988) (lf 9150449837458353291292) (lf 134152768077988) (lf 134152768077988)) (node (lf 12839366271999406669852) (lf 1044940126843371540) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 9002812823478508863496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416458905) (lf 113255335444515) (lf 9003001997752602951730) (lf 12416458905)) (node (lf 1581247) (lf 9150593966940080570422) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 1004411579963850794) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 801717704855011340) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 8560117993903508357140) (lf 11074117765)) (node (lf 12953329817) (lf 9150422809263519252496) (lf 8560235113882099269700) (lf 12953329817)) (node (lf 44535523139655) (lf 9150593984532266614870) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211049) (lf 1004418178912763974) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537279629) (lf 3342709) (lf 90165322678308) (lf 10537279629)) (node (lf 11409850508) (lf 8855301930079440338968) (lf 11409850508) (lf 11409850508)) (node (lf 16577650899) (lf 1004400582834143244) (lf 16577650899) (lf 16577650899)) (node (lf 70926621122665) (lf 7453115184498247565320) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46731190509573) (lf 107212853379100) (lf 7748434245155675324458) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 9150593952646429409308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 882810541331480612) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 990866690986704904) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 131948912214083) (lf 8117450199120411656248) (lf 14698111115)) (node (lf 614467) (lf 9298276008120105762874) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1004411580500721714) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 8117450174931155845132) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 8117450179329202356244) (lf 11208302727)) (node (lf 1351813) (lf 9298086833846011674640) (lf 1098989367538090058) (lf 1351813)) (node (lf 62127843434513) (lf 1004379691844468744) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 1044946177043005514) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 3383707) (lf 8560199067492894195748) (lf 13892722831)) (node (lf 4362461201) (lf 8265105198911463276568) (lf 4362461201) (lf 4362461201)) (node (lf 51133398278219) (lf 1044957718492545036) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018041) (lf 7748299118475156291592) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838659603) (lf 1135014320159031342) (lf 990885382684540970) (lf 5838659603)) (node (lf 16711622839) (lf 9298023799943902789678) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 1004423674189283364) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 1044909887320621064) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230797) (lf 1080987068958376032) (lf 1044936275868319800) (lf 121506572230797)) (node (lf 56630687883271) (lf 9298122889031309770816) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175145191) (lf 945860937456959544) (lf 16175145191) (lf 16175145191)) (node (lf 3522847) (lf 1044912086612508684) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 9002758786880050085908) (lf 1106053)) (node (lf 1319067) (lf 9297843639466133225488) (lf 127550328799292) (lf 1319067)) (node (lf 1613961) (lf 9298122896727891165262) (lf 1613961) (lf 1613961)) (node (lf 15772246187) (lf 127558314950716) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 3440993) (lf 8560280123490093989908) (lf 1006739467)) (node (lf 3825524745) (lf 702645110390882328) (lf 1098993765584830546) (lf 3825524745)) (node (lf 133605361344659) (lf 891787499385962504) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582389332) (lf 1004423677276291154) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 720655664502898824) (lf 981891930814890000) (lf 7231952430489609371686) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 8855256896282189807644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 882786897200971796) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 747672310303211528) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598984) (lf 927848738507571264) (lf 9002893911361545863218) (lf 10330428900450345598984)) (node (lf 1126004372998078618) (lf 7896071254737473241142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 122606687223846) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 8559955859918876213260) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 801722102901522452) (lf 2483101701)) (node (lf 4362346525) (lf 783705505637187600) (lf 909834882237677636) (lf 4362346525)) (node (lf 14698504331) (lf 1135026961187029076) (lf 14698504331) (lf 14698504331)) (node (lf 110620845065368920025317422) (lf 1044957722250641476) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624369291) (lf 3195245) (lf 801730900873592868) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 9150404799263056248856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12544308438262509879364) (lf 74774039224328) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 1099005860212703327) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 963859940656201752) (lf 990883183661285414) (lf 12013707411)) (node (lf 134152767963284) (lf 8265069172313467502620) (lf 134152767963284) (lf 134152767963284)) (node (lf 139103322218715) (lf 81371108990996) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 7453313342881852227592) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 1008919579315667022) (lf 882806686598266936) (lf 3959660571)) (node (lf 1581121) (lf 8855301948771138011194) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1004418177033715754) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 7231952416195958210572) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 891794094777925652) (lf 7231862348606289805445)) (node (lf 15101075617) (lf 7896071233846752313360) (lf 990899677409542212) (lf 15101075617)) (node (lf 100949364644900102929432590) (lf 9298167939321234718810) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194641) (lf 1044943972181205062) (lf 7584194641) (lf 7584194641))) (node (node (lf 1155205) (lf 3449251) (lf 90167201726500) (lf 1155205)) (node (lf 61026049777679) (lf 7896134288639582126104) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 882782499154460684) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 630578721870413832) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182981044251920580612) (lf 1080971123422527516) (lf 828755795293700138) (lf 10182981044251920580612)) (node (lf 4362543159) (lf 819750795330633774) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 891802892548751396) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 7305793433487435923464) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069845) (lf 981902379597906006) (lf 8560199078488010473528) (lf 51129237069845)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1044940128856637490) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 8560181039900245147660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 891794095449096212) (lf 11208417415)) (node (lf 100617059360903) (lf 1080943082922999824) (lf 9003002010946742485066) (lf 100617059360903)) (node (lf 1513271052884099088) (lf 860277697908342792) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662547) (lf 111057922941002) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 3539327) (lf 1044925280483409956) (lf 13892706439)) (node (lf 925761) (lf 8855419023669752184856) (lf 925761) (lf 925761)) (node (lf 50033349713947) (lf 1098955282677751820) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 9002677715489687502856) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893319) (lf 107214598209590) (lf 9003056036550084984874) (lf 10268893319)) (node (lf 12953526425) (lf 1008901980485746734) (lf 12953526425) (lf 12953526425)) (node (lf 942183) (lf 90167202013220) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 9002956938666584981512) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 1135030264486920288) (lf 909834881834975292) (lf 121506572181645)) (node (lf 12027736550504384708614) (lf 8855446067257749012544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081641) (lf 1044957721445335096) (lf 16712081641) (lf 16712081641)) (node (lf 3260709) (lf 738671706776043540) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 7231889370199221420052) (lf 1138823)) (node (lf 1826977) (lf 7600761199080276983824) (lf 1098993765584617532) (lf 1826977)) (node (lf 1663051) (lf 9298140911126400680014) (lf 1663051) (lf 1663051)) (node (lf 1639371844329750628) (lf 1004411581708681284) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885804043) (lf 3539297) (lf 1098959680724369428) (lf 2885804043)) (node (lf 303113) (lf 9150287705672744402968) (lf 1099005860212736104) (lf 303113)) (node (lf 1089990970752647314) (lf 1004413776705437704) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114419) (lf 122609640243282) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170760) (lf 1116999919636250640) (lf 882796790993616934) (lf 87970662170760)) (node (lf 12013838485) (lf 8855274910680699322396) (lf 12013838485) (lf 12013838485)) (node (lf 68725718605909) (lf 909808494965243924) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019261) (lf 7231889363602151653384) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10268893321) (lf 963877535526600768) (lf 9002920932959310135346) (lf 10268893321)) (node (lf 68723570860061) (lf 9298023804341949300790) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 105014501408806) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 738667308729532428) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 801722104780570644) (lf 4630618117)) (node (lf 6509830169) (lf 9150368766067990708240) (lf 909834884116725828) (lf 6509830169)) (node (lf 14832722061) (lf 1117024657037197396) (lf 14832722061) (lf 14832722061)) (node (lf 16175194287) (lf 1098986074036666436) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 828752496758816804) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 8043618169236979400728) (lf 12550758539) (lf 12550758539)) (node (lf 65426781003847) (lf 860268902083624972) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 134155384815724) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 1080971123154092056) (lf 8560235097389424853030) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1080949679992766492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 1004393987374891044) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 8560117987306438590472) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 945857082320977976) (lf 6107389979)) (node (lf 106115624272032) (lf 1080966172667183162) (lf 106115624272032) (lf 106115624272032)) (node (lf 1099005867796758692) (lf 105014769844266) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260685) (lf 891789696731414540) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 990873288056471572) (lf 2617319431)) (node (lf 352291) (lf 9150449830861283524624) (lf 1098986069003436100) (lf 352291)) (node (lf 131405532684431) (lf 9298276029010826690656) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175186152) (lf 122608834936902) (lf 16175186152) (lf 16175186152))) (node (node (lf 3154255887) (lf 3219847) (lf 882795692287361060) (lf 3154255887)) (node (lf 131403384971407) (lf 9150512885654113337368) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101255833) (lf 909804096918732812) (lf 15101255833) (lf 15101255833)) (node (lf 16712130805) (lf 6272559592575707807752) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537312403) (lf 878307492130979886) (lf 93463857561642) (lf 10537312403)) (node (lf 8120639543) (lf 8855274920576303972398) (lf 8120639543) (lf 8120639543)) (node (lf 70925010313297) (lf 1004413778584485924) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105535) (lf 8117450172732132589576) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 1080981571400237142) (lf 101162318168120) (lf 51129237020685)) (node (lf 1459212463387459588) (lf 981890277923520576) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15503777959) (lf 105015708975160) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 9002920912068589207564) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3539287) (lf 909808493958610964) (lf 1122313)) (node (lf 819750800901554310) (lf 8855401004873196158992) (lf 990907372917112912) (lf 819750800901554310)) (node (lf 63228026200147) (lf 1004393985495842824) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 122609640030288) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 123158389325859) (lf 9002956954059747770404) (lf 9346855575561)) (node (lf 1466419) (lf 9150593950447406153752) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1004392886789505044) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266907) (lf 738665109706276872) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 9002839868166017318962) (lf 12282159239)) (node (lf 1116998273120780440) (lf 8265105211006091182126) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 106994141370981130044981282) (lf 1099000915631702052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 1044909887589253128) (lf 8658067521) (lf 8658067521))) (node (node (lf 990879889489084556) (lf 5756068777307456864272) (lf 1044942872669356092) (lf 990879889489084556)) (node (lf 15503909063) (lf 9298239982621621616704) (lf 15503909063) (lf 15503909063)) (node (lf 8255283307) (lf 1098983324787834936) (lf 8255283307) (lf 8255283307)) (node (lf 3244331) (lf 7748371182666264117268) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 6789149498030877360148) (lf 155653)) (node (lf 221207) (lf 7600743184681767469072) (lf 1044943972181000252) (lf 221207)) (node (lf 1630405) (lf 1080977167783460942) (lf 1630405) (lf 1630405)) (node (lf 8255266891) (lf 122608834625596) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731907719) (lf 3539291) (lf 990873288056635412) (lf 9731907719)) (node (lf 319525) (lf 9150593946049359642640) (lf 1098999263142838352) (lf 319525)) (node (lf 102157552558725185994768402) (lf 74771019038728) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867123) (lf 127558314950736) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44531361882121) (lf 878297594512916496) (lf 9003056033251550101540) (lf 44531361882121)) (node (lf 12282388627) (lf 6862972507520915324956) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 828743699524943892) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 8117306057544056471560) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 107214866645050) (lf 1044932977064640562) (lf 13745439023113)) (node (lf 67624059232299) (lf 9298167915131978907694) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876131) (lf 1004403883113906214) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 6789068428839538032652) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3350935) (lf 765693307761541140) (lf 1597579)) (node (lf 1237135) (lf 8855139796094808195088) (lf 1099005860212703292) (lf 1237135)) (node (lf 12175256455500754599946) (lf 9298239990318203011150) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 122608700489796) (lf 7584211051) (lf 7584211051))) (node (node (lf 9597722763) (lf 3342691) (lf 747687703466000420) (lf 9597722763)) (node (lf 466953) (lf 8855220865286147522584) (lf 466953) (lf 466953)) (node (lf 64327135158341) (lf 1004418174752014344) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 1044957723861254236) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 878304192119652376) (lf 882796791798988838) (lf 5570207763)) (node (lf 16443187349) (lf 7896071240443822080028) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057693) (lf 1004418175557320724) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 7453286321284087955464) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876937) (lf 1080971125838446656) (lf 9002956961756329164850) (lf 10268876937)) (node (lf 516155) (lf 8855401025763917086774) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 122606955495466) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 7231925394598193938444) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 828743700665794580) (lf 10000343173)) (node (lf 10805813393) (lf 9150404794865009737744) (lf 107759387934788) (lf 10805813393)) (node (lf 14765605004) (lf 9150566962934502342742) (lf 14765605004) (lf 14765605004)) (node (lf 16040714415) (lf 108858027147334) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940491) (lf 3228021) (lf 882795691481989156) (lf 9731940491)) (node (lf 1392804) (lf 7896071238244798824472) (lf 1392804) (lf 1392804)) (node (lf 12618104422856248672278) (lf 1004392886252634124) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 630578718649188360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46730922074131) (lf 878304192388087836) (lf 1098969576329019430) (lf 46730922074131)) (node (lf 135801968320663) (lf 8265123215508996046876) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 1004403882979688484) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 909801896486076424) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 123156241842260) (lf 7305793459875714990136) (lf 12550627475)) (node (lf 1597507) (lf 9298140900131284402234) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 122607492366386) (lf 7449927751) (lf 7449927751)) (node (lf 3195157) (lf 76973062193164) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 7453367392674450538516) (lf 4765048839)) (node (lf 1466531) (lf 8265069165716397735952) (lf 1044943972449714246) (lf 1466531)) (node (lf 8781650092016033906830) (lf 12818677855) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 945866978798223434) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 3506557) (lf 9002893903664964468772) (lf 9731956875)) (node (lf 532527) (lf 1116976278525345816) (lf 532527) (lf 532527)) (node (lf 2039961) (lf 1044912086343737356) (lf 2039961) (lf 2039961)) (node (lf 16712114409) (lf 7305577260705321746440) (lf 16712114409) (lf 16712114409))) (node (node (lf 1237015) (lf 1008913530592428078) (lf 8560172049193664806954) (lf 1237015)) (node (lf 8120639513) (lf 8265006131814288850990) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450596896) (lf 945846088077295652) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023663) (lf 909801898767892488) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 1080983770423492698) (lf 8560280143281303289912) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 8043744292016778559552) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 1004413779926663224) (lf 8121032805) (lf 8121032805)) (node (lf 3408159) (lf 8560280119092047478796) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 7748380189865518874644) (lf 155655)) (node (lf 188431) (lf 8264825971336519286800) (lf 111057922768956) (lf 188431)) (node (lf 1630345) (lf 8265105228598277226574) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 122609640030268) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268844169) (lf 3318163) (lf 8117513229723985657876) (lf 10268844169)) (node (lf 466983) (lf 9298275985030361579536) (lf 8560280157574954451026) (lf 466983)) (node (lf 133605361377491) (lf 882780300131205128) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 134148203995216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907356971112272592904) (lf 927848735286345744) (lf 8560090982201348735014) (lf 82209907356971112272592904)) (node (lf 16308920467) (lf 9297942725255005323292) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029675162) (lf 122605479100436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 6789149491433807593480) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330320810210796666888) (lf 1080971125435793466) (lf 882803388868755506) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 8855274924974350483510) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 1004410480183771174) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 7453151215494289850380) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3522881) (lf 7231925398996240449556) (lf 1089541)) (node (lf 8191210140627507527822) (lf 6862972500923845558288) (lf 8117459212916736180292) (lf 8191210140627507527822)) (node (lf 15772278987) (lf 1135024762163740756) (lf 15772278987) (lf 15772278987)) (node (lf 7449927759) (lf 1044942872669356095) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 3309929) (lf 9002758795676143108132) (lf 11476787339)) (node (lf 1400875) (lf 819738700702728216) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 1044909887320743944) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 127556167499880) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 89620398899224) (lf 9002893904764476096550) (lf 5570453523)) (node (lf 134152768077972) (lf 9298023790048298139676) (lf 134152768077972) (lf 134152768077972)) (node (lf 12839492374438441861148) (lf 1044916484390510612) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419804) (lf 828737102253850632) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416393353) (lf 113262784577614) (lf 1044932977333436466) (lf 12416393353)) (node (lf 1564859) (lf 7600923351756606799930) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 105014769614890) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 8560090967907697573900) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 828743702544842772) (lf 13221601413)) (node (lf 15100813465) (lf 9297996761853464100880) (lf 945863681135755332) (lf 15100813465)) (node (lf 61028331806791) (lf 9298167937122211463254) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695761) (lf 990900776048754758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279629) (lf 3252619) (lf 945846087204700196) (lf 10537279629)) (node (lf 1343628) (lf 9150449835259330035736) (lf 1343628) (lf 1343628)) (node (lf 14430134423) (lf 860288693293219852) (lf 14430134423) (lf 14430134423)) (node (lf 66528306077753) (lf 630578719991365640) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182728842672787832836) (lf 963877533110681628) (lf 9002812842170206535722) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 9298167905236374257692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 882795693293994020) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 1044909887320457224) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 131954482479188) (lf 8560172056890246201400) (lf 14698373275)) (node (lf 680003) (lf 927847081992372288) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 97862910869554) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 8560172032700990390284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 8560172037099036901396) (lf 13355786375)) (node (lf 1876133) (lf 963849490866536464) (lf 8117513259410799607882) (lf 1876133)) (node (lf 62128917192721) (lf 860268901815189512) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 1044946171204460618) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 3408255) (lf 909817291930681380) (lf 11745222795)) (node (lf 7583834159) (lf 8855401009271242670104) (lf 7583834159) (lf 7583834159)) (node (lf 67626206978131) (lf 105012756578316) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712016057) (lf 8117233999950018412552) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838659591) (lf 878304194132918326) (lf 9002956957358282653738) (lf 5838659591)) (node (lf 106115288719513) (lf 927837186387722286) (lf 106115288719513) (lf 106115288719513)) (node (lf 843877) (lf 1044940127917113380) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 74774039101448) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 1117015863829921888) (lf 9003056044246666379320) (lf 88521223348365)) (node (lf 12027736550504854511682) (lf 8265123235300205346880) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016103) (lf 1004418177973239864) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 9003056020057410568204) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 6567806583544469602324) (lf 1138821)) (node (lf 1319063) (lf 6420169578360718196752) (lf 7248412732) (lf 1319063)) (node (lf 15637979273) (lf 8265123242996786741326) (lf 15637979273) (lf 15637979273)) (node (lf 1126030764498567338) (lf 14966161468) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1812045835) (lf 3473761) (lf 9003001981259928535060) (lf 1812045835)) (node (lf 7046897703) (lf 8043483061248158040088) (lf 1044956067077619804) (lf 7046897703)) (node (lf 1089990970954113218) (lf 1004411577682149384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250681444) (lf 1044950569250971730) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 720655664502898824) (lf 1008913528579162128) (lf 828753596270444582) (lf 720655664502898824)) (node (lf 12416606373) (lf 9150404801462079504412) (lf 12416606373) (lf 12416606373)) (node (lf 53332555817045) (lf 1004410478975811604) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084845) (lf 8117315064743311228936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345582600) (lf 105558753935395) (lf 891810590002561074) (lf 10330428900450345582600)) (node (lf 1126004372998013082) (lf 8265006136212335362102) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990819) (lf 1004418176765280294) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 666609717912698892) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 7748434233061047418900) (lf 4630585349)) (node (lf 6509830173) (lf 7895990169053459496976) (lf 7748542345840383574084) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 1080987063388209236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 107764958199876) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3244397) (lf 9002812838871671652388) (lf 13624500363)) (node (lf 12550791339) (lf 9297978751853001097240) (lf 12550791339) (lf 12550791339)) (node (lf 12544200348022960848916) (lf 122604674187272) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130803) (lf 1099005867393450088) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 963877532842246168) (lf 1044926379995037734) (lf 14161191059)) (node (lf 1499191) (lf 8855364982673246896156) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 122605479493652) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 828737103596027912) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107144219) (lf 1080977167783411747) (lf 891813885987225656) (lf 6107144219)) (node (lf 4362575929) (lf 9150449853951027707962) (lf 4362575929) (lf 4362575929)) (node (lf 16443547845) (lf 1004423674591936554) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 828739302619283468) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3359055) (lf 909808493555843092) (lf 1105927)) (node (lf 8265006124671490523280) (lf 8043645186436697161744) (lf 9003002007648207601732) (lf 8265006124671490523280)) (node (lf 131405532717255) (lf 9298239996915272777818) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584161873) (lf 1044957722384859206) (lf 7584161873) (lf 7584161873))) (node (node (lf 1286285) (lf 3506553) (lf 1098968476816998436) (lf 1286285)) (node (lf 91277957943849737030778894) (lf 8043708241229526974488) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798001593970114710) (lf 1004410478438940684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 9002641686692668473352) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981046450943836164) (lf 1116999920441557020) (lf 8117396148228301717546) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 8855256906177794457646) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 1004411579561197604) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 7453367386077380771848) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 1008923975214694486) (lf 945857082321141816) (lf 18143888187405)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1044957721042681906) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 9002902897670079692812) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 7748524305053594992660) (lf 13355901063)) (node (lf 127005875364007) (lf 1116971880478834704) (lf 1044946171472969802) (lf 127005875364007)) (node (lf 1513271053890756624) (lf 738665112055087112) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16443662515) (lf 122609103372362) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 107212047671312) (lf 90167201890340) (lf 13892968591)) (node (lf 925713) (lf 9150566928849641881624) (lf 925713) (lf 925713)) (node (lf 104575551798932480008470554) (lf 1099000914021089292) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 6125057697579801018376) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282175639) (lf 963877534855512118) (lf 1098971775352274986) (lf 12282175639)) (node (lf 16711688377) (lf 1080959575597416494) (lf 16711688377) (lf 16711688377)) (node (lf 843811) (lf 122606553235492) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 8560280116893024223240) (lf 8658067577) (lf 8658067577))) (node (node (lf 720662262378037388) (lf 1117024662070427760) (lf 107757508788284) (lf 720662262378037388)) (node (lf 14430101703) (lf 9150593972437638709312) (lf 14430101703) (lf 14430101703)) (node (lf 1117024664621465828) (lf 105015709368376) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 7231862348601457147924) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 7453250299084138692628) (lf 1204359)) (node (lf 1269911) (lf 702640712344371216) (lf 1044956066809086012) (lf 1269911)) (node (lf 58829979639883) (lf 8855446074954330406990) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441600868458) (lf 909834883244310596) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5033287691) (lf 3162467) (lf 6789149506826970382372) (lf 5033287691)) (node (lf 860197) (lf 9297861658262689251352) (lf 860197) (lf 860197)) (node (lf 8929206034056095482002) (lf 105012487913480) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 1098993765584617535) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662154376) (lf 1135014318145765392) (lf 91264834306086) (lf 87970662154376)) (node (lf 16443138213) (lf 9150422815860589019164) (lf 16443138213) (lf 16443138213)) (node (lf 51133398294557) (lf 1004413777510744084) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558125) (lf 8117333079141820743688) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12416393367) (lf 981891934036115520) (lf 945853783786258482) (lf 12416393367)) (node (lf 68723839311901) (lf 927841584434233398) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 122606687453222) (lf 7315726437) (lf 7315726437)) (node (lf 9482761497348356702400) (lf 738667310071709708) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 9002812830075578630164) (lf 2483200005)) (node (lf 4362346513) (lf 9297942718657935556624) (lf 9002920942854914785348) (lf 4362346513)) (node (lf 14832672909) (lf 1135039055815114836) (lf 14832672909) (lf 14832672909)) (node (lf 16040943823) (lf 1098986069003329604) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206973497100812292) (lf 3211631) (lf 7748461263454904713252) (lf 1206973497100812292)) (node (lf 15772115115) (lf 9150422813661565763608) (lf 15772115115) (lf 15772115115)) (node (lf 47834326425623) (lf 666609717040283660) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 5460866824533992112136) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 9002956955159259398182) (lf 14161240211)) (node (lf 101717107957927) (lf 1116978477548601372) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 860280998322323492) (lf 16980386013) (lf 16980386013)) (node (lf 140754468946140) (lf 828737105475076104) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10537361555) (lf 117660831105108) (lf 990893079265771576) (lf 10537361555)) (node (lf 140750441922744) (lf 1135009369000935482) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 122606955888682) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 909804095509331980) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 1044916484390223892) (lf 4764803079)) (node (lf 417827) (lf 9298023783451228373008) (lf 7748542346939895201862) (lf 417827)) (node (lf 1071978770998051014) (lf 115461539487826) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181843694) (lf 1098987168514957382) (lf 17181843694) (lf 17181843694))) (node (node (lf 5301739535) (lf 3375485) (lf 7748515306650433257508) (lf 5301739535)) (node (lf 855780147877691534) (lf 963853888913047576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2040023) (lf 76972189941772) (lf 2040023) (lf 2040023)) (node (lf 16712130793) (lf 6567707497755597504520) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537345173) (lf 927848737299611694) (lf 990885382684377130) (lf 10537345173)) (node (lf 66524279136281) (lf 9297996778346138517550) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695248) (lf 105014366961700) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056439) (lf 8560172030501967134728) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 1117010368419266646) (lf 1098979471933440056) (lf 51131384569877)) (node (lf 1459221259480481796) (lf 1008911876090396736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 122607895019576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 1044912086343876620) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 7748542319452104507412) (lf 13745036271623)) (node (lf 1035927981531652258) (lf 8265123208911926280208) (lf 115455969345616) (lf 1035927981531652258)) (node (lf 50033483997203) (lf 860280996443275272) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 120952655151184) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973581) (lf 136352529055779) (lf 8560280132286187012132) (lf 1140973581)) (node (lf 11289920815357227327522) (lf 9298167903037351002136) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003542139091) (lf 860278798225293332) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 7231862342004387381256) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 1116999922186387510) (lf 882803388063383602) (lf 14429642887)) (node (lf 1531963) (lf 8855401021365870575662) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 860280998456541222) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 9003056017858387312648) (lf 8658034801) (lf 8658034801))) (node (node (lf 990878240020267148) (lf 6420151563962208682000) (lf 107759387836476) (lf 990878240020267148)) (node (lf 14430036103) (lf 9298276011418640646208) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 107764957872188) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 8117306064141126238228) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 747678906030800916) (lf 286725)) (node (lf 221199) (lf 684626313834856464) (lf 108858899480636) (lf 221199)) (node (lf 15637995717) (lf 1117005965339295822) (lf 15637995717) (lf 15637995717)) (node (lf 7181262891) (lf 6375997500) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268778631) (lf 3178845) (lf 1044916484390387732) (lf 10268778631)) (node (lf 3825524773) (lf 9298167898639304491024) (lf 127550597431376) (lf 3825524773)) (node (lf 102158438002440724053245970) (lf 105012487749640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 12818677840) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5435957261) (lf 878301992559493136) (lf 1098968476817391652) (lf 5435957261)) (node (lf 16308953267) (lf 7084333436405832597532) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 860288693830090772) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 8560027915313891016712) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143619751945) (lf 963877535123947578) (lf 97863783120946) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 9150666020136072118318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 105014501015590) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 666609714691473420) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3408193) (lf 9002776801278559600660) (lf 1335443)) (node (lf 1826967) (lf 9150287701274697891856) (lf 134148204101692) (lf 1826967)) (node (lf 12175328513094792527882) (lf 981902372551442516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 1004418178778546244) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3178857) (lf 8117315080136474017828) (lf 10403029131)) (node (lf 860217) (lf 6863008534118911098904) (lf 860217) (lf 860217)) (node (lf 46734814781461) (lf 990866691188293640) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 120953527591004) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 878307490654584856) (lf 7748515307749944885286) (lf 3422740499)) (node (lf 16443023509) (lf 8265006121918684200988) (lf 16443023509) (lf 16443023509)) (node (lf 68725718556701) (lf 990873288258060308) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 8117369107938839773192) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416393365) (lf 1116999922857476160) (lf 8560280139982768406578) (lf 12416393365)) (node (lf 516151) (lf 8265123229802647207990) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 882810541734133802) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 7305712370893166362636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 7748461254658811691028) (lf 11074084997)) (node (lf 12953329821) (lf 7084387473004291375120) (lf 1098986069003206724) (lf 12953329821)) (node (lf 14765555852) (lf 9298140915524447191126) (lf 14765555852) (lf 14765555852)) (node (lf 1974385) (lf 122608834707526) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 3277173) (lf 891802890870947876) (lf 10537246859)) (node (lf 11409850508) (lf 8043645190834743672856) (lf 11409850508) (lf 11409850508)) (node (lf 12618104422856248573974) (lf 860278797688422412) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 878307490923020316) (lf 7231925411090868355114) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 9298140883638609985564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 105014366797860) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 74772159889416) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 123158389325908) (lf 882806687403638840) (lf 14698111123)) (node (lf 565315) (lf 9298167921729048674362) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 882810542271004722) (lf 7986798663) (lf 7986798663)) (node (lf 3227925) (lf 882782498147827724) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 882786896194338836) (lf 9597689991)) (node (lf 1351717) (lf 8855364976076177129488) (lf 945866977925791818) (lf 1351717)) (node (lf 62128917192783) (lf 860264503768612872) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 1004418179181199434) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 3539325) (lf 891802893421166628) (lf 9731956871)) (node (lf 385041) (lf 1134990677303263256) (lf 385041) (lf 385041)) (node (lf 136354475983000) (lf 1044940126306500620) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712114361) (lf 7453151213295266594824) (lf 16712114361) (lf 16712114361))) (node (node (lf 3691192343) (lf 1080971124630487086) (lf 882798992701292586) (lf 3691192343)) (node (lf 12953526455) (lf 8855301942174068244526) (lf 12953526455) (lf 12953526455)) (node (lf 17248821469) (lf 1004418176631062564) (lf 17248821469) (lf 17248821469)) (node (lf 2023647) (lf 9002920909869565952008) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 990893080339775544) (lf 86322065875085)) (node (lf 56630687948871) (lf 8265105220901695832128) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098345) (lf 101161445752888) (lf 8121098345) (lf 8121098345)) (node (lf 3440927) (lf 990868891083964428) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 8560036929110215540756) (lf 155659)) (node (lf 778263) (lf 8855121781696298680336) (lf 1098989367538040892) (lf 778263)) (node (lf 15637995657) (lf 8855401038958056620110) (lf 15637995657) (lf 15637995657)) (node (lf 16846250187) (lf 122610311200828) (lf 16846250187) (lf 16846250187))) (node (node (lf 684626317392527492) (lf 3375457) (lf 8560235087493820203028) (lf 684626317392527492)) (node (lf 319497) (lf 6862891440528599253016) (lf 9003002015344788996178) (lf 319497)) (node (lf 120410953375891) (lf 1004410478170505224) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306045013) (lf 134155384815696) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 79724190736521) (lf 107212048072720) (lf 801732000385220646) (lf 79724190736521)) (node (lf 133602945163411) (lf 7084369465202851627036) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 882786895388991508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 747672308961034248) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598996) (lf 1116999922454822970) (lf 8560172053591711318066) (lf 10330428900450345598996)) (node (lf 855786745484361882) (lf 7600923349557583544374) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 1004411579695415334) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 666609716033650700) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3547567) (lf 7305712375291212873748) (lf 872488965)) (node (lf 2214830105) (lf 7084333429808762830864) (lf 891820485607211076) (lf 2214830105)) (node (lf 13893197963) (lf 1008926169741606996) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 1044942878508122180) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 3441003) (lf 6789203550022498926628) (lf 13624270987)) (node (lf 10994736881380318601250) (lf 8264961083723387158552) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327672045589) (lf 1044957718224109576) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 127550597431391) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 83568521404440) (lf 909818389563260966) (lf 10134659219)) (node (lf 1098979476094877844) (lf 7896134290838605381660) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 12839492372788973043740) (lf 1044957719029415956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658288700) (lf 7231952413996934955016) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6789122479188201341064) (lf 963883583041880142) (lf 9003056040948131495986) (lf 6789122479188201341064)) (node (lf 1564855) (lf 864793388674187322) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 93464864358442) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 801717706734059532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3260747) (lf 9002839851673342902292) (lf 11074183301)) (node (lf 12953329809) (lf 7600923328666862616592) (lf 9002956971651933814852) (lf 12953329809)) (node (lf 61028197556295) (lf 8855446081551400173658) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194665) (lf 1004423676470984774) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187981) (lf 3375481) (lf 990882084149493796) (lf 1187981)) (node (lf 1433647) (lf 9298023787849274884120) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 1004403881369075724) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515496) (lf 8117197971152999383048) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83418980732527781374738436) (lf 981891931620196380) (lf 828755793951522858) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 9298239962830412316700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1004410480049553444) (lf 778319) (lf 778319)) (node (lf 974943) (lf 74774038937608) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 136352529055828) (lf 882806689282687032) (lf 8043618171440365453450)) (node (lf 1614019) (lf 7896134310629814681664) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 122607492530226) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 882782500026875916) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 882786898073387028) (lf 11208351879)) (node (lf 1368103) (lf 981863889644453904) (lf 9002956974950468698186) (lf 1368103)) (node (lf 1513271053890756686) (lf 666607518017028104) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577896691) (lf 1044957722653294666) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 3441023) (lf 9002920925262728740900) (lf 13892706443)) (node (lf 7583686673) (lf 9150548914451132366872) (lf 7583686673) (lf 7583686673)) (node (lf 51133398278171) (lf 76973062479884) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812360888) (lf 8559955857719852957704) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838921751) (lf 878307492667850806) (lf 8560280135584721895466) (lf 5838921751)) (node (lf 136902151184567) (lf 8855364992568851546158) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 1044957720103157796) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 1098953083654373384) (lf 1827007) (lf 1827007))) (node (node (lf 121506840682645) (lf 1117015865977405536) (lf 1098979471933669432) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 8855419045659984740416) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 1004423675531460664) (lf 16175145189) (lf 16175145189)) (node (lf 3195173) (lf 6125057704176870785044) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 6789167512429386874900) (lf 1204357)) (node (lf 1319055) (lf 6862891436130552741904) (lf 134148203872316) (lf 1319055)) (node (lf 1908873) (lf 8855419053356566134862) (lf 1908873) (lf 1908873)) (node (lf 13429788193594314408036) (lf 134155384815676) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3490145) (lf 1044916484659019796) (lf 2885787659)) (node (lf 7046750217) (lf 8264843990133075312664) (lf 9003056064037875679324) (lf 7046750217)) (node (lf 981902380672499858) (lf 909832137216704520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724918087124272316500) (lf 1044957723190165586) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 79724123619464) (lf 1080943082922860560) (lf 8560118003799113007142) (lf 79724123619464)) (node (lf 12416606357) (lf 837755298235498524) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057755) (lf 891794096455729172) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 8560036922513145774088) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 84122774184073) (lf 105558753960000) (lf 9002902918560800620594) (lf 84122774184073)) (node (lf 35738222026781) (lf 8855301946572114755638) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 1004423674323501094) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 9002677717688710758412) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 8117369114535909539860) (lf 1409392645)) (node (lf 2214797329) (lf 8264925050528321617936) (lf 8117477227315245695044) (lf 2214797329)) (node (lf 14832722117) (lf 1117015860944044116) (lf 14832722117) (lf 14832722117)) (node (lf 16175194343) (lf 107759388057668) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 3260781) (lf 828752495416639524) (lf 1155085)) (node (lf 11745452171) (lf 7084387477402337886232) (lf 11745452171) (lf 11745452171)) (node (lf 12544308438262509879316) (lf 1098953083654496264) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130791) (lf 134153237332076) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 981891931351760920) (lf 91266713518118) (lf 12013723795)) (node (lf 31339772796967) (lf 981870486714220572) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 1099000914557960212) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975708) (lf 7748461248061741924360) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107127827) (lf 1080977173353726030) (lf 909828284765143096) (lf 6107127827)) (node (lf 96718788228421268288241696) (lf 9298023806540972556346) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 1044940128319766570) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 8560117989505461846028) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 81369229656084) (lf 1006706695)) (node (lf 303139) (lf 8265006115321614434320) (lf 1044942872938086468) (lf 303139)) (node (lf 113813078204559) (lf 9150666047623862812768) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541480) (lf 108864469827654) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171471) (lf 3539321) (lf 7305793448880598712356) (lf 1171471)) (node (lf 96218744414351) (lf 8265069170114444247064) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843415) (lf 891789698409218060) (lf 1843415) (lf 1843415)) (node (lf 13872528070710125199416) (lf 6051198663690790535176) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182981046451145187332) (lf 1135014318951071772) (lf 8560118005998136262698) (lf 10182981046451145187332)) (node (lf 66524816023607) (lf 7084387489496965791790) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 909832139095752740) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 882780299124572168) (lf 2105583) (lf 2105583))) (node (node (lf 33537319477261) (lf 1008923977362178134) (lf 990893079265935416) (lf 33537319477261)) (node (lf 1613893) (lf 9298086860234290741312) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 122607492759602) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 7748542315054057996300) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 891794097328144404) (lf 13356032135)) (node (lf 127005338427527) (lf 1134986279256752144) (lf 9003056054142271029322) (lf 127005338427527)) (node (lf 1728595) (lf 1004392885984198664) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1099000918181838922) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 107214061027363) (lf 1098968476817162276) (lf 7600842263877932630150)) (node (lf 7583834129) (lf 9298140881439586730008) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357961242) (lf 860277698713649172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 6567779555349635563528) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 981891933365026870) (lf 828760191998033970) (lf 12282159251)) (node (lf 16711622809) (lf 1116988373153251374) (lf 16711622809) (lf 16711622809)) (node (lf 942187) (lf 1098983323445657636) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 990866692060708872) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 1135039060579942512) (lf 945863679390810172) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 9298167925027583557696) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 101162318291000) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 7305649324896429572116) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3244349) (lf 765693305882492948) (lf 1335431)) (node (lf 1269903) (lf 7895909104260166680592) (lf 120953527566396) (lf 1269903)) (node (lf 50033081278475) (lf 9150593980134220103758) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441399517284) (lf 1004413780731969604) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2885902347) (lf 3195235) (lf 747687702123823140) (lf 2885902347)) (node (lf 3825508361) (lf 7084333434206809341976) (lf 3825508361) (lf 3825508361)) (node (lf 51132995625029) (lf 74773166686216) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 1098993770618060882) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 878287699444989976) (lf 1044926379994873894) (lf 1204243)) (node (lf 16443138197) (lf 9297996768450533867548) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605853) (lf 81370236452884) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558077) (lf 6789203534629336137736) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 88520954912905) (lf 1008913531800387648) (lf 990889780731052082) (lf 88520954912905)) (node (lf 1423205656064114716) (lf 9150512902146787754038) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852597349) (lf 1098983323579875366) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 6789149493632830849036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 828743699323617300) (lf 4630683653)) (node (lf 6509830161) (lf 7084369458605781860368) (lf 945863679390908484) (lf 6509830161)) (node (lf 14765605060) (lf 1135043453861691476) (lf 14765605060) (lf 14765605060)) (node (lf 16040943791) (lf 1099000917779185732) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206980094371930122) (lf 3285391) (lf 8560118002699601379364) (lf 1206980094371930122)) (node (lf 15771984011) (lf 9297996766251510611992) (lf 15771984011) (lf 15771984011)) (node (lf 65426781003799) (lf 1004384090159480844) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781975) (lf 6051162634893771505672) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1135014318682636312) (lf 990883184735125542) (lf 14161436819)) (node (lf 101717107859607) (lf 1134992876326518812) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1004396186398179364) (lf 15101304989) (lf 15101304989)) (node (lf 139105000128732) (lf 9002839845076273135624) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10537361547) (lf 119852807913507) (lf 1044936275599523896) (lf 10537361547)) (node (lf 1153027620231119008) (lf 8043744288718243676218) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449944167) (lf 1098971775352168490) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 76971183144972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3260753) (lf 81371108704276) (lf 2617368583)) (node (lf 1351843) (lf 927820693713305616) (lf 945864778902536262) (lf 1351843)) (node (lf 999912930287337614) (lf 120959097626716) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 1099000917913403462) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723147) (lf 3391869) (lf 8117450188125295378468) (lf 5301723147)) (node (lf 1071961176664260774) (lf 981868287690965016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761433) (lf 945832893937762316) (lf 1761433) (lf 1761433)) (node (lf 16712130745) (lf 6789068426640514777096) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268876933) (lf 107214061338670) (lf 1098971775351881770) (lf 10268876933)) (node (lf 4362543129) (lf 7600923345159537033262) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600452128) (lf 90166329475108) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056431) (lf 882780301003620360) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 1135024766928781398) (lf 8560235107285029503032) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 1080969471202066496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 882810542673657912) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 76973062357004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1677795335) (lf 3391835) (lf 8117477200926966628372) (lf 1677795335)) (node (lf 1035923583015338118) (lf 8855419019271705673744) (lf 1098993765584617552) (lf 1035923583015338118)) (node (lf 63228026216531) (lf 860285394489851912) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 122610311200848) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 138551552344099) (lf 990882085223497764) (lf 44531361898505)) (node (lf 11289920813158002606098) (lf 9150666008041444212760) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 1004393986301149204) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 7305649318299359805448) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 97861904072754) (lf 14429905047)) (node (lf 33539064487979) (lf 8265123225404600696878) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 860285396503117862) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 1098953083654602760) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489035404) (lf 6715299469142098378768) (lf 1098986069003108412) (lf 990879889489035404)) (node (lf 127008023109831) (lf 963883575726997582) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 107758515421244) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 8560027921910960783380) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p34630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c4074808e8fcb1f9410853f1807e0f7a9f7c15527db4d4c1ef53eb824a2e623e5c88d0f96054a9f4c80f10f3226443c480d91a620329f3c63b0cb14f9615a838ea7c707040fa53e18d2e0f7c9efc83911914f760918b98a027403480953db848e0f029ecc24b07814f5e9aa88c8a7ab01bc9e8827ea7a701dc2ed8402a7a303c4076802a87bf0f1c1ef53cf8b16008413f53cd875e1ae40ba834aa79715243c38560a24f1e1c291814727624cb49e4449987aa1262806d3cb201a12c489353cb8952129480453c984660e5c9e3c1b303c54f162549248a78712c4254924aa7831dfc2a693bd08f221f443f88eb11c2223c43a8561040213129dfc77f0a464ec411a889b03c61f8641787e0a77b06ec37e847909ed437e38283909ffb3ff486e8ff50946437a2b2c5490ac94eee31b86350b314ee61d78175068d4ede11a8523276b15243bf85610d9e4ece44988d191a623429d8c549046a148c2b04aa986ca0d6c1b08aa8a75f3d3476881d91ddd4eae9d593af03ba077c75e53af9dda076476753ad8ba217d29d5cee11d8a076c7a553a980d6011404753a7823a20c2947d09524aa129c9474b99878e00fc0a9935307bd126633f849895672e6455953a58f161ce2809d013227a129c89653a39a6e3a842538e3ea743418490d84a723fd126609f8498957b0e5c55e539f836a11e427a539d87a6184c2cc539b8b1600841404393875a0e4a9ccc213043a06ba9cbc04700d6023a5ccc35f06b22e629cac21b044e06ba559cab306a62b329c9c13509354e4600c8021011d4e3e0228163271b0074047538b8aaa1544273538980d60a029c3c5530aaa12529c2c5d90baa1dc29c1c2b507210bfe12e82fea703090c0d7537f87aa04d424c50f98e0a0e4a7fed0f91ff6127c7fe50f9895a129c87c537d8bfe096c98153218f164c821dfc78f077d4dee1ea84988f6322343d85231a46248f42259246a6f309842e8827ca6ef0eac12583bea6eb09142a19370872b0eb41ca5373875a1c141ca5371838207ea9b7c24526db032c08c42e387620b8a9b5c3ab048e0eea9b4c5ff0c0e48ea9b3c2df26cb190c31f859887b70f1c1ed536384b6025c15953618b420f7a9afc10702163b0a9aec7770e5d4ac61e5860725624d629adc03b07c14d6612d80a305650f862d383e0a6af169c2ff83c704b6025c01d82b30ff20f8241cc88d10714d5644687caa6a720ec3e6c8250f994d462c385890e214a9e2ed92a6a69f0eac3cd8253077d4d363cd856aa6971e3c39e53498f36094c1e0534781d204629a2c78f07811dee3bd83b6a68715243c1846d0ac54d0612783c0a67f0f1c2d383dca67b025c98752b58b4a4ad299dc3d10aae1554201480381460ac208ec8d91005045e08e8217022d4ce617482f3145d4cde99b85ad0b52496a99bd0e30b4a439299ac29b051e4282999d333248a16ac94553338b4a169c923449d827e127219cc3a706714cc601a83dd01061ebc419532f806a0f72038c3d100e203d4201514984b609748a4430f80564aa4187834a8fff23ac3ff532d91221f6e47087daa6571c0437f859884ff098413f52a784c24a9a1e1c3ab07854ca60da84f888c3155c07a8460a64f20ac44bc899112d4c9602492c500554c8e37e81bb070d4c8631a877083ff154c1d6870f0ee107f60fe821303fd4c0e2bd93030c3d4c7e258931d8246055298dc5c900ca0fca3f7c7ef0f5f236c3d753198c76197298bc8b50fe14c562bb8698a62721cc47587cea6231c9430f530f805e041405e530d8f4220c2985c5ff25d14c2632685c1260f186c982c57b260722c446c889ca6031c942578698a5d7095c97552ff8c9a4bf62fe861a84d3095c13452fb8bfe186a97cc7270add4bde327856ea5eb0f7430f92f3906a22d646688b4a5db1c9c34c47f9a5da1fe23d3c7a7118e1a62978c6c302fe0d2a977c1030179212642492ed91b220c2975c03904d14ba6327861aa5cf067c0cb822ca5cb16ac01f84b107c14b8e254812502a94b862d68268a5bf08d410885610fc623ac44752dd879a199409284888fe705543f987c9917e1f2296dc4f9042221fc47087e4a5b3212446c87b4a5af1b643708770a5ab076c06152d382d21ab4968c1930daa4b3e3ea889911a94b3631c865ca59718ec17146e9874e059c357833b0dbb1b5440588eb119d1986381850c8c431b7437487708c3b174419f8073050115be310856f0c39196e32d87570cc14b262fe861ea58f1c341c852c1800e001496052c5826204bc11644618c8a1182961c3b105c11d062ab864508c91cfe39f87530e814ace004800325654b0633382fea57f05d41b481aea57b155c2304845911a2112428c8510ff120f646c88488f431e8441e52bb91b21fe295cc83f10954ade00380030bfe0ac295ac7270c3d21a63d388689153002400085c107e11e8e3d188a8907f1e8c41f52b38bfa109a958c4270f561ff2957c61f255b2124428c8d911610b761d882dc8f571eac42847fb900a23343fd48c18ef21e0c30b48958b6616e47e647c1912a23043e052ab82f205f401552a982f605dc015417382e605c401543c187560f02953c07705014a962a9842b08c14a8e32a865323d54a863ad875303820e4a94fc6530caa488a7c0d29f254200bc0198f80a5434a7c76b80391d794a7e0188037007a3afa94ec241076d) (ReplayFast.packedGroup 6 0x4ef404754278e06509aa48c3f908bd51f611a814728fa4ec2a47c3f908c552360a381e0a91721fc4485489a89e0f7aa43c797263152163c59318a907177c03d8418a8bf518c15a83c10426085ca2f54818ebe5102a3fc7992681516e0d9945a837b06f40df802aa8b70e6ca2d5345849e4d12a3ed3f5032951ee3aa875d0e7951e63df88baa8ef1aec3b844518c62114233cc6790ee151d612394738f320f02a38c75705c551be44b8564a8db00ec060546b81aa0b22a34c7030a661cf29b9c2b52882087c9b9546783660e5c0f2462f873618baa32c5250ef2158aa31c2b50ea61d5c1ca821f2881518629e873ca8bf51043af8394a8bb06cca2dc6f7071151663cb9400a8af1e6432f485790ae22922a0c78d0a81506e29f824911a5081e06b8207283551560e19426a8a715949fa8192a8a31e3429e9414a84b14f43c69424a89f1fdc41d544d844a06baa08c3b72822064aa25d2a90699114e0718452a8931c3c2885447828e063a062c0c500551ac60b784c68c5f1bdc0d983a50a4a1de411a8549111e224440987db117e0e241c381e303ca1cc43979311012e17fc33381230c3622c495d811d113a0ac417f86b10c5e2282a22c1750695510e0749441856a4b0a3f2c7db0fc950fe21a8442a87b1f84473543b837613e2a1cc175069950de035827ea86b188c32e5405a80a158aa19c5d104fd50c60b481928a8309242a0856aa85f14f42b5542d8386143aa15c21f022950a60da851f0dea13e2a13c42b0a1d5096129856aa84710ac230540184925002a10c42b039a1c3c287541f828e078aa0ec7d71109506e1c482ad258550660758118a82f4cb40f2541584a215aaa09c7db0fa150463ea882aa81f06d437a847909ed503631d92c2a8171914961540990d220daa03c6f509ed50163989403917e2242a00c53f0ad54ffe1ee93fd90721fa29f2c8a1111d4f563d6888ea783091c1e153bd80ce01a411647a98f521fa29cfc21111494e0e31c8462a6cf006c04753618b564f829a6c6390cad4ce63bc93318a4a4f4a997c2e32596190c2fa5329807e4f82990c63b05bd4c7e40d889aa6231cbc2d28730861f0ebc18752df8a924b7a97ac3c725e90b8613082e0a6031ab49e052e187624d9a96ac3c726614ac613093d4a53b152c9cf45618efe1582559c03725a923ce2d2930091e3169498846e986ba1ba2477c3ad27c923b62a593bc91d700d49b048e98e024c82470c0a32561237e1d8938291b72aa455948d985ea4ce2469c55126991dee1d1877a87c30f1c1f048cd878e4cba401c6071005231e3cc865c9133152c994488d807a4b82441c03f263d0abe12d82ae8567096c15942b184b60ac22b1c5490ac50fb61e483ec87e70f241f9433b874e0cea213c3cb084d0b561d482d48603097418042fd84ba0bf2417c3a325390ede1d183b687bb0f1c1ee43d9878e0f62243c3cd090d0fbe1e483ee87e30f241f84483879a120a245c3cd091512161e6848489eb152c27a44f98a9613e2228c54f08a11f9e41787e6905b20bc416481b905e206a408c82f10211f5e41787d684232264108486f913221ba3efc8990fbd215e44c8856904b226444147d591321f52008c8250021208e41288229003209440047f7904a1fda3dfc8250f7d1ece41287b29013209440447a9911a1ea2430c88d10c11ef644687bc90db234c436487791a621da45fc8e111bd21fe470887e902b238440a48a191d622823d6c8eb0f5921f6475887c90e723ac439485591d62152409c8eb1025202e475880a917b22fc463488b917e222a410c8bf10412226466888890bb233442e484d919a213240fc8cd103d1ee646687b88c67236c319485b91b6216a44ec8d911391e7e46c879e90cb2364432475191e61d42457c8ed0ea122964788750914723bc3a848a191d21d42319c8bd0c65182645786088af722842bd489f913e15ea44ec89d0af51fae452857a8fd3228c2bd42118fd208423f3c7eb04211f8e3f382108f5b1f8c10840118f5a00423d4c7a900211e963d280108f3f1e7c008438b874a0e2a1c3c3a5070d0e261d2838889ef152c27b44c18a9a1302262c54d0989130e2a684c2898f153426344538a9e114a212c3cb084910a61e5842888470f2c2114489879a12229e9c5490ac115762a4855c8abf15242af53cb84824f2a86fc3ad21bd19862a98660877f0eac1df538984c24e229cec263273943e61d690f8a6eb03349ba539387aa4e4a9a1c23f26854d663039358a68f093c9a3449d8cfe1272972c3c725c94f362d492eaa6470e94991531b87924c6a965c3b125954b1e1d692c685bf0ec416f44658aae1192284c5530a1110d61e9843488bf155c22f445d8aae1172231c55708c50d261d78348869b0ebc1a6434f875e0d3a24ac3d509290e461d68390871f0eb41c7428184c20a0213ec26104f90a0e1308282892f0f5424b427b84c209ea26ac55509a90d1e1d7834686970ebc1a5431384ca0c4a160c2630581100e1e8840289370f5424d43bd87560ef21ddc3ab07754a9631c92a48a23154c288450d8aa61432285c5530a15143e2a9850e8ad715442b5539b87a24f4a1b8c37127994e1e1ea93868b2f165c9cd53fb848e4d12978c3af25e11876130861ca7f3010c04753f7831e4fd644987d391a61f4a861d0b90962430a170c27b0502175417053f385ba)) (q (ReplayFast.packedGroup 6 0x1745dc4bb789ba1a92470cbb7053a238243dc7e710f653aa5dcc44b07e12ede5db95112aa6238414d8caa91c3554c5db8c7d11c22ee46739511005e32aa5dccbb72a22238463e8bb918e600bc6604bb998fa23845dc8031005e32ec19082ab1999319e1bf8cc6977331f44708c67006e31b2470cc7d2aa632c45dc88e1006a00fc6558c6d990231b2470ccb1193a554c5db8c791916238421c8418991708a410c811b191523866588bb718f2325c47082a91921325e1548c9691c332745dc8c7d115223841618dac9153112c95992b911512ee66588c9d18fa554c5db8c79075a1db4114875b075635b46a8954d1a9610e42318d5d0cae355c326844b01aa351c5dc8bd3072e2cd2658d511176d327663e8d71176e544464e8ced005e32c264ec0032aa62edc63c8c9d08723a1c7388ead1cae112c4548841109a109c30382c31b7532765db95112aa9322eaa98e2f191610e47354c8b8eda2edc63c8229083611943ad95530cb239446558e810ca6112c0858a66990f22e43de953c98ff197c08c8655020e299a63ecbb72aae31f4aa9951118e60aa46b64c7d98fe0eb41d88bb7075e09f42c3827b00360b04aa98db72a220aa463e4c7f9a5623845db83b1075e0eb413e858704f6006c16082c891c32edca9a951118f20aa46488c8b18fe321c21c837f193a325c22588e09a572edca9a95112aa60eb43b6875b1956374c6958ce7019e197c7408ead1c22042c329837f149134aeaa98bb718f239441e495351ba65444655825b07620ebc13d8055012e040ca9e87b50f3e048c6f88d2aaaaf2edca88955699030a9c1908c809be3554c15283211be1555e5db83d72aab554c63c8418aaa72edc1d783b126f15546339937aaa9f1caca97554d808200d4639554b8b1e0b0274fc125075a0ebc6c183130cea3a7a422c8450fd11fe63fc83dcaa930eb41d781330625551e0b494d12a8b4b3c0c7554389f612529eec4b127b95506339937eaa6b0eb41d783b104f609f400e9534aa7f02a4160553d812e02f2a9dc613016a0b02a9cc879114954de2ff889ca8df181c213480fa8de203aa9ac589062554ce2a780e3042154c64ff8357140531e61d783b10bb601dc1414bb7976e31e2a97c5a904d24c5c9644d39808216bca4447f18fda1fd43f8883d0f7a22d421380bd08d6186a5dbcbb71a72548e2d780412a455226a448268aa5b17041f64d8b8c9a186a63ccd8b082631e2a95c0a30c0e10a2a94c099261d548ea9182689b3f203c3ea818e9b37069c1bd4d878ce61a926c1c3ad075e35fe09f867f062535f645a8618998f000c00282b30ff60c0263ccbb71a720a6c63c4bb78ec60eb43ad83b10756331c1618d7d1b36361ca948d8306460c546cf87391afe1c9c1bf8b5d05ca2edaa94ccc71b0e0b0c6be83ad0eda1d6c1d883ab076a54a418e8d7f06fe2d5c174865d176554a66c383b51b361d8c3b6875b07620eac6cf87390e4e2dac174865d17f5331ea94952b198e361a67ec667024633f417f8807023a4d54461815306c61a5a67ec35706aa054c9eb8696998f360c67e8cc70452086411083b1075607641da81f5160e0b9c08c8a18aa5754a467e8cc70ec6086411083b107560c8c6c381f51b3e0764a968b0705d22ca49d2952b1b3554b66cf8d870ec61d6c1d88d9b0e721c9c1728b0caa571c9c59655299b0e0c846c18327076a54a46c38d831b3e1d8c3ad83af0756366c39c872717360d640d28aceaa530a9463c55278b3a4ba2a92c09701814d8e2ff9362aa471fd4a90c83907b94fa69f494eeaa3f076c0aa551d8b82546e02e83f2aa3313249bf55178cda04b424355158cce1a5aa89c673272554461d783b12a1f01ac13d550d874a1bdc450550b842e087ca5f550984c6098416f467d8922135233cc67d0cf11cc637b8730a94b00ac9e894a4aa0f038c22855058eaa1d9432c5503815e02942215501819a09140fd54ff84960eeaa7ec3e529f7177c20c54f9839a1c3c28654038ef2500a073c0e501ce00aaa7bc24d285f1e34a1754f583661bdc1c354f38a7a53ca469c25311a553ce3c6873ca9e31b041a754ef8d6605bc19d54ed8a4a0792a75c1690d5a1312a74c2fb0d060cc2a73c5af07bd5396a7282a9053642faa72cf3b053a3be2408c8111135538e954802b060a0d2aa70c30907254d1e0679346a64b02a41319324a9bf147c28e8c38a9bb08d40da8519282f505c9e954cf86ba533aa6dc35d02ce1abc19d54d98d1a4ed2a6bc17f09a9535628b8a9ca9a708ec0c954d18d5a1b42a67c1672995533609e81390459532e3bf94538476514aa64c373035d523e0798639291d315e0e184310a1d308ea648c57151211a461154c9a99211b42358c1ea9932a142338a68a98f191407a8462a96b05bca5a54c58dfa50eaa61c2b507295306078827305c54f562a4816927aa1592a5bc645296d4dc606a9370a97f03540fa5403a7a6500c39754bd90221d42a02c779280952ee9e882e2a9730f541e9850aa96f03d417154b58d660ce2a59c42b0ea61d5c28794b1843e4af2a1ed43d03c952be3e987e2a95b1f940f154ab8b420f72a54c08128f9529ea1e872ea94b0adc96154a3874a204c3d6838702ca0bec1a554a1836a13daa4fc21f0a1d52769aa87fca81703d4a05549b80760f74a4cc0bd0f7e20eaa4bc83b07b952561fa845ca927) (q (ReplayFast.packedGroup 6 0x17f42118dbb09d633ac21e8ea4aacb104c65780e1034e37ccab1c29f29cd1e9e3d38836aac3119c618555f816e1102aabd5571d094fae9768d2e829f15542a9814f1d2e155c9f584350046125a9f5c14f1d2e163c9c3414f829e33ac758843b08723a9471985a7093e557c9f58d2eaabf053c675843908763a94719849f0eb203843b0873d1d62057456a872b1c252b562a88553167e30cc28c8c38829f03840a78d2f02ba2b52a90c2ed17012b567588ad51d4a548457685531c261cac0ef8b3f08f22d1aa90cad52a4152262d392f495ab03840a78d2f15aa52243b08759064e1ce256acad51add52262a8855329112b5675885a92aba36e404b85ff15aa1ed43df92bb11760ac4174861aaabb154c2ab9559816a184c21a4ad58072053c697953d15aa32bc0828e8495ab0694070414f9d622b540a78e33028602dc115821b0446104c65784371d4a07dc74281150946303e0828a1c829f00dc09283cd094e053c9ad4ad583b2384a3e1c7130a89038657687c31d2e2b543b587590aa2154c742865701c211e4aac8af095fb112c7424ad58aa6155c56a847915a12bde082844b14091f0e57e92ed1a5e1f0c675843d2aba54d471947c38aa64e1c2c785570aaa125c01184351cde0f2c2c4801d267639549768d2f0ce63ad424c8dd504ba047c2a88afd15ee1c4c2a281d1006e02640a687c30f921e7c41b805d25ca303c657555d8ed61d64742865701c1556e9768e96aab3119c5794af79d622bf43b587590aae2bdc6978e850cae0384a9a8e33086e39bcaab865315b1555e22584051ca91026204811481c315442ab8ae115a2119c57140df81be03843cf555591a21b5257bcaed0aa64bb474b955515ee11e45735555a7161a7c3b087590e71553637784e695fb555475285510aa6553454a8afd0436088c19281f8aaab55546978eb51d4a55349768e131d2e1ca42508ae6aaab3a942a885532a9a2a5410d8223028607e2aa9c5550aa64ae2aa6c7610eb2553439d53d7a7ae1a62a90c7610eb21cf257ec7610eb22bf439d8ea50aa2548475285510aa6554a57ecea50aa2154caaa954d152b2a5457e8af10a4a2bda57ec5190a3e2bf2aa6c5510aaa5532aaacea50ec21d642a885550436088c70983c303f20c7c1c98abb2a9b1a7c2734abb8aa655345638abb07322bdaaa9caf115ee148456f554d8aa25486a908afd0a362b82a90c5170a2a2b9aa88c5ab1731303e2098e3295db303c57654e7864e35baa6bc03b2a41303e3b587590cae303aa44c15d0a89303e74285510aaa155c6079489181a312423580cf14f1303e2aa855729ae539c607951108d229eaaa4c1a72a6a34ba0a7d353029d54d625884a71d6a54ce98b8e96aa2308ac10d94d4a9cf08ac2aa821b0aae119c23694d514c1535e11585510aaa086c2ab8c0d189211ac53c94d5811a0452a44ce850aaa155ca448ea5087a10ec7588e331cde169ca6b846708da298404694d50831535e2aa8557181e11a42258a7b1caa0234a6ad39b195e366402d92d4a91352242aa8515185615542ab846717fd52262a885550aa6155c6208c4308ce302aa15c76b0eb2197a576c76b0eb2197c2ab855515a615445758aed08ce3a12456d52111594bb62aa855325d950762528ce0a62f19cc9c352ed826a125a960c7cd02a94ae61ea849c99b333649cd8cc8a55f2cfc59bc517166d3ade38781cd07293ab61ce839b156d23262d588c31192047441c92c107bd3a7e2fe8cc78b4e331a335c66b0dee0c021bcc24b06f20f0a743c5490a421a342b093b30da12a5654a94d5152d3a06109942a9ce317446db4e6b86021fec9b147f1813217f43f84e5782aa1f243dd4e51a60a362a717c1d925c5384638185088fe707643f982689bf7060c2734df5820a030a6f8c099017904ae1e6812b012a1e7a6f5c1ab033a08b26edc1c30a2136ee04c8dba9ba7170402e83f09b7717f42134bb98b822ee264ecc9d03b223249aa92e29b6f0cf41404dad8e0a1ce2435c86b0f9a054a6c1c75d0eaa35de35187389ae31b0ca6b4d6d813217f495784269ac70aec0e4838e9abb13ec9c94d578082539a6a8c30111060e6c34c4d47876e2f143684cab9956369a695c12d1a55350e2d7804104d134f602094889a5719b42444d0785a2200a67bd5331149339e0078300999b16bc02083dc978b20b446b4b1f978a2f1c28c8b1e998322f445b4cbb860220243f5481d823a2072655c2d111c1017e12c809b00be004264bc57f0b1e1a92648c5ff0c3d322e6c18c97199a339c6a58cc11ac632ac6bb831f063233dc6a18d471976129c6458c911a79322e01f83ad0756322c6b885f7076a0f7c41d88350f9a22d40aa861f19db0e6c5d74cab992e339c6a58ccd198233b4aa48cf71b06358c6558d71193a351a676cd710b1e322c69e85ff1b06358c25286651a8e1c9c34c88c5116a4ad2673cced063633346c183151a56339c6ef8d071bd6376c64e8cab99562322695c315063a339c6fd4ced862a37d4673c28d11c1333666685ab0b4a38d2666cc97199a169c75b85a7063a35c2666cd4b063a38ea663c3df25e6186a65dc11f1d3d32c61cd8b8a995720e49724c9d895219949764c97850a2382648c8e107620eac1da82d116c1322e1d683b12a7d3206252869698fb1b3434b4c79a83a064a639c5ff11e131b698b861a9773) (ReplayFast.packedGroup 6 0x384113875904361d9c6f9806306960f0c1ac835f1721018e18e805e80c3017c98b8e9700c204940968d2f063e3752030c3df1062270c61c8e5500be15442aa80e10306139c3738865262e3a5c1e685530aae018460089bf184e122406f83e90cd21e7c031809d013e02849eb409d80be4c5c74b85530aaa309c25d80e102d2155c600823b18c2151c3f38e85089a156c3a8406381c2154c2aa8c2702d208ec63087590436151c75280630fce226c9e583c317b5018e04a80a119d610ec737406187be20c461c8e5500be4c5c74b806109de03844e185510aaa060c2738afd01c208ec43287a100be4c5c74b83cd18c2151c737955d1b72096c06f809d090e15cc1f981b90cd2018c96d41b980be155428b869f185902761e6847f14c501861ef8831138630e472a80e10476017c2aa8835116a20f43d0883b262e3a5c1e68c610ed61d642a3855717fe26ac0b484bb1d0a01843cf83f1037215c42e2809d1cde55746dc809701363ac432b8ceb0422301421d86511d4a13b4452409d8372038411d805f262e3a5c1e68c610a8e13c404e87e70ea22304758406180be4c5c74b85570aaa2ffc25d847f01c205a44d5823b079a31842a3806107d6227427787e70422221437d85fd1d611bee37d8c610a8e39bc27c955d0ab636e430188a489df13bc9ab8ea4a7af4fac7374eb580ca17241f84c3980be15442aa80e10306139c3738df30aae30e24e1c05f0aa21554070818309ce1b9c6f993171d2e0f342a98557185e30a460189c3090211fc5318e5518734e6c2068d99052632ba598c3271a5d298e2a9855707d20f9c3cf889d0122107c2fb84351cdd052633293d725c505162a98557183613ac21c8e6e80bf017c7198149087a3a940a28eb50ed61d843ac85510aae3a1475887370cae1c9461c8c0908ce30f20a4c05f1c66104c0a4484f8aa6155c22584eb16610526675805f1c66051475a876104561d6410d8caf029239bc7428115086e04147528eb10e6e1c9453b41498292017caab8e328293017c7198145195e33ac115821b0aae3a1408a810514bd05161e78eb501c215542a9884f1a5e052425484af028a3a5c752849d1baa10f420284131d62097421b8ceb1d0a39546578e6f0792017404c844b0f4a21346dd484f9d6a08ac10d92ed1d2e1284752843d080a104c6758e85022a395465781050212112c21b8e6e821315542a9855714c211e4531405f9d6a042402f803f008234bc6b7884f064237ca9abc4f3037639bcaae843b1b723ac49ab8ceaa7d755746dc4aed8306074a479c23b0cd71dfc9e98409a7661b5204ec09d00c2109c2bc801080bf03840c1805f03a71b1c9c5405f9d6a017c332936080bf074c75a85ab07be20dc45e8831023a20ec0708c610aaa151c2a98e9707aa12746ea93eb0cce1f342d583c71106048c34c8697045e06d4335830105fe147c27b839b02ce2204442880d10361f9ca6d805f28b9074e75a85ab07be20dc45e883b0f9a20c408e83c701c231842aa855308123a5c1ea849d1baa097433388f31d4a4bb4697888302461a5c11781d305fe2bb4292869895db15442aa85470aa6155c6208c1502de53ac06f87e390ee1f8a479ceb5106e22f441d87cd0b5623cc38985550aa60f5424e8dd50aa24bb42a28d2f03a2220a479ceb50aaa154c1ea849d1baa199c34c44099d6a16ac1ef883110ca199469584891baa0494204884f81c2060c3ac876706a21bbc9c544099a5e0c5c6f9414f82d208ec3bc93f727a503fe1b292d281c33ac407f8e330b4e1dac3ac85550aa63a1432b80e111e610240a78e9725da125c697811f1731053e75880ff1c66169c576848108fe213c657814f182f20c41ec414f9d6203fc71985a7029e39bc2fe83cb0aaa155c41e8427089639549cd806d1b324cec12c85bd1139213e75880ff1c66169c0a78e6f0bfa0f2c2aa8557006a2334418883d084e112c72a939b1b32096402d879e88130384758814f1cde155c20f86531809038607f8e3301c25524a9a81091be634bc75a81a52ac632ba084c4b1094a556c69740ff909e10f43b587590cae3a140848e9715da03fc23c814f1cde08ac2a8821b0aae305c6018c35089611ac72a840914e1305e3b587590cae3a140848e9715da03fc23c814f1cde0384115821b182e112c23384691caa10245394c178456086c2ab8c0508da535452f40ff909e042474b80ff1d6a053c73780e10ed608ac3ac85510436154c2ab88f3095234bc0d284051caa3a1432b844b182a305c21e846d022a298a479c5570aa630042a88c2f0ed61d6474286572ac1213e0848e9701fe3ad4758814f1cde1d843ac85531d4a1cdc250857589d61c946194109a5da34bc0a78e6f0aaa154c24b9387003a162499d8e5502122bf407f8eb51d62053c73787610eb2155c6dd8ceb087a3a9439b84af0e4a3022084c5530aaa125c00e93870b124cec72a80ff1d6a4bb469783cf093a3754091866704ba3ac42d2814f1cde17f41e58aed109e1eac42688bd0fd223cc1f58ea5087a33ac04c80370f4903fea998683029e39bc1e580e115da31843b587590aa2151c2ab8413195e55946979395024a00c41a886e7080a3a1432b8e55097a12ec225805d2ace214c42587b3107e020c1f880f9021203fc2ba8c2300221b4c05088d10fc5559e742814f1cde101472a844b1d62)))) (q (q (ReplayFast.packedGroup 6 0x316428a8c3c8bc334a469a8007197e017c3b5876104561d6410d82c3019e343439e92c30cb20f04395864f17f62e241758a8a88a304b43368cba800f001c02f8d6f08a21784aae8d010b3a10dc68a803b0d25178622880072aba34046b78d290bc234dc6dc8c731a2a22e420987bd1a424cf463845e180be35bc22880072aba340469480b70ed608ac3ac821b262e34942f08d150826195c6908c71022a193408289d88bc317fc2ce803b25ea1cac68644519ade2bf4003845100be557469f85e11ad61c646a785ff0b3a35846c588b90f7a4cf463f47198bfe025c2ce83c7007636e46bd92ed1ace127c9ad8831107620d443287bf116a0c7c060861f1a82147c69545e1aaba34fc2ff859d086e353c01d83dd106a22d46c58d6088a3017c0038d6f163e1144976955d0bc21c843e187191b651f0eaae8665064e1c646e04721a5da33ac71345e1a5da1674aae85e11b520fac713825b0bfe0f347288e248bc3557438c85e10d8e4e2c0d38da30d9a1c8238cc03b0b3a1a4e1ee85ff012e00ec3e145e18b3a1c849768db3078e12949ad8837117a1a4c3938da488a32c7c02f859d2aba11442f08db51b520f1c9768db3093e4d6c41b88bd10ae199438c4857aaba1c861938dc08e331c9434945e184b62c7c02f859d2aba4bb42f087210e32389c1e68d2f1162230238cc05f163e4bb42f087210b3a36c438c83271d4219b418d8dd88e4332bc02f471980760f1c2ff825b0af6227498187b910625494293935a8bc317fc12d859d0bc20f1c6dc81451d26129433293fd26b517862ff825b0b3a389c1f585e11c55114658f805f0b3a5574976832708a236a471383eb1c5638fc12d85ff0bc30f34392866526051146aae841b08a237043668bda88a336f46d885ff012e00ec2ce85510a8e154c2ab92f50bc20f7439087190d5220c441d883525761efc45a936305625494a9e8d8b0c360e9428f852501b6192460a885708a136f601d92ed1b723a4c33285e09b730f1c2558c7325e64d6a6d8c3271d552f6e1908da28bc317fc12d859d078e0f744188835113a22d42f0861a963f0c9c976955d016e017c3b587610eb2154410d82230aa610dc39b865706360e540fd8bdb1b62096c2ff8db91c1a3a4c6e8872706fe2c7a6dcc59d079a19946dc92b50e4e22dc98188bd028a128434c4db99c1236e47074bdb9b823a8470b8dd90cda04b45ed4db19b6636d46d88db98e4a12843268c3c9adf2bf402f8d351aea35bc2cf84809adf001caae8afd1aea34d405b8d6f007636e26b7c05f000e34d457e8d752aba02dc6b783dd1b7338e421b8ea91b7a1d843ac85510436088c2a983271d761cdc18d83951c2a07ec6eb837f0e522c7a6b7cd351aea4bb474d8837117a35bc21b8ea9064e0c8475d8df90cca128463e4d6f9a6a35d471c92ed1d360c9c75d8665094a0c849f086cd1bf1270e2aa85570b8617044e14d2f8bfe2274675c66d0cca372418f8e3e95fb001caae8267016e0b1a460ce39261636a2003c00701430a7402f400791820284017803b000e38e42098cb4800f4bb401d802f00be1dac3ac865900122bf40034c7f882631da57ec02f016e08ac10d841302322bf465040099c4e104c65240078b3a00ec0048003000e155470f83eb0bfa193c97488b1107a2274214847f08f630aa57ec64d020e27662aa855315f9028605089d898c3195474549d9816e017c4ec8413088527661548cb48f4b04b418044ef88963ad2240c3271d75028646080a100be1dac3ac865918c24bb463f84ef0c9e1202277cd67064e3a82240c0b7059a17f404c83cb0b3a15442aa855325d222c445c88b5107a1ef46dd84291be2030408381d10a8a1c4c4ec89c9185611fc24084ef26061e942de80552676391a4ecc59d0aaa11e423d89d9260632be2e185c1064e06e263fcd5b064e39da630c76b0eb2196402f80a111824bb46308e670c9e02dc11585550436154c7318119020e2bf2630c68300be16742fe8c610f7e22ec9744c6181321d643b085510aa603040e88c398e7215123e1c5510aa620ec41a87bf0f8530b622588b1107a36ea3e1c8b50182187c0e887c297b70dfc7354b318cca1c9c9be4afd94e629fc23c8a7a94c716742a885551936329465080990bfa193497f88b1117220f43de8dbb085237c42348c3508f231224e1ce5b273636724dfc5c30b8234ec9cd8d54918334744608d210896348405b805f0ed608ac3ac821b0aae31fa460c05f0aae155468c939b081a33fc14b8c708df715542ab85c30b8233fc334d39b1a3104262258105021117160d3938a8ab71f3c0c944ef89020fa43cf44ed86360c846e143eb8aaa155c2e185c11b1a4e6c70d41b98aaa155c6d0939b1cbd05162aa85570b8617046cb939b1c9d03863df9496814302dc222409f8b464baa04ec7a30bd1018e1ed92c11075018646888a280bf017c0308e33262e3a5c115821b0aae104c2028caf1d0a39540318ea5087a10dc67581151cde0414225810914bd018e0308e3300be101472a8e851c264c5c74b87610eb2144c03184391d621cf4737872b08960512031c51300c238cc742805f082632bc70993171d2e08ac2aa821b0446154c67581fb022a04140ef8a1f144211e450e406180c2548c6b7406180be0184a9a8b3080c3017c0318061007e0104a738d2e80c7017c2d78d6f0646) (ReplayFast.packedGroup 6 0x5540c181d108424e2c6308d9688ff00240fb8d8d0bbe27642d083df106e22f424e8d9514c619945cc8aed0d2d108600481b903ee36342ef89d90b420f7c4188865107a12746ca8a630842364427584890aee170c2114421801207dc2ef8d8d13b216841ef883b0f9a108441a88b50af6364c6ce85f70c9a185c3958d888843298ca8f8cc883ef12746ca8a63001206e42098c7b1b2600c40fb8d91084216746ce41f79b2631ec0a1822b0436088c21b84391b2e07dc664811503b6303a210c05d079205142aa85530aae112c4d58bff1802374c23f8847107e0044210889e893b00240a181b9044e15543b385530aae177c1ea8477093a0d3c5338d8d0826364c98b9387092e23042c7802306a210d46c8844b17fe2e74359816f27d21312533c55514c600242a885df0b42276498b93871b42198c9f08b990d8e37ea531c5550aa604940918d95257236024ecc03f0082027469d49c3887a365a2e1c44b1b2504262a885550dce06b42734009853a00242ef85c30212050c2a885550aa6270c53184b1274627646d04a638aa215542a98d8d1c4e276624b9387003a162468349c38286089c2aa87670aa627646c689c31c4d27660a182270aaa1d9c2a984b1274636844e1c3d5093a4e1c460834b0b124e22084c5c302861dac11382230ece4c5c6b38d9504be0c8c4e1804700d604224e1cded055632922e1c009028606e425384a91a9e363471f94fd0b2f097c23b876b044e088c3b3804700d60c8c084c31d069605042cb94a504f5002620981b90456086c2ab85df0012170c21e843702124c5ca15811513b20a8c6628d5b1aea270c6b049d982863e0463b8c6b193632e465a8ca104ae168c3f8888c8213050c7c084370ed61d642ef810918d6195c5318cb4821310dc115821b054633146ad8d67022a04246b045c393b2170c2518d67054632924ecd3170b8612bc6bd82a31971170e6b582a3195100262e1931707ae050c2a885550436088c191939509ce1a7c4df81f9001237bc1558ca8801315442a984a3152a00240c48dec937f154410d82230aa610f40fa85448b8706e40a185df137e27642548a671d26365c9c385c31181299e0a187610eb2154410d82230aa610f40fa8c3891831d642a885550ece23024ecc76b04561d6410d85570bbe32e4755843d086e33d408a8e771d76195c74789c3820a112c3268a66937f050c3ac85510aaa1d9c25784a31b423a849c385891a2a23069ca954c8df7008c21a45c38b1234520dcc1b905522fc21f5c5f70bfa15ec6c841b9881a06e414e8d5506460a9c57e41b9881a27640dc859f028a177c04e82a715fa0c541f586670246104c7028e1b078e00fc25885c310620f7a2e1c25d023a2274180837f1b56557472185fd1cb50b861a582e08adb12a434b43eb8aaa155c5ed41458b82170c2ef8c9507d6104c5f88145013a15b20a2c031028915b615188c0828b17042e18caf037216f464a83eb080a363c37d856d1c0a345458f84a919d6270c0a288b9087a4d5471789be9a2b15442aa8553092e0074683c28106d233c61b584e6938732bc4e14ceb83ba1ca40a449c3992a0fac2e085c3037215c42028e05256a270a657cc9507d617042e186fb08262fc41518323118132562e085c3195e325425884a703724c5c58f4c95995e17042e186fb0ada15542ab8c9503721b9c678939b19d60c646c04cf1995e15b437d85c10b8632540dc86e719d60c646e54ceb8aa215540918dfb17313256657803f1929336601f83df1062047409182ff29b62e6264ac56d0ae63252657c5c10b861bec2b685730bbe027427688c125da19a40208b1f0372129464ac5e327c131ce6be883498c31a7c2a24bdb9b964e6c6c046fb8b86170457e86fb18e52c7e2aa85571b2a4e6c72546fb98c2554c2e185c115fa15b42b9840d1c962f6c37d8caf192a2c7c0dc86cd08264f841f54b1f98c217042e18afd063a2c7a64ac4a7192932be01f8c9588260faa630c5c30b822bf45ed86fb18c2363c1138767069616f49c485c30b822bf4639c2ab17e131862e1856d0b7a15542a9855727364cec2068d8118f6101400e812303120fac5cc84a7092e36525f8c5550aae32549cd8c7a97b7170c2e08afd0bbe050c3e18b1f8542230257ec5550aae378c9cd8d8493b30a746aa49bf8aaa155c66c48c18aaa155c4df469384b6341a334c6e70b8915ee2a98557015610d2276c09d014233ea04ec05f09da1a4c3e186fb013a4c5c21e8d251a2a168469a843b1a3a17f41e6831d1a1a340c12e866d025a32ec1bf82c31a0102763e18d370f86230402f859f0df61a4c276876b0eb210ec21e8d1d1a2a34d432b8d21079617f43268669113e15ec04e46698aaa155c12c89b519fe112c334457b8af61fa445a88390c2e1a341ec48c18aaa154c332866710af349495c8d028f870c9c34984ed03e61c863b087590aa2154c61c411b8456086c08d4693800e32fc19086928e3306949c54693999e0a9c02f45e184b61674a9b44ed8ec21d6439e85e109da0c9c3498ebb1d561cac70b46938d261c943948e148d273aa43938e0e89db1784003805f0ed61d843ac821b0446196438c869319c63aa4161864f0782383c6da839517f62f241da837f09d91c663b5822b0eb2086c2a98c550c9e33c416183c1258654845f846938d26193c63046938aa2)) (q (ReplayFast.packedGroup 6 0xa6c7ff533d82de131299dc1670fa623440c982a91b654c9e04094cea63b4cb49e9531380da117a985c3a70d6652f4a7752ff8ef214849e952f586060cc2975c47909894ba69898192a5b714941ce8dc0a583059ca2952af860643e2951d0e105363d72856d0ad05520a74781433982ce0ce294ec50f0a12071c9bd50ada1e60a6c7b5480f8efe203a263c6ad098d203e11d880e9f3b1e0c2b24f8182ce063a733ce670f9d3ac6299850e9d4b106426e939a901f203ca6d4ea1a58a060274bc6af06ba1b52745d4af031d3a1e96781929d0b1cac39391e8908f16142c188469cdf07340e2849a9cd71dfc3e0c193259e1b42086c7c102191b7636e94ee9ccf202c19d420184660e743bd419590fe209a0c8c19504020642731c20503c5397e2588d3880e34e6c03882dc9cb714442a24e5586b62e5a728c2a7051a42a2727c7811c2d392e95191db0c9e4762723c3651595390e03982809c6738cc79d82911e1938ce154828f222d38be152828d1de9385e11c94109c2b01a426a47378a6e1cda709c07704fd383677a82911e0d38265e283b697a72f4c2348bf29c0b0edc5e286d4974b05a40b38ba49c031abc6c54df5a512193c9454def8c9e49126f1cdef1bc537ce83689d9213137be32a8653212d378e844864f210d37763578167273d37660358069069d37567ce81031e05374e3bf823b0ac9372e97983e09b8b00d4a444dab80623bf26cecd9d1b56440a6cec64f1b39044e11281129b834f2c993882e9b7b093c1e14db98dfa4f926dbc4090ac936ce35786d49b63224c061c6af2aa902fe0618003017d36ae32990f29b4b018436a4da181d20b726cec65521e9366612281f49b2f199c09183009b2b535c45c4d9382460b826bbc75f0eae35da228c5810afa0cf46db801d06250f361e68450829312a40a44d91aa1252926c7c23b27a90c3e2c9830e98fb167c63e47f38a2a1fca6c6c03b07b9362e3ba8e86993b169464e4d89805e37d26c2c59d1b15360611a94ec926b08d449a4d7d8b424fc26b7c03b07bd35262d392c89a7b167497f4d2f8a32537a695c24b2991345628e940e9a0f147494e45618a921582675c77f0dd133863cc83c28cfb1aec33e4cd5873653d2657c70529e5315e29c8c56992b08d4a324c898a6e509a63fc53928a923ae1e3935a911b0f1c475480384b6200a12bc257111920be3c3882e8f87050c3e14c7b8f1e4f620fbc1f71b313186109821f0231303e8568fef09624282602c5a111992fc62d784ad1a792f6ea728299054e3c1a5cec0970bfe0ac258fc5ab07bd2c462e585cd0ee10ce6357833895fb0ad475b4afb815202949614aed8386143256fc7650ebe1a049dd4abb8e0e070c24685390a192a56305843494cf14e424d4a63854a53924ecc4ab0962424a4e1c36b04f926fe11c818e926b14649e94933926624d42cc48679112219a4d5c5490a9a312a31ec63d0b312306298842b296615ac10982170a1e1d7c95e489f8cea1a921bcc79506f1213e1288118908f05cc0d747f391da522c2af476f846a078a334c23503c9182611994668b2f0d5c1aa8afa8af7507466a449d8efe534223fce772aba3702170c66705fd027e04f931703ee177c170809d064e002423f8e270b2e0aa4647447f864e177c04e8761044e1d642a885550436088c3b3841306460c741e1939506960e4c273869f137e07e423f82ab191232a455d81dd06b22c4223fc5510aa637746f781dd08434abc59c42e1813e108423f85df000e13b433482e1199d11fe04f93170372086c11181430012127414e8d4f1ace10e421e8d5b1ac235ac0fc847f109d127624e85a3054600f498b857b0826389c7008cd5024a1fca2bdcca5024a1dba24ec21b0446050c0fa822b1a9e3524662841303b231dc08a8c0f1ac1108615082ab18fe353a04fc5df0b42108404f849d054215ec6a48cc5000e00dc0ec8009024a4fba2bdc5a10bbe0274004803f024a0f7c418883b023a1f34304831d1b8a15ec6654609824a19b45cc835905fd127604f85df093a18223b7cc890fe631aa304c09f084216842ef8ccf000e00dc004812507be20ec3e68ddd0af707640aa409f8842168498b85df19c2001c01b800907be20ec3fb857b1bda027c1918d668b8721cc467457b8bbe001c01b85a100120f7c41d87cd0542359c18e8e0d1ba2076498e4421854e108498b8ded06460a746b344218bbe108424ec66909da049424e45758efe537224ec5df0cd213b401f85a100120f7c41d87cd0dce15442aa8dfb02a511fe6b581dd1a91108615382e183ee1dbc11582270ece0aa414e8c8305c235121f5cc05186a11a453942e180d60c7416182e083ef177c0fb8007013a13b46648d3b25da36541f584211b42129425089c31b190fae2ef81f709da001c664809d1a764bb46ca85a308fe36841f58665030612746c689d903a64f8224ecda125da36543b087590aa610e421e8d911b2e367439b857488ff177c0fb84ed013a34ec210c66908410fae2ef81f709da001c664809d1a76168c12b81b9079205141f58421854236121f5d2ed1b2a368433287610aaa088c2a9855706a2069c56e938b15be2b44363831706d61a5c6c48d8107262ab44618ab929de227437e837f101a10741f5862b0c1107de23f8da1001207dc6c685df13b216841ef883b0f9a298c2a885531732) (q (ReplayFast.packedGroup 6 0x54eca70802a96432c845d6839b17ad57ee58d958987322d3a5e3cbc72b1157e616c95ecabef1e0c3bc8bfaabeb0a34153911ea26b0a341539134abe716846c655df8b4e363264ec03719394c0628a9300aba316bcaef558f83e65742abdc77f2b1d50ae3be957a9d631c0c75854118d7a50aa19cc35d0671114e31884529c271af4a08453b8e0614ea33ec5db1c2505e60bc867c98af1c2c62b4cbb84ba32ea70ac06d1c2956361e995bcaaab4bcc1ec48b390b622ca36bd56b08265634aaa80cf0592318487c95bd07a61b5ca9d55f193b6279423c89ccab7756ec9b255ef8f722012af6c06b2bb957ae2948889911220d2af4c0b30a0e073aaeac4a91f914a4694884a721313fee7fd95d520013fee25284b11ff5579e7fa9009051641b2af2c85b116615baa27c7bf117615ba5d5d44f06a60d845d555e3872e2d6a2eac5d504f9578618190deabb316cc2e555558ebe1d5c18e8738a8df08d40a39554a89f2fd41ad8b94a7af12ac1ef53a3814651ba854d44f1a85019603287a89c1b4e8c9eb8e0c8fdf1fbc1bd4f07a082413c2529046973304942538b989deb0cccae3832a8fdf0cf419842ab8066020c3f78268850f0aac1438f071dea0a5477c4287a1520a841438f16a153576479d42ababc20aac149829f21511b5e36b95b2abc3578484e8297217d57861518289222d577e2d385a12205168e2d185a90b5e495aaeec5d504fd576e3d084eeabb30a2c78655d7806a4d828f1d5d70962129c8f155d7a3a212a48e44eebabae3b8c77584a51de5575eaeb84b1094e3dcaaebcf6109523d62aeac4a721f5574e26a84e6aba30124ac355cf8cca1a62ae6c849084d437686e8ff509524392ae5c479028e420a555c3571555572601f84b126c1569633f95a4ab6300f477155918b4e4cdaab7c6a30b752a5e54b956eaaef0d745c7556faaee55baa90d4cd092d2abe11c83630d5a38122cbc5972b620d8c5574bcbaa422f2a846d08d094a41aaa99c75f0eca54caa90d59106c65482ae3c13302c55716117948cab871a7c37755c18856117aadfc6ad09812a5eabb823904662a5a5e3cbc707320e7458c4bc7978e0e5c5a655bd819e110aaddc2b50616437aadcc0cf109d56de15a82c4ab6b04d434055b38ebe1d5c39c8d770d3a4d9298fcc95263e516aad8c5971755563606782cc9797563449e4b1d97960e641ce8b1c97972d441cb8bcaab5f569c52e55758eda1dac30682c12aea02b411655ad8d1a1484a0155ab8a7a111aad4cfb502063cd2a51d4a3111d3a1e0b48e8729a1507e293941ea6631dd499855a7ab4e28641cd8a46ab1f1e04ac755a787320e7450b55498caa194c94d535b8476157caa4935a821b04342b155718ebe55c46bb93ba9b6f1dfc3568db6ab4b04fc24d55a382ba4e02ad0c545087d55861819561072551863af875728c1567e3469284aa63567ca98836306ba28faacfca5b14220d54522559d842615aa200c40100f1566e3af87570e712df65be959b14692df65be82ef05d62fa25becb6305ee2df2acdca5305da29ea520c6ad1481566616283c10152084cabc55978caa33aa3d2c6670f4956560ef8a28ab27056c0fa53e18ebe1d949f05591aa420d5c491558f8eea2fdaac6c9a706aa25f2ac5c3031ac550661289418aaeb02c4aba4e6b847639aaac4cb2717620e6c5fb5587826a058a580d2db160156162648418ab07174c2015581a42a193c909557faafe19543278f6caaff3dac3298f7aaafb03ac22f557b8efe1e045f94e058f023812abcc75f072655d2a9ac30d2a6955de120823504762a425c9c6ad172555d630682c082270854089557397f62ca41cd8bb2aae31a749d2556f959208bc593556d84c6097c163556b819e045a053c2c907260b02052c0a7014a08b2ab4c41909be100aab3c5231b8153f60b994fd005555960b7954caac70c0c87c9561843a0d2aaadc02302c554f61ae953ca9cb0854a72555786c620a2731ce630f9d5556291935a9b7315246dc8934aa9b14640da92dea63b0f54a7c89e89b03149498e8d80aa93224410287db03c15516aa286d4aa7b1dd411781470d1a53caa23c22f288d54de209843eaa6b0854109875f0eca1a041928140aa671a743405521924e0d744b7551f87a20f3c852d39108313c4e789829b214953f60ac81aea8230da4a0854f5891a1a025e2c23f08d215923bdc233073a1dec5e2945c9cc706d43d64829828e08e41ce85270ef620a441587d30fbe398aa79c1670d5e4df2a76c81d073d539e1a5834902f609faa72c2250231537e10983c0879b09741e654dda7ea4f4aa6bc23b1b1553560a3937ca9930c0c1c954bd84c209941a454afa7661b4a731ce63031d5296a8686f70736237439754978a9a345437a946790fe22ba2e5c5cb0be918f6320863ca8cb0c2c1c9545d8eea1a3436849bfa59e26faa2ac04902c550b613283d50cfe1662a15c3070695509e1ab8db2a83b14c42845411860e5112a07c23b26c64cec4494da18476051c9fb93b08daf098c1308da08da71b5c3a286d297b7298c5ed53f18d1a1cba9f5c23514314fa629b850ea02709c480953e18a22087426a53d98476059c9ad53d7853a0a1478b53d5a7aa43cc1429134a7ab0a7414890a4a7470aa4147829b21514e5623c927e8a7714eca16537daa8a1b429b1c77f0ac94d6e9fb855ea6af) (ReplayFast.packedGroup 6 0x740b1409187c60444048854f0a9238dc4318d2d10b235e2696c83d2c6e10ec70e4863812238dc66988631c62153c2a48e370c9a11bc42c87a11d72386468bc2a9081a3232431c5b31a9a041c2a7854908e2218c677c7f7279904460488cf31c6e38a4392854f0a92194caf2846e812333cc2c0859b0122044468b803f1a5a12ac1ec883119de21942414d2d8b02166c7538d2718ea216442d87a110663ae41ec8e4d094a54647484d178b02166c6a983dd19df20c441987a110b63ae463a8ea71d32396425584c9092a330e2a7854d087e10ac5ff4c758a9e152471e4c63999a0f642558d688223024467985810b36153c2a481110076354c1ee883110661e8441e885b1d720314237864d1d32396473984fb09921252088ccf30b360444252848310d220dc1ec425790821e844268831084a000c1ee411199e6024408885130b02153c2a6854918c63ae412b84b125ca20cc42d846f0c9a3a6472c84c9092a31be2988c2898c7166c2a7854b0a9221043d0885d109a20c423783dd0c9a000c2128ce884af16042a7854904ae11bc3268e991a66546472c42578b02166c2a7854b10b2216c41e883307ba000c2128d2d08763994a8c8e40822316042cd854f0a9233bc326846f10b2216c3d088331d724b941ec84a51a2d043e32a8dbe818b153c2a58eb2812333cc2c08091018a16cc63188311076043c41e87f7022232cc63a96370082350c64c8ca309f64e4c12b8c6e822320cc42d8831107a153c2a481112c6e11c408290a9198610ec6ac4d2d8876346a68bccdf197a546466b4c638b3623346598c7500824cfa087c8371116043c6598ca709563192087c8310f4216042cd854f0a9a00d46a9810f095612c47488d272a3258cc726410f8b36043a088c11102165892062c59b195a031475184ab021f042c08740c58b3600d46a98e950b0202bc9c98d2d0962345a057c4fb1cda2334418883d2c6e3aba048ccf30b02166c2a380c5012202bc63185bb008e357425584b1094a3a8c6968e95034a4e4cac384ff03de524a6aec54f0a924b9c1ec4d178a9615342a48cf9984e219e26b8c2e815f02442c0859b0a9e1534b1f805500da219c1ec8831106e1e8441e886511160fbcb1b848318ca39247208e4d1aba02ba433d63f00da01542d980910a9e153425584b1094a33e441887a107de219c68b8e4899f3333499f8d6919f2359401d81a52b1e330ab1fc0c5015e01140d2808e815f02442d9854f0a9202bc67c92e525cf20cc42d8d798ca611ba632c54b0a9258fa057c0910ca636fa048c0c50b3604440208d53199a20c441d883d0fee1e8474c8d790122095c699409198ca16142c1854f0a96151c0228135005602442128e73016602bc973808e9af3153c2a6805500da0fbc72c4d53894a5902088c1111d5d031607c80c500aa01b42a7854d0a92589423888590f420fbc433ce530b66354a062c0f90b02153c2a685492c8612c425288672c4a11c442c885b0f4220cc99f8001018a0fbc2d98d5319f254646b2486781f2166c2a7854910ce35e41ee564381f2166c087564187be50242414ce99d4e33bc21d8e728907152c2a686650905219e02080c5022316cc6b9410f8a9e1524238961f07b1031601f803b005a16142c1854718c633a46968111021e4b1406245298a96153433284a10a52219c24145298a96152439284a10a5158e6055802a9a87152c2a684a50cca58e41f04d17808216042cd964119ae350c69c87f1095612c47208e4d1aba345ab20c54b0a9258f41f08831106e20f444596371c8210ec726963f8e4a14a2b1ec4ab0962393468b963b834a563ab1cd409090558de2a7854b0bfa108aa96c84110ba042c2384eb98a9e1534a964eb38132109272ed409090b152c2a681250909221e41e888699e733cc75c4e3d8c9a11ba679ccf31c7a153c2a6854908223acc3268413080a11bc65b8e5d10b21e84a8e563586c64df2605c4d7181558ce02e83eeac4b153c2a48ccd1af3587c2384cf399e635e42a78549199a36fc419885b05ea11c26dfc54f0a925892679d63319e6153c2a482c31b7e3ae42ff86530b4e186c459846eac67041c01d854f0a9211c442d8833267e3ae2b18c66d05fd58be2a1873eac5b1e3c1de44298bfa10a207fc237010203fab15c7970c7215ac10b8462a5a708dc04092d2ac53006c076962785024b2a33bc67b0cee1dc2b12cccd2c3e11bab11c5d10501588623a961f90ba20d23eec6710cde1dc2396c6f50a361cb235bc15b02c24f421dbc79126310cee1c981410e1e1c2424a418b82ce078c3ee87db0fa62034413818b076e0a3c3a2833a8d6b1adc35a8598ac3b1e541ba93c084a30dcc128561b8d5a1b52128c2510f360f0a96ccdf125b236ea263c169098d36f63ca8dbcac2f17b4b0b56198f06584ab0bc5f1265558561fa94c6ac2708fc2368564ac2315bca3c80beac1f09c419d488989261442297c4af25ca2224297560d8bae1dc2b05d50900564f4403582e2a22f0a1414c9116ac1305d40d7524ba4a2128c92555938ce61252948d29124b1039e10b821f01963664ac9816101cd581e1ba83bcac0b1d7c3a98658ac0717ac2f7932aac0303540fe55ff84ce0b32afec323058957ee3af87530cb9578e04f805e82af1e4432f415182ae00140a854e18bfa549a5ebc2f305ca578cafd4bad816a))))) (q (q (q (ReplayFast.packedGroup 6 0x152426b83f5298e4e0c5bf82e9189d044e1e981128a67071c015450f886214dc21f43ef843e115c288425787ee19042314113885a1662048c54f0a9615342a4811307de02446208c1508c22dfc12b84c908ba117c3ab8639042e313c17683c117d9095e08983ef0a9e152c2a48091182a15346208d5d031b117422f8765015f089426a40918226095c679850f0122063422e845f0ebe087c28840918a1e044c057845d0226143c05788670a6e0242057c53304ae33cc2058405081a38c465685ab095602bc75140918a1e14cc1f7811304ae0244679854d0a9227b4626869113e2102c2028e3113c212ac75149f18c7215342a48c4908c22decabe82ef14f127b61ea848d09ba18f44f6868d13e1219e22e845f0ebe527a285c5090a161d7ca58450f8a660fbc679854f0a9a1524606850f18421a3443347f18fe24f323eac1cd2891143e1f785330226095c29b85490a9e14ec59987030a9a3034287821309be15342a4854f181a2b5c0a384dd183e1f541a88363077e2f425e1c5370a1114ce1f78113012214cc2a7854b0a92300c4e28c2f138e0fd44df93e1091a18f2299c3ef0a9a152461443ef89c2135c12b8cf30a96153427183ef188a3594574868d188e15043c68b41028e1f541a8836317ca094c1e143ef89ae044c67985331182153c2a683ee8a671e3429949e184ae33cc205840d031a38c40578cac8a6714ccace8eb0937f117495e84c907fe087c268851090bf4f8422e44d18e0e1c2c2cc44838b5a128439495ce8227153c2a68549090610ac42f8c0d0226138460841138226095c2688ea3090610ac2a6885f0a9e152460688d3179e33cc4f08bfe89a3120c215854d10be153c0898549181a234c5e7825719e62f0c60884e308222ffc56984d1137d2f0e2a685490a9e138460649e18a9a15242a78c0d0d1a12bc60994f715a626fe1b187d490bf217c241842b0a9e152426b886789ba307a42fc4830856044c67984d70a9e1524601868d0e7e3082268c4b1095e38a2241c1130906135c26847d58e9e080c10787472a8913462a58549185e152c2a484d118a2044c679868d0e7e314a26cc0eb08c5134608984dd090715342a585491882234c5f2825719e6120c6228d650a9615242a68c410e9e083c3a3868d188e53dc2a08ae91682051c1b189bf0da9120e2a585490a9a1384620411399e6152c2a685490226120c620853d184e311c34684e11889120e2a7854d0a9214c42158c0c87df2ffc608868d18250636202840d081632b47188e95006a16ac6a941138226095c2a7854d0a9210dc21d8e3119a6102c20b8e19191a041402e84711a360fba089c4d709be30042688113087633cc2d582570a9e152c2a6854915e2063403d88cd1d0220c453e8d5d0f4201f41f78482831b152c2a48c0115e21344089821d04ae33cc101820f0e8e136409e8c2f093612c40c687d511aa137462888671d2e0d44a088ba689b3300426c84d1022602cc21a821f043a217a268cc010a9e152c2a48215042e15a460a84d110bf217c6ae846290cf1d3c101820f0e8e4b4242fc76508aa1352268cc010a9e152c2a48569182a085c264846319e613743af87570a9615242b48c2f18a21a3439c8c528227300408995a50a26095c679854b0406083c2a484d7185e12c426f84dd15e231443468c530a8643e45a28bc309a2063c1a887d186ba4bc45d344d18e9e152c3a385490fa21f543ed88d527921b545f68351077d120e7298cd7082e041464941138906300426c83d304ae0244679854f0a96151c2a4843b10ce129474a8c5d19be135c4f08c1510be10bc26884d5255601140898ca3020a29f2268c4d108ae08b2433c54b0a92219a241ccf30b5610ec60c84a5090621a441b92e507be00ec65e4c19980233cc2a585491a4612c44334c0199e630646004c1b90be1dc260cc4fb0a9e152429885370856300c61084a51d321c9c7054c0199e6153c2a484370a6214dc2158e3718421c9c6ff4863802a556a42fc5cd0d76166226cc43119e6153c2a58549085a305426c853d180230643468c1a84af218c42f8cf304ae318c68b4863880a217e679825718c619342a7854910be31bc70c485f84ae19346a6886319e6153c2a5854908de216442f87a111163ae47268e410e4a10e42968cd703be380a431ccf304ae318c3268d4d18ea095c326886298df3ae4637884098eb386421b8e4098df21742374c698e4a15ba631c64d0b3e31d46a6885910b61e844198eb925ca0f6499f88cd09561294016803b18d232641ec84a5095623346378c6308763a42631c0ab07a60f6425588cd25ca10ec6318d27194e097c09a806d005531be2528e492c7a324a12bccf30b3e32cc71b8c6f095612c42528ea71a663a6466184c91cb23ae43d08257106239cc1ee803b19d1330e09a854d0a92125c27d85310a6e110c626958f09ca1a346254c6f8b3e38dc2a6854907b220c43d088651d72120c72c8e99099235946378cc29acb152c2a68c2684af153c2a582568a57222c2954cb38a9e15242098cb3080a3964a968eb89a3721744204ce9883633a266dc83f1d7131a666b840d18d1326666d8e691cca3264b1d8d1a9abb153c2a5854d0a9231041fa8c149ab317f4b1b92ad0c2d221eb1b888718c935362a785492c6e11bc696c85b1095218e75c884110ba153c2a4846e8223) (ReplayFast.packedGroup 6 0xba4138865d172d217e01b81d901811f4647082c3050a352a3e0c239047a283232fce7f0f82017c32a876b0eb2197c3e88d6b0f861d84115821b0446217c16192c31c1e1cf41ca83c103f22f5cab9485f90be32a4209844690bf1f04154805e8f833aa42088e2b1cfe169c42f8ce30ca61f0441a88b50fa235ac16192fb1b691f062088e2b0b4e1f041ec485f882202dc22347c18fa235ac3e08eab064e4c5c69484a71d25019612c80648fa30284a9184111c551f0625884a51a524bb4749479ba93223323c8d5cd19991d3e09284a90e8b199424445478a8e40f425290348a8f12c425391a48a83071c0a0453b8a4a08d4a0145338a3a5282247c2150785116e3a2874308f2131427b820f90fe21d2101ce63031d043e1d886430ee1024611a9416804f153c04880270a96043c2a68c0a83ff039c9b74091821e009c04886830e9e153c101820f0e8e153429888d309ae13842718bff179e3044569836329aa4df459781430492070c0fc410f8a92153c013810f166607fc04841cb839614ca105c0432c7107fe2a685490a9e3034341874f0406083c3a384dd09be300c60f8ad7028e0d949be410f804e153c2a58549182a14e404880270a9e152c2a48c150a9a303408781ff0e9e080c107874708b6137c56b820b0d0613743528c1f0e0607f49a581432c6a2f42105c45b087214ec5db41ff81aa111a087c0910b6a16dc2d881ff1d5e38dc0878d7283ff194c01380910b62153c2a4865b183903aea1e872e815f1e443c586a4804f03ac057820b004e1d5c3a980910e9e15342a486e3296610ac63f873508ba4af40ff86a5042e089407784c92a3230a45a184e7189631349bd840d002e211c69583510ef62f9a1f7c3ef09cd03ae46080af804e02bc3cd80eb091e135c2718aea8a17093c1dd40af804e123c075854b0a92153462083510eae1d541fa84df015e2bc4ad287d081d7123c013875701221a0c3a7854b0406083c3a3854d0a92142c62083f509be118c57880eb0f82042c53e450b891e153401387970a96135c621879b0ca61e3436380910d06142c18c8df6891f009c247854b0a9a152462087931889123e26b80270122152c2a486e318a1082e01387570eaa024434186750ce6082c24787930f1a1e6c1f7850b8eaa1d3c2a582030e8e15346238be5188a142c6a3854d0a962f941a88aeb06ae51145d1450b8a9615341ce839916824a845df448f8416024433980270eae1d542a5854d0a9231041f7c3f5015d082e0488673004e1d5c3a9842b03ff11741f792bc815f02bc23140278122082c2478673004e0fd40c6402783fe009c2a58549085630ba247c20b03fe009c2a4848f0a1627142a0863d085626fa2a0c54903fe009c048848f0b624d3461a842b012216d42a495bd05ea29c2285c3d507a60f4442f448f83fe152c0138549185d116621583f510cd082e0ff854d0a92009c61441ff89ae009c4608d64804f1164105850b0a82123c22c81ff0416142c04886830a8e1d7c4ea856b11a6084c1268ae929721434339937b004e18f42da85b114f12ba63a7854b0406083c3a3854d15d653545744aeb8a9615345f2836315d129e604885b72add151e2a3850b012216dc2d885b52add151e285820b284a024422c820b0a8e15344ea856b282a085c10c92bd08c60fdc205865f16fa1f749ce940a93ab142c29e820a93572344a2e450b841650041058459091e082c46081ff041611642a5854d188e142c5f284e315d254f45d1874d86ce4d3a285d55709c62ba2247c54b0a9a23045a0420b83fe1b1c22c80910a9615342a48c411356123c1058b4308b61a942da842b087d116e338867315d9082e2a68549189a151c2938c5f041618e43ee845b0d49082e2a685490a9631043a6820b040631246268683085650842858bc10ce60e6c3528a790b6a557a247c4590a9a15244d58c4d0a96310404886830e9a082c10189d50b6a16c49a68c490a2610ac29c8443168602dc53c839b178207343ea8499091d29e6a1e935c93ab07fc3638091135611642a685490a96310435286710ce610aca11851116f6087c95282e9189126ae2a585490a9a116462080910a6e152c2a4854d18821c0c215929d0ce6142a348c1cd091f1c3c1c941ff891e153422c85490d222d0c0ff8aeb1356024434f8377189a27541ce937717cd275622c848f135615242a686911686024434f8c4d0a4e275c34d89d50d4218f42a58c410d061d3410582030e8e1cbc47287df0856079495e80eb020e29e2348c48f0a9211642a689ab13aa275c2a58c410d2202420ffc459091e26ac048854d0a9207fc5a189d513ae152c62086918d421a6c31e89d513ae10ac63f845d07ee13420ffc54d0a9227544eb854b18821a0c3a6820b04061d1c350869f0d36313431e89ed07362f040ff8eb6891f116424741ff857a1ad40ff448f8a96153427088c11889116622c848f09ae152c2a484dd18a1123e2a4854b0d22116426b83f501d629f426f80910d061d3c2a58203041e1d1c2a48af1091e2e9c1ae810b0f81123e3418d712b4a4bc41a880810f81116e2d8865688b31164215949488b313743b28691044a116c26a848f012219cc1ea845901e603bc10f8c8913e21a9401585b50b62110c02184188d231a441fa95c093e316142ca86a493db149ca53941e93c316c435246918a96)) (q (ReplayFast.packedGroup 6 0x246c3ca8dc7121a153c1e883d528be24241d28e7f114a1a9c1b783c1120e085435984d512213a4e3c185131cda240c11a8dc7121a119c2b188970c4e153c1e883d528be24241d28e7f114a1abc3568e91920e35c44884e7f87a60f5437886f70dfa2474489878f29be1442739c213078539b66e3890d0a9e144c1e983d51cca241c1d3961d12361dfc35794751232189c2338e69111e22843788ddb12261bd42a1891c9cd31dfc2ae4e65848e039a731c80d29b5396610b96269ca70d44b164e519ca227bc3c189f49ca31df43bf89ea9c9b27bc4f5893913ae179c9694e4981aa0b32723c247077d39064fb8991137627a44fc893f12fe189c3be83a50376153c06e86fd046e377271ec799263138ee17a898c9c6f0bd44f54e3588d211b44db4e2b98ba247a714c9431ae2253270ec2f512a538663a983c09c1f18bc64a4e0b9c16149c29289c69c17252c29089509c070ad41644dff87a20f5435786ad12de35c44cd49a5879e0f4c4d2843e9b7f02dc22149a58a26371c4c9890b134a521c4cf8469047e03741e783d32632110c32d83b70ee602dc2ef89a7021a36fc15284df1b6e266a6fec3cf07a610fa6d3c5351b4d26964d282f512151cc61cd87309bef138c4934bc387a60f543818bc29bdf14e46d34dc78c8a371a6efc9810dea1f544ce4dc787a20f4c07a846483f3087410a81f89b7f242c04089269b6b17cc20c4db1a51a129c8494dad8c7211726d3c1c3297135e606a8d789ae70f441e980db01ba35ca6c2c3d107aa059c0b489bc8e8303d43a04d79879e0f4c22049bd92e635c44de4d73935a1d044af436f86de0ef26b5c67b0929170e356836329d6170c368481184764cc440883389ad30d9c5df4d65a54e52da6aecbdd05e229c26a9c24b0f320db41e14d4da8121222695c3992b5914163b885051a55352eb0f84729a8f412c8e684a723bd34ce8688291213d34ae33b849a9a5306b461440918a460242693d08b094e49fa691c525046a5012620c0b3086930a66148e511881346e18983289a2f059c1ae94d29a2308541129471078133ce17a82f3140533a654582f117f5339e3aa83c299c70bcc5284cdf85e22fca66bcb3b17be30d496d8c3c99a71d4c3404cd1860a0502661c4fb0a892f26ab98cc316360e745e44cc3872e5622358c6b302d24ba43584cbd842e1d5c9614851a5f6214440146618a6e1982659c2b9058932b66ce9523195132ae50782f11595168e2d195d121c616748704ca9995219546f74ca9a486194c92b4ca7994e0bd41798a5a994f2a241788bf8994729cc1788bde99334a7cac04c938a8a111a646c78f1b59322e475803b2931100e2018587086931fe63f8291053a42aa63fd103050a450a63ac577060131be39386670d3233042b74c63820e076405f4c19983217a262fc8b11b0931761b994fe98a3314417382e514a131465b082f11465313662690a105224382626c29d050a44a2624cc49053a0a148984c49a1d60a448514c018b564f725b3c58f1801236646c8c4916cd312e10b82e298930b9c1728a5896cf28e41788b66988f227c1944c45807e0f72621c047011d3106614909d052242fa614c29d222d309e1489114983f031c4314c1d859a02a41624ac381962b0a60dc37f19ce0aca60cc5711b09305633e92a728164bc49cd4c13807e12b49f74ad988d22b62263c16925d2131a608c23f26c530360ba8e4282a34fb40a84c0b89f65692600c2b925c12ffe140937900de4b0a5f2d221096247e25ebc61f10a24d625e7c1b3073607925e0c2f305ea29720fdc0d503f52ede2558d6e9747163c24d4b7d8aaa51da33cc67906252b9e3cb865c95cb03a4adc4ae19aee56ea269c4d308052b7605b860895a30e9c0b387e6957308741c94a938d7a0c1c1a7492f86ea2efa065c0cb15ca24b63ca960692571dfcab2429385260a5c36a40cb96fa281c4958ae70f1e2f04571934915c2032c23492cd15a1032e0658a9312562b9c3c78bc115c64d245708bbf06a251cc10d821716fa281c11883ab125a24c45d18aa127ce177c6db8add0c764f9c96182b92c0617bc60d492b92564d24570492b96fa281c5e08ae328e62efc10b836712560b9c550492b95c62df450380cb152624bc495945f25962ae4953862f27062eda5e0cb7d05ea281a5dfc79907792ede5688ba788d232525d1cb7d05ce281a5bfc70928c92df65be947f15c52df69a382e91541039e1b383ba8197032cb0e8ae481974d241238b7d140e032c496893101ce04625becae1048e51cc57193fb15ce0eec5be83510bce1dd46d8961296fb0d9c556473b8d061cea5bdc66706fe0bf227ec4fd09292d0e82684a7239d00e62d480389683478c7834b2fab4a35c2578c47929d52bb6096963095d71d94af6834c95d33a841164ad3ab4a544c1954a7d8b4e16842d5929a81c300ec07080be94f30d8472347f195fe0d7c5fc403980721fc22c6c5870afe17d22c2c58d0b0a17d24eac3b10f2e18ec3b849c58d720d2a4dfc305068d1d8e0de81f4844326fc6458dc7044232ac6d38e3511c21d8c1d6875b07620a141468d4b1bbe37f4191837f1c761ce43938b5c937f08843e8c0b7059108864df87d119a238d447087630eb6086411083b1050a0a346a58ddf064237f468881f50646076471d87390e4e2c324dfc8e10eda1d6c1d783ab05ca) (q (ReplayFast.packedGroup 6 0x26cc6e3896486f30bdc17780cb02da24841bc89689bef03744874cfd85ee0bbc67e4ddf8a8625426c0c9511316090c0ae93e29a2331740b64cfd81962582670cdc712bd32062718162974f0dbc4fb4add85d625a2404c5ab0cce2bb440488cb19012ae6065895e935300dc67e49a7825a267e1bf83010ff64d624cdc7a707b10fa61da94ff02d90f6e09683db106220f4432879f084e0fa4a8b49998b4e17f430d88b1117220f441c92b307b9264e3ca83bc93030c0c1a483470eba2ae24b7c5a71199256e56e816c928f1d7439c492f8bbe1962493cd7113b9242e4bf8d7113bd1f962a1843e86ef0e9c1d4895882db2e9c4cf854912160ddc4d480cb12b60ea41e783d31896264c0718981125e26744a3823502da110c4cd80b709be25bc4cc87e5124d26761e78543019a111a0b6c92f02da223c4d3492f86ee26a44858bc3133a2e9c4cf83cf0a2614644978446934f2e9c4cf89a7124e05a44c0837713522f0c4ce93d308b626624d3c37713522f0c4ce8ba7133e13944cc89a70a2a15820b6c90b18962604065895b1326038c5d3899f0a920ea40b687ad02d2249a4c0c37713522f0c4ce890b036206d44a385432a0105b643e887306ee26a4010890b18962f0c4ce80cb12b6264c0718ba7133e03e41d483cf0b16060c04695690bbe13944cc89a71bfe1dfc23c93010a2a56fc4c093b526ea251caa683cf07aa08140b684f5089649f42d28f6925aa48fa625c3d107a655f24b7c3d107aa35c426f896e974f242c1bb94511351242e48580cb05ce256a1bbc377128e269606a8e92925f03344a34907819a110a3b7c3cf07a614fc06a844086ef0f3c1e98377046256f448543778196256c1d48377134e37fc3ba89a5120e24bc4cf8ce10ea2312c0d9876f0fce24bc4cf8ba7133605a46fb4ce18a96153c4ce88c11325312e497899f19c208bc4938c4b09b6266a625c377134e1dd448380cb12b60ea46ff83d507a626043ea8c4b133933864d283d507a626043ea899d036a0ddc4d387751bfe032c4ad83a9120e152c3a8892f133e1dbc3f38ba71336312ea4b8998974f0f441ea8d7109b625be4b78167124d26961e983d50dee377a497c90706ee269c3ba8dff0196256c1d483d307aa152411a852527a6223c44b88a52a1a377a483c0cb12b60f441e986230c6211744c9476f8196256c1e883d301b6038c485957d13250dde270899f0a4a08d43bc80cb00420f3c2c583d307aa266448387d5130206cc1cd86f727a6500c447889110261f6c66a941f0ede0bec4938143095212c41b8837723920a0c4b783372019241e4cc84e1133e267436b84dd13351b5e29282350ef23454a4593d286df0f441e98dac8197032c123c3cf2b1903f636b9442819726946fe80cb01fa0cd41b78dc70042162c123892f269251d44a4895712a211a43bc828125962e9c10b8907123d2e9e0408359258124be1b7892f1c3a0dbcb0e8183066a371c010858b07a20f549a4936b27b639441a887550502344426a8e4d1c6a0bd499389f4925f0dbc715892f05ea24ea123c2470f1e00842c58e590781091e1b7878f048e0f0207ec0cb134a37f41b780fd1b8e0f441ea8ba71ae20d9c6b482f512a6276cb0e93c1010205a44fa934f0ee60d944f58e3528a5091e1238e1c974f250c12382f528e625ea07ec9a5019603f44a18923125f0dcc9b540fd934a0d9c0658dfd06de03f448f824b19c2387207ece651349032e4d28dfd06de144c0658ba701fa517c6e383d107aa4d2449789bb132225fc4f980dd074a06cc6b88d6908d2277c4fb87831b1d24be6e3892f12e235a417a89b6925f24bc9a48c4b12f235a471b4c4b846211a464a931f11220ab43ed82c9016e2f3a497d45f12da35a471d40fd974e517c1b782310a26371c010858b07a60f5419a83a702ce4d2449780fd1306262c2a780dd08d2325444787ad036206d44c485110ea61d7c1e08281189503f60b383a70462144c6e381b307363a8c4d9877925be03f46c04ea38366059c1d382310a9e03743d682110fb220645e7945b016e0ab4164492f846226ec4c889f30a9e03740d9846915a2226c9a18dd313ee24bc4fc4ba786de371c5d380dd18ba24a25d3cdc71d42517c1b782310a262e9c62e893f1246249437b839b03664d246b48367077a24e449d875529464d0a673c24b06da05d4673834a974f371c750945f174e06cc62e89249d4315242a6854f136624a426d89ae974f371c750889b18ba24a449f9349174e24e2750c3a7066a517c11885930042160c2c8858b07a20f5440d87e702ca05bc1408ea118ba2494499945b09aa0ab43b282de9d4324fc26f89de9d33092c483c37319c1158e49b87d51249032e4d28e3d134a1e3c1e082152c5a0d4463d945f1bfa14f41b782310a26371c2c985830b22162c1e883d51d2602dc29b8e950a9238d42b180dd1d3224dc49d80cb124a1fcc37e87830c4e4d0c1d289069d333a644e089cd130a36140da8783074a4b7a74cc14726b53a5611889b3131624e44e3854f01ba0e940d98e7f0fcb1f94a464e93879e0f4c2214e7f87a20f540b381691cdb25e46b889d6920f24cc44784d50d4e22822b1c3d107aa260c4d989b1125226b43f98147135e4f646b8897086df0dbc9a4891486df0dbc71e891886df39b448182351b8e243428986270f06119c2b188971d26) (ReplayFast.packedGroup 6 0x160c06186a500520f3c00c83d50d1a1f7c0b193a08fbf164c2c180c30d4a1a243ef83cf07361a341ea93a08fbf1bdc344877507361a3439788e50fbe050c9e48d1081872f0c06147fb85e205b23f2c6ad0fb3519c47646098d120f441ea898e8187030c23ec3cf07a614f421f40c3818611f412383d107aa15740b694731d32231c10a84e70eca13522aec2f1122511f6061868908fa39b437e854b0f160df41d283cf07a610fc22185130a8602dc2ae87811c761f64a1a88a08abb05b41e783d3088602dc21f8ddf0a260dbc0678e991d2a245223ec37d0d1200942c883cf07a611f44ad894b126a146444887db088602dc30480cb02da231cacd8bbf058257f223ec3cf07a61f9428a868926021dfc1b786fd0a961e2c1d283d107aa11f47148949129a35c44a1855d0196250431888a1111e158411d84df123d15763bf93cb1126223c46888a1284e188c497447d8a2a06ec37e8689079e0f4c49a888f1122204c43e87db287613dc23e847b0aba0b3c0658397279218249918dc10712129c04c835726d20ac43fd82fe8abb1454344893511221f6c980836f079e0f4c4aa82350d121dfc0dd86fd0a960e94482947f0ab924163448935113608d40dd854b120a25744b080dd15a231ec49049058d121dfc1d283d107aa036caa68165120a25c43188db90d4e135463d84e6920b24d444d82350efe06ec2a583a50d5e2b446dc863118f624a22aec90d120a3a4463d80e30c62377448040c38d120f441e983d51ca2030c4e689eb13ca4c0428a89db1ae225ec49389370aba224c468893d0196259c318818d136d24f635783571b821b441cb86832c5e254a49bc3d107a60f540c689b71c6a18c448c896709be2674065893b224e254a493c3d107aa4c044ed8d7112f61abc37e85490a2a0e946dc88a112a6223c2b0823f133a2462061ce51018627044f189271362371c625896305de244a493c549074a0f441ea8467124e253c11a81b32762226c17980cb02da258c63d80e3126e363c5688e92924f150c72682f7201a244a061ce51074a1a241e883d50a961bf40618e6d138e38744528825124e25e46b889d708f214cc48d49278a96394470e86891cda229443c88a10f9e271c32589d71236137c49c835d02ce511a48dcddf1bf9192e23c933c81873944344891b124e312c49e86270c5226b44ae93010a2a032c4b883572796224c32580c2927b394434483d107aa24f44b4898f8d5a1abc4de4969874a36e44a5895b8a8635e249ece511236249c49e84670dfa152c1d286890a2a157444788a1133a38a42ae88910fb60f3c1e9934512ab256c221493d98960e9434489ad260225c43578db9133a2522493c6fd0a960e9434483d107a60f5448793010a2a244474886af124e22844478e6908ce063448649278c4e18a44868dc71209246e0dd86fd0a960e94344823f08da5864447891b0d5a1fcc493491b92361a22493c8a10c4e18a467089ac9237152c67e96191136223c11f83d107aa246c49e88a10d4e13540b287e701b60374493493d8c4e18a4493c9711b8e258248dd619111e1abc45086270c52246c17b80ca92370f441e983d5031a2572344c91b12d21a2417489f492371a244fa82f3019523f62ce93028d1342fc4f789cf11fa0f141e983d50c8e1a243ea8bc3131e27e43bc8dfd0a72255431793b08d130f3c1e9843f217e27bc4e789e70a2a0dbc4dc854907a20f54344854312aa08d40da89dd111e226c48d80cb02da25a463d83a901c624f449387ac9237091c48d948515b9277685f89dd13dd43ae22590ea93bb4f2c2af816d08d251fc48d4689a17e27bc4e789e706de26e42c985830d4a27e42a2911712361a2423489dd08f225f4273815d20e9445e1e783d3120d25f61e783d5247e12c493f468987a20f546b890bf13de273c28a836f1372246c234911712fa49fc85f89ef06de26e448d8469139e1a241e783d52106572491f497da17e27bc4be814302ba24f49ec94751795445e1b789b9217e27bc23483cf07a6445c898c1f30885445e1b789b9139e0f3c1e883d3222e12a42539230a22f273c1e79103a116129483350bf9bfa14c44f384d7217e2772875c3cf07a241e42529062a17f42fca2c8955139e0dbc4dc847921d641d40a384e3127941d61e883d307aa41f4841844b20e943ae85f9459005200646404fd789623f5c0f9907ca1c3136c0b150bfa17e43844fa8ae505da25a2870c91b13ea0bdc85fd34902d942a63c5865c9afb16846be85c127f9391e723816c926b1dfc49a50a3845e08dc4814ea787a20f543568ea69c570f4c1ea88a12a1a1bd471550a18b26160c2c8858b07a20f5435686af126635c4491503586c24b6a736c3d107aa1ab43578e6c93a715342a589d2a01b0f3c1e984409c9f520c7274f0786c608026ffc0dd01b637fa2b1c3d307aa158a759c36706060cb2758c39b278d25c61e883d512e235c44d74e9187a20f54748492795a205a4493897c9d5f53ec36a4eab87a20f540b4816712153aa63bf83d107aa1b4424e8ea78d5e242a220c0cf088125861e883d512b235c44b04e2987a20f5435686af1c5133de3188cf69d470f441ea954729e63a4e4e98d7112ed396629d94030476247a726d3fb02d938ee4a886091315269e33689a69c6f0e8c1d480cb12c938ae4f187d51315387631386291bff)))) (q (q (ReplayFast.packedGroup 6 0x1bc62c985830d4a009434483cf13222624346851b24a9116e2c985830d4a009434483cf07a20f4c1ea87d510ce26444c1868d246107962c985830d4a00943448029079e00641e983d503ca493c346899112ae1f542a284e302c624fc0a3906883cb164c2c186a5004a0f3c1e883d307aa0794918845b0a8a1f544c1898b0a8f312c1b7847b921211b44c6445b879e164c2c186a503ca0f4c1e89231004a1a2401480190a620e1423d8479129e138c0b1845b0ac511ee1e785930052160c2c8858b0032253427181631266116e0a39070870b0f441e983d50972063426d897113762524a9e892883cb04842c985830d4a0094344802900320f441e983d50d1a12a44c887d513d2151423c89df031a136c4dd816321d504862c985830d4a00943448029079e00641e983d503ca48d491e868d094212a44c8812120ca1f544f4847913be078c870854483c70f441ea8d7112fe14fc0ae89f3127e078c11d8eab06ba4fda0f2c5930b061a941e981e5070a0f54937849f0242129c84081f3079e110a103c6af040d07961c285930b061a9434483d107a60f54346868f09561294258812124ba41f429f81e502ba27cc6c6893f09ce20c425c8d7103c61e844bf88932636398a1c2c5930b061a94014801907a60f541c2847b09561294258812108b641f223dc3850b26160c352802900320f4c1ea926f093e129c090908108b732042a243858b26160c35280250d1200a41e7801907a20f4c1ea87d513222514346852724e649bc29884a71316420411a8163034a137c20c89870bbe1ab49da41e587a60f542528fd682430f3c1e983d5246e49b4252927281cf0f3c1e983d52466129493340c387a20f544c38d7112d90096012876f004a1a24090877501ce252c71480c302da0e64271891f06c608e4704945c818700a400c8c8101ce0ecc06589411296164c2c180c30d4a00841e7858b07aa1d344a18283202500964d280e70d1204844a8894b03ca032c012837d0b220b040b6868d0b26160c06186a500520f3c00c83d5070a45b48b484a7204e31740b1438581ce1a240908951129607940b6868d1c161bdc2c9858301861a941be8029079e00641e883d518ba058c2738e591ae20dfc18985472325081e1ae94d683cb1bdc1208d2a8377371c625836f12be243c4e696190c524f92090c0e701861a241e883d513a2255c0908d7113be1dbc4f993011bde27a2090c689074a030c4e880e712ae04844bf81bb13e6369c4f481e506fa138c29f9459201a390448e41e58a963a9c1e883d307aa371c1b7896b13ee116c3be88a510f2192c0c689de8377030c4bf80e712ae04843448ea713a20e942a4877f040e27a40dd85152602277c0f1888f10fa2284a1d84f7070a26ec6e381e4870b11ec30085152602277c0f1889311a223fc1e283cf07a218c4316844f12d6032c1ab8ea90d1e1294981922e840f030c0738def12ad079622d896a83c7158411d84df127d04861e983d50de21bf46ed89e881cf164c2c180c30d4a0df43448029004200942c883cf0b160f540d9812113a2079410389f30efe08d49e9888f1122226c3ed882d0e8e1cc406582c112d6039c189897f05060e140f1814320250e161e783d5070a0e0c8a3914d094a452a073c12101861cc40b68689040e27cc11a877f13a207949e9888f113620b43a386f107a60f5437e89e90a22084c07347318d12030c090820713e608d43bf89d103ca4f4c44d882d0e611d1e3bf85491d4e0e94450845b12d6032c398c39706c220ba22dc6310c5209465d389ba840f1a241d280c3024227440f281b307a20f5412882070e8e1df43c089f7019605b41b78dfd12d626ec29880e313d2116c4ef8d7109b625fc49f835d1d5608bc0a38e8a88b7116c0b78eab12fe354c49f425187a60f5437886fd283a27a2103c689074a030c09089d103ca3a9c1e883d307aa081c4dd8dc706de23044b589f7031a274c4f486290fb2277a103c689018604844e881e51d4e081c4fb8dfd0a6227a4128948712d509462a781b3074a0f441ea863101c61d44452882511da277c6b884db12fe24fc1178ad0840f153c34483a5018604844e881e51d4e0f441ea86270ea222943eb8825040e2474806853113d223b44ef8d7109b625fc49f835d1d56511a103c54f0d12030c0908ea7074a189c0d9823101ba4e7c75584e3127d07961e983d50a26147429189e903ca27ca090c1d107a60f5409085131c16147c29389c103cb52e428482130ea615aa090c7df105624c40908235046608c44e3816d04a2243a090c82b121a3a843ef89ad0c120e6c34487750dee06cc1d2892f12be032c49b86230c4e18ac31681e51036048410387e683cb1f7c47c839b0d121dd437b83c511ce1cbc98887310d0a4c1a090c39b03661f8440d81e51d62516c04b803702420ac4a4e8152926f0e6c3ba86f703660e943a894a50fc220b440d868b03ca3ac410089a919a924be1cd86f703660e941e783d30c621d443f08dbf03c924363ef8dc718960dbc4af890f05de2732415c7df0c120e6c34487750dee06cc1d2822f1b0a20ac4af890d135a249c62580db121d249e1e883d307aa4b7c4e388c1031a11744e98623273d24362a78cf69057361411786891b8e032c4d683631b823c1c2a789c7105608445728df6920b26b4625890e8fbf0e6c34481d10b26) (ReplayFast.packedGroup 6 0x160c3528351036e1b3c9e78295227106de1e883d51ae2009434486a70d5a261c181944509cd01963448121037605ac2908e6911262344012806512da1abc103945d124a0d5c68840658d1204840dd816b0a4239a444988d100ca1abc1ad945c80cb0f541e987d50d1204840dd816b0a4239a444888bf01ce1dfc4bb86f50e5e0194065839d1286035470140658b26160c35280e70d121dfc0b581bb024214847348891117e1cb437a888f10aa224c4368897113606342a78021078a162c1e883d506ee0a0c4ac863101c6541c22988a5083e107435386ad0d521aac4ba84df09aa248c0b2823b0fce13cc0db84b3096e44f42d3803f00c905ae0738689024206ec1ea83d3004a26443ea89e90a2a39a444988d11d52164c2c186a507a20d6c4bf8d71272a277a073c6890efe15640c6854f0376048401283cf07a20f4c1ea868d0d1e1a1c4c88ea70faa27a428a8e691126225c43b80e7083a05ac4bf83a70c96277c0f184a509e248a422788a483c70f541e9802513221f540c681bb0242164c2c186a50d1249ec4be854503c641d20b5c3d507a626443ea89e9078a0f446b8830313be11e492f84c5233a0f9c0b58cba84a311e42628205280d063612881bb0242164c2c186a5004a0f3c1e983d5070a491c93f849f094e4a14881818d13061f548988544831b0f441e983d508be11740c6821f044a1d7c2738511034a069cad18544870b06ec344868d1376371c625836f12d6247417789f684a306ec34483d107a60f540e0818d070a092429f83e88383138c0dd8121004a1a24014801907a60f540e0868d1322277c49f87d50ede27a40b195cb12ad07060dd81210b26160c3528029079e00641ea924724fe129c24f9103250a14fc0b141bb804a1a241e983d50c1226144e887d50eea27042a586f503ca09444d681bb0382271a128c9d107aa0f4c01289850faa27042a581c107a604841e7825124660944090868913a20f541e98025130a1f544e089c70a2e39a444786f50a961dd430481e5114218b431588f9078a116c09085930b061a941e9926a84a3271c344812113a20f541e98025130a1f544e085171cd2152c3ba888f0dea18240f288a10c5a18ac2c985830d4a0f44227825124c21a2447c83c508b71a2c3428441913a305a128c3cf07a248a20f2c3a307522ae2090c0250d120f3c1e983d5004e0484304898513a21f543ba89c10dea07944e3845b135a11a4128890f0a8a110222dcdc703760ea44af425187a60f3c2348907121d079609089d1004e07063b7894b07aa0f4c01289850faa27040da851f0dea1a243ba8609079e0f4427189311b0a08bc0e089ad03ca257c065839d06c6393c70241e5875233da0e0c22f1b0a0f441e98dc708be257c06b83a9124d04862c985830d4a1a2409081e5038237f4378845b094e11ec298854708960e1427186230efa1dd41284623804a1a241e883d30c4626c42b1957d21460d947514623805200640b185930b061a9401286890b22162c23c89df130e253449995572a7a05b475989748a8f129c014801907a2320483c447b83ca116c25386f11bfa070409085930b061a94012868900520f3c00c83d107a60f542a287d5128a262c2a38983089641e40b181a509be10644c385df0d5a4eda22dc6f11bfa070409085930b061a9401283d107a60f54931844b08b615143ea898b13060dbcabe847a88b71a2422d81e507a21bc42c985830d4a0f549318121089607046fe838509c60f54014801902c6424401f85590d121dd41e8926308963a7428980250a621cc437a862309ee21f446e872d25ce4cfa398c94f028e158a311c775004e0f441e981b50dea252448f8e29129a1174a7586232a71116e1e886f10b26160c35283d524c604842258dfd0382009434483d31322255c3ea854513d206d422d46f183821a24346895707aa0f4c01289910faa27a40da8dfd0a8a079425884a50052006422d8c8120e9116e4ab802707a20f4c1c289bb13be371cabe845f12d6247406b83a90462138c49f8eab10f50fa60129371130507066bc81e5004a1a24289853f07d21a3425284b1132227cc0e0845b127e090c0ae907503ea26ec066875088b73a9c1e883d504763aac2b088930fa621dc0c784c506ba242a1f4c53f03ca04842c985830d4a1a241e883d307aa116c931844b0de20fa427384b9031a25c44dd89b3040e24a21f4c14307aa0f3c0c187311ee606b45a083e924351cc61e883d524c6017494985a702164b52378c5930b061a941ea845b079e0f4c898909088b714e429f81e50242164c2c186a50d12129c22d873108f21bc222dc3cf07a20f4c225913120f107960f2845b0a72116c0f281210b26160c3528689079e0f441ea87470d1a27a429f89f30e9a48ac22589bb18961d461b7891d08da27da3a6c68d0a260f441e983d5095211e44ef818d03c643ac4dd47478b26160c35283cf07aa493c0f2845b07a60f44918873108f21a2429f86f18de20dbc3a346f18d121bc43a3c9bb12e226bc4d9820709be24a2378c3d107a60f54625818d12221bc44eb473187a20f4c1ea89b10a7e312c1b7818d13c6244c378c46d2be1116e6bc81e58242164c2c186a50d120f3c1e883d307aa079422d86f10e621a344ab931d0a3a492491684790896277c0c689ba8e630f3c1ea9255249e13ac4a785272639)) (q (ReplayFast.packedGroup 6 0x3a49e780c2836f00840c6c5f30cb50486010816d0f2a032c9e7848f0185036e359864a804b009401083cf07a2036c2f984e52149036e01084e501b60084363890106f224ea012c0250042036c0b58121076e0b94490416b89ca0082090c0db05e624ea012c351004a05b207ec021079e0f446da40e789ba0082071c7892b85036e1a880db06be05b206dc9930041030e35c834c80cb1de49e940259b7a00863448021004a0d8c090402587aa0f4c01287d501b6008407e823b0d121dfc0c180e707a201944a58e29036e158444987d3101a234436a84e71ae2250ca6d82971a2d01964ad8064804b036c01080fd04761a243bf818301ce019401283d107aa26144a280e31786150c4c485150ac2224c3e988d102d6063c0a184e7097207e406184d50d5e1d543ae873b0da105ae01080650d120d441b18e4681b71a2407e877f0042019401280db130a4ec45e18893131221dc0718da106ba2bc406140e3804200940b381690185036e1ea83d30faa1a2401080db06c606ec344802106c60e8c0e880fd0efe27046c2816b2a9a224c0c687d3121e534c03d956a81b70f541e987d50d1203f43bf8021019604840dd81e5138236144af954d01b6038c48241bb8d1203f43bf80210306039c1e783d107aa4ec444988d11b4251f40b2807b09ce13543538eae82430194729816c81fb00840738065004a1a244e3898b1c6e39fc5e189e301fa245411b8dff037605b43c781c102420d441ae83c312f2084c95741c181ce246c03241bb81ce03f448a8dff004208dc0328bc313c639fc3448e37138e0d8c48d81218a96048207ec0e700ca2f0c4f1854b004239fc71b80251316271c3448c4b26ea26cc4a8822f028e06d40dd83631d16038c07e89648377039c0328bc313c600944c5937512a206d401089c7028e08bc62589b30a9639fc71b80cb02da25943c7824f01c60f0c1a88e8a8043091c032895b00ca2f0c0738021036e27044a58519138d06de0db85150a46253a0dbc9510a3a278a010c0651786039c344802102d6070471b8e6d127224544a889e31bfe06dc0da82310a9606ec4bc864b02de1f8a0ddc06501ce06ec0b682f1122907063bf8561276208fc481416b81ce1a244e0894b126a271a010c0651786039c344802102d607944e0890f129624c44e3818d125625cc3fd81bb84960db41df418d81ae35ca0b5c02102d6009423c81e300ca00940c68562804305ac0e0889311a206ec34480e7036e1dfc03285930052160c2c8858b00320f441ea8020838301945e18025130a2624492847909be261a0b5c065004a05ac484818d124905ae44988d101ce019434485930052160c2c8858b00320f441ea816b036e1dfc0e08021926642840b18d7100421b441a8962d17950086498868304060dec4918021079e162c1ea83b301960a0480989208407019438283cf07aa2d045e5878f0e7107060b581bb80ca137c0c68910836f06dc49c416b911e21f444988d110da21dc0328bc301ce1a241e286ad098213140b7816b138e23ec49c895113c625e468385330c0a1d0c37c81bb0d9e12dc25985c10b4200fc9ff41bb80ca1c1434183692ac61d5439c416b80ca2f0c012816b0ac631ec2ae816c831b31ec3fd416b82d6063444986890d5a1dfc25c88d101ce0f3c1e884e703821b542ef81bb034a10620e0c0e709ce01943448c7b06c205b20ddc683079e0f441ea85df0d9a10640d68b40831b223c43e889310ee1a2435684c5040a13dc37c83cf07aa243c0c6923f08da11a44e6836f1359063603287130b56266a0b5c88f10fa224c43b86890d5a131410284f70df213d4302877f098223441e286cf0b8205ac47c818d0b4211020c6c0650e260f141e783d511fa49320b5c6890d5a224c468877f10ee130436785c1111e21f4262820509ee1be43a584f50c0a08343ff886d078a12dc259803f0b420f74418889d04b2096c47a82d511ee0bc40654121828e080a073c47d00cb039c0908065038227ca090c0e702d6255c03289f3031a06ec09085930b061a9401483cf0032136c49f8163028e440c83a416b80ca039c3b789f281cf05ac07381bb0d121a343ba8065031a153c09085930b061a9401283d107a60f544c58e371cda1f544f1872d24c22374715844f24d5039e1e983cf01ce144c21f41e387a60f5448987d51211039e073816b03761a24346877500ca06342a7802507a60f544c58e371cda1f544f186f50e5e238c46e88d11c565174318896506c2032a073c1bb0d121a343ba8065031a153c09085930b061a941e883d30e36039c0b58e371cda25e40f1893906ba5174467926b24c2113c71541e380ca00940f1816d073a254406a8d8083c701941ea83d3004a262c3ea89e30d1239b471b8775031a153c0dd83b30196259431888a510f2192c0dbc4df13ad05ae26b81c081cf0f441ea8d7103820f441ea8d7103761a2434680650242164c2c186a5004a0f4c4c589d70faa4e544f1406587a20f542ac80651ae2039c0db836909cd039e34480e7019605ac09081bb0a4239a444988d106c25172073c68901ce0d840f140e783c6019419a8689024206ec0b585211cd2224c46880e7093a0b944b041e380ca1a2409081bb02d61484734889311a215640b681e328ba0d9c0db41e380ca1a2409081bb02d61484734889311a2039c3bf85590b26) (q (ReplayFast.packedGroup 6 0x575a2e2c11b013e23f46628c7704461714483805f0816355402e89051213169c6ba49078b8a33ec1eb85510aaa37ec47f4905a716060c48188fb1a41240e08292d491fb0a6c47e4901894a1994aeb48fd82361ffc32f8c6b11fa323c21b8c9b196a00e465048fd91fa240469c48fd823631ac1118c71000e069c376938a8237046c47e8ca0920312c42538cb9262e329247ec11b013e23f247fcd4f0b422e646b393172aa635ec6008d4091fb0a6c6b048fb973239ec98b95531d1e30046e7411b823623b464d809f0536356a476c7ff0876197a08dc7ff0cbe10f404f85550aae046c20c939b1c19046e3ff865f087a027c08d8c8f0536353a08dc09f0236548c63b411b813e088c08d810b0dda102c2ef87ff0aa215542ab829b1aaa01742258a6114ca29a4356877f0daa35d446a84fd112e08ec9e948578b0217d2422c5550aa6215a390cd6725da33ea111c09f11da351204fc721044e15442aa821b0446027c3b0c1af09cd027e111809f0ffe197c3b087590aa2154c9c5815d1871088e11187590e421ffc32f8767013e1d8437784110aa2154c39c854503e6110caae82c88447027c3ac87610e721ffc32f85510436088c2a988fa813f027c02f8721064e211247dd4bf0a8923c61b08b1c813f027c14b872111e2027a390c3230ffe197c3b087590aa2154c390873901aa1512390c21b0642088c0fa83230ffe1c8432f48f9878e0f2470d48f7aaa6370a47ac05f052a3782478c295190523be08e8aec91db0a6c64148e7a63209fa472c76b04562364471c2c32585054601f815080c700fc03148dd8dda366a43dc6650cce21ec6b348c98bfa17fc6ad955d1a7d226e2aa85531bae4ae474d48898d3215dc95a487baaa63502436c29100bd1f5e3eb8c028fff1d843ff87590a261cf23ffc7ff10f621b456a487b8aa2154c065887b0a2a146c5a6487b8aa615440658b470a422d12436c7ff0aa2154c4368b37167121b62a885530a4a147c617485588d22f32422c22704361b949c58417035d20ae043802a9037198c3328667270e37423ffc5130436088c0fd47fb8cca199c71395531b911f8e7568a8f07322a423efc5d70de11f66472882511c621dc128448f873237020e0c367038255841a58753091d1f5e234846b18691f06350869b0ab91e9e3c5863d0cb91e5633385a50e4e17fc34c88c32576047460d4487824a129c24347878b5612ac39287a707c11cde3818736801b147c006476f99224ab4a9545f18be217b42ae4763839a1c3ca64475184864e640fa474d81e600aa0cac2bd1b0615720a9ce6f21f100360da9407032a0802000c001001a054a3a5c84507e11d1ea7c843b0fa91d0e37a85170e77228444780648e6316ac994472f8eca1d5c37746f98ba209842d886e125ae1f74308855c8ba7174cb0645c388f2170a0ffc1ff01b5006600c8bac8de30064a5d46b7803256ca35ac01916cd082e00c820a89a3006426841cb8032072a359c0190ec51aae00c960a837b00640de46a98032585a347c0190d691a2e00c86b68d130064a25464b8032580a31ec0192ae118c600c94fc8c5b006431e462b80322b7a311c0191b21182600c94e28c0b006499245d780324d922ccc0192561164e00c93ba8b230064970458b80324caa2c1c019255105ce00c81728ac70064955402b803200aa2aec0190b31151e3298e9e8a332acc39287bb0f7e22f445d86990aee23c227ec5a725a9091e123844285071dfc14144f580f6298a279c0a92af1093e2ca824e89a7175c26944f18cf613f2259c70327d112762d58bb688fb09043e0447b8aa2275222dc177137d114e0e38888889f1e1cafb4027804e347a220c0271c45107e0138c9e87d3009c74143d5804e39f21e9c0271b990f460138de6879f009c6d743c5804e357a1dfc02719b90e160138e8886f3009c7304377804e39e21b7c0271d190d5e0138e44867300640fc93d0861f0e9c6ee42d586b24cea086c23f02190a0e1ae940e84b31534985424f8d7a0c3a125c22f266101c6a058070848f111c29c8434848b06b4047416d86ba05b4449420f8f1a51a2101c0271c0d07fe10788ec83f3097c13182c483cb0e3c1098e190721078e132826321bd07063ae87551ce60e4a0ddc01915c106de3bf8db2831f00640ff416d8d5e059c3e9880d11a2063c19c86d1028653a20b5c5d12711048633388c90d2d03f636d86e30ee1032e28e85270a46314a061c235046608c452b40299946009617a8ce2804333cc6554019803205b417980c280330ecc06580c300320ba44af4019804213940128029079e00641ea83752c3a058c5a08dbd00421b94272951e81cf510410f88ee8187030c0128021024203f40db897b1232039c0b584e113b624ec4f5816f0476064c3e787d31016224ca77827112ce032c9e58513201903f607c80fd02d64e4207ec0fd0376008427284e101ce048401289db13d624ec359816f05e2534c06587cf12ce202cb0741bb8042030c1e783d11b6a25ea090c02109ca01ec09080fd1276008427089eb0476039c0618ba5139a009401483cf00320f441ea84190dca1bb48f18b41031e058c3e9899d11264bfc4fb4121824224ec0408918824301ec07e40c380420dac1e883d51ae206dc4ed816b127605a40908025004213844e689eb0f0e0bc46d0891912a609149b68021044a) (ReplayFast.packedGroup 6 0x1aaa40dc5a71a9623320f8c75d0ea61bba0f5c1f103d602823ffc10b1df906060c080a086230c442ae47fba54e10623f4c29d05363d323eed0c90896431a3e1c19b03520282286c7c10e5d13de0de80a0898704cc01544c19126223c43b887d0982130c3a4820509ed0eb6033931284530eb418480a5005508660e5850c8233086411481188f57134428447918eaa1d9432e435597aa0d545cf47718e561ca4945476b946e0b9452b4767874220843dd47618aee17dc24484e908691d663298c688c431abc31047458c6a1972398c679014d1c8601b8e57017d1c6630784348df31cac2b746e78bfe2f5a36ed137223a1cac899469785ce0bc45b14679862a0b320e4c1c90cef0714015465f805e4bba32bc17702811886138835b0db9181610b944c8ba705640af83388b930da4ad141c1860607022e2d39d088515ee14d829d1ef9027e293809e8aaf0d8472a455580e601bc050455188ce283229dc665090d1416258888326a62c7a277c4ef0a0a424425590688a0b127c250907089df423484a44ed81ea4e0a240c77f1d2e4b3c68b447f81620282213c6f7073614ea000c00129250f0e00086f8866f00042e940fd800203f214ac0010a090a2e0008ae8845b0004310422b800237aa113c0010cf1043e000810e84470004a9040a58002029210dc0010ced07de00087dc83a7000458841b9800218120a2c0012999048600093bc82370004474411580024e12084c00125ad03e600092c481d700043b840a1800208b204fc77527e102760d986f701d5017e17282e714a5002600780050179001e2b88426800300040048223000d0026000811b07ae002404f8cbf25da15ec67a822300be0274af1828b1989027e11188ed0002042408d83c7013e1ffc32f805f09da02742d081f301f2515409980a11ab61c846ba8d410cda10342ab8d5481f3000427681a5013d002609081150002046c00485a70b5634d42408d74801323b400081090236027c0e9805f09da02746ad83d9106220dc3d0883d117a03e40dc95e3089635ec00481450d2d03e608d810903a6000404e83d910621e844768d5b013e13bc07c41d3813e103c47680430002042408d876b03a605ac2a9833503ee35546ad8cfb0e420f642258831023a20f457693a31a8234fc09980a90d5507de04f85530ed608ac47141d3813e103c000821b03ee34640e98d548437000467f81d31a7507de47680010b9207dc161821b044e074c69b8d351a0234343ca8844844f000498b83271a49086e16188ed0002086c18e83271a06347468089a71a19086e161800102360f1c0e98d351a0234dc5988d0c83ef042408d8d5b07b24c3427741d391da046c1eb876b0eb2086c190865d078656f447241218002046c04f82270ece32fc08a8cc50f860c846678327063633d41a58ccb0b5605ac6648337024205163638718822b34e408d40098aee15cc213800b07e10006111811b007e017ca558835116a000420d955d00120a541458145096204520a2c11b0b4204240e981451d7637e41918d7483a711fc6d183231a7d0026000841b0212046c01f805f295620d445a85a12bc6002475d847f028b193497d400980be002408a811b007e017ca558837117a1b3463e86650289045608d809f022a05140e98183035a300447b8dec828b042408d803f00be52ac41987a30b4205142f487310c9a199c44d41158002106c08d803f00be52ac41b88bd10761f3441888650b42027c03d81148003042408d803f00be52ac41987a30b42051404f80011cea19342f486c710da578c73b86cd1bca06b49c54115824a199497187452b9e2e64243822f285205a463c400180be027c08a800103720a2c07cc40d1aa9000608a85510212046c01f805f295620cc42d883b0f9a20c43d0814507ae027c277844b03ee00241f8847300d6000422180f903064fe22a8c109023600fc02f94ab10621e840a2864d0bce35d414581b92bc600242258ebb07e21cc400585770f210456084811b007e017ca55883310b620ec3e688310f42051404f8655052206e40fb800908960fc4239800101f2060c9cb41098236154436381091cf64c5c97695531d1e04546904109813e105c02f85551d1e0424af182951bd115562a886c7013e105c08d84a50cca57249b0809d008235822a8c11b013e105c02f85a10aa2155438c8d211bf623ea2a9c06b2865046e08d8e250aa638fc3fd809f081a23e470d85c51c3e38e42d285578bfa112c04f876b0eb2155c20b805f0cae051432689b50fd21d2c3d5800b084d1716712809f081a23e42a98e3f0ff655746d48e390bfe105c02f81450bc2317a2a9c11b013e088caf1810911e9088e20b809e8237104c04fc09f0532046a08ac81b2b91027e04f8c7702360d443ff865f0456089c10d85570aa6088c0a18189035e1714202843d086e355466281151ab62bdc6b045c58d8e353c47f805f0dca35ec43d95c88447154c363809f18ee1c84111805f0dca10446bd8d4f10f61294aeb4553813e31dc111805f0816355402e85c519f64e2c20881831a9e358448480350ffe197c2a88553120633140f985451aea1c4c46494888b8b046c1a882270aa2155410d81430ec1088e04f82228237027c47e811b1a9e104402f8223855231da08dc11b013e23f46628c770446171436386ed0dce001c6bd887b0962)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24624c5cc172a75195e20986568e63097498146ab8d56236232bc2cd064209b402382c90cf210340fc865708861cc4042934718c24d043a980188e630b242218613016a0b34191826d0cf207e49cb8c4300ce262ca9d8691086a118c3ab875f0782084c398498b80ce531c4228b7d124a1d945db4657881a0dec0238443016a184c4c58ae1121a0214630898f005657e4613865698731abc0b38e6a984f13644924c178d225562492c443124a111a355cb1f15ba023c35587651bb12e464b3844690af162442b49ef93de2e441ac8ac29807119c5904bd791b2175c5e5cadd163e1aac46c46378ebe18da414cbf316922be44148c5897870bcc52b4b4b808e2d2c46c4bb78ebe1a0215dc263027e35fc15d802a962f2c5c59f839916452ea65ba8b8328fa2a92579cc311752313c1038af297132e2417482f514792eb617a8a3297132a2c1738b88966b2cd4512846916912e1e5d294d295132a2417482f514752a265c382e7151128c617482f51462119c51b4ba78c5a118a5bec5d705c52d9e62383328c4753043114b5da4b212bc9284b518a62159c9a8811496974e5c9f94b47aa463fea59cc2750ab92cde486868896630d846114b1f802e4e32588c67d0bb601c2586d3a915ba01140478689062e3762582c21503e9170e3c085c28fb3146c3ec46b383f21aca282c03f0a0906ee0f181ba8de3542437846b783f21ada35ac57f0d6916460fc859093ef1c244fb49558efa2552383c235267117260ba85c889a71dfc9d8407580ea134a229c70708a50456137811483170d7c0c549ed845e27b257bc22f29a91e6e01a879a8677071419d48518b4e2142070c5a101c11826a5e86088c7b07e431e4af188c219f2574ce1509cd2b96897829124d12b860fc837b121a0dec56e81f9008e4e5c4c5898e95bf0d9452d4add802a4d9a188c1c506212b562ff88e09573151422181cb00312ace6bf82bd2859256e0fc895a955b1e649bb4a9da42e47d42589056930f261c22149cd8cea2732547d16b250649048cf9085250a12c43ca4a71869652f42c1497592ea09841a346199982186249ec4a3127a493a534cf35053642ea532cb5716d60e6c5834a63853a4762482cf4b05524872344d4bd0d11165e2cb890494c342dc14d8f2c862307e4188839494bf04ec05049d586be1f8c4ea49f99e5a0a3c88849f786160e424fac9eb2ad527ce6f8947925f927be1af8353155927ae20b865a93d32cac1ad8b0e93c746fc1548f2c93bf278c4ef49e7a2220a448df49e5984e47624d3c9a7159d27561af89d5157d278e172839d072e2d724efc2e5160a0e6458649dd86120e3a188c2bd06220e4a4edd53b16fe4e724adc59312b5275e05882c092774a3c49d93c509dd27561cb897693a70a6c87e4937926e03aa4e8c9c11df20a3c84e49cf8f161cf24e6c6730281271e31d85d493830a1414d82991e1926fe2f7855c92b3256478a82851e0926f638293a493771c0c07549b982b6058401549b79df6548c7a049b5990e4bea4d9c4b1095247da4d8c15f02b200aa474c8e9240526be7ac8aed1e4523862d395550c3518dea87840d0bb9143631a86370a1904564708114935b516427349a986f6346a4d3c359173522b62d088ad0bd1269607c8162830304840c0499d86062512497c92f17c11afe35f85dc92671afc499499b860a195a4c8c515168d263e1a68315069d2636b108d8c91d30f248fa915b2426415c90b914911d245fa4c5c58302e60dea474c5ff11d126262be85890d49261e21a8503088d261605981cb0869260e6a5933e92ff112c2398d2d274525f61b2835f165525ee9d38aec92f3112c6dd8d2d08e525de3f18a9c92eb24341a54973921a51124b8c1671b3e536a4b6c4170c0925ae112861d05c525a648c844692cf14c4a1f4965891a2a524b1c443088e2586298955892bf24341a7495d896254424adc6150ab9256614d828f214d255e3be86d492ab1dfc3ba8c588b5f16ac2d79591220d19663c5865892a7086c9bd4951885e4af24a7c90d01d5250e1d882df258601bc4a1494d80de0a02422c01b1089252e0fc83b101d60b8c48685d90501252616b834e928b0da4a224943822a0a024a0c2d5112524fe0758115121a0a023d4c05d0b821ea2407c80f253124f625684ee927713bc258928e9273050401548458026211249bcb7d0d7e1572260c4c11cd124d650e8a5114e24b6c53b493387f61772482cb95120a2fd2248c49109cd24c611d8a02925f2cf461b92db187d24ae52f846714e124a626894f4924f163c2e2492589f65562491d5590a6e111a490c4a709623f8a48fc14526f524767c48f97094a3e4248dd58509cd24666618442922b245425684af23a124568e584b123d1244e2559048922330dc61f85251679243e5a885211695243636086bd0ab9242e267939a9213183c07549078f2615aa407c4b1095e494a375d597101d1b7e36f86eb01d524161ae8ac891ff085c11285d3035d23f60fc858b10f503de05680f691f7090c0fa46ef8d1e1bba47cc1990342028247bc3bb077a085ca3848f59d023662464c8c91f7d23b643d80e38eba038a474c4b10cce35f2472c3c907964802471c1f90f16192c39c48c9820e040c7a3489b83f2087c10b868b03e9220e6bf8d87065921ee34f87898f121ce2436c281037a160c0504845803a) (ReplayFast.packedGroup 6 0xcdc36249918036073c2aa460d921a0d22084c6e10d36264408481d30c1a1f024c8c2630c2217c24c7d4e726f1255601a8082927b16842d391ea927700d401f8ede926716c42fa49238be21834308810891d32bc49cd48e18c5a117243dcf9903b23fba42ac0cb0a4226421dcc3b9176a0e6c5fe4845ab1619dc1c74501888e110c28087188d571aac58b8ced17c5003623c800c9053091c4b444a3894647da355cb17073a0e5c5de45a38e4a47fa2bacb4721b9142e528885517b903a6074850b150e11ac610450b88ce11b45354433886600aa279cb9517da2f9c0ff8bb0889f126427743ad875a3f2c0ee8f8887732c7459543ad83be0764835421d9246110a103c6452b05044e1fb811283230874582418188c24e6a047c2c313ed000620b8000810b22d497c406783961442021c55108da2b62000c181000224b4000806713d607e404280431796236439786430c7e1f02033c9eb010a019c1618b4a80cf0214021808f0002064420984e109ba24f41b5835113d6019c03d802917962364010875f05ba0ad4656887b10522f242278ba483230214021806b019e023a0c0c0cf010900062098000826f112475a40e9951631642348c2480030214067800080d304dc52f4001810a03a41d5806900024e3a036c525032101a607480850086023c035934900da58b41dd83bd04261d543a98c29058609b41ca806880db0214021808f00d6019c07489eb269201b405b807b06a20d9c49e818106460c54161826d03ca0b7454483ad2a6e0ee421582070e7e168c5c442078e7e2e2410384f323fa47fc39291f8840f2e2410386552a92194c3949294840f2e242858b4916762c4c1038a9889e74a7c2798b3b15e615d461a43b9811e01b439f806b17120ee42d1c8e111d21cac54743b980f62e24047806b14622cd442283ea875b021456e8b1f0086023c035806713d60b7454481e506a201b403d843b0d560eb41dc85a313764ccc57288e111d217f449988b9107231149218291224924ce95a95272511238689b8291250d168e0fc8a31166a139c1f585a317122116285868d09e647fa2d1d59b0e7224cc2c5450b92aa2e245d4839b05ce2922279c4f305224894258905c89e7401c258912283030214021808f01d224f41b38add163e01ac03389eb269201b42d18cad058a54dc9ea8181042613cc59a8c4d0a16548c42282911ffe077487e48459fde077485345a3810a010c047806b00da10ec1d68cad0b464f5459a8c4d18fe3124a9185fd25fa238445888b9107a20e41ee814b2566112c7fb406980d601a41a6888315d11aae9a483ab00ce01a405083c1039e1d5427f8ae88c1f10fc2318c4089e7531c231864109e61aac4ed41818756019c034806d01420f043ab884508c604644c540e9810a03a416189eb169503a63078181010a010c074808e83030dec0c095051619000602181e703da0002355c3190b75183e0428043011e019c0358069163e183c49d834d13d6236416e82c3056a0ccc19486751351183e0428043011e01ac034837b12761aac4c789eb063216ec307493d81aa021249dc08500861d94a828bca8d570214021865b0d5513be49d84ef095e24f24ddd0870522402a213cdf3084e2d723c7c78f13752426305890893b32e8c21a4519895e146224bc4fb092d253e298849692970a9c14c90f28323064411d94dc924f298c85d4551941e1544502463788be1174a638217044a55d2307c08f00d601a40fc837b15262f5a285cd33053a0a1488f44279be627642569296875f0ebc4a742db86be0d4c55a418f9aca531a0c0c045062e1aaa042c41305b6021428582cd008e103420b82db010a2b749cb808f00ce0ef416488f70eaa1d5c3074119871a552c189408985722ce2042c08905b627ac2708417082607e41668047030202146308119124e063c4768447088624642a28bc3085614044f782c91572530c4a58c99076a2f1c4d38637054e1f8c94383590e4e2c3c2138b8a92972f2415395f523f64864afc84a501fa4892493c2cd0302021402389eb03f2104c20b808909ba138416d807b1c96063c54b88ed19ae20a42238443089e2c042898bc327a64fd45c3479d8d72182231bd29f18062f1a307c4430c26177423189870cf103a60358c2881cb161c2bf892681132b8408c80850112104c0fc82db059a111c22180e92832135c07285670b0e163c305860f01d62f0c36240e98826110c16682db082e2b846308085011227ac0fc840d04da2f0c16480e9003219e43ae863681d3110c309844729ca531c0749559124a140429b84e70f3a13543b2894a978709b416480b50c2624343044b378d8250da4b3c96709cd2b861668181882627ac2218447081a2364a638add03f20b6c0238b4b272e310c1368bcb0c2624944b08069166e1d9426a818092cf4bc46058d70909f1cac0ef96108fe329e43f8467984da276a072c447109e03944b34657a73a0b2226cc31b13160b2216dc413176e27ac32b82c90cf20dd40fc836b09c2137426c81810112021463094e5088e110c57080b512710606306876d15ba2c7c46c82db0c8a261c0c0824704a91366164840d06ea136446c83b1298e2f0a26cc11909b22f0e36f844708861404aac4bb786420b32580ca9916022b2a5d2cba528fa385c5944b7d85ea2f0a570d56d09c21374278818f10f6)) (q (ReplayFast.packedGroup 6 0x254260bc0d528a90d8e1b19576963b0fe45ae4b1b877a32f41dd4b19963a106250bca17163611b458c4b49827e19fc3b24b35a75a2d2254ac00108310ffe59a8a9508da2cd41ff8a948faf11b43eb4c039e0a3c2c2558efc97ff04bc26a4abf84762afa5fec5890d7a539a3b2c3390bae4b0a344d4c104e61d943444be5810e1aca415c08b10551da63aa876897af4eb442b8590979700045ed4bc98d1a329a4e0cbdb275a27025e1c23f27d52ef679f8f2f094a3cda5dac36106b628fa579caf325852ea6ad795a7149a0e5c5144ba588ba117c3ab856a97473f040828f4a97370fdc320845c89e713cc5ee474185b250ca232d2a70e821192422c2a9212509e64fb884504f21572588c4610cfa2c425cac62d25792e2e5e08ce88c7b18f47f04b8785ae09ea587c4af161d2e0e0d6800096c7087c231898496bb1d342314b4d8396029a585c2b716152546015874d12a1119e2338a58811b0234000456b842e15aa5a5c10b020e3b1a5a4c5cb05be23625a3ca0f05d227f25a2c28f050a3c0a31bd53b0c6d119e2338a568af715ec88282a91e152c2e19c82dc92230bd4585490f9222243c291852718b52d0e154829d1e092c2e1738b0a8da31dfc3684b3985ea0b9c5c14b3385520a7477e4b218a7e07f20c0c181083106ee0dd9372963f00d401f8ed6963b4a9c7064b1188be117407995dc80e32c440384b1789924e6a58acbc917820bd4ad34b1385523d02551c081154501c62c8858900e12c3e2559050961b418425691fe83eb087c10b81f4960b0b7c2c882dd0eca1d7c19c81332b692c0619c92c295af1dd407f479b81321e6a233c46708da293a232c67d04f617540378464951b11ac5e845518aa22b5c2358af894371494546474d81de1d3235fd11b05123d02113c069044d0ffe2338a1a83df0ffc35f41e983de07a4050439d94a229dc1ce8a1c95e754cc2eb4af18b060d3a10dc4c904352b663818d6a957707647f2467b9d6e56941c8838f0cf639ba55bcbe520b52ab65a6851b168904460098110954f43947b0828922592a6e09e95e8952b2cd4511846b16651da63ae87650ed224da537c369000129961b08a9a94bf0c0c4ce875d072128c6570861a93d34a449e1908f094a41b24bbc5fd0b51029e2688510811f029c272808e923b2474490c9212baa3f42053c0a70cb524364f4836106a62c52464ca5d0a4a28623d3cc5715761572367c77f0d9d031e063851e8ea300fc01a8ee08cf3162c39c463d82063dba286c8c9020e042c76244d98f160e5631e865c814f023c1ca851f138209ac26c815914c6029a26cc08f072a110cafd81f913824e6430292cb0a1a0b22053c2c9063607e43d395fb0886111c05a86132a76136405381cd259a1e5c2a2450d84d619e405a80190b9e05cc03c43959382023c55681f905861e9c3a895fb26420e54063890d0a1a2596152828d1e1d031e0ae80c6872b0e541c8831b273124360478aad13ea27e44ef95af05ce29923a8c7912871171648694388a3f05743a8450d877223c41ad89e919622e6a246cdcb0add031e06880c702e64e0223fc8f115bd02b6056847e87cf2f742858db717b10d262238977088505e61ac8b0e82af2874537851f14ed023e32d85f3011e055c3cb92cd12c60b22047c08f138216cc0bc81570f2e07e41a488da811f270416185b302f2055c3cb81f90cba4b343d385930cc6023c20584d713f24c840ab89f50c8e51643f18a3114be277c24683c70b4e4bec59095af04b617fc45882e7010222745b183e71e610d263c88ad90cb90a56265829482f34d3c0abc179069207e4286815688033a148f7872923cd0d361a6835f06b22e2a1a6cab706a62a9a1a4c5f302f105f60be8400857f0b24a9d830b131505e632d8bbf02f207e446d85eb0bde57ec3c88349060e164c2ae88db06920c1c15f85c505910afe46d834d02f60afc069860882f305e432d448d9e320a3c8844179891a0b342d982c90bd6102c3c88447088602d49ce8a9509ce05e44b24a958f1642a429b92cd152925962218613016a111c0fc8965291e58549c1842b00560b0410b8545009e4f8a4b2c443016a07e449284d504d6158a200c0f3080112362469115051e3cd2246c40b01a6032406a879103f212347978f3d1e1a3cc427384b90ac64c6c26a87a12b0e20c449d933e891b102c2f785eb02161234273491585864422246c0d3019203543c895fb177e27d40fc856309aa561c246843b139e24d46c38913922a4104489904e910707e44b28592891b034c3c880c90d120354afd81f9087e12342c9855d12b642a415e8882891b19cc24693a50a892ba601d8cc695cb17fc6634ae1a5e60f7256fc46916412b761fd84e680eb0c7403a4ad986920c1c2c94abf847e08d44fd48cf919e1b3a55ccb4323c12ad601a80411df12a662d38c73267d2a5e10f80788b5316a463682688437086c24a4a9395260d7c56f4a9394060d845084a8f8c76188a30ac2bd07290afe05582bf0c2929ae14c82a51e05014e069805294c718ec3784a5f9e7a0a3c88c4a319e5e0a3c8894977885615123f1c7e312ee2b3c1cb8abe87732c741dc49a7803a264216dc2db134d2816b1189c08e0f18bc38349d188c603cca1949c193a2270471749efa6be56a24ddc90d069901d61a48075068d26a62e88bfe8e3302ac38c46c581d6) (q (ReplayFast.packedGroup 6 0x84c3a98b890cee100421d958f1cb519de5448365168e0d6c17a8ab086b30c6c190807100020c9c3ad82c303f2012406a818101f223649538677162a2e2c1ed8359054a3d421acc35910120a947a548098e4a0a947a74359955210f4ac78359114645f4480918086b32aa401082a506b220221edd177229e10048e085ff04ba3cb48da843d0876563c8d991b72376310c01a80a307b51db61de8b1b06361d54a734071864253fc3ad82c300e223642d984e517ad01c63b680708cef19dc07880788edb03240fc808713611d6e32d875b06420c6c161804902b21db42e88599281a50cc00d8c128edb1d6c19084110eda023a3adc32106360b0c02480c90eb6196c609c79114e226a431d93788eb7000404783b18822196a1d5c74b0eb60ec41d588d8971b023c46c4b058e962362200c401238646f439291c095bb048c4fcc1dd18252646926925b095241ba4a3c5ab0d3121ee43d909e91bf2d6c1388b8c8e7317fc98292fa8dff476c7da91b923ba411464e91d48dfb0e9437e46f1860e2ff2145cb7d150506060c088d904da0c9c0278b05056a03e4190825f00021bc40ad87df1c660a2c42b46f180022c544fc418191b209b4193804f160a0ad407c83210636097c35a860d11b60604145c8d904da0c9c0278b05056e0b0c35a94b70642056c378872f0822091a0c0c001162a259207cc3270e7e14f41938c4d0302251c46c825f009e0c6c13688df01f21bc4097958705721bfc2ae828b0b9e13542f884e68517097c46c8321189a060415c826d064e013c18d88df2b0e1bfc2ae89470e7e03e447685dd0a7a2b7207cc181009e0c8419388d910c60444ac389470c121cfc0b18131025e0ec495382d709aa03e42b4828a8303013c190832711b2097c18d826d11be218c08880012b0e251c304873f02c604bc58282c913524a9c47a843b09aa060237fc6ff123e1ce246fc5d72b0e54ca03cd48111bd01c618d826d06420c9c0ae81590e9631740fc8199034201c4202865b11b20ec42e98c6d136201e413b899111ea0b0c4988b1513c5264632d88d907620b2415a899113c62c541fcc5370e7d01c60d0819909be09b43a58c5d03f2196c46c83b10ba631b405089b1083201dc03883f90d6a0b0c4c349e393c60a9c1528f4c8edb07e40cf8197010e26c4636875b8eb61db432e4c6d814a02b4164456d8cca15b23f2c0b705991aa634f86a911d91bf637e854b0fc9189631292b493af029c10f82e30faa275a4e1c5d10b66270c9d64045808a0694ac3497992f242d443c829d235d21e620b8f2b12f20a6c85a412b90f2084409584c4938b0dac4e2497998ee3cac4bc8c6c849f097c136826b056e093c0444c7792f20cb4639c1a5000131b6152917a92f32e0c7958c6d18e6464c8c48fb12362104420291af232e4684326810512f2213c8cd8437235531ce190903d231231b47d881d923622e0c79585a7119a20ec3df8d89234131b68d091b1058645342ff8b831e560c8481e80310ca631c4636919298e3169c5184c6da362194c5c18f2b021631b48d782c3229a101c8cb897f0872466a636cb8305523caa537ca6f04f531ae37b839b1a452cce1ee88cd1665318604c8d4928f251b262fcff12172129c85e4c5ba95e374a4a3c755128d1aa60fc86a897cb090c0458be498b31cd4399869f03a617d2626ce4901aa58bc1938c4c899b13340504c57aa4a51e464848a39e523c843938f2a90eb193451847898cca003c00184a51a9a0f7a104c6ad0dea11e4a75887510ee21fc4518209280d1aa63548788856717fc159428b84aa0a2a629c78b2bf61ce2627c68d295e4bfa626c54303f924e6357866a923f1d5466948f5887a1cfa066c0cd11e9170e34685c287fb1064273891b07fa24e2266c4cd123d312e275876e968b2d147894b37868e2cdca22433b956e12b425791fe86130c2419d49e5a26a2792404cf4910123d02624c09908512cbe59792f0988f13fc21f45af8b5e4cda435c86b25b9128e25684a2988746ec8e184a523652d0e130807700552b26381929c8ed31da426a49f794fa27dc92c85a524ad27de2ce859f24b524c6963893093a72d0c4e9493193ee157228cc5a50a3111f623e8930952f11f4564823714ad29063578a409437286c54245118a222a5c0334c41857a0b12325c64b2c092b2623e8931159119ae55f866a8c5f18bc1254c3fa66a3bf41428f1097a73f7c84481d924292cce01d8ebc95bf2f1c560cba905e22b7a555d211250a4a0c8cf879522d52a3659992a288cf119c5e9846d151924c611f893085bf50344a682de94d7068c0004a6995562b024a5ca6b14d1249e4a5892696d30b9c5b449d393a63dd2188c02306220b02613c4e513112a562728a94984b101403c4b878eea3a1a5a6cd8702812ab64c48d87014d19de1c78d630ced279e02f8a34925709046c5438b83660e2a436c29d05523b5a229cb4d0a890fde229854481ef0b5c07b436387ee2e9a1aac36306a90e4e3848392823302c408c479d86d61e7242ac0f3292119060378b8683df19040f746158e1a18523c7c3ab0f1d1ad60fc86b48e970234ab544c384ca130a1edc3c907b51d0e130886c8467152c3a1422987921d2a00cc2630031062e119818a83c70994114419583c606523ebd5f513cd1086210885515590fae1f587d7125519163228c21963a) (ReplayFast.packedGroup 6 0x197c774447d8b4a4b2445c886108fa3af4329810b08e6112c2028f8a88fb4b2445c87bd1ada54a422584051dc9049e19183210cee003c0938b830cce040439385a51f1a3b9c017810308fa1a6434a907b0ca615bc45888b9023a1ec43de88610cbe02fc00484750016075c17084d30efe2504041447d918a22d42b7865320f5049e0808323064219dc00787270b4a0c547c190310bfa026430f88b90f7a049a0abc4131db9049e2098edd261e40ca080c101087a049c19183210cee003c39385a5062a055c1618619206240b480a8d49116222e495d883910061a4c167900308fa233476e46198e4e1694158901d2036352445c8839082e233476d4157824e0c8c1908677001e0bac158815706460c8433b800f024e0bac15886190586406a30cc323064219dc007812705d60ac417c82c320390be61e3866704ba1c9c2d285fd1a924c0c45b82ed917a178c34a42eb86460c8433b85a5062a40c481c902d206617f443a803511523b74206902e85631c9c2d285ff192222c495d811d05d5062e1bf86e682030b0c1918127064219dc00787270b4a0c54080818b0562405480e825d0cce0f2c2fe92c9260622dc45e84110d2a178c81142b18e4e16942ff8c9111624aec08e82eb20620ac481b42eb8cce306a158cc911176208c45c886111624aec3b786e71006147428a837f074240cc17682eb08e9062e39385a503160ac4373837f205a12ac81b42b1a0ca12ac83f418ba04212ac80d41018646049c1908677001e1c9c18a818b020215bc80a9031206622c495d883d0d26200c9d19003059e112c33e902e82031c9c3338795020217f480e418b8ca6407c3ca9032824f0c8c1908677062a10ec21c8127206e40b481984ab058640543298ad4824f0c8c21d873f08720c8433b800f0e4e199c09384ef0316109c161867b019e0ac42559085204217fc63381288563419c80d841706fe3b8c0858a4c83170c8c19086770cce10e400787270316419c326856f11624aec08e82c3203617fc60d418b86460c8421d81270cee003c39384ab210a19342b788b9107230145c18eec824f0c8c1908677001e1c9c2d286670f2a1a6446288b5024e15ba0abc2c32045049e1618653203d04062d286190d31003e0078321024e41545c183230cee0c548158667087241443a88787020104a63298c70824f0c845c18ee1001e0c8c33b85a50bfa0b0c80c81270252414482b86530c3622c441e93a30896101c829412986422e0c3a8800f1dc2049c1619019014617f44b78c711062191c95d82b1059e0b444e19006824f0aa482e41018876416a007cb8305920c847c38ee10202049c8288323064219dc18a902b0b4a040c007879b20a9003ea9d82cf20ae040c333802f0f0e169499f949b0ca620c441d800b001e025408e87bf1002240c1708d8903160be2093c323064219dc18a902b1dc204047c3802f0206049c82a843720b61c9439f81fd2a76199c2d29057022e194c5268a290ade2a2c0d988b7076e521c45e8a1b150e4efc34c41278b4a04a2080c32106fa04048288ee11f0e00bc191867702061694093905b086e4154094c9f30ca6415a093c321064619dc18a86910a261c9439f83210a2607f47708f8720ae041408b815714521474540410186423e1c770802f064619dc18a902b0cce342468585a50f0e2ccc418883b023a1efc180800f024e0024094946d01f60404a5649d58d324f7c44649b59de23ca47bf85051ebd081610288910fb657124cfc67d2866106235dc6bb1ff200c4781498185062d523e2c5891c260a022c5c58b0e791ebe0148bc9171502e6017814d0f8e1f143dc87af0106002c05c4005800a09a24aac1230cce267a3c4c5ab0f1116562d392fc803f007c4aa43598b2a0d620dcc3ab03710196290806488fb01ac53741c5838a277209dca970ab211f207bc06f01ed046609d8118848309043a58bc290532e44414460f843e183a4a9c1f915e50a5614a895292e30ecc4ea42338ef208ca132c265169125560098b1c8ecb07e43b2492986ba25c21acc58906b1220e31c88828cf307e433c408984c60222480c53d16a1218e29e873e90131574218895a80cb08ec032476d97464842103c4190cfa01dc26b82068d7700cc01e8ee88cef19dc35d840b21311aee33b840d05523bca33bd09b0eda41c484585a720f219dc7798035119a0174418883b106620d43d087b310b622d432982a9021631c42b784752132255435d8571054a111c1f98513029d1aee20b8ef321361db483886530d7510a627484288edb10443b684131de51db615490988eb7169c4da46bb8b4e00d451885ff204e0b0c14d90008cef105c84c82a7000206b48274563a56e0b3c00083f198ba2c121edd18f24b2365c83643598d7624a2003c83d0f420174225800707e10606112834b129903e62b1876880e31d6c16181f900920c9c0388001064209b418d83590cee035413c876d030203e458a8809182a0f6a3b6c2c3064209b418d835900e219dc3ad876d101303e45c5476d80920c8418d835901aa01c43b686b910c629c23b6c713009207e4161832104da0c6c1ac827901aa01c433b875b0fe22c540fc875b064209b418d8359193218369d6858d0c1909e69638279130119de3b683bb0b0e08544ba4359864201c4193875b05860d649b59349125a58b458d83bb077a)))) (q (q (ReplayFast.packedGroup 6 0xe7639f8b89073a168c1cd85c71eee0a3c89f45c78e4e194c46f91408b470e741ff8a171842047c2d1872710f20dfc8b845a3901e018c929439d83ba1cac3948a1722ea0dfc43c433b86761cfc5c4839d23f2457490f803f07cd0e761ce85a323f90e7601f839d22be489c1f3c5ff02510e763928f4f051e448219dc73f23ea485c908921515122e2401f86850f0d096637685b3001a075c06782c31669075e2d9800d05862e0c007831506460c8412f86ed019203542ef88e30bd6104449881d706e64d2446384e70b2618ac1ac88832b41075e06780d503ae191c1a88c51290e18ec16f892f1aba24d41b482f115862c8c4cb8995175e18bc5f141d78c8e075c54e825908760cea12cc259007e12c48af920f244e181c0944259a2b247cc7a091f1021625fa0ebc0cf01aa0ee45d4835105e20b9c12c839d178e521c27181d7160d0e761208c4e84b32ea41788b2d026e075c31d836905bd075e3f181470d550036208800c83a300c401f8ec6801b075c12f8323062a16cc12c85f3001a0f9cad589f50bbe135c271934903a20e7417885c6873b29d41ce8a6d14a22abc50345c797c22f645618ad717c50f9e0e889f50bbe0d44223844311c617ac2a2842b0b8e139c1b980c3125e24d417883e6801b075c1908323001e09642f98351001a135c22383210646003c2e781d109b22462006c5cf03a2003447189688b9f24740ec85c393664e82006c44711c6051c4fa84e30a624d242e18b03159a2bbc0068af48b87170c5638ac5159e345435689ab1101170e2e186ad05e228222e1c77b05e2284a0ebc2590be627d42ef81d728b256ac223853109c6135c9a485cf0b862cac1788a268b87187c4fd8a191452287c2e18a208c3f0bc45928b2d15ae2a422e7cb2305e228720ebc25f06420c8c18a85b303ae09642e788fb11c617ac22384431232151421884d10aba1e4434045cf84be0c8419183150b6609642f988e30bd6139c22384430b8e15140fa938302ad171e21883590ab909663768258896b1134245c48b096a0ba451b8283145512d652182831505122e59c82e705ea2602226c44d05ea2d1a175d4c70a01096612c85b3275a576442b81d7062a0c8412f826b05d511365588af912722bfa17ccad111ae3a5a175c443059254eca6387df12d624940a042598b66215c12c81d7062a0c842218691071e111c87c825f2ab22e9ca85854484b34d240eb85b3062a097c376858d10ae17d4aec93ad088e56ac27185670a620dec4af83af044a4d441b18963071d075e0eb80b10591075e10f85b303ae16242c7898708c618e437685f483af16cc22384430a06087c12f8ba702af5564164413796d60b9c52e412d83ba07647f441278e4e169444441038b56048c3338d508203167c081400f8642003c080909717060aa477841038e5212ac4ea41018642003c080841120dd0406190800f064619dc2d5840b0dda105c2d985df062a097c08081030c8e27d42f58ef12076417c83b90891f2a233402e82c3106220cc4989025023a216c085837f16f64b54147847519d6292a081c6ed0b664eb420b81031de1040620b86770b5602dc599883310b620dc45e88310f42009c1eb86ed1de240ec82f8d3120ee4224082866700ba240c08093ad02070a3c808410183061bb42ef83510c8e11cc23a844d0ab208ec22384e70a2612e41f985c711e61a5438f87170e75003e19183210cee169400787270206049c01d810115c215ba080c1010642378a080c6530c8e0c8c19086770206003c3938157024e04b4252803b07ae04042d285b329120f742ff8831106e1e8445e86950d8e17d49d685cf2106407c8059073026e2492096c5a50d324f7c4754127864204041918677001e040c39385a5024e15bc45c8839119a2e0c75e4127864204043298f8e82070c8408181011f120c8c33b800f024e1c9c21b873f1f1e194c20984111d7a045c32d810b1515040e093812d086e104c20882f902060be4191873f02020c840fe8677001e1c9c08b9595108904b60ab81270836040419183210cee003c39385a5062a0d4481682eb20da419c326856f116222e445d88b7023a1ef445e8695088e144c0969063081a3b8c0828d89005e0a5c00481d712520b82096c5a50c9a15bc45b88bd0d2a1b2436586991162219408e825d1a26343c1e485c1260617e42fd88a5104a21bc25a812d0f4a2bb4a62848b05220962175c321082e3b8c2ef8157064619dc0078727062a40b42d2906705d61a5408286530ade22c445c88bb023a1ef4430802f001211d41478ceb05c11866462847d916a4bda17cc321001e049c77481070ca610dc4278eec805f041401787b30f7e020c005930e85d70bac46241578aee0c8c19086770b4a003c39383150202199c7c1861f11721ef409382f9205a10dc81b903303be36240ab42f98aee0c8c19086770b4a003c39383150202199c7c18d950c3d049e1908101064619dc00787270b4a11f40938f8d20f6363441a82eb916a194c2b7412788fa0c841918677001e1c9c08085a51a9222e441c8b3306460c8433b800f0e4e17f40808127082e0baca4482f900763e4a23ec321064619dc00787270202049c2d28f8920ca419c6b692c9089622e483187bd2a521034771412782020c8c1908677001e1c9c5c181270cee11f42fe85a50c3e22e43de8f8f0132) (ReplayFast.packedGroup 6 0xbdc2b7415582ce055411b82390ece02fa0aac1930f9e1eb445080930c92513c42f41499e4e10dc7924139801e00dc02d8b83062a0aa47948f6d1eee048c21b8f65013204b43da87bb0f42047441e87c91b2e364c0aa84051eda3d8c2e0844b07da07fc212412d98c6003a066cb83019a03ee1548ed2819b2e0c066843705523b3a066c05b00221c9c2cf8b83062a0aa47668ecb1d8219341e585fd04ba199c30b88b1113a03062e084051d9102e62fe861711621e845dc84051f4d00460068b8300223b147e28fc31f8210dc7df8fbd1a7a028e45887a1177210147dd40119706004490f8f4f086e48549068105017e0264032c7b5000e1014903401180b600345c1800f062a169400884371e96460c90e92110eda0f6c0918d890e42193434687b70f7e1e8c45d8c188023003c01b800d170600449098f4d2416041404c80bb0f6a001c20292048023016c2d2800f006e2e0c18a840511ca01943268f4722fe4824901825d0246199c00840658a1a27cc1548f4480c304144f94017802e0182008c5fd0132170400887ea80c3003c18a917d02463ee400691fb17063d0402d841923ea0a5c88d80770bb60a0419a82e1100e1ef46c44017801e2e0c0e88323001a27dc02d83150642097c0308fcd1d8e3f3c7e5872702923f2422184fb0832132424b84f12a860a5c00b8023003a04e409e85890b1e16047d0840305021f1422a836b075e159c1fe4061801e2e0c02d800d062a0c8c1908061136a494c8c88443024607444fb8419248a041405187130e4208844c884fb099235ac24a84970b1e008c09e80651051028e1108149249a13ec2648d6b092a125c2c78023027a10d4032c45708aa088c11586df0ad2246a030c00f17060c8c006805b062a0c841a880651c623d74030924280ff17f404c92b528f2217a032c323001a27dc0078b8303a2016c3938c57193a088418a84430832111c0608f591e36249427d84c908ae11541118d6b092a125c0d585690dbe124202dc00d06460614032807f0646003c006818500ca27dc02d8c4510760aa43df92251fda07646c4928880b70c8c006806513ee0614007831512f2048c02d807f13f2033203fc2a924b1016e02d8323001a01944fb818500fe20c445888cd24b2495421d94e1247901fe05c92bb00b60034191831512f2489494b843b24ee0acc161917280b700340328b8308320c8c4fb8185001e0c544bc812324b6489c62289f910624a64432843b00fe016c8a28b11162e4e6c94984b90cda121a03fc123244e27e494c843b24f2311441883c7006209743cf80a3058645d2032c185001a0c8c03282a92535019600781850646003403280fb03b201fc0968fed086e0c8c7ed8fe11a7a22c43d08bb9080a3f5203fc00f00ca03ec0ee8185001a0c8c03f40fb830a003419180cd85524892032c00d0646019491280b985520612032c185001a0c8c07d806500ff10f4154929680cb003432d839f030e03ec0c2800f062a0c8c4bc812304ba00345c1832105fe033459081fd0a7201941548fec80cb1c6c01884b5017229cc05f8917150629fc3da8065111e01fc43e879f0132025427c44b5820a18f217fc187030a0c8c5c182fe873f061c0c2800d17060c8c1cf959b2c5e196417fc11705fe28921cfc187030a0c8c0068b830cb6045c54582ff821618f20c3c323001a5524327928881f70c8c00683210a261cac39f818701f607f432d9549169d03ee19185130e7e003432d954901f5061e1918185001a0aa4944418586462e0c7b78323170600347be8f7f0b3a3d4465b800f062a25e40918351030a3d8401f8c45106220cc41a811d0f4622d417f80b70b46061a17fcf7f0b3a3d846228835116a20cc3d18837117a20c408e803f196e25e409184b5030f0bfc031418586462e0c0068f7d1efe19342ce8f51001e061476a8037020e213c4f98f79086e3d9a0c2c323170600347be8f7f0c9a3d44007843d11ea196c7bc81dd0e5603ee06a8b4e8183110c018859f0e4e05242208c5707b638848c6923f22c6048c33380e5124a171c4038805023a4d543de881f116a230c0a680bf01820e7c1d0856f0d2a06140c380fb012a0e0c3c286490d924e7a2e3c0b51b2e364c1be8335031e0b021edc64d289e3622030d18f0cce1c9c71685a51b121ed43dd87bf023a22f445d83db1b261a5495a856f07061abc3be86d50bf2018217fc64d10ea15bc2b885770bf217ec39185e906020bfc357945d074a0182159c37f01460aca2d1cc45106220ec41b811d0f9a22f42d18f4f1efe040c79445a3988a20d445a8837117a20c408e803f0c9a168c4bc8f510246171a2d1c64d007e12c42d18725114630046c98d97045e059c0c99413179d171e2b7839b18ea21d22d1d315153112d60ec8ed31daa12c409341038962040a226c44d03ba07647f3444d9f8a076c90f407da472062c161916480231f343df814d002201f405d439da30e07647d7425984b23c8219dc5bf2a190966154918483cb487494b87272529075e0eb81dd03b63f0a0ebcabb24390496092886a83a300dc0e8400d881616cc2ef8b83001e0c541918351001a012c16180d5019e075c12c837506ce0dcc9a481e50bea2f5c208833b0a2610ec5cd844d073a0ffc0a383ea873b12d4544433b8b662f5c9d695d904be1cfc19d839d17121dc4544959f1555)) (q (ReplayFast.packedGroup 6 0x1c48079129007e450c4f2865318e217fc161910a80b702f40008d29000e02f40008d2900b60a44153874b1f3e4464038864f200a104c889803f18e217fc48a405b816e0a4414e82a7019a016c43d80072222076480240cd98e602f202dc0cd016e0a4415380bd00021d2c06f94ff2232193c04380fb0cb6016a07dc2430d65037e05b80cf800e0b32066c0bd0002011c69440bd819a38340678f17051a02f2067ce0d054e02f2066ce0d054a02f60038e3281730cc4003832c805f18e4a6389d0801f003c828802f08224172017c02f05523b82017c00f08264142007c0b920ba003c14e8ff2801f00bc77080bd00d61d2c007903f01720a9c82e40c18b4e1fe440140bda00e02e4148905c817707e42ae82c10e120c4205cc02f082e3b82017d05720be0a6c7f98035025217fc80c802f05863e1a017d05f006a04a42fe90550bfe406408585a7119a20cc42d865308e61124aac84e9016a20d445a856f08ea1de42fd883b0f7e20c443283d7016e197c0178d890012249404a90590f1227b43b040a3895619da03cc2b5071e087c03c409b8fc221c2041c6cd0ced01f61aa8a6915b5019620981ae80c717fc63840618e661cd408a405b96520bc451240598ba2263a02bc2610b2618ec5fe89c6802f3fd4af39009082e0a2477140118e9a117a007c047048900360678070800f003c191800d00b6001c53e8c45096220dc41a88bd116a00440938351001e2e0c006805b000e0c8c53e8011002e0c5412c4017988a20dc45e883b0f9a20c408e88330206080c2588667128e1c54a8a8775023a364c3578c0102ce14141178d970366040c1e380571e9a005c0c983890f9e0cec2f040578a0a3004117811d1b2e06cc6c9866702460974258803f078e005c1c485ff113a015c17c85bf061d015e02b809b0f3d005e35783a702ce048c12e803f078e205c40c8815101a234410888af19b23a5c06f85bf0c9217e4169863280232e0c008800d00b100460068323000e29f40078c45106e22f441d87cd1062219408e805b07ae2e0c18a8103235a3ca400881dd073a46a414b843b221e106447484b9099214ec8d14011988a20dc45e883b0f9a20c408e81030f4212c401f806302a24b8c08f8183234600448d4801700c257243638065129e139a032c4b9099254748ca40618cc61a14533937b09ba2cf200bc9d50cc6299c24d8537167d00462588063023e1ca4080852f0cc613a424d40078646001c289873f00b6003c2578321002e1ca40084017802e00345c18059a4460aa47a74017800e016c39280170646144c39f805b001e12bc006865b193230f200bc05b0e4a0c8c289873f001e12bc190801183ba580459f40079706001c0088017162600345c1843d1209005e00880071706005c21e805905523dda02cc43d17060c5402c82a91e4d016621e805b17060b0c15882a91e39005e00b8b831eb60aa40084017801e005c0038315232210ec91d805b12aa0b0c8b34017800e00345c1843b0022016c18a805919520184161801680c31c9c2fe8667079609742cf856f116222dc176889c80b30aa47914017a2c20ac48c54011800e016c00683150646004400b89f724a2495c8c7843b0e4e01f200bc05b001a0c541918439087a4a540f291a724e216940c582c322dd00468fd843d2439001e02d800d1706003c190800700224ebc0eb8031002e47ec7e19223086e1694909920b020a488c64c89f2802f003c0068b8306424ebc01881d700b60c5419181d91f9a3eb47f58ce5112a10dc33385a50e4e3f747ec83cb0bfa1cc42de81170cb6194c97c810b18de22e454581470f62218429b8679010611d453f877300b2015caa64011800e016c5c1800f062a0c842cf8011002e0764393806100ca10dc0518fab1d823ea432680b88147016c393800f03b2167c5c1866705523b2c1e585fd01821cc2032c2a92755018600781d917063b1c18a8fa506420eb4110801100b6167c006832308860a5c20c8fc71f4219349538c6f06d20dac490891b09f6159c103821a802f001c0088b831626016c2cf8b83002e3b147e08fbf086e19347de80a325f9005e02d8b83001e0c5400b82a91e9610dc7a24017880a17f41e5859f002e3c847a38f4304ba199c9844017813217f41e580370b3e005c8bf920304ba048c33387a8802f193403040119706003c190844d002247f47e28f4f086e00dc5e9920d020a026403280bc8023003c5c181d901f5001e00b801100b600345c180cd000e3b447f58fe51fba10dc7ec85fd080a3f4c225810b0ca64ad403fc8b308e5001e0068b83001e00dc03f8f7b250e4a54082843724ea026405d84050f6a001c932407f801e00341f4805b062a0d44393807f0272055409687b50f761efc08e88bd11760524312856e8293169439386670d2a061c1d283831b26052435783a11b4a208432888b70add05568d3843723310526333818707060e946c986950d5e1e046d24139a4d210dc94040cd8022016c5c1800f062a0d440668139055201fc393859f083e052409186670c321a540c383a5070606141c0815510be57bc17041858e4e061c1c183a50b3e199c30c8695024602540c28155074220741704187a9da365a0c2c3a3012a167c39386670c321a54091838302aa0b8423e880482ab1c9c01b86c90d9605540a687c70f72207c45a80bf0742) (q (ReplayFast.packedGroup 6 0x76e02281db064e009a0edc3bf018a00ec2a58549070a077c1ea84ad03b60f820efc38505f20fa416d8357008a077c1bb80c50ce60f5c264954308850b6e1df80c500760b6a17cc04503be0ddc1df80c5070a169c339803b0b621b946c387130e661cd40c981f9040615740ec8c5718c20f3c309837883bf0efc06284a7090a21a441b88eb070903161df80c5080a1102062c3570882077c1f480c51d71077e20a841f052e0316421884111162134062838506f210dc1ea82030a9615240ef872b0a590bb6193804484bf2134b1b404584be0dbc1df82ed05f20bfc1bb830f088212c401381f32b1e01143a581a7083e01c41e8829f07890c3e12f83bf087a0bb217fc4a505fd0be6176825f077e0be417fc43d08810be6176836f070a169412f83bf05f20f1402082fe85f30bb412f83bf070a0dbc17c841f006a169417fc2ff07bd0be612f83bf05da0dbc1c282f9004e4b9417fc831107a58dc21d837885f3097c17f83be85db0dbc1c285a504be0efc1ea82ed05f21104632888b106e0f7c6ab92e5006a0f14013841f05ff023403842f984be0efc1ea82ed070a0dbc21c888706f10bb61c2836f0e4a169412f83bf0956110420883e908720de43278d5884bf0dbc1c2825f07aa1c9417682e18882104420983e90552107a12fc38504be0f14170952308810b8621b82f906f1097e1b783850a9e097c1708441086e10141bc841106ae36ec1f48cdb10950b8617f8377016e152c2a6854907ae12c417084fb19f1097e12f836f070a0bfc1bb85a5016e153c2a58027026a013c10187271ada0de421b84fb1816125c1e984c905620f3c4928b5d298e18e4acd8b810e9631541778a8085f3153c17c42ff85fe110418783790a5210dc1ea430f85fe11042a78dbb109620fc20883e9080a3ae41ab42ff8076350a17ccdbb19de214a16dc2db267d053627f814c83b720dc0ed852a85c30efc1bc84410b5612c417042ed8a96152424e84ab2bd50b8606288491add0b6e9868eb885a70f14038802685770bc41738b64856758dc9568594852f153c2a69632852316c437285f482f31f8c4b8817880531d2c014416582ca24b4628425386ea58b20b2c74b1466059411b823f1542138c5b9416585662d8414881651d322a82110c40b082200bc20b808e82cb0acc5b0829102ca2dcc129947282cb05940c1855909cd05963a58a330442224c3e9808102c908865bb829109ae2dcc3bf874b146607e45e2856116da144c31c83f508ba10ac5b8851716f2192c4e7416589ae2dcc0b282b316c20a445bb94cf1ad22d4a0b2c18305220acc5b08799052e2ddc3a58a3309ae2dcca698d1708d205945a98b6d0d8618e41fa83ef1b5a088409f834f005e515a159c74b0766314214bc2b3052e2a82159c36516ed0a5e14882971d322d8214bc36116ed0a567098a5f032a2672148cb750e962eb213cc5df00b5097621c850884b309049da42398822218c1f1945103f214f4a12878d0cb61a74107858b04720c74a17821709ae0d8cac982450586254c46c424582ae111211cc53d0f1a1cf438081f910c60f8c2c594610d3e32bca1282cd09c6101411c82c52a7e09d41bd8bca847351ec2ee858a845b15ac5d3422b87562692056c3ab0159089e1d58c5883d30eac0f442238756089a110c3ab052907ae1d581ea84370eac36242118756269a105c3ab1211081e1d5893683ff0eac47c41f787561f0a0f1c3ab0aa9075e1d5874283a70eac19b40fd875603f20e8c3ab045906be1d5822a814b0eac05241ad875607da0c9c3ab03a505161d5814482370eac08d40eb875603aa050c3ab0141061e1d5893e829b0eac26640cd8d360332084c3ab05b20f0a034c0a904c61d2c16194ff01aa01a402489b102b2042415a808709c619140a6841112962b7c4db82a514c1053613180a900d20b0c4d8808717b504260348263015204244d88c972a7e021c024831f136205cca7f89890e96053413e8b8d07c61a941c9821f184905364c4874b2822539c4f0950511b104261d58263021201a4161831f06e2016c5ed864100d6067c0dc40cd8756098c491406989ca01a2033c5450876019a034c06905862d9c2d881a905862f6a034c2c316ce16c464b80d307560ca43a580a904c605cc42380cd029a021c015806901ea03dc61440cd87560332065c4211a5e032c6198525185d06160a180b882ab149411a8c95265a2f3a051c4ad014505361d580ad05810526161826b04da001c12f830304f104e616d839b069904b61178f808203005408041218d3a1a8c2ae41038756090c27b410180462c2a07dc29b2195037e9ab8eee819b0e3409081e28183044c5ca40bd810e03ea055c4df0931016e05e8001035a02f420980bd00b60004066828d0156069480740ab80b602f461480c1019a0a3489485a701563e8c01d83dd10761f3441892bb00021d2c0c18b9922763174136808701be196c46c40df817a011c00081f903060b3c35a8b9d0b8a442c15d910d0fae048c0ec814c819b016c0558fb7239a24f401d83dd10761efc3eb805b017a00040d2904b18c62792060d1eb051a450a055c0bd1852011c02d80010e9601c4066828d239a47ac49e82c322ae0b443eb904b239a00fc0fc8183010e2e6406091df23a602ac1058173023e04fc09e89f9065a273426f954323c9033602d8c290e96) (ReplayFast.packedGroup 6 0x64418c81be832305740c88be5270102f60ae819103ae4e0419980470179075e0ae88fb03fa144c12193e306d2138c0e184df09e506fe0ae81f509c623ec0df81c303fa144c12193e309be13cc1b485c9128a4ee404580870bb2075a14bc297242d0f6ea6883d5a76615821e9c42f08850f462bb8786879f1d2c6ae4295852a26721e5c35d18710f1e0098688878b00ec3ad41d98e1a0762019c04100650f0e2d993ac803f007400f43598b020d620b2c74b02c9098e13189d6877f07e4404425b84b61ce2013c51b004d0ebe2d08874875b27c455641b9800e06e21d5c175166d0b7e31d82de87471a5c4f343a183f21f7a03ed53100fa165a150cb4113d20a842ba439fa1f62e64872439188562c42130c2610b120e44140439d873a424c836849f211d0e7692584ad1b610e462c7867512e504962548124871f102cb154195aac6578436086bd03290a563608294871b4dac1c4c0071c910d3e3a58ca6840b148ca3782050abd026e04d84b6846f08f411b8aca85d7012402782cc83a30bac0e84345844a25221a1ca0517b50ce6223896708850af62f589be83b30af41c8401183f20042059c0b31d863cf40ec82c301cd076678c80b31d8617fc79785a70c8e4bec45c883913ea191c6388ccd127601c477c40b38fa2039c7968bbf011e27d405b89ef2bf6110c0598a1905ca285415a94851751039e77c95231e5d02ce00a85d113ea16cc9ce8bbf1e5a07640048327274a504418d8ba904fa271c07340a1aa0602cc050419f8eae56620cbc67d0baa118a056c001010e067c0cb80ad13610cc61ff8147008509ce0308988811b02349cb410383f2542c0814153ab4a054a127c24101862c9a0dcc273049d05fe10f8339139a053a0bcc331108104e641e92b280e704e40bc404380861542016c01d2c450056016801500e617441408343017100b6039802d02fe588a016c0732c4600b42d886e50686187402b93ac805b00b42d886e107124eb43cb84e6805b09842e8834501d601143088073044a0d3a00ac5d100e650cc1c4861d002a102c1128215281a06e42088281290e110c1db8967088d00561c6861d00e610442e88281068605fc00a804f0b024dfc2cd802d066a0c3e18790b9217a42bc4bd83dc861f09a4a9187ed22f223bc8e44015871a01240278015082201cca1985d10816531c30e828104c20d0c30682c70e820c3a1c6c073071204bca19826100560adc60f82c887131744606438584124b0a1c1c041163d00f601f803d1b550e066b88cf086f300f4aa74377806e00c4762437188d630221b1c8ff05c50c3e28081d081c32ed4070430d85862d12180c33b13510b46a638636852f48543929210829f0c3405c412b91b65304304410584220a02070ca5b06a62912004d045001241042088009061e4102004d04d0ca600247c280e1202e0b0ca918ff081c3038476f904d0b4e17fc30d88b1257604148258c71256e0b3c16885532009041682685ff0b4e177c43a865b0ac5038601a83e720990026004904b01c2102c82140e1a09a038476f805d020a00ec05b83d70b4e4cfc09484fd088e263441888350ae2144c3d088b52a36053c2b740e18012412c01d80b707ae341482685a7020e1d6c80b8d8d18e226344c1949b106220ec41a85710af217e42fd84490016024c3d087bf116a103c49280bf0ade410c82382350ef20fcc25d8297097a04aa004c03b2be620d445a904d207e4be4638856f0cee15dc083904d2be620ec3fb87bf106204740708009279a0e6c7f88301063a40a2198c5fd10ba213445a846f0846145c30b430f861e104c76f430f8552412a16dc2db0ab506f61b3962c82ef0c3c76b82851db1037e43680de82c3056c32d407d88d201f20adc1f9189a0d440008411011e056c2f983631c9209b4135816104e62a3c0de8177060a0cc20b0c41106a217cc72483630de20584a35436fa5061c9c942416180020d4404785d104da4e74161844282b717cc1a880010822023c1b1879102c2056c06a8a8f00b20c6c166436386a24dac46d43578822023a138c16925d5059e1b286af1a2e059c1388e6685770aec3b54355985a34f2002c5ad0cca120c27588c3119621943fb800509110d3e9619432869b0c2c05c433b84e61e7219bc9c728ae0dea198cb4d01710cb6392872b23fd00ce01995b0863f141c62343158b564f5a188c2f116d10c3e14d828f1fdd0bfeadb88d885f3133c10d427f885a238208ac11504fd0bb60fc8592841307e42eb4027804e0822095c02702550b86013950c85b7009c3d642d3804e1f9a159c027115d0a5e01388a484bf009c450420380d64afc13e41df898629c20edc1e3050106b68eb91e70c9a47920c4cb0f1619054631d8bfd0baa023a062c18125860162022c5b1035a1572013c0270816076a013c2b3004e0f1415183e8804f0b8415980c5008a0fa4176815106ae009c0ef83770ce61324aa18379052e0e120a8c2b305da0fa412f83d104060f5401385a1031212b40ee81508567107c062840d06ad0a5e32782b284bf0c8c02241df894e397444641db86ae03160ed8441018a077c20b808d07d2168475c87a11062333462282d283bf076c220841f006a0a5c3d0883107ba169c1c241db818a077c20a83e903b63ae20efc0c5083e0a5c0edc43910820e1412f8378818b03140ed95230789))))) (q (q (q (ReplayFast.packedGroup 6 0x382017c0af0cea19c433186470822105c3728325013600bc26c8007059a035421d80670ab2138c2988567290e15a411780bd066a0df408e86bb022a06aca918c710bfa43a20d5d23312ee436a08ec11d03561ffc019810b1eaa25dc7af41ab8706548c0d582fd100e20e499f810b1e1106ae0858ef6823b11d442c885b023a20cc17e81ab0706548c99f90b2835726bc14d90b080cf17ac0fc858f000e0b3406980d50b62102c30e8769064a19c40d7803100ce06ac101402f8816026c01780af0cea104408d843f066e00c44c5409b815e163c33a840b0822046c20b827b087e0cdc04d842b05a218e430783928137026c4c543378cde19d4338841102360e3c23d898a84f707e4057858f0cde19d4208811b082e1b9426c8007059a307406a80d315e209ec271822e84f7026c2a287472a7d02be2d882ed015e197208dc11b082e1b942d886a5113e058413d80070589046e08d85cd0f220a42170c2e714310b6e21a878f11b1046e0fc82db0bd6046a16dc74b0dca16c45eb82c5000e58b446c422d841e1e34116843483eb142c23481f483c307845e642ab83fe05640e7427b8b12023c0a880c58f220312131cd8709ce325c07c409b8136023a12fc147001106160c2822988223cba0c2cf3d07ae061476195df10761efc12f80092a4608a212fc3d71e5a0614761823198c63cd20c2c23108760612118cf351e5e3ccc79e85fd0ca6165445c883918e2333449d8229864e3be20c2cf391e5e3cf42d380d50166061477c8327063a3cb40048add1e3d06162d882670dca27020b7c6b926f104b630292c281bb1744606815b0029036601480dd025a30ac0b7826318760d6c35783a7030a30f43ba874b14e60cdc59d82311392317457180810d6203fc06c94310b8217945dd87cf101621cc43e94b5098a0bec1e686910de630c412f8601285104b6096827b15c504b626b874b05562f7c5398081030603740c28c3d04c630ec19b8b3b186a04b434183ca81bb061461e826318760cdc59d874b14e627245d0827b15c60aac5ef836703822eec1cd81b30dee036461592f105f60e1c40c889704964d3c61a40d983660e941b280810eea08c43568169286203fc2638e8705b61f3c2f185e50d0a036406e881305c208a4301945a84f731740144185830a31ec014418584c61d2c57182ab17be09ec5d081850e960aac5ef8c3b05064d2461a427b86ce09ea19bc0d5066e2f7c067936a866f1d2c155418584c631745718c3b0e960614a128c3507d61d2c53981bd066d061662e8ae318761d2c5398c3d030a506c9b58c3507d60d9c19bc18f01022e840b38164830b2cec19b8683269204b65718c3b1392272c61a870704962eec44981c10fa62e84408835d025a0bec0c2433798762b8c4e489cb269230d4383824b1776224c0e088d117421abc1ae86d085570bc4539427b84f658b45ef427b876600a2131c92d005109760a3800e845f4d241bd4227831e065e13d806f032d086e19b805a843301e458a421189be02320feca65152105b63ba822f02da092a0fac361186d07861b08c0683af29d41b08a50837f03f435241af8dca139a0cfc5b1044e0582092c67d005d03ee166819f118d00c600389f503f20b1415c82bd059a4c64a3184171c7a026c1db84d906a2177c208840b09da39240fa81d705ae1fbc26f81af006210ec54d84ef0d5624d44db810b01f500c60c182cd01a616bc98c946313ea07e421f85130a8a13fc27481cb00aa06fc0f089b7001e00c408582ab073e049486641e197521aac0858eea837f045407d8ba907722f1c0df823f05e21c9c6db8bea81f703ec4db41d7858a0b34afd81e103ad07d620582eb034e2374ac3838083c34b2c07881f92ab210ec06982190926298a0ebc2cd01a610fc1fb8a628137001c0fc82c5183a0b3426c863b076e17ac0eb87990ee60c644b58351064a026cb00835109b20edc31d896b063227d40fc85eb03ae1dcc3cc82cd183a0b14192809b05720af43398753082e01e434185df03ea07f40df81e083fb1e6412087530ee6136418c80790d060edc1a889f50bbe243c06594b304ba1b4c46a88d7112e20b42b28ac1001e20bc251850a83eb2f1c00781e101960f3c12e84a283c3433c14d8f4a813707e415c82bd0ce617ac03c85b10bbe034404d41bf97520ee45e3823f037d0346068817f03d5026e28982b9016e1a0c31d89f503f21514069843b075a15041318b4301f206c454784e703c2026c1e782f1150e2a14520877b1445078612093d31126224446887db0da60ee43348dc11655075e02280071965046e08d8120837f0f543694177895a05da0daced709623c2a0b0c6e513120a42060c0c1174d045687a9523248902f61088114813b0d440638160813706fc05e874b049e2c9c05b868303f2075c289809d17da06d427284df17ba15145f384790e6a1ccc04d814302961a7435181e111c218b495e840d0436085c95f41e18e26137c5f384790e962f441ca846724fa48fc933841d2911026e04d81e0813b144c05e874b049e2c9c3ea853717622f1c5fb809d2af613945fa41d7887e06fe05e8b270e96295c21e81bf03ae2fb45ee851d0826137c5f3847924f6042c7b841d78b6a10f421c81f90f56384461341bf8b6a10f421c8673037e2fb42728d8709be2b220dfc4e909be564a05ec0d5017a) (ReplayFast.packedGroup 6 0xd4c521409380a217440844067808204a477d40559e8e194c7a7405182de0162007c0411df60c6c0208efb00ce3d3c18e8f51000e3cb40a486cd012601447a3864d0b3a003c0fc80950bd2229c45587a1117a15b47a4867f027e10147a1937b093612e41f683f3089601542198f44812b05242e084051e85024e0a48f470c9a003c7a087512b9215cc45640678026019c7a0875103f6003c7a884b1049210ec0338f410ea23d4400784b11e9e3d1c9728249083620ec3df81fb0a263214762850d0ca6322c05f8cc7012a024c0ea85fb04c60b4c44288990f1204947a442639e9e3d440078f4700ce3d049728835116a07ec3a884b110620924329856f0e3a331c2fd85f91d8a14346458095083621942898c85024a3d2429d874f097e13e443f82b284933d3c7a38f410a8e3d12033c1fb1e9e003c7a3843d1d8a0ddc28684371e8a4b64225806683f707ec2088f4083f73d3c7a38f4b001e010477d8751095a0f8441a88b50eb20c747a840419e8e07ec1248f4100823d3c0098f5104c63d2c18a8835116a1d62131d5ff03f609247a08f471e9e0a6479680131ea210ec7a280411cbe003c02481f30a8e12947a481a72b0d092620881fb853a05220e1c249038614d40fd4259887e1c64223422d886e3cca0bcc4131df61f947cd90cb087a10e486990cf080a10440a4864d0b3a432486387dd02f22ee20a4c22d02922e0c8df414982920a64868422d82921fa486841498252001c8df92130e96196c000840d09ca53fc46c84e3298e046a094c00713c5049660584428137026c1ad8361171d02a627180008147112c4cc40719a4e12942589082807f27ac01f82470cb657ec3c882cd12962d1401885d1286609f400e833d01720da460b403f848e028c0b583d7007e196c4fa80a90b660b0c025800700e257ec6298bbf0172023c2e8812504fa1bc40a4895b087648440d589df026d049631d826525862c0416f821f044a3342051c0d5024901c632d89f500e202a2018c47b006100fe32d803f0822047201fc5130c8e08b402080a3048e06ac01f8a6b05363db47b784ab091900fe01f8247045a196c69c84ab082e04a2123c0130cb5028e123822d0082196c323800f21121cac24680130145091e5f8822d8c8e00fc87a90cb0df222e441c865b13d63c0c0098035062a43da01fc1250cb627d416180710b66001c1168259054a0a34123803f1dd205442a9403f8c8e00fc2568ae5091a1cac8ad42598c8e00248a9803f095a2b92123c5130c8e402c36e803f095a1232116c12501aa001c5df865b0b6627d403882c3242a42248ed83b503ba0a941708f6d02a22c1a092c125059906ae0d5829683fb548c08e41258cb602a600380a9082e0b2420881f9011e03942218125057e0af2095c97d03f902a613585eb076e1e4498c863b1c7a16cc00980070822088422180a9059204ac9ce89250636247a095c443059202d4492812b0dfd02a60038411088e110c2f593190f2e521420b85b3002607e428f89190a8a10c415e891f063602a204fc6f7013d080e798844b1e6507d6072824683c3170c00741b5850a07845c1828f036907868618008836b06d477e41d7abbe233476141bf82c6561c5ff84e6835f1d2c5c541ab8ee20dba0cfd5870222114a0b5c11d02d6104c003841102ef05dc15282a71ed505de79a82a923b1042636c869b021206041c240a981720b2415c942d0dfe0a94054416b823a05ac20890ac82d7047420a8b83124d05869a881be82a70d2c4ba89c528f6325a094d0f71ede0a7c8ee411d823a001c8e381610251054600081510ba6054a0b0d1c7054e105c9214153800225b40a8c2dd070a384c0b54129854a3d5a08ed0db023a436c5c1829b1ead047614c91c682372cc42334115aa82126419540bd806609a2057c7271b8902a67b68f471ede3ba47668c9d1ed1026e5cf835317a901a60eb81f503c1019e2038f42808b231c1bd403d806a04a2017c76909cd006601e8ff48027004c33986e50b62361c2058411023607e400c88e105a210ac0a940198b621b940098d870ce61d2c0fc840b0822046c20b892501520b0c06984d9033e172c9d6858d087e51ec11682db074204d41868c3f12b205dc1f540138816104408d874b0dca16c4009819f0522172c42b93ad0b1a173421f8447016a00bc069801905b610d41d081c70cc1006621f81f9298e10ac06082d101e6183c3828018805f0584009c5eb0e9607e4057858f082e104433a802f02a201143c586710cde023c02c847b1c7a0884205811b0dca16c434185df00260c9c16184470886144c05a8435048e1a4413581b901f2098c140818300aa019c0c289ef126a2ea455c84fd2365019e0338bab0a1a0ee4478835b17260962009c0af0bd61d2c0fc858f082e104433a802f02a201143c586710cde023c02c847b1c7a0884205811b0dca004c04d806712962d2c03484e71ae201f204dc185053642e2009d523015e17ac3a581f90b1e105c2088675005e0544022878b0ce219bc047805908f638f4205811b0dca16c404d8335050258a4009805504c6060c034894b022a02f40334115830a43044f784fc813719d420584110236105c3a586e50b62026c0c290c1006a169c187409b8cde07e4033809b017b042c08382b71d7e01a406982628137375415b806901a604aa033ca931c26)) (q (ReplayFast.packedGroup 6 0xad4135892d031a162434d88fd019a0b8c112889b02fe10740568041051e259488840cd831a1d7c27284110052110c22389252ab214e4340841d2b8e0782039c0a504da033413582c9022a01cc1048afb060101ce052826d04d60634066811505921aa42f6892d0d360d3405c841104ca13941838e4309ba00a40828b4103c20344039411585ba1644112817e819b003416440a5814a033409982cd09ca305a066c2c5019a0cca082c44f005101c6038811c814b004c1954091803a0d0a041c083022e0bcc15f408385e20bd45f4407d824a0b9c54f406f807e2c12029c92d160901168438083001100b632d80158822105c04785eb09be01140298281003609f471e89c7129a00b400a84d7081617bc00f879105be1354037840f13b210fc0f5892480df09f44a6825503b60c7ca20810480a7104420b808f09ae102c2f785eb003e4bc45978d71285a19fc1db86350cba1e6421883bf081e10fc07b8255029901162088417011e135c009840b09be17bc2f584dd003e056c02292f1165e35c41db867f077e249416180d31de9011601f827d1c7a01f200fc65b0442004c00f85ef057a102c13f401f8c72007c4f583b1008a001c029814f083d011602c865a8063004c471801909c60674208840b0bde17ac20b80590f2257ec018800706d202e416682c501aa014c13e80ab0232276c21695a08033004c208840b0bde17ac20b86ed00b200fc3238045000e16bc00c806f09ce132c05c942d2b4a17dc31a83b701d600c41628799188254ec3f78c3f07ba548c638883121ce43b4aed90aa80df0114009805909ae126405c4069800e18d431d82ed07420c2c166953f0589011600385ef00b2004c06780b9008a18d417682c5061618eca9f40458dda01142058ae70701016600785f30bde102c048805906420b3418b837b00260354024958707020e845734059882e104404780a500b21e4403440598822003c0528417011e102c2f585f302b2135c08a806f00b2111a0acc5f31359029620b8411011e17ac00780a50f2e044447340a58822003c0528417011e102c2f585f302220456208833905010296007840b0be6012405280b38eaa06fa052c4170822023c2f5931904fa50cc0bd94110e8a0af2048cbbf08220244223809111a6102c2f9800f01aa01243c881be812313642f785eb001e2edc06a804908764d240cf4069809217440f681e701ba076c05281e303bd016606e81e8801f069c271800f082e104404785d102ba004c0ac815f0b3207fc02c81ff034206640ae8443088e028428182aa80b307344de8c92801f069c11081a70342105c208808f0ba205742f7823d0eae1d543b984df09c63a6426c80c9001a012405b84e5002600fc0ac8433001e078cadb86230362045402c806917560a2c048890c80b302cc08582a507a9003e20b8411034e023c0ae822109c63a6426c85d1002600fc13e8059133a02ac00780b30796042c152c3f71885003e14582a5001d0a2e5e3847f07ed08f698c827d0de21d141ae41d584e64e72019c23d03a900661c18033003107e614583ed19bd01463a58050805f07e4017445783f220aa198c74b0661067e0fc819e85c31d2c17040698e9601a208dc74b023508663a58218813b07e404e407d8e9601f2090c1f902410af60fc82bc84ff07e413f40ad83f202b2127c74b049d0bfe3a582fe85771d2c15d418783f2061a060c1f9018111560fc89b8826f1d2c09b445383f2162a226c74b0f5d11063a5848a839307e40e440f983f203e2145c74b051510ce0fc89b082771d2c09d442f8e9619aa216c1f90a2110963a5846681ef1d2c07b43a38e960e8a211c1f916c510860fc8b5c883f07e44a840438e96010a20ec74b162910563a58abe881f07e43d3411383f2044a070c74b01c1100e3a588c8818f07e406340a783f2029a1ffc1f913090ff63a58a9287ef1d2c5d443ef8e96142a074c74b01d10fb63a58b7c87d71d2c1ff43e98e962e221f3c74b07d50f863a58a88840f07e410343df83f21bba1eac74b1269017e3a5805e879f07e43e043cd83f217c2061c74b018500963a5802487971d2c62840218e9600821dcc74b17810ede0fc84d0839707e40e543b583f21a3a1d6c1f90d150e9e0fc8630874b07e431643a183f218aa1cfc74b18450e560fc858282e707e40b942558e9609521c9c74b140d0e3e3a58a0e870b1d2c516402b83f200aa1bec74b14910dde3a58a4686df1d2c500435d83f215721a9c74b14290cde3a58a2a866b1d2c51e43158e9628ba187c74b146d0c363a58a4e85fb1d2c50942db8e9629da169c74b14a10afe3a58a7a85671d2c54142a38e96296214fc74b14690a5e3a589fc85231d2c51d428d8e962832142c74b13fd09ee3a58a1084d31d2c51f42638e962862124c74b144907ee3a589fa83ab1d2c511416f8e96290a09fc74b151504a63a58a38824b1d2c50141178e96294a084c74b14b503163a58a5c817f1d2c50540958e962952049c04105520522033c2a302f1015e2d985f480ab16142c693ad137501465078147144900be2da8d87192e00ba020c0411df6001c033800f00823bec79680510bd617cc02a835700cd01565df879113ea16cc02b8059018a0b0c0dc850d01c101460208efb001e01540338f2d0b6625941e1892d00a2024c05c800d022e14341648a590372) (q (ReplayFast.packedGroup 6 0x169c0eb8835116a00ec79f8837117a049a01dc01300b5002e1eb803b0016010201dc3d70075002e0048f2f1d86002c475883b0f7e08c201dcf2f001200ec02d801301d900ee0048f2f007603b679f84b125ca20dc41a88bd116a049c020403b81ce3cbc49d800900763ce402084ad01d61cac246403b802610ec79985fd1e763cbc01d800d156a0ebc79a403b802610ec79985fd1e763cbc2d38009188a20d445a952680173b0c797803b0b4e12c425384ad1e7e3cdc79c80130ce63cec1ee883110761e8441e87bf01da12e42648f310b820fcc005885f008103b624a954309d2312479940979e5e3b0c78c85a7012e2e743fe883903ad025e04b8f3f00263cec7618f191e5e03b432783c481db3c647618f2f0bfe00ec1778c70812f3c6404b800901da039a04bcec31e32025c2ff8f2f09624b945748c8b10624aec1778b9c81db0c6c78f82b1008103ae323864f1e76014c1e140e393de213a04cc413086e3ccc1aa80991a7a3cc445888b9107a1ef46dd885f0892002418d827900ee176c9cd92f1050103463ba86ad04e2009c3ec872d10e61924467408981120252066c77f07b5027e1cd809e813b15fc04e401b80360f1a061c053069d02ee00387ee816308d410240ad82ba040a054c2f901d5008e01180ba814f1604130400589420012052c0530899009e3ba8026813b163c13f409185d605740ff80b10262072c0e481ce8067030c1208033049d022623c811680fb062455b4073814e1512036c2d308da2f72034c1792189017e20694c6801f017c32d805f001e01a40298b0507c24d241f882e905ce016c159838f04de0d9c0b78ceb0552059a02fc06d160a4d24029858d07c2017c007801300d2001c1b38c5d058a30741608c8d07d20ba417382b304920e3c0b6816e80db00c4007405f8712003e03482e700d20b940398b05001e1364062400f80e62c14029806d001e27ac06380151359003e389806905ca01cc02981090eea01f400782bb0806093c03685df09be017c1e586ad29b1003e0398b0500d20b94029810900da177c05484db049a017c3108269001e582203ec06905ca01cc170805300da04941fe8b0500b200240a383ca80e701a4174806d0bbe014c9a48bbf26d653fc03e82b307c210541c78365189e0362036c05300e601b41f08bbf021101b6044877500d20ba40369349177e4daca7f82b304921054000838f0496024c449839b05aa0df40e0816e811301b403ecbbf2c5a0fa2039c3b300db196c582406980e6196c039806900da105c1ab406d80e617bc029806d052201a45df831506c24de437884d905da0cd400984010a261e44afd865d2ac21e5c1c2848f061d01a6039865b00e601a41b4801880d301b402980730bd617bc034831500260594471833506a20a4419b837b0d5e138c49582ba80d3001c16280131ad201a2036c07300da016c03e8bbf1ad2004c00382c50bd617bc034c0fb118e2acc034407d81120bc4039801f16be11a401f406d80e601b4085803e80db0bc4039809126f235a42a9806d09b204dc020807d160e027479e81850e4e3cfa03ec0910aa60104178807326f235a403684d9026e1bc41cd8b570606076415e406d8112014c039809126f235a4188877f05e20d4426c8013000e0cf409b80b906d2050c724807d160e020403640918cb601ca044c0730cb60bc404493490122177c1788089269201cc029831109b204dc3ba80ff09ae0e8a048c4e3153d0226039805305763a6426c947528e62efc0008aa3170a2c24109804107362d646b48b7f0c2a0af410d4073960a4d240398b39061d01ce582934900a60f841f8807305ea2a94040808908822d54234848116de065c13c4089960a02441f8800100e60bd4552808100822c141b381c126d62d6c1cd891080e70fc402983e1160a04a414b8089066e399402983e102520fc414b8089066e2c140398091837a0fa2044c5e709020a3c375407386a60fc414b823b00a60f841b281290bce1dfc582824b0a4a224c447842f05aa204c3a486ad066e0a7c1b381c125e20e1417d81b307360e1a029c18d00a601cc376808900b60dac9538a9481131044496840500e6063427284e10712001c5c1825501120bac11582c505ae016a044d4c7215a037c19883e680e701cc05686db0dc603f4087863f079d01ce052875f015a01cc15a8079038a0c740448b0080e701cc05680cd0d4219c43af875d0e22058415c92c301da03c44a681810f3a0c74044c0d3058d01ce03980ad019a0224496875f09ca0634387870b079e176c04892c3042e038c06883ad2a15038e480890681230b5c15b80cd015a01cc3858089079e176c13a82770e1e24b4272818d01220c9c27080d10a725802068c1af0042000408240918002034419482eb08aa02440b140d1925a1d7c3a9822309c20b3406a82548113502c15c82b5015a19c406687110d4202242158464819b01cc07140ad89ca01cc39780a5015a09b413580cd01a2518c08c410583f205dc08283eb06be4b6a08cc073015a09b439780a504d603340688793125a0634953800111da06bc049810505e60bc41cc837c820b531c212817681a31cbc0f8894305720f7a066c33b0046188a056c0731795029602d8073814a01cc15b82c3015a0b640dc92a708220742056c07305720f34a5b80a504da01cc15c83b50586) (ReplayFast.packedGroup 6 0x2e00a80c9004a16dc161804b001a02dc029800f06460c74a05811517ae1adc018962d16024b0c01a801d01ae087c10b82250282002c01d83a700724bc40a985372b2500ee2db84130422564c56c850f030d002e00a80c306461dcc3aa87350f1a182401c83a700f6002c6f185570011002e00a81dd0296002c5d5811b021a0382005c00b035a479c03191548073005446d825f0041009600a8053001e00e406a802505860034136800717ae2c6c0188021018600d40a380448073005406a80250586012c00684e5001e09b40038c5d017204545eb80310072566c3218209069a0c1c20e9389012500e605c826516024b0c0b8821700ca01c201ac015006a2ca41788248806b0bd41798262804b035400a800d0586009401a800f0072218c05282cf009600ec20e922722be194c01e807d23fe10ec428920e807b104c20880928077003c33d803b0b720d340e287648077003c01d81c5160100ee00a8053001e1d7caec94c313d2072413c807700d6106201cc01501860b0c007940b00a6046c21281f905e20bcc06a8249206a148c0d78dc12b364dcc1cb837c806b003c0038b1a804b005416180d9001e0094a05934907cd00c600a80d9001e2c6c012402d8192035402481a72b0e0c940068019001e014c01882c508320ae41f188f501f200b49a484e68063014c007840501aa01240d39587062e0c94006801928aa0b14098812f057200c42ed83fb29e208bc273403180a6003c2dd835d123e19e4016934907820d9c27380732a6a063c1ac8259040d00b600a80a50af5007ea7f8038803300542088019001a013c2238443003e16cc003840b001e014c02b95d9275a2f5c08083630b9a07d44b081be803f102ca63800e80330b3420584110026006400f802d0062047478190f721d2432c2fe80ae806316bc3298031006a3bfc0518f00806b194c085803d119a206c2fe88350fba021487740318ca616bc77e90d700d2436408592c9089601fa016c4110026102c01f952300620a6c32980411ea63d5497c85fd089622c409c85a8803f104400c803b082210fc0f982eb002616bc20590f521c63c2487390ed0216233402e844b10664b5442d8183051e11c4ac78ef5022242ac2ac83812c450066208801308761cfc01a80190076441c8718f0921fe434c255810b0e520b6a00cc01308761cfc208801f0032548c196802c80330054329843b0822004c2b7813f117222dc0858839117a0104666802d0062120c00c8f58803f0054329873f0b5e011c45c8839003e3bf4034810b027d011e2b7804718d21be486a4047a19e1c9c88040358822004c08e81ab007e43d478190f721e200d41e88dc4807f10440fe403baa460a6c7af403185363d82016c29b1eb5007e4668c0307b1006609a8c17034e02ac19540158cb600c4208801900b2105c3028013008e00b422185eb0bde007c0079319281a24949ce891f002a0c1c01d4015805a007c00c8059082e1814007940d124a4c643c58013008e138c00a803f1682025a023ce99003100ee00c84e30be600fc00f8bab01c211a404d4019803217cc023803a802b0ec400a802d019d005632d89eb011e026400a80dd2b4626b2056ceeb053615d2034c06921ca1c9c8714099803e17cc752402d8cb6105c32d80310059025e1f782f107a901ce21d807280cf01040338148805b0634016403b802a139a016c2470076011c016403b801e18ec01d82c3001a04b2023d487001d00ee32d8059066500b601684e6800b0c94009832717b600140004039932602cc1de400589ca00e401d807b0346001462e811a80770c94009832717b500e61938013034e069420c828709be4e6a005c0050016473414e90b88017001400191cf023a194c00591510002014c007840d281647141e48039239a196c2e084e3073e0f9c2ce82cf0bfe549c458825b25761a1c15791d1063a46cc1bf9178807316cc0a8400b823a0b0c0058fb3020e011c8d98443016a0004007808702e602b4a7f94b7056a08741fb400b8586011c035808d2bf2003c22180e5081a0b5c21181f6800b104c001cf3500723ce479e80410e56002c79980971e7e169400180990076002478c84af0f2a1dbc6258f1f09d2569479b4003812e3cfc79e800b1e6617f401c8f3900821cac77c8379256a0024002952f11623cdc001883d08522b4a01dc09701320024161803a8133002c01c800d0889025e79e800b1e6600e479c8041088a025c00483791df202641618f1881333cf401c8f390082002c799809700120de477c80131e761674395818b063a3c7a04bc03900161114009800d17b5002e02080391e72002c7978f3d08723b0c04b8f3b0c9a038a04bc00b045100ee79f8f3d00723ce476189ef0a3100e6020800b1e5e00ec21b8f3300263cec21e8ec31e7a026401c8ef88077002c797843d00763be4761800b1e5e3cf401c822c8077002c797803b1e7e003421b80411e663b0c0058f2f1e7a169404c87271e7635b42038202807700ec004800b1e5e3cf479f85a51d8600dc21b8f3313de194c4f9403b801610f4797400b9e7a00ec04b800a807700ec0204097801a0f5c073403b87ae039c2d381d7106a22d4005803b01d64be41938f3e8077002c02785a707ae075c41a88b5012e00ec79f92b50bfa3ccc05a80ed177a12ac09a8f390056125c0be892481db)))) (q (q (ReplayFast.packedGroup 6 0x215422d802a80ab134c44786d7017e00cc6bb83a4806f036402b8349088601c420d8d07008900c601380190096027406a803106a206440474031804e012406c8059047e313401992ff1126234406a8e010116013c01c83f5011a033c59740198062027c23681090bce009c04e8019027600dc0368c4f018a01c404a851511e615843a486ad0d5e223c626811704d221f413183f51ae211dc29940198062027c23681090bce1e0c00c82690d5e029c16980550712098a053c46d0f060044063826305a6015620484d28033027c2368027013a0da400c4031813e11b4013809d06a20ff4070801985a605d470980650032030402a80f501e6016c008899e803315f4136801117b6030c00c8030813f009c051406587c6030410b80ef01e610cc0324031802200c4056402789c61384013802309ae0282013c4e30192009c26b88c1013e01f417a8117012a029c01b4027813e0bd426b84e309c203243bb830d022e042401b83fd0c4e1ab43468169004e2bdc04a81c304c5032601183b8817f11e4439887d2b7e341c1f2841b08b9029e34680d081430164019804b01ae03643468059011e00ec019803901022e1a04fc2f505a50266a63806e810f011406c80390fe6011a034d6150105010e3568250806f010c01b9349051900de01b80bf0726027c17e806901321054050836f28be070414b8285075218a4496808704f5028604f82fd006e02fc37a809903f610541cd95ad0141027e04c81fb00d2008c129828d04f6134c44988d100ea06f41424037806e003a038c537296601c201bc03705fa1c0c29b934b008704941798068806f00dc146809903f614c446984e1024a010c1fe82008087209c45f8037051a138413d809903f62bf41b7809f072500de2ac80372846010a01bc021013207ec64a8891117e1f6c44788130a4a1054167945f06de0554635931f1d6233545ce87fd014e00dc09187ca814f02640fd809f014324b413d4099871a0082046c53908b1022e356945c810f1abc11940758d5e0d6c2f3895680e310ac64487370a6e38440e384592aa1019e008800280bf03241e9404d91fe0aaa012c0250591008ea1782170a7a08e4107878d10c61a8c39e845304ae096200ac053265e003a008cb830826105c00081a509c6008c00884430016249c0418015054200c6055832e802b000401184e3082e2e0c20980110886002c493808301aa023406484572a6e06a427281a500b609cc9c48015006253fc06e40319a8e0a7462f401589ca138c038808309be02ac09e9593028a060467384b30d4e027406e877b012d0046011800109c606a4043819b0116139426f81a50306105c02d8b830826028422b811f0022029c0268015088e002c271808300b600c40a280f705890056aa18273002a4e2464b83ff1335013602d8927001616dc22381d50591004600880d90106378c08e895d1be90046026801112260a9c213404d96820a9c4f440238002066c045841700b62e0c206805f044e0eac57583050841004627d9543092e163c37d400587ae05ac0058023058a03542088439009a104c1f184050022020c5ed806700ea23d463d800501c6037a033c02301aa01341f18439058a1014008808d082202740338397016a0bc4179806280cf104c03340238822035401184e3047210f446980e7064a02d404c80350052097401040e788262f6a011c439087a10145d2841101aa234c11c8023016a026401a80af014a149c910402381b2008c32a81e502921ca4395929a81cb150c0718082803f4dac00f40cb882e0062011c02301b102a654684ad13a501d601680e50016035403a80a908764d2406c800f08c2037c8568b1906da038a054c0d911a610fc4e980cb085602a485640e58016035403a843d0872101446980d9215a274c065886701530234293809680eb55fc14d8d9c80c3002c16440158e6a1ccc21d80150d3a1a8c21b869f00c210640e9811302424e74305820b059602a4485800700e9018634e86a30876195c39a87330a7a10ec00a84370a6e1a7c03081d301ca139c0f7815681cb161c26f808b010e06a40d2819b014210d401594c7061254ec16440158d3e064c0614005802a001202ac01500a9014600a805081c7005419840dd802a046a06cc01501b1035e00a82368187005449940b5802a0bfa059c0150785029600a80a4815f00540d740a3802a07e204ec0150849026e00a8bd6808700540214099802a107204bc01501d1023e00a87f0811b00541f54085802a215a041c01507cd00a600a802880ff005453c407d802a030a010c015004101ee00a95d880ef0054a154073802a155a038c015073d01ae00a93ac80d300541c74063802a0df202ec0150565016600a82a280af0054594404f802a2e5a025c01517f1012600a8bf2808f00545d94045802a2fba020c01502dd00fe00a89a0807b00544d1403b802a2b2a01cc01517d100ce00a8bfa80470dc416d401180220274a638b9b004500c67fe829d0739009600582c4801b0e541a3400b81aa005401c8053001600942db86830586012c006800f064604545eb80312c5a052406180350126023410894f7006607e415380830a46033201cc0150016032401285b70586012c006831d001e014c191811517ae2624352866f012629c49c4400b804a0b0c005831d002a003c1918b1b0431) (ReplayFast.packedGroup 5 0x99ca918023002e2a9c08e802b0e4e025c072873e805b0cf402d402b80223d7c144912a8047004435f400380220a6c14c8002803f517c007401b91ee003a006c0cb001a006c0d381a517b5006e00680cb00022f6c000800d005a0b32006c00d000e004400788ff03fe0c6c03c94ff00320bc4029826d02ba0c9c0308091056e0ae400d804d01c2000c00f806b04ee00ac1ae80a50e7e19e427f891e803f003c47f801500b50036011801f0636001c00882eb02860184029800f056e23dc00688db00620a3c001401f8046001c175814304de018400781b9254e007c018c13b003201f4010892905e20bcc02040238046003a015c2a923d9008e01884e300721014a63934909c6008c015853f0386091201cc023088e14fc9a4802b803200ac014403780621384208840b298e258c04d85b3058d00ce0088bda80634d24271802901aa008c00c802b806a01f405795570041009e0138019011e0bdc1fe4027802200c200cc053004e028c01580190f0600cc11d8f9d1126223c468881300fa179c1b282f50506316c1748db70daa0b4c134868d062a045c3a480c5189a00940dd8263055a0ddc058838b016e0bec06792f0806701f4010803705a600cc2908523018a31341314033805600cc2f38783003239a4449888f10ee234443e807504d200e426f81170d5a1b3c34183f9014900e6015830d0c4e0b4c2f380950072137c08b40398dfa586c021837706a20654062403385a6006404c803300de0f9408b9423012a022428a84c0806f0bd4015403387ea0262018c351018d00ae013804b00ee012402c801901b200c401580330a42137c03f803b0102532c033820d000e1f94086402b8056313402b40318056015c626804b00721ab4015805701b2009c0248059047e00cc0508d8b02ba090c1a8807300225822015c0d9004e012c03b803d007e012400c802b09be00e40188073006e00cc70786d7008e1d8c02240378032009c024804b00ee036401584df006201cc1a880390d5a148c02c823f032a021c15393b50d060fe2018c0390d5a0364015852300b2304444988d1101a08fc066808b0d0600cc39f8031052653bc02782950a6e021a018c0591822224c468808b006621dc0338369009e036c29b80448057016403f94a90075006600c803100ae009c02580770092016404e802b006e00ec040947d01b100de06c80270092134c44988d1006e011402a804f036e089c13c405589be384c02a8038806f009c0248059047e0e44038803304f2313a015c0190062015c0138049009602741a8808f00e6137c0ba8e130072019406c805f09a6223c43e803701a60154022842b0722)) (q (ReplayFast.packedGroup 4 0xc1bd80bb25ea00745a282d1006e020a001c003005100060068011002e00840028c5d0002009402d8031179500863fd805a802f00040028c5d17960ef43aa83bb042a016c496962d269e005c18e834b254e00ba00bc001000a31745e583bd0eaa0eec10a805b004a24b49a780b9003e00c49538d7f2ba50006002836706e6001c166800100850016029800500320d8403e4005800a005c0198067003201f4010805b05e60aa414780810f021ba40208031004900160068007002e00b418c80cf004a0014000837b0052016c04980df067e0d0401e80a903d600fa016c017017200b41bd40178022011c06384e3008e0064022800b006a0bc401480391c96017400b9566808f001c022c04509ea019a022c369059a0044021c005163100fe05a8016800702e40558002801f01a40074037806e003a01ec345001d00ee1b1800e8073380c00740318372003a015c89b001d000e0018574803b000c0da8c0e8007003413382cd0006004405c8013000a00aa00bc019006a0bc4179839700c5000e00180052bfd000e00782672b6e005c01880030dda021400883170632099c2d780bd0fea20e46bf8313015a00746ab8e71187d005e018800f0006102ca63803706320c5c1b4833d002d00c600882670057548c5464023801a004c19940178022) (q (ReplayFast.packedGroup 2 0x25941af836106062af2004c01900a602cc00489ef002a0bcc01580510051001e001800100a60014059807b0075001600180230001000e5c1800306ea000c000801306a210441b98007269200340028b45003a003c2734005802602e4035801f08a1000e0008417001a014c00084110026001c1a8840b004a) (ReplayFast.packedGroup 1 0x2004c00680010006014c00283330166006a002c0110002004c0068007000a0064000800300a602cc136800b0172002446d80270256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34630 : (runProg 6 (evenMask 217) (s34630,get4 s34630 0) p34630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,Z7052,(R u1 Z3 1)⟩,⟨(R u15 Z727 15),Z4739,(R Z7697 u94 94),(R u15 Z727 15)⟩,⟨Z1809,(R Z5818 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2712 49),(R Z6496 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u20 Z158 20),Z3737,Z7151,(R u20 Z158 20)⟩,⟨(R Z967 u84 84),Z4897,(R Z7827 u104 104),(R Z967 u84 84)⟩,⟨Z2096,Z5982,Z2096,Z2096⟩,⟨Z2961,(R Z6642 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z364,Z3976,Z7289,Z364⟩,⟨(R Z1260 u26 26),Z5055,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6756,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z562,Z4472,(R Z7582 u94 94),Z562⟩,⟨Z1453,Z5502,Z1453,Z1453⟩,⟨(R u113 Z2527 113),Z6244,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z6884,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3602,Z7078,(R u65 Z27 65)⟩,⟨(R u79 Z749 79),Z4763,(R Z7729 u94 94),(R u79 Z749 79)⟩,⟨Z1891,Z5834,Z1891,Z1891⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6541 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3769,Z7178,(R u1 Z212 1)⟩,⟨(R u20 Z985 20),(R Z4959 u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2142,(R Z6004 u104 104),Z2142,Z2142⟩,⟨(R u90 Z3006 90),Z6672,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4064,(R (R Z7351 u94 94) u118 118),(R u1 Z408 1)⟩,⟨(R u90 Z1328 90),Z5140,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2360,(R Z6144 u104 104),Z2360,Z2360⟩,⟨Z3191,(R Z6807 u94 94),Z3191,Z3191⟩⟩,⟨⟨(R u108 Z604 108),Z4541,(R Z7617 u104 104),(R u108 Z604 108)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5635 u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6292,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z6922,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z7108,(R u1 Z45 1)⟩,⟨(R u15 Z768 15),Z4832,(R Z7750 u104 104),(R u15 Z768 15)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5853,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2849 127),Z6571,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3830,(R Z7236 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1075,Z5004,Z1075,Z1075⟩,⟨(R Z2210 u44 44),Z6034,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3062 127),Z6718,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4132,Z7394,Z455⟩,⟨Z1376,Z5178,Z1376,Z1376⟩,⟨Z2390,Z6184,Z2390,Z2390⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6829 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4656 u106 106),(R (R Z7641 u94 94) u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5694,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2597 49),Z6348,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R Z6988 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,(R Z7127 u94 94),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4877,(R Z7781 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2027 u104 104),Z5942,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6603 u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,Z7254,(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),(R Z5038 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6080,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3108,(R Z6737 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u90 Z502 90),Z4348,Z7445,(R u90 Z502 90)⟩,⟨(R u20 Z1412 20),(R Z5457 u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2477 u44 44),(R Z6208 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),Z6847,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z693,Z4694,(R Z7676 u118 118),Z693⟩,⟨(R Z1737 u38 38),(R Z5736 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2652,Z6456,Z2652,Z2652⟩,⟨Z3458,(R Z7021 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3561,Z7058,(R u1 Z7 1)⟩,⟨(R u15 Z733 15),Z4745,(R (R Z7705 u94 94) u104 104),(R u15 Z733 15)⟩,⟨(R u100 Z1848 100),(R Z5822 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2724,(R (R Z6508 u94 94) u104 104),Z2724,Z2724⟩⟩,⟨⟨(R u100 Z180 100),Z3745,(R (R Z7156 u104 104) u118 118),(R u100 Z180 100)⟩,⟨(R u20 Z973 20),Z4901,(R Z7831 u104 104),(R u20 Z973 20)⟩,⟨Z2108,(R Z5988 u94 94),Z2108,Z2108⟩,⟨Z2971,(R (R Z6647 u104 104) u118 118),Z2971,Z2971⟩⟩,⟨⟨Z371,Z4004,Z7295,Z371⟩,⟨(R u90 Z1267 90),Z5098,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2342,(R Z6125 u94 94),Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z6762 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4496,(R Z7587 u94 94),Z579⟩,⟨Z1471,Z5507,Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R Z6252 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z6891,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7095,(R u65 Z32 65)⟩,⟨(R u79 Z754 79),Z4767,(R Z7734 u104 104),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R Z5839 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),Z6555,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,Z7185,(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z989 20) 24),Z4980,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z2146,Z6016,Z2146,Z2146⟩,⟨(R u63 Z3019 63),(R Z6696 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4092,Z7359,(R u1 Z423 1)⟩,⟨(R (R u90 Z1335 90) u94 94),Z5145,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R Z2369 u38 38),Z6156,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3196,(R Z6816 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u108 Z609 108),Z4552,(R Z7628 u118 118),(R u108 Z609 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5644,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6312,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z6963,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,Z7114,(R u65 Z66 65)⟩,⟨(R u79 Z788 79),Z4846,Z7755,(R u79 Z788 79)⟩,⟨Z1977,Z5857,Z1977,Z1977⟩,⟨Z2860,Z6579,Z2860,Z2860⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3848,(R Z7240 u94 94),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),Z5008,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2217 108),Z6040,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3073,Z6722,Z3073,Z3073⟩⟩,⟨⟨Z474,Z4160,(R Z7416 u104 104),Z474⟩,⟨Z1389,Z5187,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6192 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6833 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4661 u106 106),Z7646,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5706,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6412,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z6995,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,Z7131,(R u65 Z116 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4881,(R Z7800 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨Z2039,Z5955,Z2039,Z2039⟩,⟨(R u49 Z2929 49),Z6615,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R Z7265 u104 104),(R u79 Z334 79)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z5042,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2295,Z6091,Z2295,Z2295⟩,⟨(R u108 Z3114 108),(R Z6741 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4364,Z7452,(R u15 Z519 15)⟩,⟨(R u90 Z1423 90),Z5462,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 Z2493 108),Z6219,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3259 127),(R Z6863 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z704,Z4708,Z7684,Z704⟩,⟨Z1783,Z5740,Z1783,Z1783⟩,⟨(R Z2668 u36 36),(R Z6468 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3465,Z7033,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7066 u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z741 15),Z4749,(R (R Z7714 u94 94) u104 104),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5826,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2744 113),(R Z6522 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3759,Z7162,Z194⟩,⟨(R u24 (R u20 Z977 20) 24),Z4910,Z7841,(R u24 (R u20 Z977 20) 24)⟩,⟨Z2125,Z5994,Z2125,Z2125⟩,⟨Z2982,Z6659,Z2982,Z2982⟩⟩,⟨⟨Z390,Z4028,(R Z7332 u94 94),Z390⟩,⟨Z1280,(R Z5120 u106 106),Z1280,Z1280⟩,⟨Z2347,Z6130,Z2347,Z2347⟩,⟨Z3175,Z6769,Z3175,Z3175⟩⟩,⟨⟨(R Z589 u44 44),Z4512,(R Z7595 u118 118),(R Z589 u44 44)⟩,⟨(R Z1495 u94 94),(R Z5601 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2535 113),Z6264,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),Z6895,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7099,(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4805,Z7740,(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),(R Z5844 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),Z6559,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,Z7217,(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),Z4988,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2156,(R Z6022 u118 118),Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R Z6704 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4096 u106 106),Z7374,(R u65 Z437 65)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5167,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u102 Z2376 102),(R Z6161 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3201,Z6820,Z3201,Z3201⟩⟩,⟨⟨Z618,Z4632,(R Z7632 u118 118),Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5659,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6324 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z6970,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R Z7118 u94 94),(R u65 Z71 65)⟩,⟨(R u79 Z793 79),(R Z4852 u106 106),Z7763,(R u79 Z793 79)⟩,⟨Z2001,Z5864,Z2001,Z2001⟩,⟨Z2873,Z6590,Z2873,Z2873⟩⟩,⟨⟨(R u86 Z290 86),Z3860,(R Z7245 u94 94),(R u86 Z290 86)⟩,⟨(R u24 Z1130 24),(R Z5029 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2224 108),Z6062,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),Z6728,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z482 u26 26),Z4176,Z7424,(R Z482 u26 26)⟩,⟨Z1394,Z5192,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6198,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6838 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,(R Z4672 u106 106),Z7651,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5728,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6428,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,Z7000,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,Z7136,(R u65 Z127 65)⟩,⟨(R u20 Z922 20),(R Z4885 u106 106),Z7812,(R u20 Z922 20)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5960,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R Z6622 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,(R Z7274 u104 104),(R u79 Z343 79)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5047,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2312,(R Z6096 u118 118),Z2312,Z2312⟩,⟨Z3124,(R Z6746 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),Z4440,Z7485,(R u79 Z539 79)⟩,⟨Z1430,(R Z5489 u106 106),Z1430,Z1430⟩,⟨(R u49 Z2514 49),(R Z6226 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z6870,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,Z4718,(R Z7688 u94 94),Z712⟩,⟨(R Z1788 u36 36),Z5746,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2687 100),Z6482,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3491,Z7041,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7071 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z745 79),Z4757,(R Z7720 u94 94),(R u79 Z745 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5830,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2775 u22 22),Z6535,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3763,Z7171,(R u1 Z201 1)⟩,⟨(R u24 (R u20 Z981 20) 24),Z4918,(R Z7851 u118 118),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z2133 u106 106),Z5999,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2990 u26 26),(R Z6667 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4040,(R Z7341 u118 118),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1318 90),Z5134,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2352,Z6136,Z2352,Z2352⟩,⟨Z3185,Z6781,Z3185,Z3185⟩⟩,⟨⟨(R u108 Z595 108),(R Z4528 u106 106),Z7609,(R u108 Z595 108)⟩,⟨Z1504,Z5606,Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z6284,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),Z6901,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7104,(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z4810,Z7745,(R u15 Z764 15)⟩,⟨(R u102 Z1957 102),(R Z5849 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2840 127),(R Z6564 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3816,Z7228,(R Z268 u22 22)⟩,⟨(R u86 Z1053 86),(R Z4995 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2189,Z6028,Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z6711 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4108,(R Z7382 u104 104),(R u65 Z447 65)⟩,⟨Z1364,(R Z5174 u106 106),Z1364,Z1364⟩,⟨(R u102 Z2383 102),Z6170,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6825,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z633 15),Z4644,(R (R Z7636 u94 94) u104 104),(R u15 Z633 15)⟩,⟨Z1651,Z5684,Z1651,Z1651⟩,⟨(R u113 Z2577 113),Z6340,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3375,(R Z6982 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,(R Z7122 u94 94),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4856,Z7767,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,Z5870,Z2019,Z2019⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6595 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,Z7249,(R u15 Z305 15)⟩,⟨Z1168,Z5033,Z1168,Z1168⟩,⟨(R u108 Z2274 108),Z6068,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3099,Z6732,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z488 90),Z4320,(R Z7434 u94 94),(R u90 Z488 90)⟩,⟨(R u20 Z1402 20),Z5450,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2454,Z6203,Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z6842,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,Z4681,(R Z7670 u104 104),Z688⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5732 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z6448,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,Z7013,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3722,Z7144,Z139⟩,⟨Z963,Z4890,(R Z7817 u118 118),Z963⟩,⟨Z2084,Z5966,Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R Z6631 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R Z3946 u106 106),Z7279,Z353⟩,⟨(R u24 (R Z1206 u22 22) 24),Z5051,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2319,Z6103,Z2319,Z2319⟩,⟨(R u63 Z3136 63),Z6752,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4456,Z7568,(R u79 Z551 79)⟩,⟨Z1439,(R Z5493 u106 106),Z1439,Z1439⟩,⟨(R u49 Z2520 49),Z6231,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3267 63),Z6880,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4732,(R Z7693 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1798 100),Z5750,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2701 49),(R Z6488 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R Z7046 u104 104),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,Z7055,(R u1 Z4 1)⟩,⟨(R u15 Z730 15),Z4740,(R (R Z7698 u94 94) u104 104),(R u15 Z730 15)⟩,⟨Z1817,(R Z5819 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2713 49),(R Z6499 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3739,(R Z7152 u104 104),(R Z163 u36 36)⟩,⟨Z969,Z4898,(R (R Z7828 u104 104) u118 118),Z969⟩,⟨Z2104,Z5984,Z2104,Z2104⟩,⟨Z2965,(R Z6643 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z365 24),Z3980,(R Z7290 u118 118),(R u24 Z365 24)⟩,⟨(R u90 Z1262 90),Z5056,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,Z6120,Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z6757 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z565,Z4484,(R Z7584 u94 94),Z565⟩,⟨Z1454,Z5503,Z1454,Z1454⟩,⟨(R u113 Z2528 113),Z6246,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z6888,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3604,Z7079,(R u65 Z28 65)⟩,⟨(R u79 Z750 79),Z4764,(R (R Z7730 u94 94) u118 118),(R u79 Z750 79)⟩,⟨(R Z1892 u38 38),Z5835,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,(R Z6543 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3773,Z7180,(R u1 Z213 1)⟩,⟨(R u20 Z986 20),Z4962,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2143,Z6007,Z2143,Z2143⟩,⟨(R u90 Z3009 90),Z6691,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4072,(R Z7352 u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1329 90),(R Z5141 u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2361,Z6147,Z2361,Z2361⟩,⟨Z3192,Z6808,Z3192,Z3192⟩⟩,⟨⟨Z605,Z4543,(R Z7621 u118 118),Z605⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5638,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z6304,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z6929,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,Z7109,(R u65 Z62 65)⟩,⟨(R u79 Z785 79),Z4835,(R Z7751 u104 104),(R u79 Z785 79)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5854,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u127 Z2850 127),Z6572,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3842,Z7237,(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1108 86),(R Z5005 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2211 u44 44),Z6035,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3063 127),Z6719,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4140,(R Z7395 u118 118),Z459⟩,⟨Z1381,Z5179,Z1381,Z1381⟩,⟨(R u102 Z2394 102),Z6186,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),(R Z6830 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4657 u106 106),(R Z7642 u94 94),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),Z5698,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2598 49),Z6404,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z6989 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3696,Z7128,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4878,Z7786,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),Z5943,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,(R Z6604 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z3876,(R Z7255 u118 118),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R Z5039 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6088,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3109 108),Z6738,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z507 u106 106),Z4352,(R Z7446 u104 104),(R Z507 u106 106)⟩,⟨Z1413,Z5458,Z1413,Z1413⟩,⟨Z2478,Z6210,Z2478,Z2478⟩,⟨(R u127 Z3256 127),(R Z6854 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,Z4696,Z7677,Z694⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5737 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u20 Z2656 20),Z6460,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3460,Z7026,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R Z7061 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z734 15),Z4746,(R Z7709 u94 94),(R u15 Z734 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5823,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2738 113),(R Z6511 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3746,(R Z7157 u104 104),(R u100 Z182 100)⟩,⟨(R u20 Z974 20),Z4902,(R (R Z7832 u104 104) u118 118),(R u20 Z974 20)⟩,⟨Z2109,Z5990,Z2109,Z2109⟩,⟨Z2976,(R (R Z6648 u104 104) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u24 Z372 24),Z4008,Z7304,(R u24 Z372 24)⟩,⟨(R u90 Z1268 90),Z5099,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2343,(R Z6127 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6763,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z586,Z4500,Z7589,Z586⟩,⟨Z1473,Z5587,Z1473,Z1473⟩,⟨(R u113 Z2532 113),Z6254,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z6892,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R Z7096 u94 94),(R u65 Z34 65)⟩,⟨(R u79 Z755 79),Z4800,Z7735,(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),(R Z5840 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2820 63),Z6556,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R Z7186 u118 118),(R u65 Z227 65)⟩,⟨(R u20 Z990 20),Z4983,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2153,Z6018,Z2153,Z2153⟩,⟨(R u63 Z3023 63),Z6700,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4093 u106 106),(R Z7360 u118 118),(R u1 Z424 1)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5146,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R Z2370 u38 38),Z6158,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3197,Z6817,Z3197,Z3197⟩⟩,⟨⟨(R u108 Z610 108),(R Z4621 u106 106),Z7629,(R u108 Z610 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5648,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6316,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R Z6964 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,Z7115,(R u65 Z67 65)⟩,⟨(R u79 Z790 79),Z4847,Z7756,(R u79 Z790 79)⟩,⟨Z1978,Z5858,Z1978,Z1978⟩,⟨(R u24 Z2866 24),Z6580,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u86 Z287 86),Z3849,(R (R Z7241 u94 94) u104 104),(R u86 Z287 86)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z5009,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u108 Z2218 108),Z6052,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3082,Z6723,Z3082,Z3082⟩⟩,⟨⟨Z477,(R Z4164 u106 106),Z7417,Z477⟩,⟨Z1390,Z5188,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6194,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6835 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4663 u106 106),Z7648,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5707,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6416,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z6997,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,Z7133,(R u65 Z117 65)⟩,⟨(R u90 (R u86 Z907 86) 90),Z4882,(R Z7802 u104 104),(R u90 (R u86 Z907 86) 90)⟩,⟨Z2040,Z5956,Z2040,Z2040⟩,⟨(R u49 Z2930 49),Z6618,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,Z7269,(R u79 Z335 79)⟩,⟨(R u24 Z1190 24),Z5043,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2300,Z6092,Z2300,Z2300⟩,⟨(R u108 Z3116 108),Z6742,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4368,(R Z7470 u104 104),(R u15 Z525 15)⟩,⟨(R u90 Z1424 90),Z5463,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2504 u104 104),Z6220,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3260 127),(R Z6866 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z706,Z4712,(R Z7685 u118 118),Z706⟩,⟨Z1785,Z5742,Z1785,Z1785⟩,⟨(R u100 Z2679 100),Z6470,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3467,(R Z7034 u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7067,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),Z4750,(R (R Z7715 u94 94) u104 104),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5827,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2745 113),(R Z6524 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,Z7167,(R u1 Z195 1)⟩,⟨(R u20 Z978 20),(R Z4914 u106 106),(R Z7842 u118 118),(R u20 Z978 20)⟩,⟨Z2128,Z5995,Z2128,Z2128⟩,⟨Z2986,Z6660,Z2986,Z2986⟩⟩,⟨⟨(R Z400 u88 88),Z4032,Z7333,(R Z400 u88 88)⟩,⟨Z1287,Z5124,Z1287,Z1287⟩,⟨Z2348,Z6131,Z2348,Z2348⟩,⟨Z3177,(R Z6772 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z590 u44 44),Z4524,Z7596,(R Z590 u44 44)⟩,⟨(R Z1496 u94 94),Z5602,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6268 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),Z6898,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7100 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),(R Z4806 u106 106),(R Z7741 u104 104),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),(R Z5846 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2829,Z6560,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z238 65),Z3811,(R Z7225 u118 118),(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),Z4989,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2157 u44 44),(R Z6023 u118 118),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3037 63),Z6707,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4098,(R Z7379 u104 104),(R u65 Z440 65)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5168,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2377,(R Z6163 u118 118),Z2377,Z2377⟩,⟨Z3209,Z6821,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),Z4636,(R Z7633 u94 94),(R u15 Z621 15)⟩,⟨Z1606,Z5660,Z1606,Z1606⟩,⟨(R u113 Z2571 113),Z6328,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3359,Z6972,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3670,(R Z7119 u94 94),Z87⟩,⟨(R u79 Z794 79),Z4853,(R Z7764 u118 118),(R u79 Z794 79)⟩,⟨Z2002,Z5865,Z2002,Z2002⟩,⟨(R u24 Z2875 24),Z6591,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3861,(R (R Z7246 u94 94) u118 118),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1148,Z5030,Z1148,Z1148⟩,⟨Z2235,Z6063,Z2235,Z2235⟩,⟨(R Z3095 u44 44),(R Z6729 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4180,(R Z7427 u104 104),(R Z483 u26 26)⟩,⟨(R u20 Z1399 20),(R Z5436 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6199,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6839,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z678,Z4676,Z7664,Z678⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5729,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6438,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z7006,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R Z7138 u104 104),(R u65 Z128 65)⟩,⟨Z960,(R Z4886 u106 106),Z7814,Z960⟩,⟨(R (R Z2053 u36 36) u38 38),Z5962,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R Z6623 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,(R Z7275 u104 104),(R u79 Z344 79)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z5048,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2313,Z6099,Z2313,Z2313⟩,⟨(R u63 Z3126 63),Z6747,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4444 u106 106),Z7487,(R u79 Z543 79)⟩,⟨(R u90 Z1432 90),(R Z5490 u106 106),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2515 49),(R Z6227 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z6873,Z3264,Z3264⟩⟩,⟨⟨Z715,Z4720,(R Z7689 u94 94),Z715⟩,⟨(R Z1789 u36 36),Z5747,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2690 100),Z6484,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3493,(R Z7042 u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7072,(R u65 Z24 65)⟩,⟨(R u79 Z746 79),Z4760,(R Z7722 u94 94),(R u79 Z746 79)⟩,⟨Z1871,Z5831,Z1871,Z1871⟩,⟨(R (R Z2776 u22 22) u38 38),Z6536,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3764,(R Z7172 u118 118),(R u1 Z206 1)⟩,⟨(R u24 (R u20 Z982 20) 24),Z4919,(R Z7852 u118 118),(R u24 (R u20 Z982 20) 24)⟩,⟨(R Z2134 u106 106),Z6000,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u90 Z2995 90),(R Z6668 u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4044,(R Z7343 u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),Z5135,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2354,Z6139,Z2354,Z2354⟩,⟨Z3186,Z6783,Z3186,Z3186⟩⟩,⟨⟨(R u108 Z600 108),Z4532,Z7611,(R u108 Z600 108)⟩,⟨Z1510,Z5607,Z1510,Z1510⟩,⟨Z2541,(R Z6286 u118 118),Z2541,Z2541⟩,⟨(R u127 Z3300 127),(R Z6906 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7105 u118 118),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4811,(R Z7746 u118 118),(R u15 Z765 15)⟩,⟨(R u102 Z1959 102),(R Z5850 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2841 127),Z6566,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3817,(R Z7231 u104 104),(R Z269 u38 38)⟩,⟨(R u86 Z1057 86),Z4997,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2203,Z6030,Z2203,Z2203⟩,⟨(R u127 Z3056 127),(R Z6712 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4112,Z7385,(R u65 Z449 65)⟩,⟨Z1366,(R Z5175 u106 106),Z1366,Z1366⟩,⟨Z2384,Z6172,Z2384,Z2384⟩,⟨(R Z3226 u94 94),Z6826,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4648,(R Z7637 u94 94),(R u15 Z634 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5690 u106 106),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2593 u118 118),(R Z6342 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3376,(R Z6983 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R Z7124 u94 94),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4857,(R Z7768 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2022,Z5871,Z2022,Z2022⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6596 u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R Z7250 u104 104),(R u15 Z308 15)⟩,⟨Z1171,Z5034,Z1171,Z1171⟩,⟨(R u108 Z2275 108),Z6071,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3100 108),Z6733,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z491 90),Z4328,(R (R Z7437 u94 94) u104 104),(R u90 Z491 90)⟩,⟨(R u20 Z1403 20),Z5451,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2468,Z6204,Z2468,Z2468⟩,⟨(R u127 Z3252 127),Z6844,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,Z4684,(R (R Z7671 u104 104) u118 118),Z689⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5733 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),(R Z6450 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,Z7015,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3724,(R Z7145 u104 104),Z141⟩,⟨(R Z964 u84 84),Z4891,(R Z7819 u104 104),(R Z964 u84 84)⟩,⟨Z2089,Z5968,Z2089,Z2089⟩,⟨(R u113 Z2955 113),(R Z6632 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,Z3958,Z7282,Z354⟩,⟨Z1235,Z5052,Z1235,Z1235⟩,⟨Z2326,Z6104,Z2326,Z2326⟩,⟨(R u63 Z3138 63),(R Z6753 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4460,Z7577,(R u79 Z555 79)⟩,⟨(R Z1445 u84 84),Z5495,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2524 49),Z6232,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R Z6881 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4733,(R Z7694 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1799 100),Z5751,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2705 49),Z6490,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3521,Z7047,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,Z7056,(R u1 Z5 1)⟩,⟨(R u15 Z731 15),Z4743,(R Z7702 u94 94),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5820 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2717 49),(R Z6500 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3741,(R Z7154 u104 104),(R u100 Z174 100)⟩,⟨(R u24 (R u20 Z971 20) 24),Z4899,(R Z7829 u104 104),(R u24 (R u20 Z971 20) 24)⟩,⟨Z2105,(R Z5985 u94 94),Z2105,Z2105⟩,⟨Z2966,(R Z6644 u104 104),Z2966,Z2966⟩⟩,⟨⟨Z366,Z3992,Z7291,Z366⟩,⟨(R u90 Z1264 90),Z5090,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,Z6121,Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6760,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,(R Z4488 u106 106),(R Z7585 u94 94),Z567⟩,⟨Z1456,Z5505,Z1456,Z1456⟩,⟨(R u113 Z2529 113),Z6248,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z6889,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7080 u118 118),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),Z4765,(R Z7731 u94 94),(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),Z5836,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6544 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R Z7181 u104 104),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z987 20) 24),Z4963,(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨Z2144,Z6008,Z2144,Z2144⟩,⟨(R Z3012 u106 106),Z6692,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4076,(R Z7355 u104 104),(R u1 Z415 1)⟩,⟨(R u90 Z1330 90),Z5142,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2364,Z6148,Z2364,Z2364⟩,⟨Z3194,Z6810,Z3194,Z3194⟩⟩,⟨⟨(R u108 Z606 108),Z4544,Z7622,(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5640,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6308 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z6961,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7111 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z4836,(R (R Z7752 u104 104) u118 118),(R u79 Z786 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5855,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R Z6575 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3845,(R Z7238 u94 94),(R u86 Z276 86)⟩,⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),Z5006,(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118)⟩,⟨(R Z2212 u44 44),Z6036,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,(R Z6720 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z463,Z4144,(R Z7397 u118 118),Z463⟩,⟨Z1387,Z5183,Z1387,Z1387⟩,⟨(R Z2397 u106 106),Z6188,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3233 63),(R Z6831 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4658 u106 106),Z7643,(R u79 Z656 79)⟩,⟨Z1659,Z5701,Z1659,Z1659⟩,⟨(R u49 Z2606 49),(R Z6408 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3413,(R (R Z6990 u94 94) u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7129,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4879,(R Z7794 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R Z5947 u118 118),Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6607,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,Z7256,(R u79 Z328 79)⟩,⟨(R u24 (R u20 Z1187 20) 24),(R Z5040 u106 106),(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6089,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3111 108),Z6739,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z512,Z4356,Z7450,Z512⟩,⟨(R u20 Z1414 20),Z5460,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2479 u44 44),Z6211,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3257 127),(R Z6861 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,Z4700,Z7682,Z695⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨(R u20 Z2662 20),Z6464,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3462,Z7031,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7062,(R u1 Z9 1)⟩,⟨(R u15 Z735 15),Z4747,(R (R Z7710 u94 94) u118 118),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5824,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2739 113),(R Z6512 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3756,Z7159,(R u100 Z185 100)⟩,⟨(R u24 (R u20 Z975 20) 24),Z4903,Z7837,(R u24 (R u20 Z975 20) 24)⟩,⟨Z2121,Z5991,Z2121,Z2121⟩,⟨Z2977,(R Z6651 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z375,Z4020,Z7329,Z375⟩,⟨(R u90 Z1271 90),Z5101,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2344,(R Z6128 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z6767,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4504,(R Z7590 u104 104),(R Z587 u44 44)⟩,⟨Z1490,Z5595,Z1490,Z1490⟩,⟨(R u113 Z2533 113),Z6256,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z6893,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7097,Z35⟩,⟨(R u79 Z757 79),Z4801,Z7737,(R u79 Z757 79)⟩,⟨(R u102 Z1900 102),(R Z5842 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2823 63),Z6557,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,Z7187,(R u65 Z232 65)⟩,⟨Z1023,(R Z4984 u106 106),Z1023,Z1023⟩,⟨Z2154,Z6019,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z6702 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4094 u106 106),Z7361,(R u1 Z426 1)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5147,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R Z2372 u38 38),Z6159,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3198,(R Z6818 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u108 Z611 108),(R Z4624 u106 106),(R Z7630 u118 118),(R u108 Z611 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5655,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6322 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,Z6968,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R Z7116 u118 118),(R u65 Z68 65)⟩,⟨(R u79 Z791 79),Z4848,(R Z7757 u118 118),(R u79 Z791 79)⟩,⟨Z1983,Z5859,Z1983,Z1983⟩,⟨Z2871,Z6587,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z288 102),Z3854,(R Z7242 u94 94),(R u102 Z288 102)⟩,⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),Z5010,(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2219 108),Z6054,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3086,(R Z6724 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z480 u26 26),Z4168,Z7422,(R Z480 u26 26)⟩,⟨Z1392,Z5189,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6195,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6836 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4664 u106 106),Z7649,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5725 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6423 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z6998,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,Z7134,(R u65 Z118 65)⟩,⟨(R u90 (R u86 Z908 86) 90),(R Z4883 u106 106),Z7804,(R u90 (R u86 Z908 86) 90)⟩,⟨Z2050,Z5958,Z2050,Z2050⟩,⟨(R u49 Z2932 49),Z6619,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,(R Z7270 u118 118),(R u79 Z340 79)⟩,⟨(R u24 Z1191 24),Z5044,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2301,(R Z6094 u118 118),Z2301,Z2301⟩,⟨(R u108 Z3117 108),Z6744,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z530 15),Z4424,Z7478,(R u15 Z530 15)⟩,⟨Z1426,(R Z5481 u106 106),Z1426,Z1426⟩,⟨(R u49 Z2509 49),Z6222,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,Z4714,Z7686,Z708⟩,⟨(R Z1786 u36 36),Z5743,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2681 100),Z6472,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3488,Z7035,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7069,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4753,(R (R (R Z7716 u94 94) u104 104) u118 118),(R u79 Z743 79)⟩,⟨(R u100 Z1860 100),Z5828,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2750 u118 118),(R (R Z6528 u94 94) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3761,Z7169,(R u1 Z199 1)⟩,⟨(R u20 Z979 20),Z4916,(R Z7849 u118 118),(R u20 Z979 20)⟩,⟨(R Z2130 u106 106),Z5996,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2987 u26 26),Z6663,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z401 u104 104),Z4036,(R Z7336 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1316 90),Z5125,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2349,Z6132,Z2349,Z2349⟩,⟨Z3182,Z6775,Z3182,Z3182⟩⟩,⟨⟨(R Z591 u44 44),(R Z4525 u106 106),(R Z7603 u118 118),(R Z591 u44 44)⟩,⟨(R Z1497 u94 94),Z5604,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2538 113),Z6272,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),(R Z6899 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7101,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4807,Z7742,(R u15 Z762 15)⟩,⟨Z1923,(R Z5847 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z6562 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,Z7226,(R u65 Z239 65)⟩,⟨(R u86 Z1051 86),Z4990,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2158 u44 44),(R Z6024 u118 118),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3045 127),Z6708,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4100,(R Z7380 u104 104),(R u65 Z441 65)⟩,⟨Z1341,Z5169,Z1341,Z1341⟩,⟨Z2378,(R Z6164 u118 118),Z2378,Z2378⟩,⟨Z3215,(R Z6822 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z622 15),Z4637,(R Z7634 u94 94),(R u15 Z622 15)⟩,⟨(R u24 Z1617 24),Z5661,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2575 113),Z6336,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z6975 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R Z7120 u94 94),Z88⟩,⟨Z810,Z4854,Z7765,Z810⟩,⟨Z2015,Z5867,Z2015,Z2015⟩,⟨(R u24 Z2878 24),Z6592,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3863,(R Z7247 u94 94),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1155,Z5031,Z1155,Z1155⟩,⟨Z2241,Z6064,Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z6730,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4184,Z7430,(R Z484 u26 26)⟩,⟨Z1400,Z5440,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6200,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z6840,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,Z4678,(R Z7667 u104 104),Z682⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6440,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,Z7008,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,Z7139,(R u65 Z129 65)⟩,⟨Z961,(R Z4887 u106 106),(R Z7815 u118 118),Z961⟩,⟨(R (R Z2056 u36 36) u38 38),Z5963,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R Z6624 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3894,(R (R Z7276 u104 104) u118 118),(R u79 Z346 79)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5049,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2317,Z6100,Z2317,Z2317⟩,⟨(R u63 Z3127 63),Z6748,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4448,(R Z7488 u118 118),(R u79 Z544 79)⟩,⟨(R u90 Z1433 90),(R Z5491 u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2517 49),(R Z6228 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),Z6878,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4724,(R (R Z7690 u94 94) u104 104),(R Z718 u94 94)⟩,⟨(R u100 Z1796 100),Z5748,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2695 u84 84),(R Z6486 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3495,Z7043,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,Z7074,(R u65 Z25 65)⟩,⟨(R u79 Z747 79),(R Z4761 u106 106),(R Z7727 u94 94),(R u79 Z747 79)⟩,⟨Z1885,Z5832,Z1885,Z1885⟩,⟨(R (R Z2777 u22 22) u38 38),Z6539,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3765,Z7176,(R u1 Z207 1)⟩,⟨(R u24 (R u20 Z983 20) 24),Z4920,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨Z2135,(R Z6002 u104 104),Z2135,Z2135⟩,⟨(R u90 Z2998 90),Z6669,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4048,(R (R Z7346 u94 94) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),Z5136,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2355,Z6140,Z2355,Z2355⟩,⟨Z3188,Z6789,Z3188,Z3188⟩⟩,⟨⟨(R u108 Z601 108),Z4536,(R Z7612 u104 104),(R u108 Z601 108)⟩,⟨Z1516,(R Z5625 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R Z6288 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3316,(R Z6910 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z7106,(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4812,Z7747,(R u15 Z766 15)⟩,⟨(R u102 Z1968 102),(R Z5851 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2846 127),Z6567,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3820,Z7232,(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),Z5000,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2204,Z6031,Z2204,Z2204⟩,⟨(R u127 Z3057 127),Z6713,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4116,Z7387,(R u65 Z450 65)⟩,⟨Z1369,(R Z5176 u106 106),Z1369,Z1369⟩,⟨(R u102 Z2388 102),Z6174,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6827 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4652 u106 106),(R Z7639 u94 94),(R u79 Z645 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5692 u106 106),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2594,(R Z6344 u118 118),Z2594,Z2594⟩,⟨Z3378,(R Z6984 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R Z7125 u94 94),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4858,Z7770,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2024 u104 104),Z5931,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6599,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z7251,(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R Z5036 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6075 u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3105 108),Z6735,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u90 Z497 90),Z4340,(R Z7440 u94 94),(R u90 Z497 90)⟩,⟨Z1404,Z5453,Z1404,Z1404⟩,⟨(R Z2475 u44 44),(R Z6206 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3253 127),Z6845,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,Z4688,(R Z7672 u104 104),Z690⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5734 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2645,(R Z6452 u94 94),Z2645,Z2645⟩,⟨Z3454,(R Z7019 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z146,Z3733,Z7146,Z146⟩,⟨(R Z965 u84 84),Z4894,(R (R Z7821 u104 104) u118 118),(R Z965 u84 84)⟩,⟨Z2090,Z5970,Z2090,Z2090⟩,⟨(R u113 Z2956 113),(R Z6639 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3966,Z7287,(R u24 Z356 24)⟩,⟨(R Z1257 u26 26),Z5053,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2327,Z6106,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6754,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4464,(R Z7578 u94 94),(R u79 Z556 79)⟩,⟨Z1447,Z5496,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6234,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z6882,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4736,(R (R Z7695 u94 94) u118 118),(R Z722 u94 94)⟩,⟨(R u100 Z1800 100),Z5752,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),(R Z6494 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,Z7049,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,(R Z7057 u94 94),(R u1 Z6 1)⟩,⟨(R u15 Z732 15),(R Z4744 u106 106),(R (R Z7703 u94 94) u118 118),(R u15 Z732 15)⟩,⟨(R u100 Z1847 100),(R Z5821 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2719 49),(R (R Z6507 u94 94) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3742,(R Z7155 u104 104),(R u100 Z176 100)⟩,⟨(R u20 Z972 20),Z4900,(R (R Z7830 u104 104) u118 118),(R u20 Z972 20)⟩,⟨Z2107,(R Z5986 u94 94),Z2107,Z2107⟩,⟨Z2968,(R (R Z6646 u104 104) u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u24 Z369 24),Z4000,(R Z7292 u118 118),(R u24 Z369 24)⟩,⟨(R u90 Z1265 90),Z5091,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,Z6122,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6761,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z576,Z4492,(R (R Z7586 u94 94) u118 118),Z576⟩,⟨Z1470,Z5506,Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6250 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R Z6890 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z7081,(R u65 Z31 65)⟩,⟨(R u79 Z753 79),Z4766,(R (R Z7732 u94 94) u118 118),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R Z5838 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z6548,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3793,Z7184,(R u65 Z225 65)⟩,⟨(R u24 (R u20 Z988 20) 24),Z4979,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨Z2145,Z6015,Z2145,Z2145⟩,⟨Z3018,(R Z6695 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),Z4080,Z7356,(R u1 Z420 1)⟩,⟨(R u90 Z1334 90),Z5144,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2367,Z6155,Z2367,Z2367⟩,⟨Z3195,Z6814,Z3195,Z3195⟩⟩,⟨⟨(R u108 Z607 108),Z4548,Z7627,(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5643,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6310,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z6962,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,Z7112,(R u65 Z64 65)⟩,⟨(R u79 Z787 79),Z4838,(R Z7753 u104 104),(R u79 Z787 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5856,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z2859,(R Z6576 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u86 Z281 86),Z3847,(R Z7239 u94 94),(R u86 Z281 86)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5007,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R Z2214 u44 44),Z6038,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z6721,Z3071,Z3071⟩⟩,⟨⟨Z472,Z4148,Z7413,Z472⟩,⟨Z1388,Z5186,Z1388,Z1388⟩,⟨Z2401,(R Z6190 u94 94),Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R (R Z6832 u94 94) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4660 u106 106),(R Z7645 u104 104),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z6410,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3415,(R Z6994 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R Z7130 u104 104),(R u65 Z115 65)⟩,⟨Z864,Z4880,(R Z7797 u104 104),Z864⟩,⟨Z2038,Z5954,Z2038,Z2038⟩,⟨(R u49 Z2921 49),Z6608,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,(R Z7263 u118 118),(R u79 Z331 79)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z5041 u106 106),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6090,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3113 108),Z6740,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4360,(R Z7451 u118 118),(R u15 Z518 15)⟩,⟨(R u90 Z1421 90),Z5461,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2492 108),Z6212,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3258 127),Z6862,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,Z4704,(R Z7683 u118 118),Z702⟩,⟨Z1782,Z5739,Z1782,Z1782⟩,⟨(R u20 Z2665 20),(R Z6467 u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3463,(R Z7032 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z7065,(R u1 Z12 1)⟩,⟨(R u15 Z737 15),Z4748,(R Z7711 u94 94),(R u15 Z737 15)⟩,⟨(R u100 Z1854 100),Z5825,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2743 113),(R Z6520 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3758,Z7160,(R Z188 u84 84)⟩,⟨(R u24 (R u20 Z976 20) 24),Z4909,Z7839,(R u24 (R u20 Z976 20) 24)⟩,⟨Z2122,Z5992,Z2122,Z2122⟩,⟨Z2979,(R Z6652 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z380,(R Z4024 u106 106),(R Z7330 u118 118),Z380⟩,⟨Z1277,Z5116,Z1277,Z1277⟩,⟨Z2345,Z6129,Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z6768 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4508,Z7594,(R Z588 u44 44)⟩,⟨(R Z1494 u94 94),Z5600,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),Z6260,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R Z6894 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7098,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4802,(R Z7739 u118 118),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),(R Z5843 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2824 63),Z6558,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3805,Z7215,(R u65 Z233 65)⟩,⟨(R Z1045 u22 22),Z4987,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2155,Z6020,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z6703 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4095 u106 106),(R Z7370 u104 104),(R u65 Z434 65)⟩,⟨(R u90 Z1338 90),Z5166,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2373 u38 38),Z6160,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3200,Z6819,Z3200,Z3200⟩⟩,⟨⟨Z612,Z4628,Z7631,Z612⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6323 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R Z6969 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,Z7117,(R u65 Z69 65)⟩,⟨(R u79 Z792 79),Z4851,Z7758,(R u79 Z792 79)⟩,⟨Z1989,Z5863,Z1989,Z1989⟩,⟨(R u24 Z2872 24),Z6588,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3858,(R Z7244 u94 94),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1129,Z5011,Z1129,Z1129⟩,⟨(R u108 Z2223 108),Z6056,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3092 u44 44),Z6727,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z481,Z4172,(R Z7423 u94 94),Z481⟩,⟨Z1393,Z5191,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6196,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,(R Z4668 u106 106),(R Z7650 u118 118),Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5726,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6424 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,(R Z6999 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R Z7135 u118 118),(R u65 Z126 65)⟩,⟨Z917,(R Z4884 u106 106),Z7807,Z917⟩,⟨(R (R Z2051 u36 36) u38 38),Z5959,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z6620,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3883,Z7271,(R u79 Z341 79)⟩,⟨(R u24 Z1192 24),Z5045,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2302,(R Z6095 u118 118),Z2302,Z2302⟩,⟨Z3119,Z6745,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z531 15),Z4428,Z7483,(R u15 Z531 15)⟩,⟨Z1427,Z5485,Z1427,Z1427⟩,⟨(R u49 Z2510 49),Z6224,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R Z6868 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z710,Z4716,(R Z7687 u118 118),Z710⟩,⟨(R Z1787 u36 36),Z5744,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2685 100),Z6480,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3489,Z7037,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7070,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),Z4756,(R (R Z7717 u94 94) u104 104),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5829,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2774 u38 38),(R Z6532 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R Z7170 u118 118),(R u1 Z200 1)⟩,⟨(R u20 Z980 20),Z4917,Z7850,(R u20 Z980 20)⟩,⟨(R Z2131 u106 106),Z5998,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2989 u26 26),Z6664,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4039,Z7340,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1317 90),(R Z5131 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2351,Z6135,Z2351,Z2351⟩,⟨Z3184,Z6776,Z3184,Z3184⟩⟩,⟨⟨Z593,(R Z4527 u106 106),Z7604,Z593⟩,⟨Z1503,Z5605,Z1503,Z1503⟩,⟨(R u113 Z2539 113),Z6280,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3298 127),Z6900,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z7103,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4809,Z7744,(R u15 Z763 15)⟩,⟨(R u102 Z1955 102),(R Z5848 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2837 127),(R Z6563 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,Z3814,(R Z7227 u94 94),Z247⟩,⟨(R u86 Z1052 86),Z4991,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2159 u44 44),Z6027,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6710 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R (R Z7381 u104 104) u118 118),(R u65 Z446 65)⟩,⟨Z1343,(R Z5173 u106 106),Z1343,Z1343⟩,⟨(R u102 Z2382 102),Z6168,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3224 u118 118),Z6823,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z631 15),Z4640,(R Z7635 u94 94),(R u15 Z631 15)⟩,⟨Z1629,Z5662,Z1629,Z1629⟩,⟨(R u113 Z2576 113),Z6338,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3373,Z6979,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R (R Z7121 u94 94) u104 104),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4855,(R Z7766 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,Z5869,Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6594 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z300,Z3864,Z7248,Z300⟩,⟨Z1167,Z5032,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6067,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3097 u44 44),Z6731,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4188,Z7431,(R Z485 u26 26)⟩,⟨Z1401,Z5443,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6202,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6841 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z685,Z4680,(R Z7669 u104 104),Z685⟩,⟨Z1712,Z5731,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R Z6444 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,Z7010,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7143 u118 118),(R u65 Z130 65)⟩,⟨Z962,(R Z4888 u106 106),Z7816,Z962⟩,⟨Z2083,Z5964,Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6628,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z3914,(R Z7277 u104 104),Z349⟩,⟨(R u24 Z1202 24),Z5050,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2318,Z6102,Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z6751,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4452,(R Z7567 u94 94),(R u79 Z550 79)⟩,⟨(R u90 Z1436 90),(R Z5492 u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2518 49),Z6230,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z6879 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,Z4728,(R Z7691 u94 94),Z719⟩,⟨(R u100 Z1797 100),Z5749,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2700,(R Z6487 u118 118),Z2700,Z2700⟩,⟨Z3496,Z7044,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3601,(R Z7075 u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z748 79),Z4762,(R (R Z7728 u94 94) u118 118),(R u79 Z748 79)⟩,⟨Z1886,Z5833,Z1886,Z1886⟩,⟨(R (R Z2778 u22 22) u38 38),Z6540,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3767,(R Z7177 u94 94),(R u1 Z211 1)⟩,⟨(R u20 Z984 20),Z4955,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2141,(R Z6003 u104 104),Z2141,Z2141⟩,⟨(R u90 Z3004 90),Z6670,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z406,Z4052,(R Z7350 u94 94),Z406⟩,⟨(R u90 Z1324 90),Z5137,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2358,(R Z6143 u104 104),Z2358,Z2358⟩,⟨Z3190,Z6806,Z3190,Z3190⟩⟩,⟨⟨Z602,Z4540,(R Z7614 u104 104),Z602⟩,⟨(R (R Z1525 u22 22) u26 26),Z5630,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6290,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7107 u94 94),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4827,(R Z7748 u104 104),(R u15 Z767 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5852 u106 106),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6568,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3823,Z7235,(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1059 86),Z5001,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2205,Z6032,Z2205,Z2205⟩,⟨(R u127 Z3061 127),Z6714,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4120,(R Z7393 u118 118),(R u65 Z452 65)⟩,⟨Z1375,(R Z5177 u106 106),Z1375,Z1375⟩,⟨(R u102 Z2389 102),Z6176,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6828,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4653 u106 106),(R Z7640 u94 94),(R u79 Z646 79)⟩,⟨(R Z1655 u94 94),Z5693,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2595 49),Z6347,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R (R Z6985 u94 94) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3692,(R (R Z7126 u94 94) u118 118),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4876 u106 106),(R Z7776 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2025 u104 104),Z5939,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6600,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3874,Z7253,(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R Z5037 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6079,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3107 108),Z6736,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4344 u106 106),(R Z7443 u94 94),(R u90 Z499 90)⟩,⟨(R u20 Z1411 20),Z5456,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2476 u44 44),(R Z6207 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6846 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,Z4692,Z7675,Z691⟩,⟨(R Z1736 u36 36),(R Z5735 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2647,Z6454,Z2647,Z2647⟩,⟨Z3456,(R (R Z7020 u104 104) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3735,Z7148,(R u20 Z149 20)⟩,⟨(R Z966 u84 84),Z4895,(R Z7822 u104 104),(R Z966 u84 84)⟩,⟨Z2095,Z5978,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6640 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z360,Z3970,(R Z7288 u118 118),Z360⟩,⟨(R Z1259 u26 26),Z5054,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,Z6108,Z2328,Z2328⟩,⟨(R u127 Z3151 127),Z6755,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R (R Z7581 u94 94) u104 104),(R u79 Z557 79)⟩,⟨Z1452,Z5499,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6242,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R Z6883 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4738,(R Z7696 u94 94),(R Z723 u94 94)⟩,⟨Z1808,(R Z5817 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z6495 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z7050,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34630 ok34630)
