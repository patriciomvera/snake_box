import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s35881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248952513) (lf 7453250308979743342630) (lf 90117)) (node (lf 221199) (lf 9298167898639304491024) (lf 221199) (lf 221199)) (node (lf 7047012361) (lf 8264979114614571089974) (lf 7047012361) (lf 7047012361)) (node (lf 8121032745) (lf 1004418179181199434) (lf 8121032745) (lf 8121032745))) (node (node (lf 1138699) (lf 3277107) (lf 8117513241818613563434) (lf 1138699)) (node (lf 1333122668064743462) (lf 8265069170114444247064) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 16309215443) (lf 9150593984532266614870) (lf 16309215443) (lf 16309215443)) (node (lf 13577380161132323242088) (lf 9002677715489687502856) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1319057) (lf 3318163) (lf 8560280143281303289912) (lf 1319057)) (node (lf 31339772796967) (lf 9298086840443081441308) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 1044912086343999500) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130775) (lf 9002920909869565952008) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054252200188107210772) (lf 1008923977362178134) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570745373) (lf 1117012562409111592) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 1004403883919212594) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 7969876222341210996748) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3178765) (lf 7969840207837843128358) (lf 1089541)) (node (lf 1564823) (lf 9297861658262689251352) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 8265006138411358617658) (lf 15772377291) (lf 15772377291)) (node (lf 16040960235) (lf 1098993765584724050) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3440961) (lf 8117414167024857743410) (lf 15944059559947)) (node (lf 59926403964941) (lf 9150666008041444212760) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832836757) (lf 127558314950719) (lf 14832836757) (lf 14832836757)) (node (lf 1990771) (lf 7969759126551875895304) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 3309933) (lf 8117477222917199183932) (lf 1220629)) (node (lf 35737953558553) (lf 102258474057768) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139035) (lf 1004411578487455764) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943320) (lf 6936642381429482881036) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 119309428072601) (lf 9150269686876188377104) (lf 119309428072601) (lf 119309428072601)) (node (lf 516143) (lf 837769590141796396) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 1004418177973239864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872510601273245884) (lf 6936723450620822208532) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 9003056034351061729318) (lf 2617319431)) (node (lf 10805813393) (lf 864774695634173976) (lf 10805813393) (lf 10805813393)) (node (lf 1810573) (lf 8265069192104676802624) (lf 1810573) (lf 1810573)) (node (lf 13429788191944845590572) (lf 1062977070374420584) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1140973579) (lf 3490121) (lf 8707836078174203740210) (lf 1140973579)) (node (lf 16107700398) (lf 819740897712635932) (lf 16107700398) (lf 16107700398)) (node (lf 48934106488855) (lf 909801897895477256) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 7305739390291907379208) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876933) (lf 3424633) (lf 9002902928456405270596) (lf 10268876933)) (node (lf 16711688377) (lf 864791188308672552) (lf 16711688377) (lf 16711688377)) (node (lf 1567305453124927516) (lf 1004400584578973734) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141303956054201) (lf 7231889365801174908940) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627467) (lf 1008885487810969616) (lf 12550627467) (lf 12550627467)) (node (lf 17248559289) (lf 1008911876090232876) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 1044938474622804028) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 7969795161945964691476) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1677795335) (lf 3260711) (lf 7453331375972059414570) (lf 1677795335)) (node (lf 30239724216359) (lf 8264961083723387158552) (lf 30239724216359) (lf 30239724216359)) (node (lf 1974479) (lf 8855401038958056620110) (lf 1974479) (lf 1974479)) (node (lf 7449927759) (lf 8559919828922833928200) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 3342675) (lf 7453367412465659838520) (lf 1187857)) (node (lf 16443187379) (lf 7084387479601361141788) (lf 16443187379) (lf 16443187379)) (node (lf 9076798001593970114710) (lf 765688908842614796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 9002857859474782650376) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282175639) (lf 3473791) (lf 8560280150977884684358) (lf 12282175639)) (node (lf 138001260044443) (lf 1008911876090232872) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980386013) (lf 1062954526560845862) (lf 16980386013) (lf 16980386013)) (node (lf 16846315739) (lf 7453313345080875483148) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 9297996761853464100880) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839118407) (lf 1135026961187029036) (lf 5839118407) (lf 5839118407)) (node (lf 15638257863) (lf 1062957271447494724) (lf 15638257863) (lf 15638257863)) (node (lf 8658067553) (lf 7453367392674450538516) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 9002776811174164250662) (lf 155655)) (node (lf 778255) (lf 702645107438092312) (lf 778255) (lf 778255)) (node (lf 7047159817) (lf 8855301946572114755638) (lf 7047159817) (lf 7047159817)) (node (lf 1117024664621465828) (lf 1004423676739420234) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885804043) (lf 3424567) (lf 8707908131370195288106) (lf 2885804043)) (node (lf 1400875) (lf 8043744270026546003992) (lf 1400875) (lf 1400875)) (node (lf 14832836819) (lf 9298276023513268551766) (lf 14832836819) (lf 14832836819)) (node (lf 1657395039200723048) (lf 6936723444023752441864) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422724115) (lf 3473761) (lf 9003074058645175894072) (lf 3422724115)) (node (lf 101717107859607) (lf 9298122869240100470812) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 1099000914021089292) (lf 16711884953) (lf 16711884953)) (node (lf 16577781975) (lf 8707836055084459556872) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 1135043458626453624) (lf 101715094462613) (lf 101715094462613)) (node (lf 139101174472891) (lf 1135030259721961512) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450695200) (lf 1004413779524010034) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180221) (lf 9002893890470824935436) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 7969876236634862157862) (lf 1409392645)) (node (lf 1318945) (lf 837753097467265048) (lf 1318945) (lf 1318945)) (node (lf 1810635) (lf 8265069188806141919290) (lf 1810635) (lf 1810635)) (node (lf 16040943819) (lf 1044957723592818776) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957888517) (lf 3547567) (lf 7305793456577180106802) (lf 24740957888517)) (node (lf 11142328850567594819598) (lf 783712100156768284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482309) (lf 1004384089891045384) (lf 16443482309) (lf 16443482309)) (node (lf 7852679219) (lf 9002776794681489833992) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182728842672787832836) (lf 3408241) (lf 8707836083671761879100) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 119852807585832) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407790235) (lf 1004418175557320724) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445145505848) (lf 8117234002149041668108) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969822190145161576596) (lf 6862891436130552741904) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564847) (lf 1080963973643681836) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1004423675531460664) (lf 1876163) (lf 1876163)) (node (lf 1056863) (lf 6567806583544469602324) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 8117369126630537445418) (lf 9597689991)) (node (lf 12953329817) (lf 1080947480969183256) (lf 12953329817) (lf 12953329817)) (node (lf 15906414733) (lf 8265105220901695832128) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 1099008066416705644) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301723147) (lf 3260747) (lf 9003001997752602951730) (lf 5301723147)) (node (lf 1466419) (lf 963856087935975452) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 990866691188293640) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867109) (lf 8117396129536604045320) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312389) (lf 3539321) (lf 9002920942854914785348) (lf 10537312389)) (node (lf 1531963) (lf 1116992771199516712) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1004406082137194534) (lf 15101305051) (lf 15101305051)) (node (lf 9445854497302812229816) (lf 6789203536828359393292) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 819734300642869264) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 963883575726948396) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 891820484734795844) (lf 16443613413) (lf 16443613413)) (node (lf 2056431) (lf 7231952420594004721684) (lf 2056431) (lf 2056431)))) (node (node (node (lf 22541666230281) (lf 3522857) (lf 7305793452179133595690) (lf 22541666230281)) (node (lf 100617059360903) (lf 7084387477402337886232) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974497) (lf 8855419053356566134862) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 6272559592575707807752) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784716) (lf 3490135) (lf 8707746009480191049784) (lf 1224996691971784716)) (node (lf 1466517) (lf 9297996768450533867548) (lf 1466517) (lf 1466517)) (node (lf 53332287348761) (lf 846753702135431180) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114405) (lf 8117450172732132589576) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159239) (lf 85764860043292) (lf 9003074066341757288518) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 963883575726948392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810589) (lf 1099000915765919782) (lf 1810589) (lf 1810589)) (node (lf 16846119099) (lf 8560117989505461846028) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 8855301925681393827856) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768159698950) (lf 1117024657037197356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 909835982755938374) (lf 16577781959) (lf 16577781959)) (node (lf 8658034753) (lf 9002893894868871446548) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 6936804525309719674918) (lf 1106053)) (node (lf 1319055) (lf 6862891440528599253016) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 8855401025763917086774) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880550) (lf 1098989367538212938) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 11476770955) (lf 3391803) (lf 7969822200036403380274) (lf 11476770955)) (node (lf 102816082649227) (lf 9298122867041077215256) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832787653) (lf 9150666044325327929434) (lf 14832787653) (lf 14832787653)) (node (lf 16175194345) (lf 8707610875103090622472) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 3162467) (lf 8117450201319434911804) (lf 10134659219)) (node (lf 135801968320663) (lf 8855446047466539712540) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 1004396185324437524) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 9003001974662858768392) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007063) (lf 6715299469142098378768) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559197) (lf 819750793317302316) (lf 12953559197) (lf 12953559197)) (node (lf 15101272225) (lf 1044957721042681906) (lf 15101272225) (lf 15101272225)) (node (lf 139104664527069) (lf 8560262104693537964044) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 9002893904764476096550) (lf 10000343173)) (node (lf 6509830173) (lf 981868287690604568) (lf 6509830173) (lf 6509830173)) (node (lf 15906463941) (lf 8855446063959214129210) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 1099000919121363032) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997285959254020) (lf 3260741) (lf 8560172053591711318066) (lf 9887652997285959254020)) (node (lf 11745419407) (lf 927827290380107804) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269854691524) (lf 1004400582565707784) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577896691) (lf 7305712368694143107080) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243008891927830532) (lf 3506545) (lf 9003002003250161090620) (lf 1243008891927830532)) (node (lf 66524279021593) (lf 138546786959400) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029609626) (lf 1004423673115541524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456473) (lf 6789149493632830849036) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 9150287701274697891856) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 927843783054671916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1089999768121016514) (lf 882808887433527356) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1007711) (lf 7453250299084138692628) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 7231952432688632627242) (lf 11208351879)) (node (lf 15101075617) (lf 7600842268271616311320) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339945998) (lf 9298140903429819285568) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980484325) (lf 6567671468958578475016) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956871) (lf 3440975) (lf 7231970454783723536440) (lf 9731956871)) (node (lf 12550856883) (lf 1116978477548273692) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 1062972116733624328) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675405039932162148) (lf 7231970428395444469768) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1677910035) (lf 3441021) (lf 8560280149878373056580) (lf 1677910035)) (node (lf 94905178124558541550600218) (lf 963872580610506792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810651) (lf 1004411579695415334) (lf 1810651) (lf 1810651)) (node (lf 2056315) (lf 7969795157547918180364) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 1080943082922672144) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 1135020364117164076) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 2023647) (lf 8707691946493453205524) (lf 2023647) (lf 2023647)))) (node (node (node (lf 79790579942186610048679940) (lf 3309867) (lf 8560172049193664806954) (lf 79790579942186610048679940)) (node (lf 126456052433063) (lf 9150422813661565763608) (lf 126456052433063) (lf 126456052433063)) (node (lf 1728595) (lf 9298167932724164952142) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 7231790284410349322248) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187983) (lf 3440987) (lf 8560181064089500958776) (lf 1187983)) (node (lf 16443220153) (lf 8265006121918684200988) (lf 16443220153) (lf 16443220153)) (node (lf 8120967257) (lf 891789698409218060) (lf 8120967257) (lf 8120967257)) (node (lf 2072821) (lf 7453376393276635529224) (lf 2072821) (lf 2072821))) (node (node (lf 1253401) (lf 4496654376) (lf 9003074076237361938520) (lf 1253401)) (node (lf 35738222026781) (lf 1117005965339246632) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 1004410480452206634) (lf 794719) (lf 794719)) (node (lf 68727732084829) (lf 7453331359479384997900) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8117414157133615939732) (lf 9150512881256066826256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 8264979110216524578862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 990900776048754758) (lf 1908841) (lf 1908841)) (node (lf 17249050873) (lf 8560199058696801173524) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 8117396146029278461990) (lf 1138823)) (node (lf 1269903) (lf 8043483061248158040088) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 9298167919530025418806) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 1004423677276291154) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3326269) (lf 7231970451485188653106) (lf 13624369291)) (node (lf 128654538793098) (lf 9298140881439586730008) (lf 128654538793098) (lf 128654538793098)) (node (lf 14161584277) (lf 9298276029010826690656) (lf 14161584277) (lf 14161584277)) (node (lf 17248952557) (lf 6936741458422261956616) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161207443) (lf 3211625) (lf 7969885255928744820796) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9298239962830412316700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1004406080929234964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077785) (lf 6124985642184786214924) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 101715094446217) (lf 7895891089861657165840) (lf 101715094446217) (lf 101715094446217)) (node (lf 1135012671898730652) (lf 963865983540641836) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 1004406083345154104) (lf 942181) (lf 942181)) (node (lf 9445872513900345131196) (lf 9003001976861882023948) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1155205) (lf 3227925) (lf 8707836071577133973542) (lf 1155205)) (node (lf 4362346513) (lf 1134990677302902808) (lf 4362346513) (lf 4362346513)) (node (lf 1810629) (lf 9298239979323086733370) (lf 1810629) (lf 1810629)) (node (lf 68726792429613) (lf 1062972122370768988) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10537279629) (lf 3211591) (lf 9002902918560800620594) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 1080949679992406044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269451923604) (lf 1004406080123928584) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880275) (lf 8707664918298619166728) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 3277173) (lf 7969885260326791331908) (lf 10537312403)) (node (lf 106115288719513) (lf 1080959575597105192) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555816989) (lf 1062972117538930708) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238745) (lf 8560036924712169029644) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537361555) (lf 864770297587630096) (lf 10537361555) (lf 10537361555)) (node (lf 141300197728441) (lf 1135009369000722476) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 1004413780195098684) (lf 7047258181) (lf 7047258181)) (node (lf 909375) (lf 6936777493816350752788) (lf 909375) (lf 909375)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 8560118005998136262698) (lf 13356032135)) (node (lf 417827) (lf 9297942723055982067736) (lf 417827) (lf 417827)) (node (lf 13893165199) (lf 9150666030031676768320) (lf 13893165199) (lf 13893165199)) (node (lf 7584211047) (lf 7305541231908302716936) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 3162451) (lf 8560136028093227171896) (lf 11745222791)) (node (lf 16308986035) (lf 8043600157037493141532) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571270) (lf 1004384090159480844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114419) (lf 7969840191345168711688) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838659603) (lf 3359103) (lf 9003056050843736145988) (lf 5838659603)) (node (lf 103916399583387) (lf 1135009369000722472) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 990883183862710310) (lf 14832853149) (lf 14832853149)) (node (lf 16980599027) (lf 9002812825677532119052) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 7084369458605781860368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221259480481796) (lf 1117010363385823276) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 990899676537126980) (lf 7047274535) (lf 7047274535)) (node (lf 9445859000902036996286) (lf 8117414150532183326740) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 79174032212100) (lf 3440943) (lf 7748542331546732412970) (lf 79174032212100)) (node (lf 31338833174537) (lf 8855301930079440338968) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470404365078690807826) (lf 8855419057754612645974) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8855513644349823500462) (lf 7969660047360073564168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187981) (lf 3244381) (lf 8560199078488010473528) (lf 1187981)) (node (lf 2007229) (lf 7896134290838605381660) (lf 2007229) (lf 2007229)) (node (lf 15101272279) (lf 972854491702034444) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 8707754990291166740488) (lf 7986798647) (lf 7986798647))) (node (node (lf 48932092846101) (lf 131948911886371) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860061) (lf 1117010363385823272) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 1004423674591936554) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 8707709956493916209164) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 8265123208911926280208) (lf 270359) (lf 270359)) (node (lf 7047012421) (lf 8265105211006091182126) (lf 7047012421) (lf 7047012421)) (node (lf 8121032805) (lf 1062972120894373958) (lf 8121032805) (lf 8121032805)) (node (lf 17249018097) (lf 9003056024455457079316) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 155653) (lf 17248821441) (lf 7969759143044550311974) (lf 155653)) (node (lf 778267) (lf 9150666003643397701648) (lf 778267) (lf 778267)) (node (lf 7047159877) (lf 9150422830154240180278) (lf 7047159877) (lf 7047159877)) (node (lf 108807751488355205487820840) (lf 972888576562495562) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1006739467) (lf 3309875) (lf 8560262121186212380714) (lf 1006739467)) (node (lf 1333122667058085896) (lf 8855364980474223640600) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14430134419) (lf 9298167937122211463254) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323242088) (lf 6272640657369000624136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1204243) (lf 3375457) (lf 9003002001051137835064) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8043744272225569259548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043033) (lf 1044957718492545036) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130743) (lf 8707809033486695284744) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107210760) (lf 1117012562409111587) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11658900736126696652828) (lf 1135026961187029032) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 12987084341976450695256) (lf 1004406082942500914) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792889672121417788) (lf 8117450174931155845132) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 872488965) (lf 3244301) (lf 8560136018197622521894) (lf 872488965)) (node (lf 1826967) (lf 83565836828696) (lf 1826967) (lf 1826967)) (node (lf 14698504331) (lf 8855301948771138011194) (lf 14698504331) (lf 14698504331)) (node (lf 16846266603) (lf 1099000918718709842) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740957888523) (lf 3473729) (lf 8560136024794692288562) (lf 24740957888523)) (node (lf 59927477723149) (lf 9298239960631389061144) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443449541) (lf 630578720997998600) (lf 16443449541) (lf 16443449541)) (node (lf 7986913395) (lf 8117333079141820743688) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496403) (lf 3342701) (lf 8560199080687033729084) (lf 15944596496403)) (node (lf 66524816023607) (lf 105557411594280) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 909808494965243924) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943288) (lf 7231790286609372577804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 119309428007049) (lf 9297843639466133225488) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581247) (lf 864791188308672556) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 972882535221231672) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 7231871355800711905300) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 6789203553321033809962) (lf 4764803079)) (node (lf 12953329821) (lf 927825091356885016) (lf 12953329821) (lf 12953329821)) (node (lf 1941645) (lf 8855365002464456196160) (lf 1941645) (lf 1941645)) (node (lf 13429788193594314358828) (lf 1099005860212703327) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1140973575) (lf 3162443) (lf 9002983983354093436978) (lf 1140973575)) (node (lf 16107552912) (lf 837755296490553372) (lf 16107552912) (lf 16107552912)) (node (lf 103366625961301253300994070) (lf 1004413776705437704) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 7453313342881852227592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876933) (lf 3449251) (lf 8117477227315245695044) (lf 10268876933)) (node (lf 16711622809) (lf 927841584031383592) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861148) (lf 860288695038050342) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 136904835801273) (lf 7453250294686092181516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111115) (lf 1080943082922639376) (lf 14698111115) (lf 14698111115)) (node (lf 17248559265) (lf 1080969471201902636) (lf 17248559265) (lf 17248559265)) (node (lf 16443580645) (lf 1044957721713770556) (lf 16443580645) (lf 16443580645)) (node (lf 2105567) (lf 8560090972305744085012) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13745036271621) (lf 3309863) (lf 7969840210036866383914) (lf 13745036271621)) (node (lf 56628540137479) (lf 8855256894083166552088) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695889) (lf 9150548944137946316878) (lf 1695889) (lf 1695889)) (node (lf 7449927727) (lf 8707493781512778776584) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 3359063) (lf 7969876246530466807864) (lf 9346855575561)) (node (lf 1548467) (lf 8264979100320919928860) (lf 1548467) (lf 1548467)) (node (lf 1777753) (lf 801717705861644300) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 7305793433487435923464) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 3506559) (lf 9003002008747719229510) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 1080969471201902632) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304989) (lf 1062972118746890278) (lf 15101304989) (lf 15101304989)) (node (lf 16846315707) (lf 7748461250260765179916) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230797) (lf 7896071233846752313360) (lf 121506572230797) (lf 121506572230797)) (node (lf 6912925767) (lf 1080987063388209196) (lf 6912925767) (lf 6912925767)) (node (lf 15638257831) (lf 1062972120760156228) (lf 15638257831) (lf 15638257831)) (node (lf 8658067521) (lf 8117450179329202356244) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 7231925408891845099558) (lf 155659)) (node (lf 86441664369572614215221262) (lf 702645107706527768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237858288320520) (lf 9150449851752004452406) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1117024664621465828) (lf 1044946171204460618) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033517067) (lf 3506487) (lf 9003056036550084984874) (lf 5033517067)) (node (lf 32438747504683) (lf 8265105198911463276568) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564352197) (lf 8855446081551400173658) (lf 14564352197) (lf 14564352197)) (node (lf 1657395039200706664) (lf 7231871349203642138632) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570207763) (lf 3490145) (lf 7305793462074738245692) (lf 5570207763)) (node (lf 135802102669479) (lf 8265123215508996046876) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930329) (lf 860278798225293332) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577781943) (lf 9002983960264349253640) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507029) (lf 5756068777307456864272) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685107357) (lf 1117024657037197352) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450662432) (lf 1004421476105519154) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224719085) (lf 7969885229540465754124) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 8117450189224807006246) (lf 4630618117)) (node (lf 2214830105) (lf 864774695634141208) (lf 2214830105) (lf 2214830105)) (node (lf 1941707) (lf 9298086856935755857978) (lf 1941707) (lf 1941707)) (node (lf 16040943787) (lf 1062968266563772504) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887580933094851559428) (lf 3178821) (lf 7453367409167124955186) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 819740897712603164) (lf 11745452199) (lf 11745452199)) (node (lf 14832672917) (lf 860278797419986952) (lf 14832672917) (lf 14832672917)) (node (lf 8255332435) (lf 6789203534629336137736) (lf 8255332435) (lf 8255332435))) (node (node (lf 1243008891927830546) (lf 3441009) (lf 9002983988851651575868) (lf 1243008891927830546)) (node (lf 35737953443865) (lf 123151745122344) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675210) (lf 972858889748545556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955257345633878072) (lf 8559955859918876213260) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7969822186296669536392) (lf 7084252365015470014480) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 1116992771199516716) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1044957721445335096) (lf 1925351) (lf 1925351)) (node (lf 1056831) (lf 6789167512429386874900) (lf 1056831) (lf 1056831)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 8560090984400371990570) (lf 10134560903)) (node (lf 15100813465) (lf 1116976278525018136) (lf 15100813465) (lf 15100813465)) (node (lf 1062970471896088716) (lf 8855401031261475225664) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091621) (lf 5460866824533992112136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723143) (lf 3293515) (lf 8707908135768241799218) (lf 5301723143)) (node (lf 63225878470707) (lf 981870486713892892) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415315) (lf 1004423672310235144) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936103172250681444) (lf 8560117987306438590472) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1286293) (lf 3187075) (lf 8560235113882099269700) (lf 1286293)) (node (lf 33539064487979) (lf 1135007169977434152) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 882810541465698342) (lf 15101305051) (lf 15101305051)) (node (lf 9187586568371679461560) (lf 6936777489418304241676) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15944730714125) (lf 864770297587662864) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 1008919572671741996) (lf 614467) (lf 614467)) (node (lf 1941733) (lf 1004411581708681284) (lf 1941733) (lf 1941733)) (node (lf 2056415) (lf 7305739396888977145876) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1677860873) (lf 3162411) (lf 7453367404769078444074) (lf 1677860873)) (node (lf 127005875364007) (lf 7600896311467144855576) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843345) (lf 9298140911126400680014) (lf 1843345) (lf 1843345)) (node (lf 16175194319) (lf 6567707497755597504520) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784712) (lf 3539287) (lf 9002893914660080746552) (lf 1224996691971784712)) (node (lf 2007219) (lf 7600923335263932383260) (lf 2007219) (lf 2007219)) (node (lf 8120901719) (lf 1004406080392364044) (lf 8120901719) (lf 8120901719)) (node (lf 2040053) (lf 8560172030501967134728) (lf 2040053) (lf 2040053))) (node (node (lf 14429642887) (lf 85766403620892) (lf 9003056054142271029322) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 981897974504865832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 828755794152849450) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 8707691942095406694412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682637) (lf 9150449830861283524624) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 1135039055815114796) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1004413780866187334) (lf 16577781927) (lf 16577781927)) (node (lf 8657969249) (lf 8560181044298291658772) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7231952430489609371686) (lf 1138821)) (node (lf 1564833) (lf 7084252369413516525592) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 9150566945342316298294) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136355549880548) (lf 1099000918181838922) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 13624254603) (lf 3440955) (lf 8117396152626348228658) (lf 13624254603)) (node (lf 129205167055019) (lf 8265123213309972791320) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443482323) (lf 9298276025712291807322) (lf 16443482323) (lf 16443482323)) (node (lf 1974511) (lf 9002758780282980319240) (lf 1974511) (lf 1974511))) (node (node (lf 10403094675) (lf 3260771) (lf 8560172059089269456956) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 9150593952646429409308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978123) (lf 1004400583371014164) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440393785) (lf 8707908112678497615880) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88520954912905) (lf 6862873421732043227152) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980123837) (lf 837765192095219756) (lf 16980123837) (lf 16980123837)) (node (lf 9445746397716005191840) (lf 1062972119552196658) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139104664527037) (lf 8707836057283482812428) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122437) (lf 3490065) (lf 7969885243834116915238) (lf 1122437)) (node (lf 2214797329) (lf 1008889885857480728) (lf 2214797329) (lf 2214797329)) (node (lf 13624713357) (lf 9150593969139103825978) (lf 13624713357) (lf 13624713357)) (node (lf 1941613) (lf 1044956066809110620) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997286160605188) (lf 3293509) (lf 8707746006181656166450) (lf 9887652997286160605188)) (node (lf 16040452263) (lf 963856087935942684) (lf 16040452263) (lf 16040452263)) (node (lf 990910679371776148) (lf 828737102455177224) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16846332147) (lf 7969795155348894924808) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321931657363) (lf 3539313) (lf 8707908141265799938108) (lf 86321931657363)) (node (lf 12953526455) (lf 837765192095219752) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 1044916484390510612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456441) (lf 6936723446222775697420) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959660571) (lf 9297861653864642740240) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1008908577555300396) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 1004410481660166204) (lf 1876069) (lf 1876069)) (node (lf 974959) (lf 7969759133148945661972) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 7453313361573549899818) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 8264925054926368129048) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12322920488879339913230) (lf 8855446067257749012544) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135039063399416036) (lf 6789032397843495747592) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745239183) (lf 3457359) (lf 7305757431078695960632) (lf 11745239183)) (node (lf 12282388627) (lf 1134992876326191132) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 1098953083654496264) (lf 135804250415255) (lf 135804250415255)) (node (lf 1675407238955417700) (lf 7305757404690416893960) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1677910023) (lf 3473789) (lf 8707854102468317904964) (lf 1677910023)) (node (lf 103916399648939) (lf 1008908577555300392) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 1004413778718703654) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 8117369110137863028748) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 1116971880478507024) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 981902372551442476) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1004418178778546244) (lf 7449944167) (lf 7449944167)) (node (lf 2023615) (lf 7231970434992514236436) (lf 2023615) (lf 2023615)))) (node (node (node (lf 84122371432581) (lf 3326251) (lf 9002893906963499352106) (lf 84122371432581)) (node (lf 126455515504774) (lf 7896071238244798824472) (lf 126455515504774) (lf 126455515504774)) (node (lf 63228026216531) (lf 9150666037728258162766) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911055) (lf 7305577260705321746440) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 3490139) (lf 8707755016679445807160) (lf 88520417976457)) (node (lf 1515669) (lf 8855301932278463594524) (lf 1515669) (lf 1515669)) (node (lf 6510288921) (lf 1004411577950584844) (lf 6510288921) (lf 6510288921)) (node (lf 8121147479) (lf 7969885227341442498568) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346069) (lf 131948912074792) (lf 9003056064037875679324) (lf 48929945346069)) (node (lf 68723839311931) (lf 1135020364117164072) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 1004418177033715754) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 7969840193544191967244) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414157133615939724) (lf 8265105194513416765456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575395639430) (lf 9150449847353957941294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 1004423676470984774) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050865) (lf 8560262109091584475156) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8707691956389057855526) (lf 1204359)) (node (lf 1564827) (lf 8264843990133075312664) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 9150666024534118629430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 1044957723190165586) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3350935) (lf 7305757427780161077298) (lf 13624500363)) (node (lf 128655344099466) (lf 8855446045267516456984) (lf 128655344099466) (lf 128655344099466)) (node (lf 16443400341) (lf 9298276037806919712880) (lf 16443400341) (lf 16443400341)) (node (lf 1974509) (lf 7231889363602151653384) (lf 1974509) (lf 1974509))) (node (node (lf 12013756563) (lf 3178861) (lf 8560181066288524214332) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9298275991627431346204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 882786897200971796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528306077753) (lf 6272559594774731063308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119307280490633) (lf 8043465042451602014224) (lf 119307280490633) (lf 119307280490633)) (node (lf 532543) (lf 1008901980485435436) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1004410481391730744) (lf 876647) (lf 876647)) (node (lf 9445872513900345000124) (lf 8707908114877520871436) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1220741) (lf 3277077) (lf 9002983976757023670310) (lf 1220741)) (node (lf 6509830161) (lf 783709901133545496) (lf 6509830161) (lf 6509830161)) (node (lf 1941701) (lf 9298276008120105762874) (lf 1941701) (lf 1941701)) (node (lf 13429788193594314408036) (lf 1098999263142862940) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3375433) (lf 8560235103986494619698) (lf 10537246853)) (node (lf 12953444497) (lf 1116978477548240924) (lf 12953444497) (lf 12953444497)) (node (lf 1098999269854576788) (lf 882780300131205128) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577880243) (lf 9002812823478508863496) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 3309941) (lf 8117459212916736180292) (lf 10537312403)) (node (lf 136902151184567) (lf 1116988373152940072) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 1099000914557960212) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641107641) (lf 8707610877302113878028) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361547) (lf 927820693310341136) (lf 10537361547) (lf 10537361547)) (node (lf 12953559201) (lf 927847081589604396) (lf 12953559201) (lf 12953559201)) (node (lf 7852630117) (lf 1004418178241675324) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 7231925398996240449556) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1122313) (lf 3490079) (lf 8707691958588081111082) (lf 1122313)) (node (lf 1876101) (lf 7084369463003828371480) (lf 1876101) (lf 1876101)) (node (lf 16040714383) (lf 9298239982621621616704) (lf 16040714383) (lf 16040714383)) (node (lf 7584211023) (lf 7748263089678137262088) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3227987) (lf 8707709980683172020280) (lf 13892706439)) (node (lf 1089973376620322962) (lf 8264961085922410414108) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8191327264458147414166) (lf 860278797688422412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549875) (lf 8117414143935113560072) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838921751) (lf 3383707) (lf 9003074065242245660740) (lf 5838921751)) (node (lf 138001394393259) (lf 927847081589604392) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843421) (lf 1004423674323501094) (lf 1843421) (lf 1843421)) (node (lf 16980599019) (lf 6936804511016068513804) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 8264961079325340647440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1876165) (lf 1008926169741606956) (lf 1876165) (lf 1876165)) (node (lf 6912794663) (lf 1004423676336767044) (lf 6912794663) (lf 6912794663)) (node (lf 2105473) (lf 8560136008302017871892) (lf 2105473) (lf 2105473)))) (node (node (node (lf 83572078723204) (lf 3506479) (lf 7969903260431649685546) (lf 83572078723204)) (node (lf 57728185999399) (lf 9150449835259330035736) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512451469747699730) (lf 9150566962934502342742) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1974385) (lf 8117233999950018412552) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 3277149) (lf 8560262128882793775160) (lf 10805715081)) (node (lf 2007189) (lf 8043708243428550230044) (lf 2007189) (lf 2007189)) (node (lf 16711885015) (lf 1004421473555382284) (lf 16711885015) (lf 16711885015)) (node (lf 7986667575) (lf 9002902895471056437256) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846089) (lf 131948912074796) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738221912093) (lf 1135024762163740712) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 1044957720505810986) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 9002857861673805905932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 9298140877041540218896) (lf 270351) (lf 270351)) (node (lf 4765294601) (lf 8855446057362144362542) (lf 4765294601) (lf 4765294601)) (node (lf 8121098345) (lf 1098987168514957382) (lf 8121098345) (lf 8121098345)) (node (lf 17249018081) (lf 6789167522324991524902) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 286725) (lf 9482761497348356702400) (lf 8560054953404329705510) (lf 286725)) (node (lf 188431) (lf 9298239956233342550032) (lf 188431) (lf 188431)) (node (lf 5973254153) (lf 8043645207327418089526) (lf 5973254153) (lf 5973254153)) (node (lf 136905372803303) (lf 1004421477716131914) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3326259) (lf 8707836073776157229098) (lf 2885787659)) (node (lf 10920940896786378440712) (lf 9150512885654113337368) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16309248211) (lf 9150666042126304673878) (lf 16309248211) (lf 16309248211)) (node (lf 1657386792662171752) (lf 6567788562548890320904) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 3408225) (lf 8707908139066776682552) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 8265105201110486532124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 1062926485121916940) (lf 16711950553) (lf 16711950553)) (node (lf 16577880279) (lf 9002956938666584981512) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107194376) (lf 1117012567442522202) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953559227) (lf 1080987063388209192) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600517664) (lf 1004410480989077554) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139105067245805) (lf 8560172032700990390284) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3260685) (lf 8707709970787567370278) (lf 1409359877)) (node (lf 1826959) (lf 783709901133512728) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 9150449853951027707962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 990910671653404760) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559941) (lf 3506497) (lf 8707709977384637136946) (lf 15944059559941)) (node (lf 1433647) (lf 9298275989428408090648) (lf 1433647) (lf 1433647)) (node (lf 14564237461) (lf 1004379691844468744) (lf 14564237461) (lf 14564237461)) (node (lf 8255348851) (lf 8560054936911655288840) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944596496389) (lf 3285391) (lf 8560235109484052758588) (lf 15944596496389)) (node (lf 31339772715033) (lf 113254932512808) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 1004413777510744084) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950812216) (lf 7453151215494289850380) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6789122479188201341064) (lf 702640709391581200) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564859) (lf 963870381587218476) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1004421476508172344) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 7969741118750436147220) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2617368583) (lf 3473689) (lf 7231925411090868355114) (lf 2617368583)) (node (lf 15100813469) (lf 963853888912719896) (lf 15100813469) (lf 15100813469)) (node (lf 15906611397) (lf 9298086860234290741312) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091627) (lf 1099005867393450088) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154255887) (lf 3195211) (lf 8560280139982768406578) (lf 3154255887)) (node (lf 131954281660560) (lf 864776894657429532) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151126) (lf 1004418174752014344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 7748461248061741924360) (lf 2007157) (lf 2007157))) (node (node (lf 1253525) (lf 3473785) (lf 8560199085085080240196) (lf 1253525)) (node (lf 136902151184537) (lf 1008906378532012072) (lf 136902151184537) (lf 136902151184537)) (node (lf 1567320846287716380) (lf 1004403883113906214) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445854497302812360920) (lf 7969759128750899150860) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698373275) (lf 1116971880478474256) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 1116998268757737516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638241477) (lf 1062972120223285308) (lf 15638241477) (lf 15638241477)) (node (lf 2105535) (lf 9002812830075578630164) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1140924421) (lf 3326247) (lf 8117414162626811232298) (lf 1140924421)) (node (lf 88859811084653856798556166) (lf 9150404799263056248856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079631) (lf 9298122896727891165262) (lf 16175079631) (lf 16175079631)) (node (lf 7449731119) (lf 9002641686692668473352) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 3424599) (lf 8117450199120411656248) (lf 10035172900632860393480)) (node (lf 12685041813) (lf 8855274910680699322396) (lf 12685041813) (lf 12685041813)) (node (lf 6510288983) (lf 1004400582834143244) (lf 6510288983) (lf 6510288983)) (node (lf 16980582645) (lf 7453367386077380771848) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159251) (lf 1080947480969109528) (lf 8707908146763358076998) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 1116998268757737512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 1098983323579875366) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250203) (lf 7969822179145682452492) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730843) (lf 8043645186436697161744) (lf 121508719730843) (lf 121508719730843)) (node (lf 5839052807) (lf 1117015860944044076) (lf 5839052807) (lf 5839052807)) (node (lf 16040911047) (lf 1098986069003329604) (lf 16040911047) (lf 16040911047)) (node (lf 8658034801) (lf 8560172037099036901396) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 7305712385186817523750) (lf 286739)) (node (lf 1319067) (lf 6420169582758764707864) (lf 1319067) (lf 1319067)) (node (lf 1477237858288304136) (lf 9298023804341949300790) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 131957033582820) (lf 1044957722653294666) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9597722763) (lf 3522871) (lf 6936804531906789441586) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 8855401009271242670104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443449555) (lf 9150593986731289870426) (lf 16443449555) (lf 16443449555)) (node (lf 132507192107241) (lf 7969741112153366380552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422773267) (lf 3514795) (lf 7453367414664683094076) (lf 3422773267)) (node (lf 100617327796375) (lf 9150566931048665137180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570648) (lf 747678908379611156) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577650871) (lf 8560280116893024223240) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462601) (lf 684626310882066448) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091067) (lf 1135039055815114792) (lf 16980091067) (lf 16980091067)) (node (lf 15101305049) (lf 990889780932476978) (lf 15101305049) (lf 15101305049)) (node (lf 141304224719037) (lf 8560181039900245147660) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630683653) (lf 3408145) (lf 8560172046994641551398) (lf 4630683653)) (node (lf 2214830097) (lf 927825091356852248) (lf 2214830097) (lf 2214830097)) (node (lf 1663117) (lf 8265105217603160948794) (lf 1663117) (lf 1663117)) (node (lf 16846250187) (lf 1062972122102333528) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652990688889487364) (lf 3195205) (lf 7748515314347014651954) (lf 9887652990688889487364)) (node (lf 11745452175) (lf 837755296490520604) (lf 11745452175) (lf 11745452175)) (node (lf 16443482261) (lf 1004393985495842824) (lf 16443482261) (lf 16443482261)) (node (lf 8255332403) (lf 6936777487219280986120) (lf 8255332403) (lf 8255332403))) (node (node (lf 1243006692703223812) (lf 3457393) (lf 8560280145480326545468) (lf 1243006692703223812)) (node (lf 66524816023593) (lf 131948911886376) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 1004421474092253204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 6272640659568023879692) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7969822190145161576584) (lf 8043483056850111528976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11806208975238779568160) (lf 1135007169977434156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 1062972119954849848) (lf 1990887) (lf 1990887)) (node (lf 1007735) (lf 6936741465019331723284) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 9002812842170206535722) (lf 11208302727)) (node (lf 12953329809) (lf 1134990677302935576) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 8265123235300205346880) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 6124949611188743929864) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301985295) (lf 3342667) (lf 9003056040948131495986) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 1008892084880769052) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311441748119) (lf 1044957718224109576) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936103172250681444) (lf 8707691939896383438856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220741) (lf 3391869) (lf 8560262135479863541828) (lf 1220741)) (node (lf 33539064487963) (lf 864793387331960872) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103322218715) (lf 882796792805621798) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302006923448) (lf 7231925394598193938444) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237069845) (lf 963849490866208784) (lf 51129237069845) (lf 51129237069845)) (node (lf 680003) (lf 1080977167783411756) (lf 680003) (lf 680003)) (node (lf 2007269) (lf 909834883244310596) (lf 2007269) (lf 2007269)) (node (lf 2056383) (lf 8117396136133673811988) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2751602697) (lf 3244331) (lf 7969876238833885413418) (lf 2751602697)) (node (lf 127005338427527) (lf 8264979098121896673304) (lf 127005338427527) (lf 127005338427527)) (node (lf 1974417) (lf 8855446074954330406990) (lf 1974417) (lf 1974417)) (node (lf 16175194287) (lf 6789068426640514777096) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971768328) (lf 3359067) (lf 7969885253729721565240) (lf 1224996691971768328)) (node (lf 1548473) (lf 7896071240443822080028) (lf 1548473) (lf 1548473)) (node (lf 5973401625) (lf 882782499154460684) (lf 5973401625) (lf 5973401625)) (node (lf 16980549861) (lf 8707745983091911983112) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429905047) (lf 981870486713819164) (lf 8707908156658962727000) (lf 14429905047)) (node (lf 1548349) (lf 1008919572671741992) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 1004403883382341674) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 9002839847275296391180) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 9298023783451228373008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575865442498) (lf 1135043453861691436) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959)) (node (lf 8657969217) (lf 9002902902068126203924) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 7453313359374526644262) (lf 1204357)) (node (lf 1826977) (lf 7600761203478323494936) (lf 1826977) (lf 1826977)) (node (lf 12175256455500754599946) (lf 8855446061760190873654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 1004421478253002834) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3506491) (lf 8560118010396182773810) (lf 11476787339)) (node (lf 102266259726474) (lf 8855419023669752184856) (lf 102266259726474) (lf 102266259726474)) (node (lf 14832787605) (lf 9150666047623862812768) (lf 14832787605) (lf 14832787605)) (node (lf 16175177961) (lf 6567806576947399835656) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161191059) (lf 3309923) (lf 8707746011679214305340) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 9298167905236374257692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 1004403881905946644) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122665) (lf 9003056017858387312648) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715631349909) (lf 7084234350616960499728) (lf 101715631349909) (lf 101715631349909)) (node (lf 139101174472861) (lf 864786790262095916) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 1098983324385181746) (lf 843877) (lf 843877)) (node (lf 139104127525053) (lf 9002983962463372509196) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 8560181054193896308774) (lf 13221568645)) (node (lf 4362346521) (lf 1080947480969150488) (lf 4362346521) (lf 4362346521)) (node (lf 15906611403) (lf 9298167921729048674362) (lf 15906611403) (lf 15906611403)) (node (lf 68726792478765) (lf 1044957723861254236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10537246859) (lf 3342661) (lf 9002893911361545863218) (lf 10537246859)) (node (lf 96218744414351) (lf 981870486713860124) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854691476) (lf 1004403881100640264) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662547) (lf 8117369107938839773192) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876947) (lf 3178869) (lf 9003056046445689634876) (lf 10268876947)) (node (lf 12416639129) (lf 927837185984806952) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 1044957719029415956) (lf 1810525) (lf 1810525)) (node (lf 136905775325369) (lf 7231871351402665394188) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107144219) (lf 79167790317584) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 1080966172666970156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 1004411581171810364) (lf 7315726437) (lf 7315726437)) (node (lf 974943) (lf 8117333085738890510356) (lf 974943) (lf 974943)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 7969822195638356869162) (lf 11208417415)) (node (lf 319523) (lf 8855220865286147522584) (lf 319523) (lf 319523)) (node (lf 13893198023) (lf 9150593972437638709312) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 6936606350433440595976) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3490127) (lf 7969840217733447778360) (lf 11745222795)) (node (lf 16308953267) (lf 7895990175650529263644) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 1099000913752653832) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675407239156768868) (lf 7453331357280361742344) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 3691192343) (lf 3506557) (lf 9003002007648207601732) (lf 3691192343)) (node (lf 103916399648923) (lf 1080966172666970152) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 1004418176765280294) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 8560090967907697573900) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 1134986279256424464) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 1008923970718318636) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 972885278027612228) (lf 7986815079) (lf 7986815079)) (node (lf 1958079) (lf 7305757411287486660628) (lf 1958079) (lf 1958079)))) (node (node (node (lf 684626317392527492) (lf 3359023) (lf 7453376411968333201450) (lf 684626317392527492)) (node (lf 126456052375686) (lf 8043645190834743672856) (lf 126456052375686) (lf 126456052375686)) (node (lf 50033618214931) (lf 9298276019115222040654) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911023) (lf 7453151213295266594824) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 3539291) (lf 9002902921859335503928) (lf 9731940489)) (node (lf 2007225) (lf 9150449837458353291292) (lf 2007225) (lf 2007225)) (node (lf 66526963769369) (lf 909804096918732812) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 8117459179931387346952) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 100059182366755) (lf 9003074085033454960744) (lf 31337759285257)) (node (lf 33539064438813) (lf 1008923970718318632) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 1004421475568648234) (lf 778327) (lf 778327)) (node (lf 70926889558109) (lf 8117414146134136815628) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117414155484147122316) (lf 8855401004873196158992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 8265069182209072152622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161895) (lf 1044957722384859206) (lf 7584161895) (lf 7584161895)) (node (lf 17249050849) (lf 8707836061681529323540) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204363) (lf 3260681) (lf 9002839861568947552294) (lf 1204363)) (node (lf 1826971) (lf 8855139800492854706200) (lf 1826971) (lf 1826971)) (node (lf 14698537163) (lf 9298276005921082507318) (lf 14698537163) (lf 14698537163)) (node (lf 7449960523) (lf 1062964968028889170) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7748479285549995622450) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 9150593950447406153752) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832836805) (lf 122605479125012) (lf 14832836805) (lf 14832836805)) (node (lf 1974505) (lf 7305676339897124077576) (lf 1974505) (lf 1974505))) (node (node (lf 14161240211) (lf 3244397) (lf 9002902924058358759484) (lf 14161240211)) (node (lf 1515577) (lf 95660598984744) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 1004410478975811604) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528305946681) (lf 6567707499954620760076) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101715631349897) (lf 8264825971336519286800) (lf 101715631349897) (lf 101715631349897)) (node (lf 516155) (lf 1080959575597105196) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1004411580903374904) (lf 942183) (lf 942183)) (node (lf 9445872513899808129212) (lf 9003056020057410568204) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1613957) (lf 3293461) (lf 8560280133385698639910) (lf 1613957)) (node (lf 6510092321) (lf 819738698689380376) (lf 6510092321) (lf 6510092321)) (node (lf 1613965) (lf 7896134310629814681664) (lf 1613965) (lf 1613965)) (node (lf 13429734148749317144620) (lf 1099000919389798492) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 702640716170477700) (lf 3424585) (lf 8707809056576439468082) (lf 702640716170477700)) (node (lf 16174817455) (lf 1134992876326158364) (lf 16174817455) (lf 16174817455)) (node (lf 1761367) (lf 1004410478170505224) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 6936804508817045258248) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537345173) (lf 3252619) (lf 8560181070686570725444) (lf 10537345173)) (node (lf 136901614297241) (lf 1135002771930857512) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057693) (lf 860280998456541222) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185305) (lf 9002758782482003574796) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550643867) (lf 963849490866176016) (lf 12550643867) (lf 12550643867)) (node (lf 17248559293) (lf 963875879145439276) (lf 17248559293) (lf 17248559293)) (node (lf 7315693637) (lf 990895278490615868) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 7453286327881157722132) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13745036271623) (lf 3522847) (lf 9002839863767970807850) (lf 13745036271623)) (node (lf 1867908) (lf 7600878297068635340824) (lf 1867908) (lf 1867908)) (node (lf 8781650092016033906830) (lf 9298276011418640646208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 7969624018563054534664) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3277139) (lf 9002857885863061717048) (lf 13892968591)) (node (lf 1515699) (lf 9150404801462079504412) (lf 1515699) (lf 1515699)) (node (lf 9076798002144061571222) (lf 747674510333100044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549875) (lf 8560136001704948105224) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893331) (lf 3408255) (lf 8560262136579375169606) (lf 10268893331)) (node (lf 102816351084699) (lf 963875879145439272) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386013) (lf 1044940128051331110) (lf 16980386013) (lf 16980386013)) (node (lf 16980599003) (lf 7231952416195958210572) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 9150404794865009737744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613957) (lf 1080983764853276716) (lf 1613957) (lf 1613957)) (node (lf 16040927463) (lf 1044942872669577284) (lf 16040927463) (lf 16040927463)) (node (lf 8658067577) (lf 8707709960891962720276) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 83572548509830) (lf 3162419) (lf 8560199070791429079082) (lf 83572548509830)) (node (lf 57727112241161) (lf 9298023787849274884120) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668770955282) (lf 9298140915524447191126) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 62129856946281) (lf 8559955857719852957704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715081) (lf 3293533) (lf 8707836081472738623544) (lf 10805715081)) (node (lf 1098981675520901268) (lf 8265069172313467502620) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14564384921) (lf 990868890211549196) (lf 14564384921) (lf 14564384921)) (node (lf 16712130803) (lf 7748542312855034740744) (lf 16712130803) (lf 16712130803))) (node (node (lf 84626873552489231146975240) (lf 138546787147820) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311917) (lf 1008926169741606952) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827031) (lf 1062942977796333610) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 7305793435686459179020) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 8855446040869469945872) (lf 778273) (lf 778273)) (node (lf 7047159879) (lf 9150593962542034059310) (lf 7047159879) (lf 7047159879)) (node (lf 66528037642281) (lf 1099000917913403462) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018049) (lf 6936741474914936373286) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 8707628905994274553894) (lf 548869)) (node (lf 516119) (lf 9298275985030361579536) (lf 516119) (lf 516119)) (node (lf 7046995977) (lf 8265006136212335362102) (lf 7046995977) (lf 7046995977)) (node (lf 136905372803301) (lf 990902975072010314) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033271307) (lf 3359031) (lf 9002983978956046925866) (lf 5033271307)) (node (lf 1333122668064743432) (lf 9298086838244058185752) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 8929206034056095482002) (lf 9298239994716249522262) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200723052) (lf 6789149491433807593480) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1812111379) (lf 3440993) (lf 9003056044246666379320) (lf 1812111379)) (node (lf 101717107957927) (lf 8855401011470265925660) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272217) (lf 1098955282677751820) (lf 15101272217) (lf 15101272217)) (node (lf 16577880247) (lf 8560262102494514708488) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122774184073) (lf 1135043453861691459) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557187741) (lf 1117015860944044072) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095537184) (lf 1004411580500721714) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067245757) (lf 8707745985290935238668) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 7305793449980110340134) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 819738698689347608) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663173) (lf 9298023806540972556346) (lf 1663173) (lf 1663173)) (node (lf 15906726059) (lf 1004423677678944344) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3522881) (lf 9002857882564526833714) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 85764860084252) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443449493) (lf 666607518017028104) (lf 16443449493) (lf 16443449493)) (node (lf 7852679251) (lf 8707628889501600137224) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 3375473) (lf 8560262131081817030716) (lf 10182728842672787832836)) (node (lf 66524279136297) (lf 117653515894824) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855771) (lf 945837291984273428) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643491687329514818043960) (lf 7969660049559096819724) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7969714099905612644488) (lf 702640709660016656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564855) (lf 1008906378532012076) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 990893079467360312) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 8707610881700160389140) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 7453286339975785627690) (lf 4765048839)) (node (lf 10805780625) (lf 1008889885857513496) (lf 10805780625) (lf 10805780625)) (node (lf 14832672909) (lf 8043744292016778559552) (lf 14832672909) (lf 14832672909)) (node (lf 16175177963) (lf 1099008059235991647) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301739535) (lf 3244363) (lf 8707854092572713254962) (lf 5301739535)) (node (lf 16107700368) (lf 927827290380140572) (lf 16107700368) (lf 16107700368)) (node (lf 103367511432038939215052822) (lf 1004421473286946824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867123) (lf 7969822176946659196936) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312389) (lf 3506553) (lf 8707773037675025088580) (lf 10537312389)) (node (lf 1116998273120780440) (lf 1080963973643681832) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1567320846489067548) (lf 860290894061338662) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9445854497302812360888) (lf 8560054939110678544396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618171440365453450) (lf 1134986279256391696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 1135012667535654956) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 1099000917242314812) (lf 1908965) (lf 1908965)) (node (lf 2056439) (lf 6936804515414115024916) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2751537157) (lf 3424553) (lf 8560136020396645777450) (lf 2751537157)) (node (lf 88859811120682653817520134) (lf 9297978751853001097240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101190289) (lf 8265123242996786741326) (lf 15101190289) (lf 15101190289)) (node (lf 16175194347) (lf 6124985639985762959368) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224988445433233416) (lf 3473751) (lf 8560172056890246201400) (lf 1224988445433233416)) (node (lf 16443220147) (lf 9150422815860589019164) (lf 16443220147) (lf 16443220147)) (node (lf 66526963769431) (lf 1004403881369075724) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 7969876220142187741192) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 1080947480969371672) (lf 9003056051943247773766) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 1135012667535654952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2072797) (lf 1098969576328912934) (lf 2072797) (lf 2072797)) (node (lf 16846250171) (lf 8117396131735627300876) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 8265006115321614434320) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687948871) (lf 1135030259721961516) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 8658034785) (lf 8707745989688981749780) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7969795171841569341478) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 6715317487938654404632) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 8265069186607118663734) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 1062960569982378058) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10403029131) (lf 3359035) (lf 7231952437086679138354) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 9150548914451132366872) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14564352149) (lf 9298167939321234718810) (lf 14564352149) (lf 14564352149)) (node (lf 16175194349) (lf 8117315064743311228936) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570453523) (lf 3539297) (lf 7969876248729490063420) (lf 5570453523)) (node (lf 135801968418983) (lf 9298140883638609985564) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 1004393986301149204) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 8707854069482969071624) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119307280507017) (lf 684626311150501904) (lf 119307280507017) (lf 119307280507017)) (node (lf 139100906021021) (lf 1135043453861691432) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821465) (lf 1004423675128807474) (lf 17248821465) (lf 17248821465)) (node (lf 141304224653501) (lf 7969903243938975268876) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9463472261) (lf 3440913) (lf 8707745999584586399782) (lf 9463472261)) (node (lf 4362346525) (lf 963853888912687128) (lf 4362346525) (lf 4362346525)) (node (lf 14832722117) (lf 8855419042361449857082) (lf 14832722117) (lf 14832722117)) (node (lf 16846250155) (lf 1098997064119607384) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997286160605194) (lf 3227973) (lf 8117450195821876772914) (lf 9887652997286160605194)) (node (lf 16040452267) (lf 864776894657396764) (lf 16040452267) (lf 16040452267)) (node (lf 16443285653) (lf 1004396184519131144) (lf 16443285653) (lf 16443285653)) (node (lf 7718199347) (lf 7231925392399170682888) (lf 7718199347) (lf 7718199347))) (node (node (lf 1243008891726479364) (lf 3482023) (lf 8707854098070271393852) (lf 1243008891726479364)) (node (lf 66524816023577) (lf 136347495268392) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 990873288258060308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554777) (lf 6567788564747913576460) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7969822190145161560200) (lf 8264843985735028801552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11806492703664705601592) (lf 864793387331960876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 1099000916973879352) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 7231889370199221420052) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 6936804527508742930474) (lf 13355786375)) (node (lf 15100813457) (lf 7084333434206809341976) (lf 15100813457) (lf 15100813457)) (node (lf 12322920488879339946054) (lf 8855419045659984740416) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980517101) (lf 6272523563778688778248) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956875) (lf 3359055) (lf 9003074055346641010738) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 1080949679992438812) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804250415303) (lf 1062924286098661384) (lf 135804250415303) (lf 135804250415303)) (node (lf 1675407239156768882) (lf 9002839845076273135624) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1237015) (lf 3416479) (lf 8707836088069808390212) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 927843783054671912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1004410480183771174) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445854496202495295672) (lf 7748434228663000907788) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 18143888187405) (lf 1008885487811002384) (lf 18143888187405) (lf 18143888187405)) (node (lf 1614019) (lf 1117005965339246636) (lf 1614019) (lf 1614019)) (node (lf 1876165) (lf 1004413780731969604) (lf 1876165) (lf 1876165)) (node (lf 2023663) (lf 8560117993903508357140) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2751668233) (lf 3260715) (lf 8117450191423830261802) (lf 2751668233)) (node (lf 100067236438150) (lf 8855274908481676066840) (lf 100067236438150) (lf 100067236438150)) (node (lf 131956429406352) (lf 9150593980134220103758) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943823) (lf 6936642379230459625480) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956873) (lf 3391835) (lf 8117459206319666413624) (lf 9731956873)) (node (lf 12685090965) (lf 8043645193033766928412) (lf 12685090965) (lf 12685090965)) (node (lf 66526426882073) (lf 1004410478438940684) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549861) (lf 9002893888271801679880) (lf 16980549861) (lf 16980549861))) (node (node (lf 7896026202252887867526) (lf 2953117731) (lf 9003056061838852423768) (lf 7896026202252887867526)) (node (lf 35738222026797) (lf 1080977167783411752) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 882798991828877354) (lf 1826911) (lf 1826911)) (node (lf 68727732084845) (lf 7231970430594467725324) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117288054694580748428) (lf 8265069165716397735952) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 963883583311200390) (lf 8855256906177794457646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 1004421477447696454) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8657838145) (lf 8117477200926966628372) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 7969822193439333613606) (lf 1597573)) (node (lf 1269911) (lf 7895909108658213191704) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 9150593966940080570422) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449976939) (lf 990907373118521426) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3522875) (lf 8707691962986127622194) (lf 11476885643)) (node (lf 128655344124075) (lf 9150566928849641881624) (lf 128655344124075) (lf 128655344124075)) (node (lf 16443400389) (lf 9298240000213807661152) (lf 16443400389) (lf 16443400389)) (node (lf 16175177961) (lf 6789167505832317108232) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 3342691) (lf 9002893916859104002108) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9150666010240467468316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 860290892853379092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122617) (lf 9003074032256896827400) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 119307817394325) (lf 7600743184681767469072) (lf 119307817394325) (lf 119307817394325)) (node (lf 16980091037) (lf 927837185984806956) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 8560280119092047478796) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 8560262118987189125158) (lf 10000375941)) (node (lf 6509830169) (lf 1116976278524985368) (lf 6509830169) (lf 6509830169)) (node (lf 15906463885) (lf 9150666026733141884986) (lf 15906463885) (lf 15906463885)) (node (lf 68727060930605) (lf 1062970465587028060) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720901) (lf 3162439) (lf 8560181060790966075442) (lf 86321394720901)) (node (lf 131403384971431) (lf 1008892084880736284) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098997070428668052) (lf 846751503112175624) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443662515) (lf 8560090965708674318344) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 3228021) (lf 7453376426261984362564) (lf 10268876947)) (node (lf 16711622839) (lf 1008901980485435432) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 1062930883168428052) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 7969741114352389636108) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 819734300642836496) (lf 6107389979) (lf 6107389979)) (node (lf 12953559225) (lf 1116994970222805036) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 909830485197799484) (lf 7852597349) (lf 7852597349)) (node (lf 909407) (lf 8560054943508725055508) (lf 909407) (lf 909407)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 8117396148228301717546) (lf 13355901063)) (node (lf 352291) (lf 9150368770466037219352) (lf 352291) (lf 352291)) (node (lf 16040714439) (lf 9298167925027583557696) (lf 16040714439) (lf 16040714439)) (node (lf 7584211051) (lf 7231754255613330292744) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 3539279) (lf 8117414170323392626744) (lf 13892706443)) (node (lf 12550824083) (lf 7084369465202851627036) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 666609717040283660) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 7748479262460251439112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 3539325) (lf 8707908145663846449220) (lf 5838675991)) (node (lf 138001394393267) (lf 1116994970222805032) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 1004421475300212774) (lf 16980353243) (lf 16980353243)) (node (lf 8255135803) (lf 8707664920497642422284) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 7895990169053459496976) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 1080981565829988396) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1004421477313478724) (lf 7047274567) (lf 7047274567)) (node (lf 1827007) (lf 7969840197942238478356) (lf 1827007) (lf 1827007)))) (node (node (node (lf 684626317392527492) (lf 3408175) (lf 8560181056392919564330) (lf 684626317392527492)) (node (lf 1035927981531652230) (lf 8265006119719660945432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12470512453668972421186) (lf 8265123247394833252438) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16040714415) (lf 7748299118475156291592) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940489) (lf 3178845) (lf 8117477220718175928376) (lf 9731940489)) (node (lf 1548437) (lf 9298023790048298139676) (lf 1548437) (lf 1548437)) (node (lf 8120901657) (lf 945832893937762316) (lf 8120901657) (lf 8120901657)) (node (lf 7986896983) (lf 8560181037701221892104) (lf 7986896983) (lf 7986896983))) (node (node (lf 48929945329673) (lf 100060054863916) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860077) (lf 1080981565829988392) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 990885382885965866) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 8560136003903971360780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615890572) (lf 9150548910053085855760) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5973270597) (lf 9150512897748741242926) (lf 5973270597) (lf 5973270597)) (node (lf 66528037642341) (lf 1062958370959122502) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050817) (lf 8707908119275567382548) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 873778601320824964) (lf 3293449) (lf 7231970444888118886438) (lf 873778601320824964)) (node (lf 1237135) (lf 9150287705672744402968) (lf 1237135) (lf 1237135)) (node (lf 15772278987) (lf 7600923351756606799930) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 1062972121699680338) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3408193) (lf 7969840214434912895026) (lf 1155085)) (node (lf 59927477723179) (lf 9298167903037351002136) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482329) (lf 122610042732607) (lf 16443482329) (lf 16443482329)) (node (lf 2105585) (lf 7453250292487068925960) (lf 2105585) (lf 2105585))) (node (node (lf 14161436819) (lf 3260781) (lf 7969903270327254335548) (lf 14161436819)) (node (lf 35737953558569) (lf 100059182366760) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 891794096455729172) (lf 138003542139083) (lf 138003542139083)) (node (lf 66527500640313) (lf 6789068428839538032652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 119307817394313) (lf 8855121781696298680336) (lf 119307817394313) (lf 119307817394313)) (node (lf 516151) (lf 1135002771930857516) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1004413779926663224) (lf 942187) (lf 942187)) (node (lf 9335178535360133824700) (lf 6272640663966070390804) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3326229) (lf 8707908129171172032550) (lf 1105927)) (node (lf 10805813401) (lf 837753097467297816) (lf 10805813401) (lf 10805813401)) (node (lf 1941725) (lf 8043708263219759530048) (lf 1941725) (lf 1941725)) (node (lf 13429788193594314407980) (lf 1062977062656868447) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1171471) (lf 3457353) (lf 8560262125584258891826) (lf 1171471)) (node (lf 12886327440) (lf 783712100156801052) (lf 12886327440) (lf 12886327440)) (node (lf 48934106587207) (lf 1004411577682149384) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315699) (lf 7231952413996934955016) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537345173) (lf 3375481) (lf 8707755023276515573828) (lf 10537345173)) (node (lf 12953526425) (lf 837769590141796392) (lf 12953526425) (lf 12953526425)) (node (lf 1567320846489067610) (lf 860285396503117862) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303956185273) (lf 6789167508031340363788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698127515) (lf 981863889644093456) (lf 14698127515) (lf 14698127515)) (node (lf 12953526433) (lf 981890277923356716) (lf 12953526433) (lf 12953526433)) (node (lf 7852564549) (lf 1004423675799896124) (lf 7852564549) (lf 7852564549)) (node (lf 2105591) (lf 7748434233061047418900) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1140924423) (lf 3162407) (lf 7231970447087142141994) (lf 1140924423)) (node (lf 1368103) (lf 8043600154838469885976) (lf 1368103) (lf 1368103)) (node (lf 1843407) (lf 8265105228598277226574) (lf 1843407) (lf 1843407)) (node (lf 7449960527) (lf 8117197971152999383048) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842263877932630150) (lf 3293523) (lf 7305793459875714990136) (lf 7600842263877932630150)) (node (lf 12416606357) (lf 9297978754052024352796) (lf 12416606357) (lf 12416606357)) (node (lf 9076798002144061472918) (lf 1004393985764278284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007283) (lf 8707709954294892953608) (lf 2007283) (lf 2007283))) (node (node (lf 10268893319) (lf 3441023) (lf 8707836089169320017990) (lf 10268893319)) (node (lf 138001260109995) (lf 981890277923356712) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304989) (lf 1044957720237375526) (lf 15101304989) (lf 15101304989)) (node (lf 16980598971) (lf 7305739392490930634764) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 9150422809263519252496) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1117012562409111596) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1044957722250641476) (lf 16577798375) (lf 16577798375)) (node (lf 8658067569) (lf 7305793440084505690132) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 83572548509828) (lf 3227955) (lf 9002920928561263624234) (lf 83572548509828)) (node (lf 57728185999369) (lf 7896134288639582126104) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698602707) (lf 8855446079352376918102) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186217) (lf 8707529810309797806088) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187977) (lf 3342685) (lf 9002983986652628320312) (lf 1187977)) (node (lf 1499191) (lf 9150512887853136592924) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 1004423672578670604) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130791) (lf 8560199052099731406856) (lf 16712130791) (lf 16712130791))) (node (node (lf 84628054144109948558278664) (lf 981902372551442499) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311901) (lf 1080983764853276712) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 1099000916034355242) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 7453367388276404027404) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 9150593946049359642640) (lf 221207) (lf 221207)) (node (lf 5973270537) (lf 9150666020136072118318) (lf 5973270537) (lf 5973270537)) (node (lf 7584161833) (lf 945866978798223434) (lf 7584161833) (lf 7584161833)) (node (lf 17248952545) (lf 7231889380094826070054) (lf 17248952545) (lf 17248952545)))))))
set_option maxRecDepth 524288 in
private def p35881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c62bd85308b530f442d4528d8b9647aa8dec57d237947261d391c8a51704241669207025d4a260c09287920e210e4a1884290ab215410548679286219a92dc16324b6069a474c88b121a23a2444c94311114a160de81eca50722cc49d5281855a025414c527f907a24ea93ec5eb0bc61d1a325c6450c9616c22d4c0590bda0fd206ac0d901aa007a00bc0170b52097293dc033249e49e62d1825ca4ef178c8c89275802209d2939c1b303b549c62e0860e90a308c448781db11522142937c1db05460762924c23d249149b612381a4a4d71d7c1b2458b8ae2162a934c5e30c1d499e155827300320a52932c3a702c20c4a930c9071283250c4a04a5b94b649845158323144d498619783291681296e1988327065a296a73dd2611cf607540eb8e4a9cf739ec0e88e5ea4c7178c30552619cde39540e98edaa4bf287c5388375149549761598691058148862e79220a4ab1efc3e3879696932d2492a4bb7976e2bd4573836f15a1496e2be917d249e1c2426f525994f629c41b78a4aa49315c43f7858723de45ea5dbd249178a0dc45db4367874a0d9a605c20d042e0692439c89b10e52d26605832b06422d22605cb65064a302a92bc2150446069292aca65146e0c7c53d5253a49608fc10b81f0a4a3006c03a524f809a09d2926c5eb0bce1f62166c2590599492e11f81a4a4930dd41bd8c24a48f1d7c1b352458fee0f1240fc901103d490e2f18270a3370e8c1248393078921d68cd8874a48303141544369874a0da291fc1bd03e548f6318809b053548ee33a86710b6148e612b8085051d44e691c914d080244e2435c2a110d548e620383fb22b948de50f89a1014e292a91ad23502f605dc78f52359eca05d479352339d2e3eac0bb9054a4631f7c3c0522f82c61372916c02b07b148ae1068217034d48a612b808b051d0f662de83d890d716f430d83c704ae0214015886a91672404459483d920220f2913c3310da148961e381d32382471c911c8b5107f226c41f5221807a097290fc5ab0b5a1daa90ec5a50b4e1daa8bec5ed22f9486e2e085e30eb148663e687c904da0ae290bc3a3100609441e252158aea233c469895b125e20ac47380e903f2131a909c7f70f39484632e83a1018a0a9a494c94d129e24a21d9c7e1073608f41be83b2a41f197431b8686a41b1f8c1d8520b8ae21fac2c452098b761de43205207835e20da902c7590fe21f62901c3d10afe15f41fa487d8e661cfc3ec41af929621f20d5c1ab041e06ba900c11f090d0c0e1cf8302a3cf0e6c8f351ff87a2014c06e83f4a3fb256c43a51fb920a212e4a7884aa3f3058c0d651e58dea47923acc75b0eb216c25ccc20101d127364e682bb173147de0da8518a3eb197434451f38cba098415444858ec2121429751f18ae208f48f3858923df2294485c90d121547b62e391eb807209728f4c39f063e479e11e83b4a3cb0e7c130865d0552081418251e38eae06dc1a74767874a1d9c33387d8a3c315e42af8592a3b715ec1d287690fb107de371879a83eb07d410681f6a1ff168487f8640a38f042409740fba38e03ec76385cf0e9f101c871474b8e9e1efc3a551d98fe61e5a8eac8e312b621028e2c7770c8103ee07d85cf238a438a87fc91b12962442848c7770da5247630c863c901f072409740fba3aa173c87185cd0b6647647b2802b23b603ec404c3c707b103ee2e590fd0b5200cc00f810321fe16cc2d288ab115e2024407887d123a03ec171909104b21aa41678349053641548efc61b054218f207dc5cb21fa43fc86a80fb0ef218fa8eec1710259476e8ea85a90066007c33d80ff00ea0b1c09a9181049206a28ecd1d50b5200cc00f80f7017a01d409c918123af08fc0d440fba1aa16a4019801f0b9643f42d28da31b4a0a7c82a829905360ab407d82d705f947562e790e3009e0fe487651d3915e474649e891ca39f19ec16140f383d203cc05e51cd8b4a0a628e5c7790da503ee2d48031003e04440c980fb00e9204e40989390da521ae147886b101222ac1ec51c98e1a05b418b51c5a38a471e2e390faa38b006400984071d8e470e07f80789187230c4a588aaa38316fc01683d8a37f042c09751bd8e1a05b426e51bb8462082c2c3885312b6240a8dcc3cd0d4e042c23e51b78f0203ac4a6894f105920ee492883aa36b1cb439b87d8a367074c05951b18e5246be423890d128d46b61cf81550dea0c14394888712b624fa8d5c75d0a5d01fe04880bc80fb01fc008807ca35318248d3c7310e7a1f62321c05504e918fe32185970c7d469630c8640a3471d9c1b2411381220aac14c41118226044411351a190fa252c49a519f8b9609723d0c57f0cee11723cfc79f0f7a1e828cac00700024652432c161066a069240dc81b10c9463e8c7886aa33b1eec34489592337256c49351999296230a45bc809116d465e4a5886a9233058c11348dd90262372405c80b1231220640988809173202c45c51958c32105a8c9c8c7127a236a8c8c5c704b9463e4a5891aa31b171c2e785cb22ad232e34e860c902f205c465485f9296217a436c93d10d9462e2e385cf1f0946260769187921220c64978830a30b059c0b5801ea30705a40b2801ea303057c0ae801ea2ff0314075517d80b209d28bdc39b07650ad615a82949de70fe420384031de545e63e287bd037a0d9a8bbc23d0761) (ReplayFast.packedGroup 6 0x162a9b0c02b01614d7e23f852f0f8e13729aec0c50cba4832982c37f2609198e1bc8662a6b714f43f08588a6b324244968831120647f4062865d23ea253413e80eaa6af06cc9aac75506a14d4e3138296923315f448c53518fc645ec3c18939113d22fe45f8908a69f0a2c1a84915922a4d3647284c6a69701ac0755349837e4bda9a3c23d25294d160a7812102fd4d0e9648686a68308ec03584f3267f162c9438182829302ec0a481eea66f029c99b53178fda4c5a99ec843105d4cee03584f301da4ce68c3858aa66f031414580e924224cd68fe882aa667087c0d253318496164a997c3b1265b4b1c0c1532ba3060c62994c0cd08a54c9e31b920ca64b14f496f5323845e14f494a52df8462029c94792df1212080441880e8a643139498fc3e10df31bec0ad84c68cc71d540d9839d0a7a1f84118857112062414447884b12720d441a781db03ba1e0c3c08b49010a186c35481090c7a246c8cb81af12220a3416686f90cc6244a98ec161062d4b6e32d92daa637031c22984010d114c668bd92e701d14c5e97692cd0d0d4c560e28530a62706dc3ab8350a623077442680e8a61f01b48e2530d836e1462985c16106314a6e94d8588a613068c03e530782ae060a982c7e322f54c0e0df8530a60311fc29552ff80da03aa97ec5ed07e54bee0da853b25f31d4c28c49559182255297bc41d0a614b7e11892dea5eb08fc09f81eea5c74b8c22852e98fbe4ba494752c38eaa258432e828b124e47f444792c3054d4bce20e92f1838a1da4298468b8f9e137a342c68b0f4e1a12977c2310b114bb611792eaa5d324144848939125a4ba2975c7ed22f54ba63c187af0d0d4b9e41988a4a5cb1fbc8bd52e3881e112a970c6510dda1e5a96fd28f25bb47ec0ee52958fde4a5296dc0c708a14b6641880eaa5af1fac32d92c90d114b562e1860ea5a724b434452d183660772967c65b07c2114a966c8a712654b2e102817ea5934ae42c552c7908e2292962c3e108154b0e1008350a583490403c52bf8bfe4af632d8688a577162495cc90b12614ade8fb80eaa56b233c41552b38ab6164a958c0ff00f94abe12592aaa55b17fc8fa52ab8a0e164a954c66505514a9e2f1924e90d321a449952a581d647dc34452a383ba03b4426c83110994a8646e88b0a53f1d4c28b492992521e0a94ec58725371e0c94cc93912094a5e8c380eaa52b45ec452890b0b114a4e459885a90e721cc42e52418092012c1135225902a216a907c5c10c152e665cc81dca313462494749178416245a906c0e90d0e47de41a8932a3e300bc8f4c0bd23cb006403a51c7816a007a8e2c0c701d546ee3f091b38a7a161a8d6c897121d45de447834ea1230a241a84b498f0216ec3c14a5b8ae246ea4b1c32723c925863ef920e92bf00a48d9495d865246b24adc5bb2121253e2dd91c487370e6c8f8494d874249024a5ca5b1691250e1cd920c87b30f1c1ec493d805a4892497c57323ed24363f791e881e700bc0794901805a471a0fbc7f103ed0ed61cd83b4854f0e84153428f84ae0a3a146c2570519106e1e5841a91e708e48bf45898ae21622182c39f0609099e12a826684cb095413242a987420aa220bc3cb082d0b3e12c82ce91530e6c8bb43b187360ec21d7c39b075d0eb61cd83ac88f70f3423d43e987920fa223bc3cd08ed11e61e684788a3315cc28c44518aee114242bc8a910ad229e45488a6912f22a444b488d91522232434c8a910d120d6454883484172434105484f921a213a46ac90d11a9230648688f290672434419489b921a2302423c90d108d003e44d800e9133226c44c4829913620a2442c89b11092056480881491fb240447e48279202209a46fc90111bd24b6497892c91a724bc46948bf925e22fa472c94311c922f64a188bc9273253c4a648ef929e23ba448c94f1121244e4ad89129033256c40c48ed92b623b2471c95b11c5233e4ad88ce911f256c447488792b6221a492c925127123ee49288fa91f324f447c48c7927a231a411c93d104524464a58910900f252c40348d9929623623ddc9610f7525664ae87ba922f258c3dd491592be1eea489c9590f75168648985a0922324442d0485d922e168242dc9150b41082e42d820a90b32164105485790ba082a429c85704152066429820a801f20640074815902a003a408c811001d2036406800e900f201c007529188aa10921a7c39d069d0d461ce83508a3715cc28d45178ae6145a262c5750989130e2ba84c2898f15d4263444f8aee113a229c57708a510561e5841488330f2c20c44138796104a23ec3cd08f9161e2b885868b0715c42c145858ae21612935c3a524d546ae2bd91aaa48b0e8c922522f8afa48ba923c3a5248d466e19f919aa51f08ec90552298fde479a90cc61f2451036606c9218a4031b0490051c1878e47028f0c24523c1478e1ce91e2890b15ec24251a3874a468a15cc3a9057111762bf845c8a5715ec295442587a6109218ac3a706290c661d3831886370e9c18d436b874a0daa1b2c3a506c90d8e1d28362856b025415a448787aa121a1f9c3d107e513862be84e089bf15f426f44dd8afa1372189c3a706250c5e1d3831687eb0f441fa43f187a20fc21f6c3d107d90fbe1e883ee89b315f426c44db8afa136a1e2c3a30789164e2bc85928a6715ec299452f8af614ba296c57b0a59)) (q (ReplayFast.packedGroup 6 0xea493c8270a89f004412e4d4b852e352c14a544d8d521dec36954478f8a1f4ca22c6eb0e8d510e04280aca883186c48853638c3e105a445d363111550f627a8c76a6fb13a46464d6589de13d44f94d6193ee268427489fe9abb264419189949a9716ac00c82769a8f4df40ed4d43809e0fca69fc08b0c3e106269ec8b31011342e38c86d0975f0de45d74cab889207ba612c3971589300e08f86c105b52fce62c832918111f365f991ed17e6336c69e94411a860e943e283a70fa60e8c6ae87cd1a160bec17482f71aca1d1c69f8d470e362edc1a58c03027a309419092588f9b2fcc01c87cd149f173412e47cd949e3574a208d430f8a1f4c6b287470b6e1c6c6b28bf319b634f4a208d430f9a1f14910928d1a963584016943d1a7e0b8c6a38799053e29a63bc8bec949f2fcc1d483a3149e03d415f4a4f82422fcc66d8d3d2882350c11083a504260ea41d18cab034a05d45348a4f0516290266dc3a5075250c25f9d4411a860e943e287d307520e8ca2182f91aca511ca228cdb1aba1d1c38d8c2517e60a2c69e944b852e0a542d294498026097266dd44519b6510c17b8d0b00520be46b282e31a7e51046a1822104260e8c91091911a9600cc2df8cab034a50e40ba8a2aa88b336ca2182f71a1600a417c8d6505c634fca208d43288a50f2a23ccdb28860bdc685802905c634fc17c8d652882350c1d19445287a50e4591544585f235942df9446a887336ca208d43074a084c10d83a70746351ca21944505f6342c0f681d115822b0c562832306e62edc3728ad2a88b336c6a394432882350c109821b074e0e8ca228d0b03da07445608ac5063e2a9aa22cd6519b6510ca208d430f8a1f4c01d91911aba1d1c38d83a507462edca22813d1495510e151829d288551161d383a3178a0c845d5544185da0bd416e82f31a8e359469f8d0b2882336ca229447a442352aa22c1d10d5204241e38901106e20ec0d788b1059e48b41a594439ac250fc69e544187520e8c07c82bea87f0e941d49352a87b1aa4084943d059a220c0d7883d126a04b419786d0a87b0c8c1909436a87749fc09654398d520424a1c82cd110606bc41e8935244f489c0965439864a0c9ca1bc12d24fe1b42a1ac085016150ce1a5861b247150c60488294a85f17841f9542d8d5e043c23d542b924a1b42a14c6a90da123a647484c6a7fb13bc9fe5427873a1d54489542584724c6235dc6bf0d75508e3aa8782a8431b6c376923aa83f1bcc2758720a757058c0d348e78476031c9d5858a91a702e412081f28f4f031c47388e311a6240c22987a72805507611b81811086241c2c5541b838a1da429754198fe21b8c3a452998fc24a62a0bc7fb0e91505611b806b0309504e2af87fb2811504697383b4a81f06cca06c755069d502e3f085370b1150261228592a5671fec95954078fde500aa02c22d1206242440c8831039603929bdc23b26f5500e11d858aa8031bec0ad8304a7ff14f40ee53fd82ae1bcc26253fb9112224a3ddc681125a1eea9fcc3770a6e44ba9fbca390c6e28d29fac9071212250449687290f661a029f9d183003e0b4c18b53f18cb61a1a9f7cecd02ee3f4296ec231036a14e496e8586a7a30ca49e853ed8652055437a8304a7d74fac882871d22e94fae38c871f22114fa62fd8b84a7cf4f9c54e84eb15154f9e27684f719014f965f284f7148d4f8e9f18be10a722b4a9f1c5370a7a2b2a9f0c5fb171d4af62fe92bca7af13cc9eb53df82da138299fc237267d4f7629b8a20a7b71d4c90853d9846e060a9ebc4f127ab139454753d38de61c929e8c1552795046608e8119044d4f3e2ff840aa79b052c0f641bb83e648fc0dd829aa7971f9c11b84f5267d30be3aa8753185d4f2619f81a4a78f06f41c581eca78b0e940de8226a78706fc2108530a78301ac9bc53bf954a14dc54b53bd86a2224444f53158c4e0a62972c23d25c94c363ab930c8c274e7c0e2931506d1184630885a30c252e661168833109e2e629adc0c7045a054e9ad918701d1050e3f5823b02a504de09b8143003d4eee46e847c90b3216407453b9847615c4075882b1062206448481730b154ede23f84dca76b01ac0c153b38c5e0a6a9d8c23126b54ebe3a98782a75b00c403b53ab88a24ea64698908a74f05b426f53a582c6137a94cc58725321e0294dc487097148463f0929a90ef0a2c908887706a14e8e0de81f0a38f15a410b815f02ba4bd40a491c6a7430814075539f8846070c298520d8fbe08b431b80a724194d369a688d0a73b4ad4075539b89fa137a426c0eb109a076a43bc89110ed4ba631b92e8a73301042ec9224a72f00dc05e539588fe46f29c9c0ad272320a445a4815902a21c29c7c0312482007a9c6d24100e94e2e94c8586a6ff0dec9bf53898bd20fca97bc75d25ed4e1e0b081a8a62b0a6414a863126294e164728906a70723bc4825381846601a4075537fa2f607749bec84f11494dee06380e882a7196c063920c82a3054c0a882cd110220429aac1b326a906e60dc81bb003d4d561bc9354a6f305540c15377837e07ca186c227061a0ae242cc83110b14dd612f8318a54b17fc03692a4a67b4cf40755373a3fa4da29b8c1b9027607c20c2c58b250e06129b7c7bf0f8e1e729b6c82912454dae38287d88d771aec3ec53698cca0a9a9b3c243247d4d9645293639216) (q (ReplayFast.packedGroup 6 0x15e42bd87c30fa211443a38e451b5615f454b8a5f8e3a28662868e2888a338d42bc857b08a21bc44faca1913ea2a4c29e8a9893eb14e429d8a9e88a336ac71a8215043a11444ebc14b03e1114611187d10af60e5c1738391062e114452f8a7506461bac54b44518af215ec2288a7714c20c8c3758a9c88a314dc53e8a6706461bac9df40738af215f42bd807315122a2c2288e350a7214dc50b8a910de21f2c3e183970f35114603984510f8615e42be87d113ae127c4f1c7470a19275e2be857900e62a2c22887c30fa238a43a693d6930351dc45a407388a2088c10a807313ae377c4c0813f1a6a06a40168489093e386c72286a7021651e423d49d784460854255849d03512606039843f00e610e46ef89811a0600ac1e385670a6a11442bc857d0afe390491688b5105210a4706808713ae278c4fa8c8318fe18dc05680e108dd27d630c83c7245a22ac8cc8087083206d4a3f88b5105200ac2be823114e6321ca4b940b014e24144fa884b01fe49bc090925694e7021c32d8a7293c72c240588637160d275e30c83c7245a22ac8cc8087083251fc45791d1116a20a42de802b0afa19ec23694970c760a841518bbd268e275c0558aed0476031c15e940b15aa4dcc48149d78462029ca0589e312060af48fe89d717a703349b44bbd8af215f458280a713e5260622080738af215f42bd8e35177a31dc4c08b050a7601cc64149818afa15ec2bc8bbd18ee26040a28d351c6a08740e492f5088610f42168e411bbe383401685bd1012144445a8e1b107e480409481091b212ef60a28d351c6a08745de92f5039215e42bf80b908de110c21e842d0cf639046ef8e0d005a16f44048619115622d44579199107e4744094863b001614dc20c4bbd9c6a2ef4039c451028a495c3e587c30de21e5c5e9807325c20972624d4a709712f4e2bc857f1793193c2374bbd97a615f42bd8bc894e729fc3f580ab12ff08c44e6858888a31144539857d043a15ec5de897f088610fc32792f51c6a2f4c5e4cc7d0a722c224bfcbbd08a219ec5398e41179238d44bf843d085a377c70685bd0c32311c1ec88ab116a22bc8cc883f23a218ec29b853d17a6106409f800b025234d2623c02d05e634d24bfce350f86390433d87cb0afa08742bd8d0325ea311c5e9863f124222cc624853903a625fc63e8d35245a1e5c2578dde989315f45644bd38afa15ec29b853d16052f262148439088238346ef8d030056311ca4b4bbd977a114433d8a730af215f44f98bd31c822f242148439088215a47068ddf1a062c1401580a7292d2f265398bbd0af215f44f98bd31c8215ec63b89811c6a2f2404f843d085a377c70685111c3648046c88c49160a04fc69a802d02120f648f3d223025131262bf85790afa317c063857b18ee0c743e587c3045a14ec0748c8310621e74451836d076e0eb46244bc98af215f410e8bc897a715e42be821d088610fc5e4cbd51a064bd40538b04977b11b42284ba5a5a60ed253fc7eb251e273695c868892c707e42c5445194e60c7465085790afa15bc2bd857f14fe2f5c5ea8bd317921fac32d8689125624c449389331112242c46a91fd114e48a45de8339068a2c9c5d28bd90dea258c48989cd018e4a3c289845094ff29cc53f8e41188e340c07c8c79867e0b1a623c2a305da370a53fc31d0af215f410e857b0c66110c21f8e35067e29fc1b68c4718fe31e429c92f5160d311e2bc857d0d0a24cc4538c4718921fb41d74c478afa08742bd9229188e14e497a8aec94ff38d468185790afa085410e857f1b8607cc0eb8b0515f22bb458387ef23ce196c966868094e70c742bc857d042a08742bd857f151229fc5458a4529622a3432d87eb0d1224cc453922914e60edca598443087e07cca5754b39b8615f43e587c31c8218dc1518a911a0611043ce54b18afa28bc236807d133201b466652d3a5a6228aa57ce350a72285aa56c4eb09e22dd2a55c115090d527ea4f8d02a9534f345db54a787aa4802a52c2ff0599528e019919e99e733cc2d48cdea943013c1f7549f8afa15fc1fc8cf3080e0fbc0278ca4a8131fd42b29408a93b1bcc0ab87e9065e0ed4450884311ca25040c1949b898e100439454998ed207141b454978c3251862de94608d5b1ab43aa82cea5fb016497e53dd871a491a50cca1927ba286aa4ac7f90e99481e08486a9025a481c1674d65a326516a6b0cd651ac1524e1a4829aa9231d0c307545b810e516aa47c59f08f91aae35586af069d52362f083f0a91720ec4125489929e247c49286a712b5521e46f8882a90b07448df54838eba14aaa40c627071a0a6a0d0c087015906460d08191044d51fe0438619082d51f68e581d1127620f48df52398c360a8491c4307860e09d2a3dc75f0f3151e64709477907e04b29efc70d27bd51d69508808a8e70b3c48083790da551c63f483b112921c92a37c10f0d5e11f2a36c00b059d25264538948a8d7249448f5467859e221442e4bb986fe2ee269ed467025d022669e893a808b09540448045001d51a6288847ca8cf20ec4588808a8cb201c41b54638c3618f2a30c80923a618f2038c04102ea01c28e5c6a72395517e38d86d0a8bb186c4a7545b8a221062a2cc3a907460b12a2bc48d0e9951562e791eaa8a350cc438882728691f36a2887cca8a712242985451874e0ea41378011074e) (ReplayFast.packedGroup 6 0x35ec681808124fe02c20e6c0c91c8a16fc40488b1124a22ac0d788b500e632842be856f0af6386c1ea92011b221aa40e68d35091e125471486d11c6a3914354807309de13d42bc857d0da614ec0a58b04839b1aa441f85bf078e240408486d30da208ac0da86ad059e0b3429d851706f2055447888f51112225c42b93ed008a4d5a064ce450b7e20244588925116a20fc45581af078e01cc650857d0af60b7c70d83d52402364412c86a907ca38d41e9848f1a6a240408486d10456073416680c90a7a1b4a064c5790afa15bc2bd857f18ee319c0ad93fd01920f9e472885287a701cc3e185790afa1f442bd8e290e8a0f4c9be8c7a87a715e42be857b07a50f96722857d0af60f549008d910d5222c449285bf00e615e42448e290da20f4e277943c85bf39142df880911562364353946f08ee11f46c8810b1a6a0f4c71a82df1c8a01cc3e187d1063a1d1c1f284e927750f962bc857b191a128438e8e2885bf34d416f8daa87a739142df880911562364353847d021634d445889250da61dec937407387a638341f2861907ce377c0398e35190e386c288945d13023914353847d0016000c20c947791860f62a2ec61911b6237446388b1083200041ec49819302465617d8d3493030f9c6ef8c871c360f94016810b1301321e1f283e71bbe15f42bd83d5240236446438d35005a04244c0c98107b111162d2829a80e711141118215190e34d48ca8e1b28ba127c7148073034d5176a3b88b5107e0f9c6ef8c871a6a00b48ca945d096d46561f38ddf005a51dc45a883f0afa15ec1ea920108a23642039d19500e5480e0279202a8ef0f941f38ddf07b200b42498d35277712847144bbd8082201a1f3cbbd1c8a0f9c70d86a707a63834a3b849d094a51e471a8d351192144408593baa8ef0f9c70d8bbd1c8a0f9431983d31c1a01cc3e587c30af21f442bd8e290e8a51dc2558e350f2e14443bb8c9309ce323aa3cc3e71c360f4c70683e50c32127471a945b087a340aa3bc3e71c3611140398223042a38a40d39195897e28c46fa43e787ca2ef472285bb079e0f4c70686190796111403982230afa08542bd92010932364469a82590d520424248848b1c6a069c4ad8a31126a24ec6fa9199122220f41f39195025928c62be857f29410f961f28a311a052c1e40988b089272c1c1fb8df488a3042409643e588a22ef46ef802b07a638342498e35010e0f2c039857d0af651dc70d83d52402126c2468d911a6a38a412c810903a604a441b8807160e0f946fa5477888a124c5de81451c6a0f4c7068511088a027c10e92f51bbe00ac04383cb00e615f42bd857f1a6a074c085896d15f604a441b83e1100e37d401f83ee977b111403982230afa08542bf8497094612bc70d8e29034e12fca508df48927124c2548dde892701cc249849f1c362ef471444519c82114421f8e34a8bb122470d810b025911467208451005610ec6ef44519c8a11140a28450990f051422244519a6a11449108dde88a3074c49e91c11b2222d456a883f1c36042c09443d38afa15ec2bf93691af6114470d83d31a6a126408a84950936377c2438e351c8a16bc2df84250126340c0158809115e474464393bf85425172217c5af090d0f4e9df8d030afa15ec1e984511c3648046c8857f085e39043128431086a10946ef8e35003a24f424386b51c8910be9df8d0300524da46bd80850afa15ec1e984511c3648046c88109054251dc6ef842f1c6a074c0588825107604a2a3bc3c7277e340c014857d0af60f4c2288e1b24023644084898124594efe2be857b07a6114470d92011b22042421b8e410866377c2de802d13022022228c451085a340a228c44508a2051469a53738efa075c56953698af615fc98cc09b0c62109293fc29d24df0bdc6e1445188a2321e2158e4088a3114464391e7884e377a643c02902160f348f3922c88a3074c2148e34888b11442228e2909421274244849f1a6a377c70d8e450216297e01689812381111e00c80bc888b138c22880730afa15fc64383cf095612a42488447088a10bc69a8e4514be386c6818e411c1a49bc1e68475097e00a404386190b7637d42d483ed07de357c2e8803f04aa4892643c07309ca321a937c57d0af611cc3548e1b24023642643cc870fa2138c3e1874500e615e42758a9c990f377c22880730926386c5dec4bf1bea2c1e2be857f080a0fbc0278ccc819715e42bf8b06819303240658806960f2a042738a8494bf15e42bd8a9300e61f0c3e88e290e8a297a518c4431c8111465188d3505e61142518ce350af215ec51889f508a2085410e812105da07c256ac57d0af6529a54cc57d0af615fc1f683ef0b5600642124a7385f61e5a52fc4e7152d28c622887cb0f860bb44ebc6f10f351eee93f86d28e27085410e857b152e14e450f839713ad114671a87cb0f861f442bd8dab08a21d1c52f879b072e0e4c5398713152e14e450f47139c6a36ac3e187d108a21d1c52f87cb0f2e1e6c1cb839314e60e347228ca10af61f9c38987bb14ea0cb451847bb8c6615bc2bf8539142a28443ab864f0f762872539c579153a29dc1968a328f77196c3dd4a5f9c6a15e43e187d108a21d1c7228dab0afa29cc5448a5f15392a262bc857b13ea085410e857f0a6e4efc54387e7029607bc0f8809f01720db41c889a314fa08ec063931894e7)))) (q (q (ReplayFast.packedGroup 6 0x31da2eac5d50e361c646d245d59c621c7c6d7447d80c211f42528e0488fb10241fe8cc3146237aa065c02300e60184065848f08fa0f1c2dc802b0baa230c7008e130d4e20244558c13122209641748d88982715f42bf85d90bae354c2d48dea918701842dc88c3080e304a461c02b28b6230c4044c13891e331442dc19b256117560118073019611f401580610b72123c2ea8809116224942038cc5091e388c2cf885a8bab008c03980cb08fa01842ea8c13080e330a609c0730baa384c01180cb08fa01842cf802b0b722024458892510b517560118073019611f401580610b72202445588d905be1754581c2e91b2d2616009829a922b031c11d933901d517562cf80730046032c23e802b00c216e440488b1124a175442dc6d1033615e42be87110a1917560398023019611f401580610b72202445588d905be101c1748cb088fb01846e78de70baa1c6c1798d9a801b14441e5945b1192205c46e885b001a11f23bac57d0afe17642eb87719a9e16a46e545d59bce123c6e9898500c1056628886a70b6e0f2ca2d88c9102e249446e885b0d9611dc23e85d30baa175c3b8877502b224524c2c5b7130a0ba46c249858d4e0b7c46c89350d961dec08ac2f71b65032e011807300c21f0c3e88745022a373c6f38dd70e322c0c6238d4f0196353c6eb82230af215f43e8857b18f632344c284b109d2480454b8d850636066460983011b35032e2ec82550e3216dc1e585111ba6260406586a118c5311e6f38dd70e3216dc1e5857d0af615fc2d48dcb0bae311c2888dd307aa48044c08d8501961a8412c8c63922224d43684c47844615e42be87d10af631ec6468985096213a49008981152e16b40cc8317249d2c0e0308dd7081232f208ac07300c22c0c08a871b0e320bcc6d24b058afa15fc6ab85a91bdd2c0e0308e31022a1c7c1798dae95ff013403d4afb8b7216742ec85d7082200ac2be857f101222c449286cb0ef62bec2d482f71b692bee17b8d48882315f42bf8d690b5237f208ac115080638c2065c5790afa15fc2088c6f18c614e42748aff027e032a4c0c57d0af652aa08ac02b0b7220244588925096216e42be857b022a121c35086d0804701844c08ddb0046386424784031c4d286607f846e804701cc0308e3d004626046ed85b7101222c449286a714321c6c1798da8943301842db86d0930301842528e2708120ff4665896d946237ca011c02b0046376c66584a51462389c1fe8df291eb15f42bf85d90bae214e6ad85a91be5124e313865280e7027c0308215043a0bec6988d2503de01cc24988d90dd60be417582f51a32344c68a81d705be34a42468d2d0e3e2b42249c6eb010e15ec41082f905ea346468a81d7016200ac68e8497094634a469685110e3e2c32039c2fb1a6234940398d3905f2346414e8d110c4e17243e5821d05d60d9ca24829a85bf1444a37407380c216d416f8d29092e34740158809115e4744039849285bf1864030851128b623248cc88dd123651bc68982df0546124e17c8d1885bf16d48d2877d05ce346207bc34b243101ce3be82a323490186030919511ea124c16f8ddf01ee340c015806100e615e42be8215043a15ec090896d1c6a07bc5818b0b09d238a42468e1b1302202445a883f10a5260603084930afa23d42bd80f7042a048410e896d03de2c0c0398579161613a4714848d1c36042c71a82df1bbe340c2cb85990b7a11f472088db118e516c2158e0c92db0184039849f1c5205e417a8daa91eb01848ca80f71a0601840e882f91b8523c600a925090a703dc68182df1bbe00ac0e991be89270b7c6ef80f71a0600ac03084931c52123424f84a71c3638d469a851103a638349b4842b1af63904356c2a1286a4e441ec40f780c203dc714807307a715e42be81710dd6143207bc0f7088238d207bc3d301ed12fe1e2831712950f4e17d806081ef15ec29a84e305be12cc2be80610d6a121c00d80731a6a05dc666802f02e203dc03a42df887a018424b8e1b094638a403984af1a6a05dc6668a311bea12fc2548e350af215f410a821d1a0607bc0e984f31609032635387bb237d018603080c9087a377a030ce450192377c681806105be0f4c35684271c191ab635684391c691ab60438a311bea0f2401a83cf00e605c42be857b0a22386c90084991b2234d412c81090052074c09788371072201c411803f0156038403a42df946237d4681857d042a08742bd857f093a122c2528e351c3634d40f781d305be3834218c51115f60f8458142df8916386c24e8e3526d210c46bd8e410542186ca44406180c2383406491e680c3340c66680230192377c7228073042a08742bd83cb010e0b7c71a86ad0916129470d8d3503de1a9c288810b03a625b423e806111ba2042356c0731c520f4c0bb85111a6a126470d42df8192377c039849d095638a40bb8d34839b2034463947e819303240e68c471b5507362498e2900e605c43e185790afa1f4418e89e2819339142df8809116224940e686a70da239140e682df019110de930872885bf15e42be807302e21c4435385bf101222ac46c810b08f613bc50c40c99c8a073435380c90b7e20244588925116a20a469a84370da60b7c71a84a11c521c741798daa886f39140e686a70b7e20241f2d42b11610b7e2bd857f0a2214ec3bb8e0d1c824da421b8625084a) (ReplayFast.packedGroup 6 0x15f43e885f108fa278c1758b0288fb2c0c56a85d7146237b4539847d18ea042c2ec898902e204b441e893b18f60bac2084c7b8b2a1674a2f4c758be2044c01692210ee92c0e2ec85d70ba2088c3e8831714e611f45818d5118ea00949278cbe98eb17642eb8b031aa2088c3e883170ba2493c539847d0bae17644c48b031b0e042454c8b0f82ea175c2ec85950b3a101c0968775107a128c49d945f08212c0e2e88afb8afa15fc1f64a998afa15fc65f85a9195929ce2f88a698242044a4c4c57d0afe36742d48d44930f15f42bf8cf28a2b024414c41138226110428a484d87fa0fe46eb45158226001428a8cd88adf08ec8c44515a93e12ac677415984ae16d4a2041138f961f0c0ac851514e614540ac811305f60bdc2b78e491c7a1df46e3456f8ade1ddc3bd82f71b8915be71c877905ee36fa089c51502b2001403087c30fa20bec17987470ade33fc71c8e3d1b521c6c5f6884d23d6169408982f71af20a7c6df484d9b52088c3e883191ab6307418082e91b1d15be17b87c30fa20bec179874700c215bc0a5821505e61f0c1e282fb0af621344c38b0f192631441bd89891b31261e426821505e61f0c1e2803b05f6261c6d68d99053e29a46b649878af2261c29c8c5719320dec4c4c71b1b8d261e57b8b1b065a2af22b7c579042a08742bd8d0919ce07cc38d8c99192614e458d45159a62056469c89871a761ddc3e587c30f2e001466c8039193a0184111857d0ade1f442bd857f15322bec581853918f602e41768d150e8e1c6c63a8c89140e2624063823b085a10f469284b90a2a480442c831702b6307263dc2ed1a7601843e187d11a2a1d1c38d8b1a96070bb469d80610f861f442bd8d150e8e1c6c6494afb85da34ec03087c30af21f4468a87470e36326254ccd311a72001466c8215043a07c468c884d053e3444534c0f900fd21362bc857b109a2b4a4c3c00519b2230e01c8a4e82b30014221949f087633ba002c005085605621e6c29d03ae02c20acc00526d2018453485b5130e11f468882570c36056469688c30912127c24e8d291a7634741e68d349187261c0ac8d2d000a4da46888a6900c234c423e85b5153234ec25188c29533186c150825719421ddc68e848b1a520f346874159930e0564030498794d20014214842700c216d49b48a99130e35e46b883c7160635d42478d73245a22c44928afb0d4e1b2a57dd36915f52c0e2018d7095f70bec6bf46cb8eee1b2a4c3c42700c22c0c4c386a11302327c17d8c7b1c61261e5818a99084e01842da87cb0f861f4417d87970e8a261c6898afb11e9261e30d82a104ae16d43ba8ddb1bce1ddc4c390fe9607109c030848f193e2c0c2538de696070184213848f193e35ec2da8d13094e388c3578b029af701842ec85d7094e1042689c3c70c36095c6894c9f8c36095c2da8c9f078e328447a8e191a6b1a9c689d2932459327e30d82a104ae16d46e987751a26376a54cc42700c216d49b48c9f091e129c54c8d711ba61dd46ed8de704ae0a8430d8d13879a1ddc687c6a721fd2a6638885790afa0fe42038a990a1a066c65f4c9fa6d2018464f87191aea375c7138ca1878e4efc8e9922c993f327c17d8e30993f018417d8c7b8806379a534c061000a29a469c4be18d4e1b42534ca991bf20ff41fc8e2d094a378a426cbe70a722f821f2c80901974e440584023845a2132002c0230196327c1f2800500c232842da8495095629a4256880918f622c47008e13124a0bcc353945f1b3d31ee01180cb193e0f946508619010e12ac6878a69000a01842da8809115622d4457919910524744a3f81a1016218f4063822d0cfa03ac41588cf18f6114a534c0610f961f0c3e882fb1bce0bcc6cd874705ee1c6c3cc8a691b65343e01180cb07ca12ac68184ad00c21f0c3e88de705e6366c3a3827f0e362cba681c40700c104562ec804104fa0992002c02b000a12ac6e740058056328430c8007000a01842da849509561dd46e982fb1bce1a9c87f8779022933362dc880899430bcc17d8dad013e01843e187d11c921d1c38d87cb0f86085410e82f705d237141e28367176e0bdc10a821d27990f9664f80cb013e01843e587c3042a08743e883e505ee371417d82f31c9236b43a383c50e360ba41b394a887cb032c01184ab054601842da80230196327c650849505f60bcc6668db31b76371c6cc88090d4e1c6c1f24ccd85ee032a650c4ab0056378c1518114993f10fc0114c878c4e0a6a4c1c03b233d032e01180cb1306347463dc3f900c1318e1db82c6988f0e441634c138af215f40d1850c930701841fe849d1a59032e01180cb08723472065c98300c101ce0538bca8047018403980231a62349406588c39a3a230c4c1cd211462101c65448c387f2347223ec57d0afe17642eb8d0f0b523482065cd3b00c2032c696815988120ff46548a311a41032e2db848b1a521a9c0ac8d210bae032a0acc57d0afe0fb42e880cb801a10ec30c8d38804701cc01180cb08fa230c252849900c21f0c3e8874502b212644c1851108120ff46628a311bd9260e2bc857d0af632342728c7a82b315bc2bd8c9f1c623854288898318260562461c02300e6032c23e849900c2129446185b70e323854353806118c62c142ec8c4698c7175c623c00d1827186421d8e2c918715e42be857b1c62388c28884f109d6)) (q (ReplayFast.packedGroup 6 0x46c637a91b1233551061d8894992921ca2779cf071de63b9a77dcefb1e2a0fe4777543d80ae13441f948a9970a22a45b1543b8aa211fc258543389ea2f8aa0ac7e7046e13d42c544478022111a0f0c1e10179504e279933ea81f08f445451e580264792a00c501274922ee1f092c5098e238c45d48bf917e162a9bfc7e526fd4ffe1ac829aa7fb141c8f053db86520cc458f53d587c2131a9e6cb1f165e0ca451153c98802101c89f48a98fde4d9445453c38a0a11ba8b8c71b22e14f0608c8486a77713c421bc4370b1502ce37a8728815f02cc00080aea74f013ca46539189e629029bfc6f50d021ca44a0892aa6fb24249abc92d0d010ade15b8678a6932c8c598837316414ceea32812ea67309040f64b4d96ce0ddc5a6532582ae4cfa98dc2a502294c1602783f0a5ef2e341be8b62a5c31aa408482cea5872d9c1c08aaea5670b741b3529582121c4a949cb31154e0dfc591527f80320a62937c505256549861519450830b08dc0c2525184664cea916c5b728bd358e2798d62879b02141e646cb8b761b2a901c02d101101c613c8070a40313aca4e51f38b7651f28f3c53727b547762799414a38f08c49ff519b84664f02309c7690c25465610791c6a3130ddc9614d458462351264fc539193d32262e48c88a06b00a4a424e4580562022720c5bd234930961c98c249c6b0a7ca194e2d84924f220a4c569029138a62b392e09c370e049924e0d84764a52700c3a123e50a36150828c9bf30dec9764df586f2503a6f5c5592785377e11793049b8b155c97b4dc38ab24d226d5c3c7245922a63f788a89b2300cc8c84d898a0a504a6bfc7f72335357e3b88d5e851b021430d828c9af71c349d34d758b861ce493445df8bba177c3ec4d738dea0c0a6b6c5892752114a6b1c06f064a4f626adc05707dd355610b820f03dd354e2f283f09aa3014c11342658bb209926a4c40707f640d26a2c5390b0d35061178239046a262a69ac8f911b5346632d80c7114a228c41988d5125a4c6c0754d158cde16c2689c2310fde4dfa1cdc7ef0735344631b87df0d0d343e063865b08a5342e12888030b2533ce048829a99bf090c1e24cd98dd61d2a64fc1b518f5327611881da98f708c40ee4a9986460c8454e48e9914e48a2389c6a9059910c603d8215043a17c454c88e9092e31ec3898cfb1c2a001409084a903de17c40028e2703a615f42bd857f084e10c47024c7b887a23a263ac10b28d12c160268b0381fe00cc03c4afb8d6a121a54cc4a311d323a403d83cf080232f24c4c5c90c4e3222474c3f900f51dc603d88e90ee1261e288948f28b523a64748d550e26355c23e84a3093a35a46ad85b70d4e10f466f84270876354c6b1800d8c320032474c7131aae01ec245877187f2353a389c3fd00f516a600e8015017910460168112879f173418340c9878a252a03dc07b0b6e10442dc8cd90ee101ee03d8a990be2044c012857d0afe327c679841116062c1424e848b18ea0f3c0ba89890e2616a46ad80c905da31ea389cdf30192261a1e7cc9f16062c142458c75079e33cc2088afb0be2044c64e807b153200940968837107a06bc46c893b08f61b4438d898905ba1c4c166815b11d12c0e64f83cf19e6104457d85f10226327403d8a99004a05dc5814cf3993e336603d8a990be2044c09082230afa08542bf84a309522c140d3817719b216a46f98cad8af2085410e857b1959336603d8a990be2044c64f84a3160a05dc09082150446069c2548579043a15ec6ad8cad85f21bc40f889f4993f01ec54c84070ee315f42bf877091d31abc166847b28021bec4744c9d8216042464e8c750d821c4a63dc57d0afe31ea64ec57d0af6040c085848718e932263c9865295f715f42bd86a70d5231d4900871280f701ec2d183078066097203dc5f1240635440268afb0e262b541838c751312044c01982eb08221c6c03d92211b9501ee353810b0b7200b4368893b00f620f48ee4afba406354402682230fa20b2457d831704e92c3e0d7825912220b3c30a949295f7480c6a8924f1aa200cc026833500f52a5e01780f500f123d624384b68eeb074450447138afa15fc587447d8bae17642e885f108fa1c4c5828a970eea2bec6a88c89153223d40894c89834600d457f48f5804a175c2ec8713160a2a5c3ba848b18ea17642eb847d152e1dd42e88713160a2bec4c38c8908221654064849d11e903260ea877b01912a5e2eb85d90e262c1423e85d10afa15fc20383ed15323544544c1a314e700cc57f498785da36d2389c71308061dd2389c5f1022629cc2eb85d91912104438c84e30fa217c43e1874508fa17440908987193a12442bd8a970af22a7447a8713151132761118215034e0cd4518924f1aa1261e53985d70bb2322420887190b2a1674368893b107a31d4085812d0052173c8f5898694e711f42eb85d90ba229cc0bb8c9d15320c1e5188d51009a0c1a64ec5d70bb2322420887190b2a16743688935035e17440bb8a99146235446c3924f02125292644c2f508f931ee6da85a91a9111f62f8847d02252c3e6c385a91a8111f6111821508fa04840d485d70bb22c144c481790fa217c43e1874d0e3e15e454e857d27a92c0ea1d8d0a88fb17642eb898916062b5423e8a9914e6009463a810b161d31d62be857f1aaa16a46f64a738be2044a23ec7c30af2) (q (ReplayFast.packedGroup 6 0x566e6108375178155ce0a28c0aaa970e341b454efa9de1432aa0d54b2ae554ceaa09532aaff55fc567836f15c9552e197954aab330a2c5e95597a99617ec4e64c3b8bf61a2254cca9918760cbc5304897912e23aaa7ecaf3188630246278c53189614e4a7e93208dbb06d429c8c9c89031b7428684812a1551063f683b4a6ff4dfc62949478fd23044a208729128e242c2c58b1106e230c2acac4df27ad564e1bd83acab235324ac7d2b90d0956369b29228ab170fec7c653438fd64d0a56dc23d0fde162c8f792e4928b1fa456d8b11128a17ec9ab4bb397662b8c1b78accab1305dc7e355878f821f3cac2c6e50e8d560e2798a4aab031fb434192cd25d555fe1bd837117692ece1bd83711765070693581c1248d55f63f68686aa130b9425d4adb8fd22b6ca848b10aaf713c49f25579aa8208d41178a1aaaef55dc1b9837f15c555de61a8371162955d63a981b50a76145aab9cadd0642287aab8d3b1235a4d5261dca99182d2b9e61d837306fe2b9a61dcb1b06e230eaab7caa506423072aa6c7cf2a990f4639584fd07a155b61fd8f80813b085c10f809d230155ae29a844aaad313dc8cd5567808e099a8d7c157235e4f4aab2c14b03e9558e0a5950ca3671f7427a91b2aac313e46bd52ab84964aaaaafc235045626aaaaec4411a15556e29b8aee886f1f9c37984e7086d55660f482528a9b15343cb55579d9e0fec875413d827a492aaaacaeb0df62bb2489c9130ede1c82a8fc2d12a3e0d9aa5cc0472971554e01780769abb554c6ae832f06522762aa9c9eb13420c844ee55518fc235b2aa7c23b28bd553622b940091eb154447a4d6182e23582aa5ca130646283aaa4c1b318f5551e87690fb07f2438aaa2c3f91f914d3629e934c917f22fc20543b18fd20ec2a29caf118420de462b4533a8a614caaa1c7e70fd2314aa20c7e928814756531832314f12fce8ea8bf298231bcc37a8c10aa8308f41188237142554fe8af8f08aa7b54f420184091da154f688984051db954ee893910f080e3b62a9ccd7b27ad324629c8c90aa6f17941f65535849e164a33cc5a30cf14f9e85b90b107f63ada628caf70a7231429ebd3d727cd40ce2ec9032aa6729dc1158af0aa63314c2fd937e8cf3169433c552f992a503c62c5163a2aa45cc1fc9162a2c345841fd915092c70f8422988d1119e2394481896327a954b66378c810df6305aa95c08f011a089a06fc0110026037a89cc6f307c244e426355298c560a62a93cb8709ca2de2a92c097044d548e95c94c8aa430b8c1b5551f842e0c5aa8ec4071cb9546e0098298a3f715442954943865e250a8e3c53d23f6471aa8cc62b052d12061718480a93700e403f5287a50e1612997c3e1265e162a9d4c5dd0c194cbe9d49328a60b092c334866b0f821f3c2809401260a164a4a1c1570de613dc11a87e906fe250c99788a111ca2504a4d44858aa612120b4c317062a05a413941c183820a62a8bc7c90f82193ca8ac5670f2d544e3799426a357085c8d554178dd6505a441c4ff1af5207e40f8882aa231884329550f837a0e2c1688366aa1b15a40fa550b8f921f042b3879a9a2b19cc68a472b89fa1caa36fcacf06fe2faa361d28702fd0f461e885b089031f243e784810dbe1b0aa84c5fb2a094ace17692b287a30f541e884d8aa0f23549675505864602caa81c757036e145a5ecd50317ca13945ec550389e213ac5ea55018bf6180459646c18d8212da395c481245d1c9e39587a50e4d53fe1c28b20a60b1f3c98283ed245e12549d554fd91c6240c2c254fb82c6140c26f54f9837e07baa7bc231135553d62ab8530a737058c9cd54f382c613f49db4c7b98f616126b1c1551ac54a2611b815525114e2e06686fb82b61bea42ac89110a94d369c594228df70f8437d934ca9d353a4286502d9a9240b2a78c15509e61f8499f54ef89161382a76c37f159953ae300840ca9d311fc9ef45cf8b9e17348ad54e786a60a5aa72c7e70b154a269448584a9c70b448e454e182da0c6a428c8510b11537e19d8746a9bb08dc11989c0a3f747ec2c354db8fce2e2a63dd1fb18f553662748b78a9af0834297534da69a114a8eac32f0642306a44dd1d503051a063f285fb09d61a0444d92c4a9ab055499f54cf89ee055ca674d7382aa35caa69c01107e1534611892d186ea4b42445c7e71115533e1f094cd8de6131a445c2371115532e3f5858a830305540c054c98fd6160aa63c5070aba164a89cc20508a5222e9f684f511153bce89c8ef2a98b101c74c54c3822205ba9bfcc5526fe301aa60c6f506521ca28d7d1af030552fe3f59412a97b1dbc48954bb88fe1432a5cc5db07d111ee085847aa96f05b418c54b59086466a44dc89b126152ce1cc8edea557156c955444f881e113aa58c4f328054596789915707f645921c7c38f0f39257627b895c910f221c18252e3921623542c1858b0a6a07ec97154af845e0dfc4a148ef91de227aa55c56925e952a68af8f09294b3be41fb8eeca2bf457c89f83ff229d457e1fd840522bd527e3a18610a3c313e48f0549d8a0e524e2ad8d0aa91f13e4685548d8ad2112aa44c50d09121382a42cb6306462d1aa3ec33114f151e651a8b6306422d1aa37d1051d9a101c8745469951a0f84541532f846a4cba0f0c08f03c1517e3f393baa8bb155c3cb5451838a0daaa24c05904e5) (ReplayFast.packedGroup 6 0x106a641c5750ae230b45ea83771905589eb1a96272c6d58fe3fc87010e8958f623b8dd0ac6715dc2b99632ac77125467b563999ee335c2478cf888ef1a9c2b9857508ed34d62b985750d4e58dc69a8476ac6f15cc2b89636a54315cc2ba86a725420f62b1bc7770a7d4a869508476ac6b15dc2b98619082558ce0438414ac63464cb15562f83a658ac69a8540ac5b074c2a0562b8ae615d40858478ac531054b13d19911ed58968f68d068d5f1abc16656238c321062afac5032be94e16a659385098d5886019804d00f146c61d387030fb1181e27b91b08bdb13dca60405980b217b2302c6070c0a16c2b0fc7010e8d41a6834907108023a6a072c20501c958767c08f8b07f23e422f6c5ed07e1586e38484de87ab0f5424180d4a7670d6c9d956199d663ac41fb8eae8e0b0f8458046b38d7a1ae43ec44e18e0a1f6435e84e08d631acc35887d8ac2f08b41c080a703b9585611c961386fa45ea0a3c23925fd04e609c814701a9584611c836f22f54aa628494189b4b03349544da39b4a368c113558d8fde08f4ac6560f8dfe1bf42d8560d876a081445088432769582e3138cf2ac131ff41a096028c971fe432586fd0dae1d1aa08c2392821581e1a18610ac0b1c0427d8744a823504407554cd82ae13bca6656038722337ab00d2c923e94ed611993b4a97f01bca5f55ff8fd6500aafec7f10f2d57ee3f29403120e24244a0892d0e4257e63d98688abef0cbc91455f58e02137a2a2d1c12b361512af9c5bf12021aa43dd55f18c4a1092af7c3ed2a6e57b62f487d8aaaf177c30450f5aaae43d289cc4eb227157ae3fd850b0b2557a691e82b8abcf11ac1634afb89762bec259405380a60fbaaf2c23922f5578e11c87ed1a3245ea43ac65d055221d461dc7e5187544e632d87e50bf61a24495893111ca44e2af0c161034944e646a9138aa0f541c49855df8bf61ca2340c65b0d01577632d8946abb71bcc27593d4abb304fc0f855d78b4616ac32955d5809e01e24a4c94907692576300895caba7188c32955d187220cfc66f55cf8ad61e7aacbc7e52b2d523e2ae948eab9b1bc43cf53658fd208f491484f126c910c630386050eb104c62188060825704c4001812aab97178430655c98b8216ac311887d0c1525fe3f5897ea15b042c08490acaaef0cac18f8a60a8a755dca2955c78fd61f8462d55c595e2570e62b853b189957065c4853b156d47ce2ff868480e3009403851cb8b76472a315c02923e50ade31582b6aa971d7caa5555f8466557aaa1c7e52a8535ce1948d728b9f172c2e754c78496531a994c66526511cae382872aa96f1c34a5b54498bda51226f5c7651bd5519e12c9466861b0ea4186415182aa0542377c7c90f821774ad286ef0f31569e7b48f5f07f23d72377c6ef2b4d5676ace94ca9aa7115c6a955a58d1a5692adfc7e70b0d1b0e11b86c2ab7b025c1ae811b038d56ee0c68226ab732e1c5ba84ef146556b61ba8b12a58f060c96383acab430134ad6452f842e14ba240c0ff0901566e47c88aeab0f026429281c6ab03074c097800b015512063498480aaf30cb454e52cd845e4b3298bd317063e0cb460b45e78bce09c2aaacc07064a29da95dcc09064a29e2343c7eb25761a1aa6cd4d9146e139c51754d989ea5362966d2cd28814df63f5937d0b110ade2f382b6aa771774a98c5c70c1954be30c861b20a512062409578aa5b01bc53c550b9dd609ec7454e839d4a09ec7414e4d9cc209ec72654fd828a06aaa42cb23165e0c8c58f53d19646288c1978b2e9d2340fc789827b1d2140fe13f8279207d275e58f8b2b14464f4459744818902275a3cacebd202209f486c4481887612043ca879305ee12ea5d9cbb32b354dfe008919ea5d754f4a9d523b95720dec59644818902275e3e487c113ad12062358480928f4b3497544859ca6101c7ae4481872e1e541b695a52a16561c91295a109c618cc3e486550f9e194421584630902121412e803b05c60c544a58c0b09fa14c44a381fb26fe54b4196923aa6ff07ec11e937e928f251c2ff93432b024c5e62a923b864e301a4a3d4fd063e0cb460d44858caa1f3c24293172a664c2c454894596c22d141918b86915308f4adc448597162d8ca42832f261628d2240c6332b4a138cad0950b244a561c1cb836d08c619441c686210caa1f3c16086751152005c12e803b05c6120491d8c0b062a1cac242894703f654bca969531045e2512a97c1fb281e4dfe118955515ad251eadd937f18a654bc3008946a6ff17fcac0937eab77503c9a194fc915322a4add8b61045e2adaaddd40f2b7308c45574481802e12042d855b780de060aadac231046e28224ebc43f13ad542e17686f12a1522a698b88a8ab6739641fc8e60a2cf101c1fd9166aafb18042ff8aa0a40308d490052cda59a55f29b1c08b26c556c6abf8bc2a62f4c5c9a18ab6a62f4d0c98b8b60a44b09341c99244808f011c91255a18bce5684159824d058156be1968327174556b62f38272ab570e4c4eb55a98d4e1b4aad3c6e50c1d31ee1188c7aab4b1774a93c5c10c195216a428b8aa95b52b4a935017a02e43ec13e8ec6ab47568c27884f3146d568e51984f7170d568615982c104e20e4c1999244ab3f46040d6559bab362bc2abcc7c90f8254563789514aa6755e4a99559d8fd62732aa4c2312a914b4e3f692d325d9))))) (q (q (q (ReplayFast.packedGroup 6 0xb02b90d2fd1a87350c985571f8f9e1f043a2571d806a01e2b8dc53d0735011e2ed8046ae3308c4117822d13cd52260b6870d291235eab8bcd4107592e963f68ba4ae2b5c54768840122255c561fd83f91db9346668c9440ae2703fc16353318a164cc29aec23b26b940b620090de9a9340b46a48401204d5c4675f8ec19d820fe4765570f87f6101c878533da76a01ac99e53318ac24cc2b86c45d08dd5c2e3e4879aa0ef101c83b48f3a30e23ca0fbc75f071a159c0fb57098e060c622c3c7e10b0d5c1e1c38cdeae0b1f9c2c157038f8e1e6a303c7e50bf6181ab80c23528813bd67748ef507f23c32aa7c601064e553ab7fc0f903e95bf632e897e9a8b1f9c6a256fb88d61432aa2d5451f955be611d9296a65f199499756f786464d92b7ac8012c055bce1c593a2a4e70de493956f1920e50521b2c36306ca08343de83c4addf0dfc9a356ed847e07b4b75c21703515ba61f09328a6fb196c9be56e7867e485a6a3cd472bc95b963f183ae83b708bc0da81daadc71d4c3f18780adc308743ec56df8d360b1ab6ec70306295b6e19b9262adb34664b6bc8ab1c895b560de8362ada744641fc91269c83474472051c78fc2471ab3cc2d1062a0c4c3e39678a6631fec99856d18f8e1ef43a456cf8a2234faab3c5db2acd5b3617c96cb85f607d2074c23b01d15b261858274ad8f08ec343533f82ae13a499f56c5841a0f12b61c243072a4912b60c0a726b55afe32d9342a41b031c32d920cad7b2424418937aab2f13c4acb55eb849657aaa11c3792845531e3fa94c68f4f0f8499084e50f4d5aee10b820f03e15ae610882b8ac2344042038ec8a66b0a2c99a51ef8fde501c8f79610ad6f100489d5335a6f64cd45e947a181ba1e82aecc23f2bb105a6381831524fa05a2b5ac4f90ab95ace121839103e1113e1f093d50986162c3d98471120614b4467844ead6308fc9e254f9847e53e2b57cb1b06622882b56c33729c55aae2798a7cad5308dc11e8a788dd31ba43a556a78b2e105ab52c4c90971350e2f4870d1a85221e37a8886917f1fac2fd84f1117d5a8e118853910a15a862788601117d48be27e922ead3f12e4a5382fca35b46b46fa52118a7a08c490855858fe25612b4ec09908495a6e2f487011a85148e29184b88c47188431187d8ad3313d40aa832927b15a5e1bd89b2ad2b1c0ca0c569386ce0a6ab48c7cf0f821d32adcc6d70dc216c28b8d17122d950cea198a48a9b35364adc547b8fee51ea9c9cdab00564e4ab47c5bf0b72441aa36c9b9064626da147c34b28da0a3a44dc4ef02ae226ca6644dd82c61c0428184dcad1b08c429c8588a79f532c48388bd279d58062ff87eb09e65802a72c23b29c95a2e0b08642ad135a244da806f131d5a26036806b1445538638694e0acdf0924af05109a21259bc7b6455d8aba1fd42c9568785ea0bac8e4568588aa0162b41c09b0c620a62b40c69d0c2159fe97380e6abbf1bcc27595dea4330a7c320918f243159f60d9837903b959563fe9654a6f30c849bc4263835e095435481091222201c13187128c1f16b42d3860ea6d715f49b546bb8d760b6aa1bc6a7021650da076cbf31541039e07381fb01d957e63f288a11146250449695f90e5159ee1098221034d59e610b8366a73b08e4063939d1a1d14662c493830a314ef61b892ed03664ef2b3bc27904fa1ca2b3ac25f2cd559ce3af9212a4ff09c413785ab24fd59c6ac7928eacdf0a8482e53fba7f60c12a92c295012a5492b36c32d245159ae19994b6accf13cc2c55337845a4cdaad0c7dd12bb09844ae46af821e1abaa61c7cf2b420c62a3ed4c3044d4eee2de85b90b7e45d29c5c32d28f94b56550832b18b138f62d585a50c1538e66bd9449296d389e38183169c330b4c1894e0987460ea415fc2c108da0afa6f9c455274d376e01481d1016136fe4148923241136a639c92d49b1f08d411c899c9af319949c5488789e21f9c300832704c202cc9dd893f03f2221a698c61b0c81332e9b6943492db00ec8c84853a442376c42980611be625b46654cff84ae02144034853a442376cb358d8f1c124da42168d7919fe02142158e390b7a36ac150861b10a622bc69891d105f60bdc3208e3d0ef236fa6c7d2211bb659ac2bc857d23da33fc04388531a620bec1798e3d1b5216fcb338e451162249436887110e3a389c0a2850c90a70f1c70c88531c7a16fcb3391c1115622d445881af107e2494096812f0da207446df82e305da363c6d483290e25214e70c82eb05f2363c6df825903a204bc41b880710a63644665566b8b8e48846ed802b23d633faa45d48b0259011e12a804692db0fe44b64981930212c2429c57d0afe010402188529be715f42bf840707f60184b2f8df2acd3170434b86529c33042c0848e18accf1aa43538e199b1e2b5470c52998a7a08c494c56658efe1ebc34156638e021362373c3412c9d1b6637386d90b6159861d486750fb10b9e17391c8acbf17841f6565d847e069ab2dc47f0a595966b158dd080e701cc4f75657838a1da41b35655868a09241e2495792ae229c8bd5653868606aa8fdc42123f5594633593a88c0f0ca4303564f87260f123b0c7610eca16c2b26c5bf1c89592e1559448ac9300e405e5647ac6659160e988c92c8723ec2a05641891238da347c68f0fb1237e46f893a883715dc2b9808b0c3e) (ReplayFast.packedGroup 6 0x371c6e5800d1b3a14d46fe85bf1a5a12e46908ad52382361c45588b102121aa40d7892514be4a5419486d09a5b16fc0648dc7091e37b469688091162249417b95a90ef636d2696cdc7004e364465f498186021aba064c00d044a088c10a821d1b8e03246d18d9d130206a41ff92b1196926060068dc70192367410e8225044608546d187c30fa20fdc6cd84af0d3a1d2430840c9819226040068223042a06a4696817902f64ac46544d2d8fa200342be85791302085411181a927ae506429a821d0af627d48f681ee93030324696800d042a088c0d489810a6a15e410e857b23da07bc4fa8307161134b60068215044603240d487d11a5a0c643e194192c9e252a064c00d0fa2088c69683190f86085417d8749028a0bdc0644d2d8bc626044654b09844a088c10a821d1a592a265448cc707f6375a4c0c5c313012b7e1ca82c695130ffc1fb8cbc930314d42d385c513011f5e66a877719a11c162f1860c88fb10f467d400d85ea4884006442f8afa15fc3828b08801b003429a82f3097501ee2178424801b2b7c5448adf04be36a4030807b0fae5d4c245840108fa335466285b70d4e10f4652843b084e33440068cc2aea72b7c12f8da900c201ec20083f9197936a634e949e8faf097c3eb87cb0f865d4c6d48130aeef10f40f75775909a15f42bf8dd71b961024a508cbca8a714dc55a544d9b9e4da46b84dc78afa15fcb2f4dbb887a34226dcc6a92ecd364e0818a5e9abf15f42bd8d93294e387a4d9c6d30b3e48224d6c9b3135a14dc4d74adf85ea0bb416e8ade982717ec2ff8aba95bf5dd427187cb0f8614d43cd8215043a5dec53481f10226357c0309777063a088c2bc87d10af60c6c1b38c130e2214244fa92211b7216e40169203116a22c441f89251b76514c0ea8adf025e1dec0848d969b77371ca148d829b731f2c3e185350f3615e46d98de728a607543bd8adf957a2b7c57b827d0fde5352609d7752ef6044c03085790afa143460981711b720754095883b107a22c449d92211b76480c6f385b72899480e2dc92029b7732c42038d849b73371c6c18cb90212009452f812d1b6620dc2458427087a466446c8dbb1b72261c67557758a6a5dec5349774aef714d417982f52ef61d0cbba577b85e60bd491085350afa15ec25c860f090e5de600a9190aeef15e42be82f306820bd419f850d0a6a5dd691084ba9a5b368c66381751a5928662bc857f14315dcea538da0a64f031c32d9326aee3242441880e8a69f0e740668855269d381670285111c295cfe0a596b2aa3f006403c541d82ae50724c0c98109754d0635386a91ba62b546c245238ace1b8c92a451f8a3e148a178c7e126810b9e17882e68d330ccc9ea951f062e1ef4b9f468f8ffa5cfc713464d8d321a3a323c6470c9a16c2bb7c57b09021b943f8875d0f2e1f64bb6c6490ca25082addc341244901d60098019012e01d40ce95ba85830e44160576b805e4e32147c6a90b761de430d86d3126a465c0d7828e81af035c06d8136aed305d4a1b57678b7e1ddcbb2cb0707b15d8e15387af269d054e0538152aec314243a5575f8e021d2297ac23f25ea04fcb75575d8fd61a22badc53b11dd585e42596169f1b0fdc7c657598b82194a6a8c0571aa14bbe3f592eeae8f029ca1255ab8fee56aaa87d50f05a2460cba35757847e302c0f65755921e229cafb575384be49342f18130a70f0cd49c3571d86f64d1a99cc5670f3d02de05b93388aab15540df95d8a95f02e499c51ab88fe4edc2a991aa91df06d494f88ef295d583e027971cabdb1f3c3e08746ab73152427c8593041e4eda95bc23300d64adc61d45e58bca57b2acfd28d2ac9005e00b95b88db3005c36c4761802e1d820dcc017037110c600b84308c97005c3255421802e583a09cc01702714cae00b932a8c0b005c302541f802e567a04ec0170139345600b8d14a7e7005ca10538f802e4fca09bc017026d465600b9194a44f005c9c7521b802e486a902c01724091d6600b8758a307005c8c15181802e46028c2c0172309007e00b801e8b63005c2d846bd8bf6507a28ec6bd0a3a121a4afc9251076489a491c95f0eee2094414892512461b4cba8c59f129d5d3e9df946b0d955d3627d8748ae9713f43874d138a72344aba4c1090d52519a963c235258d5b8610d96e0aaf71c44abd534d84624d328e3c231238d5cbe3f1972eae530dfcb9456e586fa5b92aa7c6f52a9d599e11b9666abbf1f94aef5601846e5802a2ec75d28b9051e0638146acdf13946bc54f58eba53d270cc3392cdd1b9e3fe86e69b1f08f46c7416582ca3862ae3c7ef2b8d035600b80d4ab0300a4ac048f591ea12ea428c23110a14d363f0934c82a309640a8554187565502997c4e5265d46ce11591b2aad30ca4ab455058fd25412ba3c7c706355d162de863aa6bb1fac9ae57438a7224baba0c02b28695cfe10783c4a6ef090c9bb51cf854a473ab9ec24924895cee2b395ccabeb058cafa57398dc61d2ab0ac7e32c295cde0639410ae6b08d41958ba4ae6717fc5d24d1984721fb468c573184725102966c65b25995cbe1b995e4ae5b196c11e8946ae5703e405e57298a765b8a338c67105715b16118853d2b7d4f563e387bf070a5b141b3445387c2233c47184530f664f52479c8f3280d02ce3f380b2ae4f132497e5725805a16fca1c57238556)) (q (ReplayFast.packedGroup 6 0x36cc68e8cef1bc618ac6e94771a4421d0c389cdc708fb2a2423e8dee8af70f1c1e48dca896b003421f885288fb10cc0308dc7197e10146e54451801a10e4429443388065dd2208c00d10a6127c2548dd687bb007414d42cd933a266427389a0826333546f383fb1bf9040e25081ac8193003424f8852801b0324534841102e20324030800d0a6a044c0818179026210cc56a8451097638c45848d8b07ba0424354922d126a06bc166830115fe1dc2228c41102e215e406487d1001a1f0c098874707a715f4286413182620f4c208413182060324030813104f6044c2088179001a15f42bf8b0908a2375c46f9203060222ac42f9567294237ba228c0c9001a1f44111813104be0c6424b800d01921f0c3e8874d0226104408181790a6a085410e857b087a109c0f78cfb1c0a074c586832915b1040e06481130a6a15f42bd845108fa12ec57d8103096911f623e80c9022600342468da1021612d617c800d019201842288d9b240622d441f802d1b320754097447d8192044c030800d08a2366c90188b1124a10440b884331b5e2b546c0893d0d52339c4ad8ca888a310440b880c9001a1f0c2bc857d0fa211f420881710192003411282230f8615e42be8215043a1f443a6842fa7ae368a208c4b50192003411187c30af215f410a87d1082229a42178cbd034a114423ec4a313c51146064800d0f8615e42be87d10e9a11269eb8cc6885f0324217813100c200342088a69022611240e98535043a085404f81ef08a2366c13d812b106e217c51882eb1b961f5c6c244518192003411187c30af215f410a87d10afe28c4251874d03524f5c50b8a1507c237ba224c42f019229a400682230f8615e42be82150fa21124251874d03524f5c23e4449885e173420891eb19dd10be064811314d21044030800d0a6a088c3e8842f1b3612e46f38ad5062e3614354922d126a06bc389442f81921f4400687c30e8e01842bc857b08a210bc3e584491b7616dc38d86d50a7614f464644498f9610bc22883db089247ac68444498192044c03085b70e3648b409586d50d4e1aa441b877b0eee06bc63584491abd1f2e29a821d019229a410a809f03de044c01481d3085e1f4400687c30e8e01843e582230af215ec213843b0f2e27d40d4848b19561c6c63e8b1a995700a40e98e131c92388c30c810b28b604a441f88cc98fb032403085b70e361ddca1b8e1e885f28c4064811314d2003429a87cb0f86085410e8daf1b3a515467381ef03a610ec3cb8dad0eee10ba228c0c90226003449d883d195631f4228843d19cd1146006857d0af6074c014812908a2042cbb98d80995724ec41e80c9022615f42bd843d1a12074c014812908a2042c6cb94a71c4531f649d883d126a06bc1ed80c9022604ac0e981d523d631ae064811300c2003411187d119d60b8c18b8ce50e274a5418087128823032420880c9022629a403085b9101222d441f83d7001a14d43e185790afa1f446358747097212ec2868ad524ae28c422883f91b0d31ae064811300c216e440488b5107e04ac0ea82eb08a20be46c148df8a6a12cc56a8d8a8faf0c04ab34713a4f61dc225ac0c90226032400687c30fa2048425a87130fae515c3a347d7824212d43898ad5042a088c02d800d034a00940648061044a15e42be821d0a1a4f5c6c58da3021204b4203883d1bae24ec24b8e310d5248b2389c2150446016c00681a501921f0c2bc857d0fa210cc6818dd309461d349eb8e14896b048410a822300b600340d28471086614d465644338192003429a87c30af215f43e887470a1a12d2064c713087636440648713094a003463e843319563342219cc6b001a032438984a3094a364463e8cb10fae237c2198d29084e3492219cc6b0d4e03242bc87130afa085411184a5001a36440d2850d0e22330c9b48433195e5d3c6524d29801a05d42138d9e996336bcaf88d3a8faf31f46c880c90e261294251800d0fae32ac3bb8daf02ea34ea655cd3902ea36b263ec0c90e26128c3e187cb0a6a1e5c10a8223094a00346c881a50af208742bd977713e931ae10a822301921c4c252800d1b22069424584a31b8e14d43e587c30afa15fc6f68d291b4233140ba8c6b19621e5c54383e1152131ae0648713094a122c694800d1b42364466281750946388c10a8223034a14d42bc821d0af61db43bb89f51956387a46fc0c90e26128c3e187cb0a6a18cc3cb84a51b8e15f42bd857f0a2231ac63e83e11bfa34843538c7511be256a658c43b0e25261e8cc88d9130d1c4e4b68d910e2532a62218dac900f470445581af0212201a389c7130a6a36d425c8d2d2b5232c41fd8ca89963003465883fb196932c656a8d7102120fec6584d71a85635c441b88ab025a4704af8c17519a950ae6588d97254f05d452f4d71835e35c4403c6a9100e4a526b8c3fb19a9201e2df91c114be22c4194942a8e27088c00687d10a6a36d425c8ad5062e34b41e4857b0afe366c68e8de71b0a096408486a92c9e1c4c65e804302ea481c0968349106e20f4403893b0102256c6f195f11b9e021c0458cef2c1635c2389c6a9021200346cd92a71a9e0c0438981af126a256ca518de2ac9f347401491ed19dd56a6ad4802d004e32a2ad4cd1d004a32f26dac00d01921ce46da4d2d819234b42538739019200346dac5790afa14346c892569a5b) (q (ReplayFast.packedGroup 6 0x1126a108448996346043e14caf8f16175216fd19305bd32b626883ee833b06740c686b0995706740c680c89953063c0cf80c8994b06e406449638fce13c43798962993b1d643cb4c7d8cb64b4a63ad18123ad31ae51e8a3b148635e452248e78cca239a5f9c3a5071a0d6c40284c49613006c2434aff822e05ba076cbf323aa03b257dcb2b163e2c94593966f163923ae475923c88f3466446c9623001611e2573d18509b524fe3e987c50e9123aea0d931891c715dc5b641f78436006c00c81f72ede071a294c529111b18b421245278a4e5b823b0c61b24311bee0a282fc8cbf10e495880ff0d3a197c237466184b20424a3245318ec214c232fc4692bd61842301c10b03a600a44c38837025d17e63538c748b8b00a4a4581a089af0d143fe8748884703bc06443e7884614b206dc5c52ca200d4213846308ba036c03c43b18b3a1b1c301434d89ae4e22181ced907f644620adc4f32b19043637987e90df60f9c98f832302b6198432f88eb11c62234453893f06060ec49e987290d5204341a685f928cd2b66108933295ab0e9c0b080c895135d54a0a4a69ad3210042f64a5b846e01bc9e741418fce08ec03696a0826b04d40a080d4925f14240a288e18dd6594c6c8874a8d5701a4119832b265a5cc234cc2d1070a1a621a8caa5067e3172022c757046213d4adf890311da24bc1e581b50a2e2414425888f120e22241ce87e7193e32741a8834f0d56021c092812302a250b452d88e1008a22149f686ae946311fc8fd4a2788fe1544a0d4955836a1f7c1c0853b275e255494f43e78aee0e7c275815b07ce4c7a50cc3852dcd278e06a82b892ff0aacb41405580aa0144064491d83be032246fc75f07121e6a44dc097019121f638194de90a71d541bc9298909b031c32d92a48fb3090c0de838703d91f5e2e0921b2ba510ce2e487930d2e59a4ae99511086638f2002c0051aa11f46002938c8f970014bb545e5800a179203ac00500e91936002864c8c47001431147c3800a5ac23b8c00528f91d9e00291a6832300140c84713800a549235dc0050d751bde002966089c3001427046b3800a555a358c0052a55177e00286b28bab0014358457f800a57ba2bec005258115ee00295c88af300148d844c5800a177a25fc00527890466002811888fb0014913430d800a0c3223dc005248111ce002924c88a3001443e4449800a4812219c0052369089e0028766842b00148d44111800a0442089c0050fb10326002822680c3001435993c0808f0e5c006c56b0de2567c3cf4005808e0014030857f0afa0324a5083f90b72044c016821500b60034429849f0912480c6fe8ded115622d445886a70216236441f8925245a297c23d91bf08fa1b4210ac215000a0f5c2bf857d019252846f7884d00c21a7450c442f88e61bdc26242258dd65a0210ac04700c2100c00240479b220322002c451019203fc3eb8cef044a03245188dcb0af608546f39341001a214c2bc857f08de5884214843f0cf6353c6e78de304aa176c2dd86191222246c48e82a31b2236cc00282e300523614084804688230d0c95843d38b5a169c30642239142219c143421585ea0f4c208800d10a6088c10a84e3095a06a21e9c4110af215f437593d6844b021c042944c843b06d4b5141318cb625fa081c0112321032621980c90262040c65a800d10a61f0c2bc857d0fa20874286849d0e8e366c6e383fb1b39087611282230f8615e42be8215043a1f443a4842e826310cc064800d10a61f0c3e88449097e127424484a12b521c4c1e987471b8e1dc409887cb0baa34723e5c2790fa21f0c3a385c70e221f2c6a78dd324fa50dc30685bb0d2e378a3e5c5bf2ed20fec6f64771897e10cc3e880c90f860f4c3a38dc70e221c4c006885309421274ad48489020615f42bf8a2f145a04c41f08d211bda372c2df943687a70f4c25f4713801a214c25f84a1093a11240ba81131a3a371c2eac3fb1a4112fe081843301921f0c3e887490e26175425f8b088bab1c4c3e880c90f8610cc3a484490206088c10a85d50632355c4a58279078a289c17183011b1517560648433020611242ea85c70fa21f0c3a492688e271c4c0648433020611242ea85c70fa21f0c3a485790afa1c74a6c827924d235a2389c57d0af2040c3e880c90f8610cc3a493d70892040c3e880c90f8610cc3a484bf0e2628dc13c85d50b8e49a46ab471382f62c2225fc2230f8608543e882e905ee12fa2eac7d10f861d24030811304fe17540ba8a36889310cc06487c30fa21c4c3a3844907a7040c2bc83d28e2710cc66a800d10a6171c2248489198a1a9c24e8cbd0b7e040c2bc857d23d6329428687110da224ec21f88b313c51126219810301921f0c2bc857d0fa21d242244103819200344298223042a040c92b4433886601840068853093e12a438944b5865a2b9a219c00d10a612d424f84a90866104225ac00d10a6127c2038403198d11f6115889a81930bcc23e84b50ee21f5c06482ed0f950326064847c8f970034429849d09121f2c6f347718fae1dc403088df080e32924f1cdab19a1237e3b8811300c211f4006885309120bb42038cb9198a40d4911920288fb0bd417992210ee215f446f88f50b5a169ca27847c91bf006c030857d0afe10cc1f78ef288fb15f42bf83f508f91f5e006844110a51dc63b896808f97) (ReplayFast.packedGroup 6 0x3a7674e8112a69b0de49a654eda9da2f0286dc27121b609bab1fc05504e55686286848f27bd560eac18a409b37366c3bc90f497372f945238ba717ce56845cd560b973e1f84b05558b8a7a2fb2abdd57b2b16291ab05cb9b172228ec03794d4abe30cac18f8a3cabdf1fbcb3355c995a20dfc5f64bb986e22ee2497c343125d4dae3af936aab7f1d7408955b389e656be195958cab5356345f2558baaf613b45ea54458e065112ac4d58d148d34e63e4879c8c97192c69c54eda9da2f9aac1ca4d06fe282a420c1570306114c420557b89ca13cc52255799d123b7413c90229d1309fc13d8e88875f1fa41d7556dab5e2f1418f8baaa9df143438694eeaab7556c5e2832b1495556e196833114814f96abd958327c9555e5918a2306422c7a325c64b0dfe5612a9cc6670cd21b64af647cd84be09c4239c7cd08e5089e2d585af0e1e089a6bccb9b174e2f546bc8bcaaa5729040378b228c5b044c2ef851f0c595496809827d1d7d14ce3b485328a43148425c4c0d96ce0c94606529d8fc24a72963c155258d54861f694510e02188c36c551d94662d841908b44aa37294c1308a60a3f31f84a6a44e185a245921b5c4e323f252b21abc39906ae0daa241c4e12c3616c20b3c16709052abe55d8aab06462aba18dc31905ba0c6a8e6c0110032473412e41198b4616aca8d825c8223044408c84b686d70b441b54ffd84fa3ff2a6fc2a120cd522ea44850c984f3cfc14f8f5a95d30094bb4462d8c5a1daa570cc2715d22b841bb8af69e830a7c7a05487a1d23d741509050a8fb18bc0895467aaf229daa32c17514714ffe3fc87450fa64ffa389c2951b5e1c4aa2bcb8915b62d9a656c005195a0322a28ccc52c3e15fa9ffc7f90e8a58fc9ff4f3b8e1a05b418c82dd29c1398e7cd8e6304fa3cea796c2a3053e3d1c727827d1e59513627e942ca86f445476f840722653d1e151829f1e8d50b61f683ef21b7168ca275025a04a3b7c13e9132a0b7436c151829d20b5436e86d82a1209d43f67c68d710542360282ac2e324093d9682a90fd05423d92a15cf8d1b020a8c65c53ff8f8e15fa9e9d3d7210e0164a7053c996962d9c1918b8ea78b13f49d553c185c60bb418b538d86c25b829c4c16d0e1a0b4418d451d8a3a12da574c36f06fa2ba2613c37b07020dd4613536b8fe61e626feca7709ee315253dc4f114f526de1988329136d378e6fe8de2a6d354841cc45d585da17529a0c09727fd387e03589c48bab364417b81aa8443175470f4213842608840d25333812e0a6a241c48309b54cb62e09222a63f2d4c3aa8b88a5871f9c3ee8c96a58317542ef84b69f173974ab68f8a92ab18dc4aa47638f9e1f043a443a5874a044c1138762a4fb1f4c11084dea4af521ca1651a1a342256a926d0e91d9a0fec8794dad9b5a1c4a269c4d30225490629e955aa44f1e4c2e492238c46194a90dc4ed18fd475e31791d6a433300c25c52058ed25142724ce490a1917be2f785b09ac319443248d609b5f00646d751fba3924bf28ebc35b052d47563fe857890fb1ff443e51b5800a0fca8d8cd6102250d5e3e38357062d46a624083989f1b3e34ad984072b1507961ac923d0732079422551a7a93647ac1c58db4a29f3c248a7840722d9464e38183372b09460e3f88578a2e310fc6855119a23226328b2c3352639446619089b6a1ab0c845a5508789c654e283bc47304e941a6118822d13813fae08984731ac209d27c6cf7d1f0a100472b4ef98616044a3b1c7630b613a769b587090b6139ce6928f7d07fa3e12724c4cb097134962018f8c98bb349462e4d9f980e367c62a4e3180d629da711c2371329387e2ef84b89c2b005caf64dbb853616ac6dd4e139a0639fc0bc8f089c0b4fac8b84dfda46a392c0bc8e5c9bdf3fdc7f384071cfd37b67c4871b1f09379e2b3844a9bc748d47294dd79eca1c647b44dd39ba63f9473e83fb1fd5374e6e9840707f239ca6e9ce7108023f7a6b0c70b0e0e16c2166cd610599373e14d85af05b5372e36c971e9b8f18b408946c38d86599a6ddc5af0e1d36d62d28cf29b671c3c0894daf803a05ba269c4d30a1936b61ac80c89b470ea43c786490ca2177c2d847418f121e3c08947358e6a1d040894da18a2a16948f546bf8d7e1daa65acf77196a3dba6cfc32914ed36761c08a7c826b084410f8135034933be0bd8cee9b373af486883fb21a536667298f5d07f63d7a6cbc4812a210d3602b834c9b1752dc2864d8795e60dd46114d4f9a9e361c89a871d224d361e38d871f225536166c2911307fa442a6c2c3f70806446a6c1d6a50a191eee3dd812e9b0345949e48eed07f23be26b8d0691ae241dc74e4d7187f20fec7524d698a0e06a26afd4210e8d355e0c58197019132e6b8a8cb9221535467c8951d1f0112162428f689a9f437486c871921a934ee3cd87c70bde1d6269ccce50f8e5612696c08f017934a638786229a4b30341948a7c9a430864108813903d934762e584929a13168c13a4cbf8bd65b224f6ccbf13d9112622486529a0705ec0ba8ff499f73b64677c1751fad33ae75e958921a9339e386816d0d624e3a672c6e50fe21e6266ac71b210d334613a81b923060322663c219042207c2662c7c70f7a1d1a661c1eb03c6032265fc37d2d2d27b64d5838113d932f6961837b06fa2af265cd11b080e3b4a65ac4071ca9)))) (q (q (ReplayFast.packedGroup 6 0x44247b584f120813eae7e88fab05423c7a820c5bf285224ec20288b31d9a36ac7294f6ba12e410c1508f489e63110425d44338866352e4b6977299d7416474b827d1ff533967b48e5304fa3cc213bd2672e460aac34c91cd04ed309e82d8c271ed5315667287c7283130ce91e8de6886738242199176985f13cc11142b5ae460aac1c283bd0776475c6a59519056a044c1888dac945f045c16d46d5858e33ac15f4223836e088c61786d5208231549ca8c3315362a742fe832714c21a6453693ef145e2a7c9f5837705f244ca9f7c393244a5b0c4ce8a1b014e0dd47bb88c31a9d30ce198817b02f20c941d98c95182e18dc34c8c9918660e4cb6195ad1cdd4e5617d82f705d248cc54e93eb267228ba919c331064a305c8ead1c927ad410661797728dab30bc11181b71c121b5462a9221251a467c009803b23aa2a741938a610d32321c820921bad0e4f5a820c32714c21a645368a9b0bfa1c7478a908b1f3a09e414e828b2082353c52982e307760ef415882b3239256c28ead19f007648840bd81791ce2100c73e46d5985e088c0db86d515362a742fe9221251a467c7b4803b27e20be437890d91a3a0a7482c46d5a51a467c01d8de323aa0be436a86f11a3947568cf803b22ef48849f8515fa4423062675c0f1057130be11186109833159c25d4bf385360e145f94a2f953618dc54f493f87264ce2499cd7b09b2190c24a925509bd088e1118cd891d339a414e8e6e8dab33ac91943b39c264fba111c8e904462a7c54d8637076648842e3860d0bc2457ca5243b391d257c4bac4223836e1bacb68876311d2088c19583250daa1bacb68876304460cac192893302f205ecaf897590765088e37585f1127e486c64b806f0e021d243fe8c5304465b9249fc7110dd657c4bac896d24424fbc31b806f1d9e3afc7368599005a4a0c1ec48e98dd65b44a0c87f10dfe38a430646d598a6475460a46cf8e0223a22ccc6d50b321b3a499cc5723aa3062474d77911e906de0db95a2913b171c93143b38c6e25b473f41b799b223a4a5981b70be213941d98a2f0e0250643758a390e925dd43fe89332eee28aa1d9c4f3296506de51a86eb09d25b443b1893f16ee1c04a0c8113171a1ff4a3c8b6325ee5ab49ca91c907662d546178b7f059222740db9176aeff2824b048a2aa96733644748a3302f205ec5c295f109da2dd4375870128321d245c497590ffa18dc73f951d16c2052cb56837d296523a666c85f12efe13942798a35145e1c04a0c86eb14721d24bba87fd126623a4515577f8be228cc5c284ed16ea1bac380874928321ff45c4977f16c133ae14e8cea9baf375c7b6529f91da4a7abc3d245058d5e16b6182c6af070a2c5a95529855e54a2bbfc2352efe5102bc0d2b92ee95dfe451892d2ee9232e29d89f889b7178446544d9a37a45f426c84db0bd6190abbeca4909e62f8abbdc43b1d995dde45383b2aeeb18dc342416b9c7209bca24827102d6586abb9d7730812101491090e6aee73b2c91084031d7d4d0e32e9342aedf3b243bb8eccaed7298c31b8a66aed3200466f57558ffa337a6fec24d0ffa0f1253dca7b1bf95d4e72e8ed9053a3a82ba7c69d0e955a5e2d79696a7d34fa45c3574786ee4a72b8fc64f058d044608888f4ae2b315c31b8bc0adcf594c7c181d51e45594e0eb81d11fc556c60889652a3631e2c3c291b0a7eb085c9fa557fa8f218dc86a4bab8dd612ea08dd3db064a2eaa08bc1170235361eabf8d872b615ac61928c1cab7f56fc51547c58fa61f143a35653a58223d2aa3d6532d615516aa28fcea1bf437caa356c98b92188c3c28652a7e310fc25d51f7a38a47dc9f855bfa81e28ca6e3c7f72b7d18a63148dc6a1e315e483b468b8a92071a241c68b0905437e86f90e707ee43c286fc3fd0806437ab29c6012ca63162b58d65316c54d463d793509abf1fc46af56a5a8425062b51c7f10f3546c61d391b0acc30cac18f8a66a1ab4354606558996ee2dbc5c2932f1671555eac49556a7170cac59652d5a5aa28d4b308b62a5ab4e2c96a55f18b56169430646c18d8223d2ac4d5f117460c945204b51ab1229023a2c7c70f7a1d125a7d60117512d0e5168b4306422d6a599cb51169e4cbc599537d863e0cacabb8a6314ba27d49be56a1ab0a575ab4bc5a70ca5304e6098b170c022ae2b34cabb170e2e3cab88b56a1a7434c86c83f921a159861978b8aaca717fc2fd8b649ac33584ae4c4810e8150cea198be8a83b1f8cb9b53f5841e07b21d8c5b707614b0e274941ca57f0decba34a5b89e6296a6cbc46d1b2d1af63f286bca3771fb495f46ad80561ab2518c7e52585197e11891ba87cf1d9451840db81b6197a0e1c1c307cd237e3fb88de8d1f0cec347447384be11ca227c4e5089d351e1168d46a57b1f949fa46218fca4af22bdc6210af5556eae48bc4a7a3556c9e84075812a01d2a8fc0132a3d315662a9652a8cf16ac00c827298ab519c195833118a9594e5b08b87065e28ca6cfd0e521de0fec7644323865e0c8c5334a999532367aacac4e32b29046e08d80c8aca32bd41938ad6981b303453e4e899d1244b286ad0d51471593e6a48e8a91df2a7c50d8a9313ea23ba53dc4f314f52a46559837f16f5147628e84ba94b32a1c5488a592cde299a211c70d273506b6afa81630a064e9c0d640458a72011207ec0fd0845) (q (ReplayFast.packedGroup 6 0x9dc04891a729364a046799603048612fca87917900ae461457f48e9926623a47464c03829a184253dc0a7141129865308a7b05463c2413c903894f73b6413c902094c3397413c8f36856b19dc15a414d829a1a7466c43b385f213620a6c0b724421a740a683b3052e1a6c26c82e321fa29768fd917c93233e44150908287671a6c1d9493384f609e478348e984fe09e481b43b3829a1a7491080b70e1623a41d9843309b209e417c82f70d9e28dc7028d51054241b4203908291d348843858d511de6453c15192eb05c61d3c1a6c94b062a0d34189474f857a1c7e1c2944a8e173b1c3a790fa8d9f48d4681817505423eca0a6c69d244211b405b8e0923d6168c367870b1de6053497e470b88da200415e9603088e09ca383d16d04fe3c22367c0b723d603ec2d1869d2442190c77981658d3e1a4c3609603057e252c0b282b88d8311b4223846107e1190e8f585a5007211b48d3809100fe0a6cbb4950f1295136626c8643210a0a74894464385460a8483144d99e8a3e4c14f8f7288673c2472e82a11d410ece801903905423cda15ac0dd05710a4e23083ec836f2d141948b8682d71f9c92889b682cb52dc10f91ff0e160c6205bd221036e059405b82932b464f5c0b582bd14f60ecc196832b12964724a7182e324b254f20a6d221118647ac01c85a3056a09d40a68ce7097607ac12942b5856a111a149c1b702ca02dc23682932b464f5c1d294b70766252c400960308660cc419284f3182d10ce91b832709e229821d9c1b72ee50e9667283659c9a09fc13c8f3885a7512c34f86930b9a0bac11183a4852705949eb80b702ca06dca5b869f0d26568c8f585a30072230c946922108da1184a1d82b50882526c22396491a5a12ec1f8808d05d20bdc15c836326720afc1e2822921be0a4c2799232852727d4149925f1d110ad62b4814b09750a5e1558167057e1a6414b946705290a4e149832714c2264452e8a671c7a283a149ca33131a282451c96c11459088ea2593d5057d05360a5814d04a6339a0dbc69d016d05eea9290e682cb1bacba780b782ca1bac90d816505f2230cab18165016e06dc26c82f905d610cc375894b0de20b4c1118293118605ec68e83650e3e4884278925f2a7905ee15a817b02f20ecc6f182a31cdd13660db82230866059437582930de202dc8be9221204e13cc38342d385f605960b284d90c860bf491082d30d9e52dc360471f983a4a3447446cf8c86488425d856912661b3c3218165244212ec26c80b70e9610cc1118c031af638e415d843f21d240fc38e871f1a9e4facb25829f211543a6b258c1ca07f2a945508a1f1c36268260ec17b02f20ecc734829f1cdd300e3a593d69267190c8af46cf8c86488425d85670ad2190c0b2922109b20bf416880b715c254f2321c4d9016e1d2c17491d489b3059405b8433044606dc26c92210d9e3064910874b097610fc2b486428d9f02dc0db84d9044610cc3a581650076467c99c814b0c850ad615a8e908c870a4c32184f5064a2b7460e863707024092321c2b527d6409450f8381154913660db8223086602dc3a582931296059432182fd27ae13cc26c8c031266059c3674933a44245f48138707856a3602367d245041a552a321d17d036e088c21980b70e960a4c4a5816505d200ec12e919f02964f5c27985a309b2190c499849508fe565415a89f527aa4fac92f912e82cf0aac93f416582ce488417b82e30d9e52dc0b283150e0e23d2367c167086602dc0db82f724421d2c36783bd0726088c704829327ae12dc27982b521d21354914903f1e26100c77652298b96488a874c74b052613cc15a93f11b01396608985e50e1d1b3e4a594b727ad059e05b874b0866382491082f705c639641c983850722475425b874b22fa4f5c0b3847f077a0eec36790978032071c02a5027abae3dae93a919e9cb347544a546cf84ea487c83b42b58c6e5dac1938aa485270a4c27a832518350a4e550832714c502de30891ed0dd63f4415a9191002a25b42e38e092da21d8c17e86cf016e1ff46fe87490af20b0ca1082930d7502de15a8fd10ec61b3c0db84330c1625b417e91910026171c9108c550be2088cae382c72be2183414d85e105a20d7405b84f32a66118c25d85510a6a1624484892d1ed6409c84b83f71cb20a8c76950979da20a8c72b502784f20ffc20290269ed754cc9be8f6a8d9f1b543fe8dfd078a5ae416142b5a4420bdc17c91910d9e004c17185c7212e0db421982231c120ad4b6e95f12d4a0a6c279838b097612dc2a8853508e24d1c6068a1314f2255453a5097a4420bdc17c87630d9e41067e886d48d9f1ff43a486fd0d9d3f462e387049ed71a1453c48e982f605e44748de29c7b031c0a94c2f8b7216f4882443388665dca39bc027005a39b2219c4330dd61842396c5c30e5a1cdc3729222886710cc91091ed0c162fcc61391910026171c2f88c2f044606dc30895f10c1a5b4462a94210532178437b87fd1c7a48a44508867080a0a1a71ed6ab14f218dc9264d4b83a204aa5f9cf5d21a20a8c874460b8b8e1844af896a52eb110cebb98223086648848c891ed0b8e0be417180131ed6352c71e8bf30c15352e219922123da0be4171919100421c441118c2f1a963dac00985c72be2183414d85e106923f4487a8405208258627e8d0eb1f92481c8474f6ba90e) (ReplayFast.packedGroup 6 0x512c8e6968319be0b4ca3d846108960fc42508d81197255146cd82a303a22b4a033c6930d3e2644286846d23d6230c01c8e090b4a400c033813b057d019e23689910d3e1a4c70491eb0b4a400c2d985a31186027c34e867b057a580cb2484410d82024c2308d8121ea367c6b8952f0eee18ec490891f116624942cc8067069a0a7c7858cb880cf05ec300880900ce3b2a1eac569089612e4a5d931882770ae410f80d507aa110473c813b0971400e46191a7293633cc0a585691c920bf41af81129fe711b433d82a10c365a24a308ebe9fbb5a0c2254fb388da027c4a593cd0882118449981b7136e49440b587e11e1657345c749d7ad12275a7d2c38106f631727c9cabb06522aaa741ce8304fe09e48024f9195620e045b94f81842204e40f74f739eca14f4bc18b369ecb2aa41458aac9e8b2cac4da8b25154e4d6c5984f37956e0e045c44f0b87260e1469048e7965e2c7459589b511ce2c92784d0f9202a09f47614ee7a20e407413e8ece9dc73dbc759d05f05424452750c79519ce0a8c1d249b7936e2712746c03903c2526c9b44c1f86ee0df460f4e898ad6573273cc25319f539765918adb16553936116899c9c7b08ec118898a9c730e041bb8aac9c27474cba24e05966e4c7c7024c8d8a763232702cb53156e2db40d9934e91cf1f9c4734de38a7a514a690cb3d16b2271c5b9933517111e6624f87989a07138c4c84cfb8d62592236dc6db0dda16c2677d18701d24dec0628b3499cf3b3480d827d2209339629c839a86070c0c8874cd58036425a63ed56d290931562ff8be8983b1c0ca0b4c0d949a2cc41928bac98073034b3090d497571a6caf3499185822644af3949305812bfe239963e94c344142038ecc932311a4160431980b20c62474cfad1e420a847ee477584d64c2a3a4c4091dc51c2e124880107891c1e5958b2f16465bdc58f427784ee06ac124880105ee0f12367c269057d10ce5958b1f164e26d43d38b24862b51b44e242c1a9fa09de1608cd900770c54160803b04ee4f44219460b965656345914433a4421c2a13bc31508660b0401d82771656288c5968b2f0ae21fac2fd966721f63c1c48193db2d121a6491282bb16422cc458e8e390cba544c59343b38cee1e8406e95e884ef0c5421982c1007609dc910870b0c1617fc783968905760eca305ca4906622fa2219c2c119b210ca26cc96f165625c45538b3116421166331865e88670c54236803b08664f44b448ec688670c5423682c100760af41a6827724420ecea248ef2869b5a245958a23136a53745978b1d282a031494b43158582336401d93e485830b0430586970583488422c84630582116408080f90d3a57c4308803b0be20ecc21991910b8e54ec009860d2842178c1a686d5053601bc763955705a20c5222cc69d0c220b0c23784570f4210a44b68baa88af1784a98443396562cb4592823725ad0ece5238a4914861fac32d868925c624c2160d221007617c434e91ed232225b42e380130c2257c4a9d957b0c1a5084b5286eb1756178c2f0961b0e920b0429a820f0ffa0b1c36a829b278e5df423183b317962f0456694ed18f90ece1cd9390869b1ff41e282f90e910b0638094b70e921ff4aab414d8236292c1938a3c8077488401d40b7898a16c201dc03b19b20534305803b016e0b0414b84330e960ecc01d834d08670b040a68fd0858300ec05b82c10e9610cc17c8991229d10ce01d82c1069b1ba48f542c18076053405b8e09058247b41a6919112da171c17c82e300425b44b6e95f10c1a5a942f084c50ffa54fcabf845704f23b9c73c8f0b08663aca22bd0291f4a40ec80784338b7a50e21a6cc5514c225b41a691291f26384c7fa8a3903a20df4bbf434d91d24fda160cec721c603ec1fd860d0bc243b201dc03b08760b0202bc46300b100ee01d829700ae0b0460180b71de645f497e843f23920d341739508869b35449759753069a0a74203906c869b3e44893829d210500ee1608c03029a02dc385803b1de60d344a58463063352dc1f68d5b0bd20c621a6d2252bae118c9bf83f0807702dc0a68c0305820b0c163803b07263bcc237845708b2347415c403b829a0b1c05b8c030582015c3858277233e00ec1a696c31aa24bac219843f1826594c2038e7a88673c1c8938ff302ea1dd21a6c2c1233e00ec2e5814d058602dc601827700ae124c32997530ce2037469089331bc633bc0ba829d1f650b06601814d016e488402b870705820a5c26c84331eca0be417b82e30d9e28d451b85fb15fd0b0605b8c032442453c05b8c032442015c3838c1d0e1605344c882e31aa23bcc15082c105760d32160c2f9057e0b049128385289659a466a9082983b02dc60180570e0e05341639221016e453c60e82a11aa1307605b92210e16453c4c882f905ee0b8c0a6839315fe0e141c88d512cd2304c2fd80a713852bfe8a68ff322de201c85f499193222bfc2038f810546443a57fce5d05463b624c8cf910546449a499ca37146626345048a2d29ca029cb5e48e99bc60a8c67d470784ee0a5c2198f6504fe2644383427791d2405a02bc0f9029a0b0c02b82b10566230c910814d08de1104216845d22fa4bf48e482e90975015e0a682c3058e02dc6018057029a09dcb0187c1057203742374277ac92023415c867708dd015e9108ef3058e47ac2d285a30072))) (q (ReplayFast.packedGroup 6 0xec6bf844108da200401d8249057a386456c8c0b04262464113869d08d206ac2308cad0d2610b40d2814f0e160db4271809f0cf647ac461838505c616cc25c80610a1e374c1ad8d711b020fc47a28f651e1641a47b991630ee6134c4718e0489a7552459943f18c360b4c77d83f10eee18ec48d8921233222cc69f91c11dc9089ea18822709a5226e25089908f4f0fdc76947218fce1c823cac779178d1bf611f852281af035c56c4647a302492a04ac095113504d609a82b88c8702ec05a91808a670a8479e4523827e14568ca81a48317062c358939685af145416b8a128a2b0dec6ce44d99aa2136473084031cad136620284091f0905360a693cc86b70d6cb878ec082d71ddc0b5403b88d200ea1a6c6f123b108a68c791de84473a441d282a11d05079624f81f482f7199c3348e1480771a7401d87f9288a1a7401d944700761a743fc85150e8e1bfc37e864700761a740f2817b044614543fc961f06da340c114951d15b62d045ae846d069a11843d38b4284531a7401d81e502f6088c28a82e309b208a460144d9aaae1a7417b8e9100761fe431c846128a2374c1698efb0eee0fc422083a5005250e4742827b1d6d0fc675a97251dd10b4e13c8d4884471a6c0f283bb070a0e4c01d9609057a05ec34e87f90a2a587c38982230d3a00ec3fc8d030cf61184a2882d308da19ec1d28e911d06186c150813b2d12542a0bdc69b00761a7428a817b04531fe4291874682f70794114803b0d3a145423687f906da1c44681846128a20fc40bd81652b7e01acb88417b9dce339c0bd83a505c616ec6d588b1124a50a4219ceab080e42521f8c69d00761fe40f282290a2a11b4a9c846128a20afc662961f06da340c33d84412ab210b41f8814b260612e403082ad1b3e10cca2b946f0eee43d2219cee719ce05ec3bb952f0e6e05aa1f8c46d198a3a32114c69b07760e141c9803b2c120af434e87f905f2587c38982230d3a00ec3fc8d030cf61184a28822905a743f426c422985a60e92111c7f92c3e11b4b248daf19f5079634d82230a2a0794114429394160c8456042298d3a00ec219822908da1fe4b0f864b08c25144ab183f1197108a611483a484471a7401d851503ca10cc34e803b08da1fe4b0f864b1a061184ab1822307e20a4a219c46d0ff23314b0f8441085a10cc73c8daf2c9110ce0a593032d3d0fc665e843285af0df451042c1a8de0a8c2424293a1b243442038ebc8453555c74882a32af1088e3ca8ea12b0653b41ea958d00d22e8c8fc8bc683cb1a6c01d9609057a1a74236864b1a0614540f283f104462c7cb448a23181a2a9c4da8b2b163a0e7c0aa87e10cbe15c406294050d85088e34e803b0c965824a9c87f90a2a07941f882c12c3e0f14108820d04520af4681829304461184a1690fc84471d1c37f961f0512088ca259683239a0b5c174853307e606dc22e853519723cdc7c88585120647f45e98aa907022cf2149c69d007611b432596090ff207941f8961f0e8e1bfc66283c5041a0af404f829308c2526c1b48d211c7232e21f8c03b0d3a1fe43a386ff2c3e11b4abc8e9107e25a2460687791e2a09ec74943f19d220fc4151836487e311b4a4d82931d060a7c6c041e580761a743fc87470dfe3314b0f846d078a0834b0482bd0c961c440f283f10c86512c82d829308c2348471c90d28c870af4236836906ce4734a4d82e907e62fcc39b8c2f101222c4492946f21ea366c2cc41e588da19ec673817b0f2a3b9c2de87790b3224ec49b88b323a236ac1d2949b19d60794a3145158dd600ea269c5151fb90fc658f968914462caca788b30869b44644dc422180d628aa0dbc4fb04424a6a0b5ce1307b105964dc940f1381046e66d947d19e500ee34d803a80cf550456b8a1306522bd201dc03b00ce26446c5894a8077019c23682bd00761434a5b8165069a046c51d8a3d148e221c525416580761434a5b8801057a05940338d0308da1a7423084d32d0610a487e84c902d60be417b84b882d7580cae683f10c8624cc0db89b71f2614f4053816b171d190e1b29579053a3a0a269c1650746200401d850d0d3a11843498067296e0af4681846d0896379c29a855107e21d3c1c290fd099e044c90e921f29a609721f8d603078a08a426983652af20fc414e91cd1d05134e49981b7136e3e4c2c280a719dd0fc61b2957905460a746c08e83023304641f84165a3da019c681846d132247ac461850d0c86168ca5b894b057a2004b0196491f663a0c0b284411b02134cabc9339053e3034b4487790efa3c42269ce0911860bdc1dd84b9099a1ac21eac9cb2b1a273a1add0e7205a3afa0f2c1e521a20a7c82841e599be0a7c1ea8ebc80cf1a6c033413b80565182033c69d00ce12144c8850d296e04ec0f28ff305a61c1a0f2c13b057e382434e8067090a1a4c34f89910a1a52dc23682ad06b6275ca3782a303ca3af45f983d5880e43621adc69d00ce121433d8ce702f636ac01588af23a20d6c3ca8ea1292e18fc784877d085258421adc99100ce04ec15f82ad1c121a4c34f81e585f20bdc236846106b60f5412981e486b7379ca2e931883cb07941cc80c906b6134a09dc69d00ce121423682bd02763fcc169834c9fe71214a438cdf0542298266fd059080e3a5a169cce702f633ac0158ff282770af434e8067090a1a7c4c8874f0232) (q (ReplayFast.packedGroup 6 0x5a4a08ec17124420bd416e846d2c0e1d3c18e84e309fa141c284833f075e3e3417683351c1203c40c8811d233e172c00a80211b66159c21584b90eda18cc65c846d0c56198458984870d42374c26991c10b7e2c1a330d26b176e2eccaa18c112b1a35c45d8829d158918aeb73913d1dd63f948a290b102560f2402180870cc10476236922109c613f42838509075e03849108cb909fa118c08e848908523e343158d808e9f13f4231942c8c570a8c3158dab005622d441481a1015e07447f8462b9fca452c3159158875f184462c83af1f1a1d3c6e9500f8ef23602803d5c90bd6368a08ec4b9089601ee08e807a81331f1c3de96c880f70264292807aa00b4404764840121dd400e1db82be915338240644765a83648f414d87650a550ebe4548b8716c22e141d78ff38bf657e2454c8a9281e2d745b29547086d316630085ff18b13f76841916f051e42fa491c5bb12453f1eac693e89f6754045974fa583a6151a7b9cb0d0c02275c7b98c129f273e445534e59a7c639626d9d5112bae36ca648cc91162d388e33e94bc9b1f363c7114f459b1e3d1411989e69f232cc429e8b2a9ee714ec29e8b7c9a07340ca6e8a329c9b08ac7264f658bd20fd27a2cd8f1c4629da7a0c7e10b153cce1b7837d16b131469208c509e5b3d047c34e639e5a3ccc14e8e629e674224803827d1d4d3bfe77f8f769e3f444c8ac90b120e20a3c8ab4e238476388a785ce0924453c261a082c69dff395413e8f329a530e8c1998d289637029c58d4efb8eaa5d1a778c3c7079244da6a0cd411425317e2b885750aee317a37bc01728421bda773d5772aa93b4e3ef932687a31c1c1e8428f853e0a3a760c7eb25593a861c39366968316045a04dc78746371a749c7e32c253a361c4947a8a530264294410d89d60432420c4ed108107de2b381f69d0b08b498847c58f8a5142361c4f30d8529a63f38a6889df13bc8d74945a62e2512741c321258d36ceb4b95d3100a36ca32cc6570cb2244273ccb810a722e1a72ccbe717b614ec5664e3da94626425f9c9250b312c4e978875d273e321a586cbf316262c6c29b8b0c9c733e940334d3b8fee34ea70acf931411384e59e95109c0b367c0eb81d51e3d36be7b690dd053a4172649d52902252fce5f9853d0a72324a6cfcfc721ae074c7ad4d9d9afe0b1a6cdc8df190d070631381c126a5362e3d082c29aaf0d7c0894c59992a563462c47078f7e1c1a065c02b0195354611d94f69a430cb419389d89a07537471e4051a2fa1e840284cfb88e25d6a677cd852da6443a1dcc3b9100933ae1fc8eb099bf3bc477f83f91dc9336e88b911d07f63b8264ccfd302ee3b42646c83f025530be27c929a9823241c4a092bd18221ca2606c51f243d1ace3c2878b0d652fce6468c98976308c42c54b43971e2e1c29e8aba8b075dc42c147258fce1c922f3c55b097509be8d8834683db086410881ec80a3512413785e700a211725a0ca310fc21fac64d4b3d8f825c2a59ac7bf2e052cce32e865b16692c562e095ca95bb1314907479b8eb21e6a56bc1d11f2d2abeafc970095533b6c88884072259275e9f08b8c936f17f43424933846e5afa489c1bf0a59239e215970c91c717f495e47d3823a561a3cac7df23ed1d3e0e88c128e0f1f1c3e787d31d391bf621585de8c5f0cd495845df856a45f43d045b397a22eec1b98bb089a73bec8b39141080245621eed4c520cd0d7e317835f07ba1aea25ac27b04fe3a3a00ec015003a04d6222825c807704d401d85091321089e09f9756826b00ec37e8134844712d455741358d36088c26985df044e112c09a85b3007504d626982230fe6089c01d84610bbe112c3ce875d263204d22efc567044516ce1c6923d0269134e1118d7f0075088e34d82228997029c25ad651065a0c7c56e436b922653b2169c06d1dd509de2838990844716cc11384b5089611a4230840f04ee088c113869d007631f493283191b023e3416993730f290b4e4eb82d31e1a09ec74742238b66089c25a869f08d21184225840f04ee1a4c34e803b08da264470484d309c60e94748822311c60a8c91e93192af2506c1a9876923b60bdc2ef92650996396498b8dd315b6074cb284277844e1a7401d846d04920af413b870712660dac47344b588d212d429a84610e9e26dc4ebcaa716622c8cb778b2a936f14d43a784d29227244c62b838115e1244e1be837b1629134e2d9869d0076134c65e926506321e561718cb88e9f089c34e803b08da092415e827706d61c1c59789b5154e2cc458e8b2b164a1f7411696c5074203142b8932f0cca245448389032aa22c9c4a083df080252dc6c089130dea2c7a383c2490e160e8c3a782f721fa302c56c8cac82a708ec0a944d388da264455783150e0e4f242718381014e134a25ac4691322138c34e85b31d2214d4113803b08da118449988e32ada499418c82eb05a63bec17182d12af212d43ca48e39d220e9411182a32af20e641a9926511c64c5a499c03b0d3a264474883a51c1219ec124870b0e9e0bdc1118e8318162b6430d8cad02760b4ca8548e3a492594405389d9064e27aa2d9c69d132200ec230944d06b5089e34d803b08da089c01b93971a5a02344c88e091aad0fc615f86930571089e11383f089a72abc18a89452e32054c10091c687e311b401d949b026b0afc3498134844f) (ReplayFast.packedGroup 6 0x2a9c2368acf0fd61954b3385ff1399384e3f586552bfe240c48488cf106224b43448e13157e19dc56389150802343a709c237018a4d2a6e7cabf0cee2b1a6d9cabf018a4bfa6c1cacf08da269a2bdc57b0fd6536a2bdcb850fca2e1a224c57b0891324e9d98c929a7715ecbac4d399f121de47b74d29857e400cb61487f89da4b123c1c7e30f051dc612987708d9b1f0469c45f38b7621fc44081af23a2168449a863b0be61b3265fd18701cd326e03e899098f314246e54b9b8a9211fcadc85930f8e535a18dd18101ab0a6c14c80d50f85069e18d83a908da069a18dd19f00260bd42e58b9b233e004c64382dd0b96124c9ee82170ebe0bd404e82bb087e0aac59a96a306360d1a5cdcc8709260b1c2b388de8e7715b40fa46fd834e1a6ca2c41a7834e1a542bd86112eb20d04b8f45e9ac0e01f203cc015003601e2294c33f00f90f465628d19134d091e2f4903322b9069e12386f1034e091c2e4869b2dbe0b0c237849306661bf20d3c2470de2091c0d3858f0e76172434d96df2d2e194caeb83d08503101414042478d3614a412382f318f210ac2378051066a2e6a63cc2470b1e163429482f32dbe0b0c19982b30b9648848cf8011002a32fc13a92230b5a371c61745298d3631e412382f30a522e6e21d842b087e11bcb6f82c30682360c3d04529848e1634b6f83b70a52172c7094529848e1634b6f83b708be14a43288d3b291e50b2294c2470b1e5b7c1a095d72d2e172c2d883d189f234a21d7c3eb07a10c2603589c685030fdc77b424785e645da0d3d1712dbd05763bb859928d6469208cc2ed267211ac2368119066620149108463013a0b749e980f905da03c4080815d1e761434a168ef282bb11b404e831d057e0c24b918059048e032464d85292912112a08cc2ed08c611ac18e809d068e0aec07c922121b6558c99c815d2b464f9408c8b9a82bb436c910846d034e0a041d781191cc636cc0ae43af8502436c9108dcf02330464a154281a44250ac08c83af0502304c1c089d68233473408c4281875e3d1c75941a788da14740d3828116562cb458e8f912df90a0604e846d05013ace7cd9133053a422273cd4df22652e6e73190251dfe0a840ae906685032e6c5a0960b1762241c4848867125a0a048fa82611751373e73190671b6740941508efe861713442864277861609da64dc09d08da14349eb8865224e3f748b64c59a4022dda62ac5ff193531267709117080e44d25cec7e71739304625084a508952ebe29e8bc6973b1fac5f44b138f66517a57ac38115e92c26ad48bc48dbf1b7c5e14531a9ea575c29846b9975e2f1a2f4c5d70bb640da1facb0907e9135626a85e90d721c3a583c7ad0e452b562f283f2928b39e455d492380823af2432d54718b23f1a3ccd0991d5a0fec84d47278bf61c9a3a7cafb0bfe2f8c5e68ba9173a59bc5eb4679adc20d8408d4613975a0c9c5f645158cf24ea225ac4b51e1a09e481e43dd8eb25a8a15bc2b719710ebea1b8cb505420f7475941178c325d2204bc097022e0d746e742b79ae20a747c6424785663be204ec0ff01f2027409f82470a2a027409f82ed2a1909de15b8112826f1efc3e3879926dd04769dd811d22b216ec8ab411d8b6a16dc8ad40ef8b7619048e991c081a31b8c99c40cf89fa058c0d4409d81f2047404e821f019e034409b80ef24d9027607f809c84270704249409d813a04744c8409d81fe09dc08e814524da302c109824710ca142428384fd013a488423689230c220ebc15d9245087e184c2e484931972374c7c68d7103a20a740d343af875e0bf42e58db3087e10aca7a8c488c270bf425c874f0c26529a1d7c5c90de236ca13bc3af0576051413b8e2c8e9f486417e4277828a091c432846d0a12184428384fd013a48842318d5b04ee374c7c68d8103a20a8c0d343af848e0ebc56a850909fa027408e9221028a49b43a7892388c6356a3a7c46d0c2209dc1ad8f8d1b020a8c63e427788da184465c409d81fe047413b8145013a04744c8850909fa091c23682132bc21d3c1de8d7f2bae5a5c38792288e9f091c21f95e10426264428484fd244211b415f919f05f2172c00984b91b2e36cc80394810da9027608e89910a1213f49108463028a49b46ad874f05760274214968305f20b8c236861101c20d6c6e98f8d09a6360487e89230a3a43144039150813b051408e926d0e9e0aec4c8846309fa356c23685090c2248840b880e10896127c24482e30e3e02740108dd31f1a134c6c08d7121fa16eca218825105220ec45a812d101242b23a7c11d028a49b44c8846309fa356c123886508da142430884e306da48840b8874f08520be4171835b1ba63e34269822318fa251401481d321fa2b6c91e95470692481c862474f828a2644284861109c60db40b8844b1bce127c1cc834905c60d6c6e98f8d09a625140148adb240e551c9f3451d8a3a3eca330cfff054240ba315d18b231a0a84838451daa0231521d7c11d2ae5069e55f8aa7159a2b444438ac0823b03fc179811c83234bf415c82b52a6d047619f811c82bb3ff474c411d8322091c08e81a702ba48ac9d5922108da0d0c17a82ed05ba581c28e836708d632e45db8bb309e23bca0c8c247023a069c0af922b2cf64eac910846d25fa46d46a985a30b560cfc0d3815d24564eac17686d504ba0bd416e80130a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf6455880881670bc456880cb141602744d3823b2996241c4a080b3064e2a9a059c0b30bfa2a9a178c0cb125e282a0d6c7030196282c19e92a8828f2b140658a0b013a269c569972f09c22b0a065c3e3159e051c56683b515a61f8411b9667121e229c0658aa72c0206b43348abe8197269c0358147159a0ed456987e107c62b3cb338909125a20c448388bd09e62a9c2ff93810d0a49442068dab0182032a103c7e105e2081c8ee43e3828e2b341da8ad30fc2599c484883108da269c03584f3046e2a9cad78ac5057a19321dac147159a08dc553806f07c611b44d383b515a21f9c1989415282610be484820525b10ed60a38acd076a2a9c1f195af158a0e8c3f980170dc610bc56487012c0a10c4089442f87c6051c56683b5154e56bc562842f046e13fc42189070b0a14d41a08c252b5610c43254437a30610c443e442f87c62a9c00b83251582464c218918287c72a9c0378147159a0ed43b68237002e25ac4b48acf0fd6296c2ff94cb120e24244878843117a239449688a71ac610340d68ac1158a10dc568833b0e065a546e384fb15962b248f9959d02ae0f8c2de8657085e43fa21bc147159a08dc55387eb076a532c48788a7035a2b1448388431ac62b042ff806f117a1034481888f1282296c1ef876d02e21c44198843728be238c39394bf030a2b243d686330d8a07fcaf994891d1a1e7c561836d069d10de5538331028e2b343f383b5046e10dc99285fd00d2360a233d221096d0ed60a384f315990a4e35481090f75081e10281ff040e4ee20d6c32b0769051e0a38293134d051e0b880e1028e0c742858ad10a0a326a0a3c147157e031411981ad1592055c276933c85272a9c0a38abf08da2b3c32e81ad159213b403785ff08ce181456341478c0e269c1498ac5035a2b240ab8aa7065613b49da86ab108a2b3c41881470ce5181e1498ac5046a06b4564846d159e2a9c19597011142210c27fc15709da56da149c29308be2b1a149caa7057a2b3c14982bb134d0a4e0d68ac9046601a406380eb1056233c96741ad835a11ac4d341ad82e206b45688469046601ac22f8acf09fe2b1c1498ac504a2157456987df109a2a9a149d39d1a320f7c44182928a170cc455341ad835a142c4d381f9158a181c56782bd157e1994339c465158d181e4d3806b0e2205c433d85fb0c0e2b04553807d0c220cc4335c3331d95142e27b846d159e17ec32e8abf0a1619a615d8ac48a170cbc55741ad8a16269c2368acf187624ac433846d159e17ec0d6450b80d608cc0fc8ac50a162b043039569159e211415e88310c9b45fc55f450b83f22b14b3a81f9158a01ac388850b018a2afc15e8acf154e147461d833110d20a12285c1f9158a08cc03592b701d62b3c41582bd23fa25320fcc23300d613dc3f4832f2c1a504200bc01715a2142c567846d0cd619b44d38ac7157e07e450589cd00d608cc8e2882f1056210c47288cf2ad2533c9948ac115920f7cab041f9802e2b440fc84f109d62b343348ac883f3142c567866d157e19ac563846d134e005c568864d159a19a456486f307c25ba446888d711ca20d426381f90cce4712334c50b260a2b3a326c50b159e19ac563846d134e005c56887e70cce2452285c01715a219543e78c3b1262242c46a850b134e19345058a192272343c56483df274a500427195ff1599193628589a7002e2b4432a8c3b126220cc0358233256e47140628dce8a17005c5688655187624ac2fd809d1416219c0d6caa702f701bc1988286802f195400b8acd0d262b3c0bd809d0496142c4d38669158e031c9988ad30fbe1934b4885f1035a1a24a838ac88c9b02744d3831d068a1932334c17b0cee027434982c28ccf01b4553417b802e2b34282817a8c0b055c43f88bb117a1e94495868888a7031c8e28453105505ee00b8acd08d61bac3b1831d02f617c45058693159e005c5668655134e08cc5d28ac507a30944937417b8d262b3c00b8acd0f821f3c0bd866f158e18141e8417b802e2b34282817b0ce62b1c3498acf002e2b343e087cf07a31d3418e855b2a6a342c1e8464d9a322b12302c0170a0a2b320bdc017159a14146e540178b022734505809d134e08ec0bd85350d222b3c33586670cda19a45638abf002e2b4c3f0932f18f22b243958604802f19a433387d50f921f3c00b864d2bf91a462c089cd14161f3c53f92a90d2129fe2c089cd141602744d3823b0caa0c741a28ac52e662a9a348c581139a282c0bd85090caa02744d3823b27c65a443b185f10bba567436c84e507ce2b220bdc581139a282c04e89a70caa05ec5678a7f0bfe2a9a0bdc581139a282c7098ad31ada1fbc56283450d2205ea6b6c581139a282c04e89a70cd62b1c063866d157e08ec32a87cf265e35b456483df29f5384e2c089cd141602744d3866b158e031c3368abf047619543f09551265e0f7cafa8ac8939b2b347318acf139a269c2798e129cc72b34236866b1cc53be63f592c90c4128665638677157e03145058a191df22b3277fc4e729c9286633b8abf074219ac56787e50caa1f3caa68ac909d630ec2fd88750aea1bcc495919d04be2504aef831d26162b04a828ac5143235fc561875515a53be6563866b159e195411d9596929b253455f4eb3acda2a9a731c9a7158e13cc03589150fd61f9c3f08acf15a22b4c3719516939b) (ReplayFast.packedGroup 6 0x4bf456a96dd0ffa1dc2224d5ed198a11749e1803b0ff243c21b1c14b272e00dc70486fb091e12842528d2d05d20bcc17b82fb103a11248f6844709f2023422f83ef242e526c1b1881f176e35c4269835b08861c6c6c08f1f051e1eea40fccb908be1644656444982964e5c70486fb03160ba4179881f0126526c28691c9104e112423747bba1763adc86290cb0d4e1eea413c05108dd207e40e814b088e382437d818b094a0ba4179803b0a1a472468491ea903b1bec0a580371c12062c8f446fb82960ba417982f705f61bec8f889908fff168c13947fb8faa28e45a58329171d1f563ea96b115491f56198832714cd1eee013976687e30fc416343e580560f92398c10903aa1ace0168d3c816f172405b86b28c131704aeb87310c111eb6284868c88fb11f4a0f47318e7a1cc499647a5842e086c6d64763876e26423adc92320211b1e04e846d0d8e28aa3a6c5bf0da50f8e1f18bc08e5709341e2472798a25712364cf3326911b1e5b18b6112662d6a355c09d27fa200c3ff82c6801b0e5400646918fd20cb44a4421f8422087c0d4468d827e4654b2e4689a3822fcc4584657a44200ea038c6ab0d1a01c4829865720f6101434846578cae1a2483e4691a44241aa32bc46d293d01c67d8865720020384038881d107605d434880f91e86352c83046918cae400407082ed05f20b8c17b905320fe411c7d8830100e2207c94a4689a442101c8354657a44241ac23686570d221a2232bd22120d6414c203865720f91af60e880168d5703fc74f46918b8e5b6c93b468da44225b48358689880e41f232bc05b063a26441eb85c712da464432b8fb100221c4439c907f0b7e2ba483c868907f641d2344c4c9285d195e30892690075142e317924e88930ad416141978d2e170422492708317065c0c54133813a04cc2d4418b813a062a057c657015e42e428583fb1d7502be2858ebb015e1a2491090b50076101c22b90cc8d1302bc52e450b8a163644866450b8066488485a80ff0a1519e60278076831b074c09540af815e0bb4853928d1eb2063414e919f209a06b60098678831b0bb485382f31f8a02bc0c690cd251a3d640e894a31d763654344846d1a761cec0d646898dfa02ba0c6c0af2946063475d4679834e4c52057c0af0caf488485a40af815e3aec20290c3080e0fec86690b90707171c2f09490831b488420390b4815f433c6ca803305da429c057829f054609748268f590b4a0244679928101ea59240de80fd03d6330c0c687d081fb576495840afa19e488485a8d91219a0bb4853805b063a365417980af013e03d407e88b5115e22648e8819d08825924ae790c903921df44ea83830cae18fa0cec19d23c903f69018fc4815f0bcc7e29221216a3644866803305da429c7ac81d101fa248441380af01c2142e1fc95d5217103f61798fc500660bb48538f5903a2488485a802d1b2243346ca825d002e16940f693f50a1619e414d933301fa01d233cc7c32561142e00b85b5214e4134b6a850b28c61db42ff93490ce703fc29440dbac1e036a334c08510da208c8e8923901620de469846679d3a2b5232cc75506f2484232bd67f2e61192e13482da81b311a406c438f8ebe0e3a322c1910f41159656f879e81b3192c32b814b281216442b281f103ea02ec0dc864526de1b343fa86790f3a1d6c3cf80d90db5195e0a585650c965bfa326ce8f080e40aa325c46b15bd19163228395175519162b2959e8c0f117c98c4605ab3620222eaccc50f2d036606c82c28a1750d49b68d3088cb0e140e344378cb619745fb43e3802e2f2c9668be2876b03fc4c840b78fe6170c3c286450d1a32bc05b43a781fe0d1601995d4828f0f3c4c840cb813a0b1a00bc0cb1416027400b82c7154e0d1400b8ac5035a032c505809d134e051c56687ef2e6e11845634345802e2b140658a0b125e0cb45684147802e2b140d680cb141602744d394c708ca2b4ca0e8ac6802f032c5058017028e2b44b2a83450baa33620a3c0cb1416051ca4e8acc869f1fec95542f180b6264200bc0cb1416138c2838017159906b60658a0b013a199c4d3414789e2005a059cff32e61005e0658a0b013a269c11d801715a63d0448488310166032c505809d035a269a059c0b3159e051c15e8ac4828f051c56080cb141602744d3823b002e2b4c7a0890f114e243455341478196282c04e89a70476005c5698f41121e229c178834f15a21c0c0a3434f85e22b140658a0b013a269c11d801715a63d0448788a71d650bc60658a0b013a269c11d801715a63d04484883101662b3c15e81ad9b662a9a00bc0b3159e032c505809d134e08ec00b87f3154e0bc40d68ac504920ce41e282bd157e03141a78ad129ca242441892fe869f1fcc2bc8787086d06b61788aa72b1a0cb40d68ad085e32a9c0658a0b158235fc562831f2b1902ce05982f115a2032c505809d134e08eca65890f114e2a9cb368d7f158902ce56980b31582032c5058335076a2b24a718ac30eaa1fac04e89a70476532c48788a70e1a051c12491c905920e9c1788ad1121224b4481888f154e4d644db85fd2bf63be455f8779158e03741a781b112310ed656982f115a2032c505809d134e08eca65890712821af436386c905e22b440658a0b013a269c11d94cb121220c448388bd12d625a4553806d2b2e039ca7586592dad)) (q (ReplayFast.packedGroup 6 0x5ec6398aa1192a2e2c279823701e22f4c43c887b1086242c46a8d632cce161499496e918362d041ef8c851af64f7ca74848f192234a4a8640f1ad02118c0fd817b08da31cc64a809d154213cc5c5806f046e2fa407880f901fe0934144828b186e0e14a4c9221056e0f7c99488d1119e210c48184bf192216120bdc1fb2d0203e407f82bb08da09840bd8b8517c6180403783311cc23b2c38f83b71e263b740d3829d1d4905ee13081fb08da50544838867050e14740bd8b2c850f0984a0a8903119e47f44838941108608dc3f381fb08c603c407c80ff0576093404e846d07460a1c3008b6f2b1236945e9932904be0a2c1ef840114d22d545a383c102da5384a5b9489182603241aa82f31cf50a1ea0a890323fa241c4a082370fce17b41538331050d0a9e5b79589168e59d46d24287a82a241c433806f050d09860fd846301e2093404e846d074628d454d8a83110e15c427887e70cca03345318963151a1c340b680c90362098450e823117620ccc2f7426181f21f620fdc4632d0203e407f82bb013a098443f866b09e221d432d91390c423be449381fb046e08c48fe88e3110e0aa4153825f129a28f4b358a44929b027414587d914221a6450748e3857602743ec8a0c90eb13c42fd8875172e294403794150662398438f88e290eb13c4b008ec10cba290c49889272b2e242c8fe81fb046253241538a150a6a0a2c7508a6a8cd721fc13085fb0fca5a0423180ff0576027443a8bf51502257403783310cd6303a43ac87f04c25a0407c80ff05760274310892b10ea25a452948758c42249c8fe893111aa24ac89c80cd10ea4ca45e9825f07be0a244b48a472a362534545496990ce17ec0bd487f84c217ec3f2968108c603e407f82bb013a2ccc61d892b1262249c472894111aa47f443f8b6d165628cc59b94cf0bda033443a932917a62dd45a2825f07be0a244a6d3df296e35ec24583b7056d21fe15d8463166630ec49391fd013a0384acb82372b6a1cd45128a2d078256645144261ad02118c07c80ff0576027423682612b4628dc2bd8b8716e22cbc59d82372cce4d0c481863323fa233c5e9932905120f7c21bd22121f909862ff8437153a31bc5f2806f1cc21c7c8f9892b117a21fc1308c808e3f0a841518ea50e3e3b72130c06f18de2ff4495892710ce47f41308da52cea305a21bc5ff086e1facbae8931124e242c46a91fd2cce292c52b8a85019a4ca45e98e01259e0f7c1458a65151e421c538948917623a8450f4949a442379a3ecc3912ac51a0e14e8ea6897f1f649a284be878303e407f86830fb23a841e0889a8d075c1c17987d882d302742368a9b06824894b048dfd153e0e148c48168850b11b414282370b0a241c4218d63169e2e42142c09d08da292451d94c925723b020b4c46d186256ec61a87df0c6e0a1415d8bf10cba2d4c3fe809d14da01bc2ff86831256219c1308c01117603fc4c8873905c605a2142cae3063a0d04610809d14da2d4c115846d18625104451892d2376118c6144261864a098414247a38f462c1a499c2ff25291fd607c809283831e4c0e047a584321e92322c0dd0c8917a607f85e886bf1ef41af43a98fea0ea20a3c2f5028d248e1c49672923b13e45cd490d9e8a16046c748f5846239320f3c3cb1de1069e23681a6806f00dc05e81e71c12247246fc23d0b0254cc04e8d50836f06dc25d4483a4fa120a1afc7c906bd1f5e16b9582832f170470485e30fae498c92e81970ece26423b1c46d034e468c93586528e6b288c04e89b48bdf240c8fe890f0742215c154814f26e9153618c8d7a87531d742a642e1827e033a16cc06927424f2a109c22b045a08bc4ca41a781fe084c0d381ad835a467a0d3c1a71321084e313934104264d4ca7393dd1a39084e0d386270ec650fc04e82af1322172c24987411ac250841a341a7834e321c009919e834f0b8468e8213071a069a109c2e104260ea415782ab1a3a1d7c39a86110202034c31385cb13060e3417e843f08c60d7416c8b35195a17ba39ac6270ece1cd42e58d5e87eb13241fa42e185c2347235bce051b3e3d9c0e88fcc85c3084c2b3935311be0afa137c70728421432109c0ff04250706a1f8caf0d6e0abc0e042138b92027431384930dc623d410982af057609ba109c8f513121724170821291eb23d42e484930dc61e2c3c2943f013a189c74e96fb132123d64c485c909261e2c39582af057d235e32887591d39232e23687fd1bfa489c3a344658722119245dc6eb10f922662718cd891070c74271850506822704ac689b890db4b9caf248358ad2331a26bc4d71d0248847f48835080e3fe42e3860d0bc20fec7f648698c120e4c3c78789072e0e3416391a90ece2b72422c03d233d20d641a84d71d0248842038fe8906b1a747fc44518ece11444c8482794f6263226bd2211fd2135c7fc803301fe57541fc8fec81b703fc06d44d781fe135c06d8fe889af209c34e861107a603fc03e807907ae135cafa88f489af1a7430880ff00fa5a6c26b82c6904f1a7430880ff0a1201f240fc4290f41207607c96208f7711b437e47718dc606da37dc55b0a1911263a98537253906460fa801680a74bf415a805303210d8e0638e84831714f446540939c1200dc17d82f305d2052c6969397088e023404986fb031612941b1850509f647948f68cc50892) (q (ReplayFast.packedGroup 6 0x9348cf8011007a06b402b427981e21b5202bcdd30dfa1a6c0788d5300ae1b52126d22104e2056400182f329463fd47fb84031fcd06766da91ea82b305640ce86970c2106760ac82ed068206b434b95a5208105666d4800305e63fd49108fe72d020d0c20292b11cfd000e17a82f309ae05643bc824d04f2000c03ac5bb0da64a0c6d5400384f209340ce800305ea0bcc26b81590ef201d42148f2912b65d9c49b8021004e4744725863f04e203fc33d8f272baa17a4692427985e609e400192211e4509e691082f3050a3f9416e8fbb04f209340ce800305ea135c0ac877900ea16ec31982ed04e239c41538fdf0792175c1548faf247a10a4b2b81f50f3e3f8c3038e588553096430d88731c690a9e214845500b207d43cf96531f4609f455e42859b5209e691082f305ea12ec214819c849b000c17a82f309ae05643bc80750b760b742cf86a90d4e3c747df86411242247c45989250b3236ac3888fbb09163f0438c96811f85067600182f505e6135c0ac877900ea16ec16e9221049a167c35486411e3a3eec490802b03390936179800324420bd426b81590ef201d42dd86d3127624dc45991d10c8218647928dab1fc107ee1a587608007110421682f505e6135c0ac877900ea16ec31982ed05ba1e7c0fd809112fa09342cd859f0c323ef47f794551fc21b4cbb38003126909368f682ed0c660bd43cf82f309ae05643bc80750b760b74320891f124a09343548fc305ea0bcc26b81590ef201d42cc82618c022cc2126c07505ea0bcc26b85bb02b21de43208813123d07ee21682f505e6135c0ac877900ea16eca2a81fb0d520a3c3698fb11f5e390449b41fb85ea0bcc26b81590ef201d42dd82dd1f763ea4698892111660f640138e6b01fe4c2425d400380062c3a0acc2f305da056401992211fa6470c0278fd501fe4c241fb8fd683d7013c8e1415985da0bcc73792211fa6101c0ac8fda81fb48847e9407585e60bb403a92211fa603f47ed8d911cde05666d484051fad03f617982ed00ea345c0ac81eb1cde0c1c2d281fb01fa33ca0fdc2f300ea0bb49108fd31e4236ac179807505da0bd426b815905ba3ee412c86a9052e3e842ec92211fa60f1c2dd88ab1162244449286350e9907ae91084071fa501d60ac82f505e6135c2dd82dd05461de49108e09052e01d47d18f231f7636848f691eb0d520a947f285a519e603f473881151026218203ac1591c120a8c17a82f309ae0b7403a86a903d501d60ac8e0905e60a8c16e807503d73c748f691eb1f86169467980fd080e39aa03ac2f505e6135c03a80270ef216ecbb2419d91660f6203ac2a302b20bcc03a819d1b2247b4725419d9c120bcc73e8f2b01ea06748f580fd088901d60ac82971c120bd417984d70ef20a8c0f58e4b1e3217640fd80ff00e907ee1e385bb0da624d449d8b0f1166000c1ec41eb82b20a5c70482f505e6135c3bc85bb23d602442d2829b01fa399c2ec81eb0c3210b473a41eb84b20f1c13c40fd9b420ab417680f5293606f407e8cab03d61f2a0acc2f305da093417a84d705ba48848f691eb03f6168c130829f1fa63ee43548159080e39ba0accfd3078e135c2858fa10bb2056449a895b08823f62130c2f305da09348f585a323da07ec91082f509ae16ec16e8fad1f523ebc3bc82590d520f1c1308e690a163e7c2ec842d1f62186413cc5a1124a1d32138c1a32561098617a82f309ae0b747d486a905da48847d7824d004e5d9c2208fb4849b18cc474829f05463c6a0fdcfdb053e3eda0b4d089053a3e6a078c0ff01e20d044c88505050a03c41a080ff132256ec23183a303f6232c21f87010e5e05a423695d707da10ecb4b842b034e03fc07c80e109a635c41ad8f8d1306467c25c8dd3002a121c0ba850f19be34fc4669199107e20a4455958123823ba20b4c1fb050a0aec04e846d02d2289452a85ff04c105a615d80f107460a141a081fb11961c0404e870308c603fc4c884e318d611b4add95d707da09c421d8dfd087e069c1c296091ae20d6c0b4828b14b228a4508853d096907ee14280f1068237f41c280ff0ffa118c07c82bb049a02741d182a710fa1f14b0f8713244243f414282a701e20d0413c82bb0ffa21f4b0f846308da1d3c0fd42a78dd603c213cc0f10dd60a1407883411bfa0e143fe846301f203fc15d887d2c3e09e457d428581e20d046fe82f701e20d046fe838508da57c41e995bb0746118c15d851501fe26443b3876b10d203e414242879a2218dc3ef8928850b1ce491085510a3e112a0fdc26103f603c423180f901fe0aec04e83411bfa0d044c884e30ffa488417b82f905c6047443e87c509a6587c6358f8d1ba60d6c037802928723ada130c1fb01e21ff423180f901fe0aec23683a32442260c2e596092b760d0491180172bae2644a9087010e0611ac2718f8d1ba635e40e9828483f703c43fe846301f203fc15d81fb04c20d046fe838504f34884a2582f90f8a43f2130c43b01e21ff423180ff057611b41d195bb0682575c465952106b61c0c13c90db1a9107ee07c80ff0576398438f8f13034e10ec7528eeb053a3b7417b82f905c60edc73e8f151d6e5c9476540f188d603c20bdc80323c103c6b4080ff0576027423681fb01e22fec59c8a5517fe13c43f3860100de0cc4a6a8ecb06662fba078c1fb08c603e415d809d08da) (ReplayFast.packedGroup 6 0x6860838c4903a2045e7ce84071cc9041e2209173080e3c42056c3c7020a015c17a80c92442047400182ed238222ac45a88b1035e20fc49280ad013e1104216810704b204243548901252a4b840d6942914be1d346de912d224244bc37a871504561864b3e81a11221041e06480d505ba43142038eb4815b000c8e088b5107e00b408280572442035417682dd05e6041c056812b120246fc08b821709123d3a08bc003238222d441f802d025e002c8df89011052035417682dd26c2045c1518ead213a1014244909e822f035402b82dd1d7242f42028489218102b600191c11162249445a883f115606bc02b80c92442035417682dd015a045c0d69436822f42940e88f56815b0bcc16e82ed0006015c06a80c9244204140838429238222bc8e888b1124a0f1c17a811d063a02b41238f4b1eaa1de40d891cb0da616641ba8f4f0b3a1c642448116848f000c06480d505da0b740e882711d5902b68e088b1124a22d441f88ab035e00b41e3825902121aa494a92e1035a50a452f874d073e1bd411581550ee602b431a8911048e028c150826327f64d52123c1b303ba33a47bb81a19092174ca1340ad8ee608ac0d980ad03ba33a47bb8f711092388ca4b40ad84561d540d98829078e02b40508247001e32dc76a8edd0186245c33e9496815b06cc05694430342020c9aa8db710a9091e050805d001d041e8e088af23a222c449288b5105220fc45581af005a0f1c22581070212240497081ad14be39ec1a48f75225e48f483282a12886017467f4107a18e42847a982a30361041602b82f50192488408e80d500060bb416e82f30a6a091c082816f03ea112c207824d10121acc45a88b10212042c083883f124a23ec057812b04c21ddc4ad85450b32151c352851b27065052130d0cb080e3ae2126c16f023a0934130911521661dec149426182de1ddc149909902b23d32126d1171f12456c0acc2a3002d041612382ed00ae0bd429a879f0192488408e80d500060b74216824d020a02bc08486b322b2456c77791490efa00940ac812703f641cc14b903104fa03e4184415980ae0bd48ad877d01aa3bbc41b883910be47448d28159052e40c498d8da082bb0a941324105a442091c216824d00ae0bd4064811d00060c743bd815d005a202445a88b1107e249447d812f02561b4c2cc8547020a1a8c27a87e7282a4f2c4838941080e1ca20aec00300ae0354064922105ea0474123842d049a1dec00382dd21560b7402b90b301aa3abc858877b00720bb417a85350f3e0bcc8f580f90b4a057414f904501220a5c940949b19e6402c0de96bb2a1e1f0c959827d2d660d1c3a28a3900d6220a0aec26102b9001e12c95f305261aa400380250da63bb47728eeb124a0a3c30c8e9b0b42176414b8e8a849b015c17a80c901aa0bb41268c48848f0bb402b82f52442032406a800305ba0754123842d1892015c06480d505da0936a1b82ed0192035416e824d1d5a4264138c407214509363bb82ed00ae0bd4064811d00060964354895b126a24ec49b88b323a24704889910d0796186448885f50c75091e0e981d502de3dbc7bd8f791b723d2a10dc21b03aa074c7bb421b95ae44b2064c69d0191085e7a881771ca1079e354928a82df00a406940c988ae171c8f59221019105762dd815c8223112c230931881a700940168e5681931a74308874306860cdc1a081e70222171c06a805700060bb416e82f505e60c7410b94af04ba49dc70482bf0022004c00a802101a60404af8953b01920ae40a7816f0536598c1a49657248e11c425d85352952086c1cd836b11de0c0c64c84050f4d086e10d8c4d17822bc4629895518ad086eae3821b0fae13cca098f8b054654aa10dc79919b60c0c2799206842f3c2430841e7abce0d0430841118d3a086c10c8217041a0bd417986110e861ccc0f384df0b5e04420f3c5c705ea0bcc3a1873f2a76079c10c82170906086c106811083cf086c96041b18ef216ec4d940ef80ea167c07741ad8b7e04243549472832f03fcaea8cee82b341cc14f915a81ab035413882f505e6488479840d582b200cc12e85a5244218bc93d8d9100ae000c17682dd05ea03fc8e1804f0096012400d80190a524c2403e8e09068632acb8983f108d2118499980d50692595c9b58017084a065caad836b03a213c4b0e4159806609742d385a50b464884317927b1b22015c00182ed05ba0bd418e815908da470caea8529261201f4a8f80790092012c70482bf02e20d0c1f88cab0cda11a4230869f01aa0a6c0d883492cae4dac1b084250226112c387853515ce11c40cb836b13da08ec1cd81ad09e22bd41a841adac3a16140e8890315de4a7c57b419783ce04746c28247032d045e1518f8f1ea2045c7ca4197a252427c8958117223d0566339971280af015c2e5800305da0b7417a82f30dfa069c3b19221251a528c078843f03ea39ec0cb81591dc23b4472a8ead127a3b6a0cbce9b1c9e3aa474a893d1d45056600b8ae1053a1db472b8e512be6399202bc6fd00ae0bb417980b90509015e3dd92210b961bf46cb82ed035a000c02b8017013a016c319831d08c611ac07886d507c654ac0cb80590736075465c4057a442172c37e8d9705da4a340d6805b08c603c436a819700b20ada001d2210006015c1798159049a37ba142c43f03e9015e17982ed02b2)))) (q (q (ReplayFast.packedGroup 6 0x22dc0c6436588da2f0a13cc5c70c1a54ec308921f06a1059e07f85e901f202742f7816706ca09e474880f10bca555c31b82a318060e5cabc427988da069c2e58d9704f1059e2f785e9013a11b418e80f11296059c7b585eb2d41059e2f4816722fa17bc07c809d086e555a2f7c5e924ee11b412080f901e257c42f7896d23224f1c4c245efaa761b522f6d0710542455a038c085010e01c22f4c0f9063a264404e846b0ad2052cab18d5524425b349e08e4905c6389a2f2c09d08da4aec04e846d06560c7c53145d79dfa3c147818e771cb6001c76b45d3837a0e1c0f845af8b5e0fb418481bd243d078e01781e3060917166dd84c485033bcc2e28403050117162e283ff07fa3baa2e2c749227916be00283ee830701ac11989071212210c4188183040a09322d0c4712ae9035611c80d48b3701541c1457f8c6e1a1a2bec46908d6093c1634561812a4eca2a2c49f024d018670480608a5f382446b40519c120142294ce09145d11f6704847c8a3738243b845159c1221a2285ce090c1102de70480b6812b382404a44db9c12199a262ce09192512fe7048ad484ef382413b40979c12025a25ace091aad121e7048adc836f38240db435f9c120d7a241ce090e5911ee7048cd48133382404c44579c1218a2228ce0921e10f8e70487408793382465643c19c1218b21d1ce0919510e0e704907680ab382402a43719c123342002ce0900090dbe70487d086c338242f243559c12188a1a8ce090ecd0d2e70486ba8687382435843099c1215fa182ce090af90c0e704891885bb382426242ab9c1211ea10ace090429044e704811281bf0ab406f42a9836a344a153ce091fd50a5620e87a0851f4edc23f852e850b013c54b427d983e30ac1b78c4484e30bdc132c003078909865938b2d164a44e4597424f8726093a12cc30706b5093e2b095cd04a2200c1e2846b0df90936119934a845f2b841174247846a4de2117c01717721ae210bc4d3201e32e2109ce0908a1060611581808417565c2fd8b1283f7382411f8ca483d713ec38093b683bb093cb5a41cd82121aca01ac03503d5072e1258d68835b382404e819f0af9068620e845c81df1de4077415985464822093c00305f903f607e81271cde36440938e6f006605647ed83f92baa3f520ced199031b22ac6d5412787ae016c1fd8405080e3f547eb8fdb0706057401d812682bb1a747e8415988da48847e980ff1cde049e20383fb1fb6115c7ea411989e62b6a039c07315f9045e70482ab23ae0afc1dd83bd0f4a2bfa083c2bf01e20b0a072c06b108e20cc07293b4820b14ec3a981b5045e229444f884f118224e40ed81dd25f2145c3c1810b0c6e171206ac6010d21034e55c80a7165903263d1877e816305d40c640ad8796021c0e640838426557c6a04061843206fc030407588da027451a405d8b8e136a02bc02d078e1aa408480751b56297c35987730ede22ac458822b039606bc492929525c250a40aa93550dea224c44a88911112082c4ac83050106185c131405188da184408c40438d3a54c2003c2a30c32021c904936d1bb5000e06480d500ae000c17682dd05ea488408e8105015a017400380d300a207448889099222a445c889842904b20424354910d0796021c30c9399203e010c466885d28fe175c22680b08087042412c8885001e4a5402182ff22fa442a028c00301aa488408280ad00ba001c0e4805705ea032408e82ed05ba01443cf911122a2455485791531f061de412c86a9085a450c1e5861903f617cc83792e10122526c1a4837506e22f1c15d829480a3000c06a9221020a02b402e800700ae0bd4064811d05da0b7422084291f123e1c7b78f851e9a3dfc69c82590d520f2c30c85f3252a4b8417f837521fe17642eb8f3500a23df2069cee91da211040e88e5680bb00a401280d308823ba2003c2f505ba0bb4001805701aa488408280ad020e001c8a98eed21661104214825902123e1c8a383cb010e4cec0f3804100860bfc817913f00a3014402c400785ea0b74176800300ae03540649221020a02b4083811d05e6001c8889151215e1de412c86a900ba10b48a183cb0c3207ec2f9906f25c20d240ce405da2223e0c0fa8158800f0bd416e82ed0006015c06a80c9244204140568107023a11042148007221a3b4484c91131ede0f2c043861904b20424354805d119a2174a3f85d90bae113480f80b180b2442a003c42908820bd416e82ed0006015c06a80c9244204140568107023a1de400382a31f0a395c7a68f2d1efe0a5c12c86a90796186479a85f304fa01042ec92e110ba0d2440d815d2895001e214844105ea0b74176800300ae03549108105015a041c0038f4d2156021c30c8dbf0161001e17a82dd05da000c02b80d50192488408280ad020e04742148779000d041e057911722aa456c77782590212110421480251f12452415192610796021c83980b1052e20845de9030815b041406480d505ea02b408382f50006015c06a80c9020a02b417692210342049c179811703ea44c40ac8f98822f0bd4001805701aa032408280ad05da48840d081270852045c17a80570192047406a82ed035a3b8478082a3010e0f920d6c00305ba0bd4057810904b203240d6840722d506b601683c7010e017445a83d880bb20fc414805c824f45d42038f1680bb049c007805d0155) (ReplayFast.packedGroup 6 0x7e000849719ee58ac46d88c7084e33d4b1a843b1a09000604d80770002341400f803f004e33dc2488cfd2c4e109c67a4027813601dc0138cd7007e15cc8dc88db118e026c00080771a0a007c213963519e9009e04d800100ee341400f803f004e33dc2558d3519f901de21e801e804f126400fc01f07fe036c03b8027092a024c06d8077003e009c24a83ff000200fc2b9857106860cf420283fb2332236423b842d0bea47047078e371162106c47d8d7d0a820724a4d433d80ee007c013803f0b7e0cf21a1c001007e34bc20a8d3680ef00fc04d8ced0002378406d8076803f036c04d8001007e007c6768de100ef3764b13842d1b99007e2f783ff01b6007c03b80931a5d01de00080db1c6e00b41d4842d1c0d007e2f78001007e18140168415199e000401f802d082a0ffc00f8d911c7d007e017803f005a1054000840307f238ac6fb804f00ee05c40c7819f0686364c00f46058bde0ffc000803f0c12183430280931a5634dcb1b8d3511ee349c8cc83f92c6a347c0028d228c1b47b42f7460987ee18240498ca68c13024c1d38d1e8c0b024c69945ef807e0ffc06d809b0002341467e8ca31a6a58dc24a88f7005a22dc8cc963519ea588466e85e92c7233c42018df31a010ffe2f780f901360ffa2f7c0db013617bc30244158b7e10522f7c0270bdd181607c8cec8beb00fc2df8809116223ec1d496371c2e381c6f880051c4917be07c8495807e16fc04d80011a0a33f420ac6052c6d0ea6a3b963481b7026c000803f088210a46828ced19ea58d4464919911ba22ac8e08cd708ee58ea04dc03f082a16ec04d802b2542202423c88b111f658dc06d8dff0852385a06dc09b007e10542dd84790752036c21484951a45036e01585bb101222c447d9637115622dc23c80da875300fc20a809b005616ec40488b111f658dc45588b708f217bc06dce0701b60ea22f7c09b02420f5c2a885ef0b1a179a2f7c7b70aee15cc0fe82090f5215c4633846108c6179664589f9254a2df21d4ce2502ee10146644177874e03fcb108df10bd2356206dc005085237c41fd85e919922c146ac409b882a00fc2f2809b0752109c21c8e070eee58dc47f88fd107e24ec2f781d30916380c2fa8e0b01b633040bb812a8beb1c642cc45ef8bca026c21383a90932348a1d4c09b0bca105401f83a91bfe11dc46d88f92c6e10e470343a9884e026e2f2803f082a37342f785e51b9a1054000803f0aee15d42fa8dd90eee58dc47b88fb116e247c9df8d6f0136181c1d4841d08fe319204dc09b083a0d4a04dc09b0c6200042b985750ae24c649488c77191e118c6e4925513f217a49cd8d4d152658840358cba8beb17942f9c4291b9917be6e88d35085237622f2c03f082a15dca3f88c911f658dc2f78dd9081e027c00085730ae2379c2b485510ab6323c5858c6708c2118c2f28bda8bdf15dca3f88c911f658dc46e84770bde12742458e168bdf10e42bb947f119223ecb1b88dd08ee24942dd8e251c2e126469780071b7a0b8c0018d8d1b4e1c74a1445e98aee15d4a5c45e58c6e029c4fe45db810e15dc2b996290691105600085db1bc2109c70780870002176c6f0803f0aee15cc20a88c911ba23ec23b8e1d093234dc1a484911c6d176e000803f0b7e176c715840308f238fc707807b87ee37dc6f98405199d0016264845507de317c03d85910009176e015803f0b7e00042ed8e1d28ea11da2edc0012c82000401f85730ae2593445888fb0a82074c2478d36886f000c4c8435388fe317a0eac42b2c663732000c43b000210dc01f8353088633b40ea8d1b2c66232446e848f2c7900061a9803f0b7e11e421b835303aa110c01f8cd70002128467e43ff81fe328a000c0011156236423b848f19ed00062df85770ae6202400082f7082a33a4464877b11f60ffa21bc35303aa10ec221803f087e10dc2df847919f217062018d01080a364465144378ae615c46768d1b1bb258cc46488fb0a82075c17b8db086a7075421d842b088600fc67a8dcd1a46593445588d908ee37fc1a9848f086d0d4eb2688ab11b211dc6ff848f0b96380c2018e0b0d2a572a0eac43b0856110c01f85730ae207542f2803f088610ac21d85c10b6e075423c85e8869315cc2b8962c83ab15dc2b9857119da33d421f91c119fa22ac45881af233223ec20d84150826150467080810c2a075414d8ce906920d4c9708ce28b83176c6768cf51a02170434a843f238233f445588b1233223ec20d83ff19c21db424945db8ae615c42ed85e59b9a10fc8e08e070bca22c22edc5db0bd315cc2b8843f2c6659146ec45e583a6590a2edc5bf08f114fe2b985711982591c6644479adb258ca21bc5bf0056202445591992c66380c1fb8de887ff15cc2b8853e80bb11fc489403f80ba334c01f8e47087637941fd84071bf6390c2f086952a61017601f94a31c8d00fe01f805d007e390c1ff843d1bca101c1d38cd287ff390c31985771a0e0ffc6698409080e38bc6f28427091638447108c1128fe58c426b43ff874e00fe2b985750ae237ec01f8e4307f20ff46f28e2f084e10f424e84a50916384468384371c7500feb128dfb0ae615d42b8803f19a60fec1ff8de51c5e10e421384a5091638ec708843789ae38840e98479031b23dc2a0403f9bf615dc2ba803301b603fc8e18de52c4200fc6b385db07d2)) (q (ReplayFast.packedGroup 6 0x1f7c257894101921c8c4a987b326ad12be3ef892b12a2599224ac20d2dd5102e6c8899084cb1c4433d861104ca03840018c9a84cb18cc2fe867b01c2138c342892b117a01b4161826508160f7c21587a084cb03842fe806d0cf6110c03e8e610c661a1449588bd092a138c3f2846f0816099425783e1109a08b427c8a16895f290c0538a1484cb19ec16383910b22163c132449581c201f42fe8069066211e60018eca88ef207c2374451aa465d720dbc5dd08da54c2030d68b034900de65f94e4800b230c220843d000a1fe42368693036e00bc03e951f152e02f48c095f5009208fc01b88a900c212e20dbc43d000600ec34e86930d3e10f4220842d08da230c662807b0022006400d80bd01264c0c0db44098e8e331438187cc800b000c2308059087a11b401d93a7000a5284281840888371a4c0894409a92a5a6c01d4405881210142018f128813455c2048eec882b3d742018f688827012422e418b935a062c4fd8539140107fe18888a8830b08ec3f3806909ea0cc4ace93cb030a1ee410281ff27710ffe1d982c287fb34a4ae743f788da041a1f4cc1113210c3e18785eb04ea006c1a543a9a30e57fa1c7c09d05850d4e3c8879308865b2a08dc09d1b39015e1c7811a8003000402b43498002388a1a1c0012339082600088588407000440c41fd8002215a0eac78d0f0e044a025c04b275905de02a827481b7189c04a829a816f3314b51407b998a1142039c50d193500fe1f38706800b013caa94001800a230c00040278e725a0200fc3932425001605b8429016e009c01f8005003e34ac20183f7080a34cc68f8df3194d007e039800500f601dc013807300f6026c234845f000a342c01f801f0f6e15dc2ba8af9187a05dc630407b80e611a422f807b000a342c05b803f003e1edc2bb85730c0e30fc63480db02ef07440e992d30806389206dc03f003e36ac45888fb0ae615c42a086ad1aed01ee05b807b0856001401f8e2b080638fa03dc005016e00fc215807b1c55001605b801f007e15cc2b881d501b605dc0e9854111ee23ec46c88b12c5636ac21580b71bee001470e417780e602dc013803f1a3e11540fe8ca7080e34cc27c965e81b7007c01f80b7004e000406d82031a6610ac69b8dab02ee22aa101c01f007e00ac2bb85730aea15c40e9854111ee23fc47d88b7107e22c4722859507d2002409741fd80e602dc22a84f9294107560138d2f016e00fc00f8001091a385cb1588dd116236ac2158e3682ef22dc2f48d751a19036e1fc803e816f007c0fe80db2c66231445c80b7004e00fc1fb840502ee347c1d38ca682ef176c0bb853e81b702dc0fe8027007e007c69183f7080a37a41d3853e816f07f4013801f000202dc701848d03a902de0fe8027003e00fc01580012c66232447d82030752036c10487390d2a02dc2854209807e007c23c85b9004e38cc1a48d328407009c00f8e25069234aa0fec55b00e715cc2b8807303fa2c2c2bb8c67003e118c4fc80a717b501ce2a8820308da07f400f85770ae211840394203807e0f5c000834304124bcc20e84630896172404c8531273e14ac10c8c870d6a345422e828f08fe1ec410185750ae230b464189f318fe191443b8bf8851f17243c5864906c216c2104c34303fa007c2bb857115fa31b405389ef07fe10ac10482a106a60ff414743ff807e0f5c000844b01320d4c2954343868615dc2b8846317950ff62bb857103fa2bf43d8941b277a30a21a1c03f07ae00042ba857108de10742258bd501324c02104c027003e34dc0e98e3683fb009c000834308c207f421f81f5041237ac6444209800207f4013843f03ea1e4c1b686330686118436287b70f6215cc3d485711916323c3bf8953125a34445ed41fd8ad20d0c2318461007e0f5c3db857303fa08243d48571089610742f24343868615cc2b8857718ce06fc62f8027007e0f5c00086c50f6a07f421481f529f207bc1b68a810486310423f84b309c613ec637832f28e10d0e2b985710aee319c0df8c5f0ab2596a19ec05927bd0a3e0788c4080ef24743df828e807f007c03b8001095e12a4213843b092e075401f80da83ab15cc2b88e071a4658bc6ff403fac66232446e88fb007e176cb158e16807f0004697803f05f203f206dcd371c1e176c71b4077803e000406d80771bba170c34e87051a9a07546e683ff2c6507566ec833d0d3a00042e187051a9a36c42158de1007e23dc45b834280ef036c00f84131bc201dc46481d480ef23741fe8dd5081201dc65d43fd8002129c24696591a3501de6ec83fd1b92013c2158dcd0bb601dc68d428f8f7a0a3a209c33d003e036c6ec80011b62075c15182fb03210cf617c800081b7036c21f8de081b7007c06d84290cf600042bb8dcd28fe18648cc891b0d3a377417c85b51b620a8c31e40db803e15dc06d8cbb08523734a3f88c5117203fc19e40db8002104c06d8ddc882717cc7e88d4d0aee51fc1ffc8c511720d0ea9885e90bc2372206dc40901b50cf6b108d4d0bd20e9c6e440db893e375204dc54f037e09140f740778062470a01fc5730ae2075c3be8542803f007c66b802785f6000200fc0010aee15cc00f8ced005a00fc682842b19ea009c67c848d19ee58ac46d88dd118e22c42098597101100fe00f8ced005a00041ec88ab11b258ac67b848d19f2009e00f85c119d9) (q (ReplayFast.packedGroup 6 0x2cbc0de8414883308ec5978637013e02ec05a86431da62dc406e8cb1115210565ab81bf06ee479c5c04149870e2cec15d89c50fd628dc0a4809f24a105261c38b3b0576271459786370cf616040a4967125d20db420a4149938a08ec5978637048614d429b8b81037e4ddc0f78149076e0dbc4c884e3091e5afc489841d16e10e1e5978637231225845ab8931037a0e1c4858419138a02744698a370a6a08dc90544198cba4d74b63809f0a6a3a821fec4e307690bd602d91c516e1039623689c508320392103c2bd1675039618e8a3705ea056c27980e482b711a45c340e588da27141198b2f02b62aec05380e5114a081cac98b64840f056c2368e1f138a08cc4008469170e060c1038585171e2514327945c82b711b470f89c508d22e1c0ad8b65040e2e3c15e864f07f9106620c823f027e15a459784e308662d9456d91ef06da4e8c5ab441988322d94219c8012ba110668ca813f047e06a418e868d00b61fbcb9b846116e11056ad1857b170e500c484883107ea01ac928824d013e081436181212a190fd651a85fb146d0f2e51a806b13850d56037899e86a701b4504431b870208c429e86370afe1ebc90842f18e0246aa155c37b15b50a2e0e9855884c7264401781331935015e16380570fee0e541a98b35167a5aec66383550571015e16387f7072a4dbc36681f5198e015c15c4133816a31d411f81df026611f212bc03313210856739961c832b47ecb6e41898dc21bda0c3c4fb2ebd04ae0c48195115104a634e95f081eb1fc4bb681128097061c02540f3a3fa223c14540ab8d2e142a051d2170ba5022e00c801101e603d40f082aa80e30a5c01d830700664ac403c951f0b4a0c6a020c07105f201c417d85410b8e1a6c21d8215011610ac2e594a304c61adc1788041209e095c04280a30eb602ac08482eb211902ae1e38029101a2044411883b015601ac09440a385f6150438290d905d616e40e6908c80830bec2a08263053a414c02080a30e0a416417585b9039a410a020c087053a0bec2a083c700520954020812b05d6410a095c109267501c62e3843b011601c417885c70256260c2a0412b80e236bc2df808b0b8e528c13182150242470435b88b5107e20a401586b30256002c03580aa84c73a5c14e8ebc81473fec14e901080e3171c21d8215011610aca5182f70a8200a403881d30146439482b8ec921ee440c30f91c1115646649b1844d05c616fc1e3854121260fec13190ef00b24062038c5c705ee1a6c21d842b01160f2c2a0802905c60e4c1fa82c701c201c405543cb8116171c2e582f70a821a6c21d842b2946575c329861504ba264428582e3002210540148ebf21ce43ac8709051211e16dc1e5808704ae1aa4084928b27320bfc13a9012882b1504b4786b3021210ca1fac54100522094414883b116a04bc08480af2c9a423a10ac43f0b8d022e2e3843f0b8e3cfc21d8f5d042a3db42df8257011603ec2158f610c3e12ec1fa88ab116224941748f5d1eda16fc1e38f490d5224442e88f5d1eda16fca14871124e2375a1facf5d101200848c884148117171c21d821508563d740458541294625b42e48e5281173cfc7b0861f01163db47ae869b238222ac8cc8417089a0fd407f846f0a0e4ac21facf5d1ece3d8479f8f6d238222ac8cc96cf1ec6022c30f8417089a1064287869b09065a5caeb83f51b31120e7ae8f611e7e3db48e088ab2332022c30f84190a1e0484242869b2322184400a85150dde1fc428d421588763d7434d809929460be47ad8147042a1e2c2428483090d17262038f68842b0bec2a0843f1ece172404c95d72a2208547b482eb0b721cc47a445c78c2e171c9108f5c8b8f185c2e386211ca60e9c1fc8f5e8c43101c2e3c3d70c2e3da434e8d910b8e572c6cc4617984e185c17c91088c2f185c91094868c2f309c1718c270c42188c2df86168c430f5c3108a610d3a171cae5924c8c470bdc7d546218d8a309c6c883a705c6488408e82f7290e150430b90f307f2441230bc2a11ad60004821460d8576041a1fbc60d07ee26d2306c2bb136918265e1846d13950d962c0936506ca0f52303c4f3030652c2302cba7281e2e8a2fac7e312ae5b8a0c8c1210a6a074c0c84413809e104a24ac249013a051424a45f397b217be0a280ce8bd7027424ac1ab092a00cc18245e983565bb40178c748bcb1784a1e45dd8856362a2edd2450422485cad28b1511cd174e0788bc886ab0d549408095190e0abc9c688a88b87133c26484b90de217244028f0a8a93237cb8c8af085e3434414e9050816f1b8c05b40fb85e23b1c07d8306852b0a5423740778a9201da2e0c23f027e4f122dac16309fa4d7a275c23709d61f9c2c5890711ca533442186f3260e1004a2f41a18bba06822d8c7f128b9165ea74894a8b2b2d042c5431f997a4a4a18ac3151a420c7a2c7c1bd2e7d15de3648b4d269115d61c982be8a2b1a5c28a4573a4ae1aba2b8c2191f010c7e4e289eb063e27722accccb28c5153e07c8d2c8a8348847e4854124423f2434e95310bc23f2c1fd8d911cd9150e8ef91cf051915067e7840707f239b41d38fca8a7f0a9408345318486174a0d0c5e105ba068490f42fd88da024c46182fc8a073b9ca8e44b3a6de0d4c59a44af80220064367932a851706cc145976288a7055c119806b08a510c621883508193) (ReplayFast.packedGroup 6 0x11b403a8c5916c5033627d82f0815b02b406680e116be2dfc4df837f08be578c5b540e180ee2d744de8b771522578c22f8b68819b2acc03b8ab4815b2e0c03b8b7a80bf15442b38b29002e2cc407180cd164e1d4c59587e1036a08c44b7853509ca162428c89071206243c20788e511da229caba8ddf08ea2c8c0bf8a23049a160c05280a116561624484883109ca103c48388e5049a03ac02f858301c202b4226932f08de0af458e40ad92de25c400788cd164a02b420b84610c3a5b1c596424d840a03140638b1d164a1e841ef84c70de624bc01f417f84621f842c4890311da55d423a89091062241449c8907108606d43a9851909ca49440ab8209049a01ac05280c302fe02b40e893ae81c703345938b2b046214d44da873509d2161c48788a71bbe03c459140cd965614d421480cd04621f842c4890f114e377c591890910620fdc07080eb00b6243c4538ddf16465a2412481452789033611887e10b12243c4538ddf1646038c59280c7019a26d415d8b1c81c708c43f08589120623b4aba847108c611844da8b2d018a2c743d083df04c600fc28e84f1117e59c4afd80e30ef24b72131c9b509f6137464d8a23063a181a12bc94b068e03ea11ec7a1020d07a60df85b4817f02fc10090910571078e84882b481175bcc0f193c680ff115422540719e6a3cf478c88071e5d015615186bc800b001402a807f016a11a400196f50d3a00e4236809311864884045807108c2110466383f1103a01643238e4903d2252c1ad41e9895e4e3a045c07f000611b4131405580fe07a401c846d03c202d400196f523d60afc2d180550cae022c8e14055856201541b8407f800600e42368447017a01fc15e91eb24421ffca8f803a80ff1a7411e82f9000600e42368d2d00fe095c9b48cc50f8e0e6417180bd011a111c8f583f10b4611a413a881d23921384286899084af08f417182f9007211b405e808d00fe111c001869d0fe6193c23491eb057e0fc42d1866d04ea207403d84412392264492a91650a1908f611e864f0882573211ec43d00060bf4236844723d6168c01c80bd011a01fc1f8827505a208bc34e881d0d8232e210ccb93173e0dcc5ca4071800611b4a4d843d00e106263f881888323027c0c841858bfa0612104c4ed08a5081e3df830e835b06b495841f38006095a0f8c6e30b61077e001840a83b308343d240978432025a03bc4f900ed075661784ba837b192429741b9853e19a20b9c67f0691056e3f885d482a709f42d94097841a025a0a4c529024d03961288803007e054c955846908be156c2c984e309f209840728827029218dc0ad80a700d62ac43408ab282b726ec89c89bc81cb039451c4153a93a054c4c68a391412288c116846908be28d47698a2c82a7054c0b8807d04a2200c01f846908be156c308859309ee13e413080e5029217ec31b8f9b0876575c1f68f8c82a705c403e8447088610f4aae846908be138c30884f904c20fbc6c080e50c6e05264e18b6f08a62dda072c9c716e6114c5bd403f965e00fc5c380e5049e2e3c0a48abb0d5611a4235845f146e2e2c4e28b710466387c31b8794829300fc5c3814908d22e2a0a4c03f170e03941278b8f165e11ac22f89c5241a2dc20a1c385242d03ce9a8894681cb039401f95e7170d03960ad803f965e03942c0803f16862e3c55d80f3171611b44e2813982a64ec41009617120903ce01f8b8f01ca2aec18d8b2e807f2cbc01f858101e615ec5c580e5157608c409c8535128a4bc451392f3081e2dc40a189c5013a5364b5f858b0c66243c49188a71bf22d920a1c0a725b64ad49bd413981e62e2c0728abb02722714053971d0ade2d946bf8e1f146d04e60798b8b01ca2aec09c890f25dd04e64538df901e22d9201fc0e515762d5c5978375007e2d949728139114a2714485809d2bde28da01fc7f70ace039455d8b57165e03cc5c58581029225143ae8e2901e2271499b8b3b02862dc46e2841d0cee037422e820d2dc214ac1b0803f09aa2cbc0728abb138a029c2c080f30af649440b98339146d05ce3fb83c51b463274039849b2e4238620a1c0f31716039455d8b2f266e2cec05387f70b02159c0a489450eba38a40d9839d0462031c0a1937b041218cc415883124261e5c467890927e6343caff81d5098200fc5bc414981ca2aec597837501e62e2c96f860d138904e62c080f301ca383456d8535128a1d7409c841d029214aa09cc0e10b0211ba095c75d0aa656aa079c46d138a039455d8b2f014e08c42c0846116e2031c9bd882d1062212c48480f317022514b4681b5055216143d5820903b22d940b98d7f146d03ce23689c501ca2aec59780a708c22dc49bd8831114620ac063864f0fe61d742ab879d06da4b945b2892316ae03cc10340e582722e2c23689c501ca04ac5b2823d165e011c5c78e9306fa229456d883309c6264423082f4827304ac33d8139058d052623f94ac827304ac5b28b2f0b0202740238b8f06fa568c56d412b82562e2c07296f4825705245c796c3072a04ac05c82f30e7504ae0a48b8f072a15b4b6187f70fd619ec12182c3025604e4138873a82730b0c2b684b30176077c0dc8057056609b408987590ca21bb4ae7412b83e607c405d80b50272048418e88a90256461451b92c316f105261218b2f0c6e0e1c59d82bb138a08ec0a484192956))))) (q (q (q (ReplayFast.packedGroup 6 0x1d44e19251008e034a056c57d017214d403a89c308be2dbc0568b63293a342c51a84f904122dda056c075138602e422f8b6f018e2e3429a8973075608e43f180e1157214ec05680e5049657ac283803f021a05149c38b4681cb1f8c0708ab900ea270c11c83ab08be2dbc0638a350796250c420803f063a51e42828c1c81c30eac22f8b6f00ea270c3558d8907964b54b9b40b980ea039407083cb017103862af80e08173039403a807d0171039635580e181ca2ae205cc0e100ea270c40180b91a164abc55c850509f228d406c803f16ee08cc5c687dd0722485c76d831d09de1de437e8f0e81cb02e4070c075058d02e60e4807507a2093c072407580ea03c45b1407581722ae41d58075013a07a40f5803f25aa060407081dd00ee13e45c68b7f19f646f20f4cb85046e02e491d8ada8173011c5c68241017215a40f4836d06e648fc5aa41e984ae00fc0f481eb09c607e212bc07509ee11ac0fc423789c607a20fccadb170907ae28281e983d20ed20c0c171068e00fc30884f701c213e40c041e988d601d45c284f3063a56345c2418d821614444c3818c83b71ff4b0f41bd8536278a0d4c3010ae5013e6c891750066470c0279169060e0fe42e741878e9600fa0c0ccd904ad035606a809d0f8e1efc2358e290c9209ba0b1c2b9020d035692a82f926dd03362b38b3480af143407d404581aa015c524804506622cb2022c0d500ae29240668be3008a13ac5eb40d582c62fac5f480d5016f56ec1c983410ace03442ed80b682c72fa40b1801701aa01145eb8057149203345f184e9046e1f8432f853d12062414447884b127206041bc87551bea214c9a6967d26aa2d2435486d128d6477a0c0c04517ae015c52484e90cbe241c42187fd02ae2ed41a083850d321cac5d489d1165a0c9403493d882c7582406a40e38ad2163a06ac04517ae015c52480cd17c613a45e1938b2b19033602b8a49008a2f5c235845f13a208245e64057813a274402b86ab298e005c5f5822d019a2fa43ee80d517861b7caf288a51066038c10280eb00da2cb2071c09d13a2015ca638beb019a2fa43ee86ab01aa1b7c5e195e5114223940228bd708be576c5e640d5a93a015a066c34f00af0514065833f00ae2fa428488e080af032c6bf8beb067e092402b8145013a27445f1823b008a2f5c2738eff12062424447883101aa0f143df80cd1752058470c8699062e016c5da82c901c603aa066c09d13a203345f140d58722098c00b405780ae2f0c5f1809d13a201145eb892f17d2139c37980d51659015e1b68d7f17d62f8c0228bd72caa2fa42738b9d013a27444bd89792806015c3318bb50d322ea4066d54f1659015e04e89d117c601145eb836d2caa2fa4273833f028a005c02b956524a6027c02d803680af15a400b4045a4420114524809d13a2015c5f186ab0a02005c11694c700ee2fac5ee81b50a7603345e186df0fc617d46a386c50242179a066c05717c60114a4e8a4880af03340228a4902c615ac02b4163819a159c00b8181008a292427e80cd030e2f740da81a9245e11c40ed8c190242058c328879f06da1b74424884b11da227ca8192e5176a0e245e14163808a292427e81630352137c0668581013a27440de85ab0c9232743cf87db0fee0db46a38bc283b71bc406641bd875e11ba0d4c0cd0f7e1f1c3e78709037a54520c3c045149213f4a79847f0e12520c25884210db506060228a4909fa033429a8057002e14e45ee94f307ce50ec38486da80af13f40b1809d027e08fc1c785c103525c4c19c925b00ad03360228a4917d6033429a853d0a6e005c0f48bdc819b03340c08bc30dbe4d1a0c0c045149209242f78045067e2922066c0451492033418e839b067e2f0a0bdc5690a6103360228a49047e0b82022c17b13a201145f480cd17c608dca0a890910622cb419882d882f705ec0788bc282f70334022827d17d1011606680452c122f0c59695b317c50336022817b008a2f0c6c48be903f211ac4e84045802e01145f580cd17861b7c0c08ba906425c6c5f181871bbe227c49c88a51182213c29d97292aea0e6c0ed86c508e22f8c09084f908cd06060228beb002e03345e18ddf114a23040b6826d17d213ec0f5818084db01145f58017019a2f0c6ef88a5121646cc1978be309f201dc8de8cfb17b9061e03b8bdc830346f42d08bdc819b033427c9492819b01145f5801702e22f8c3f080cd17d250cc8d98907108622244a081810666061a0c0c04517d62f8c00b80cd17d246cc481888f120e2504444884302e250cc3f08181030f2ea49f686f52d3259dc596418184da4722066c7010dd61ff41a0974c808b005c02287f10dca03345e18341030d033637287f1075606045f180cd030e2f7418e8ce483030774163404597d201145f1948f03ba2f0c0fc89d0808b2fa400b8b9d09ea08ac25e818117520aec42194151212243c41888a72bee2f0c1998699025648945da8bdd13a20114928806b01d6074496542bb89ea228448395f71a8a2f0c0958bdc83031bc419486072de20ca427a8843111206046b981210592049c1c9836484fb2a245f1426d85920b446fa8bb484c725ec4bc8459070a2ed2126c5cb1e15080690b825104020bdc2f5420181e209444018593242e11a44c88033188e23c48f283850d160dba0bfd2b11321038e100940c81c3) (ReplayFast.packedGroup 6 0x488407f806f09fe31fc07980f9182a0cdca7183991d7903e61158155048e05f427181210dd612dc238847f2aea322a079c46b013a11b454d803700de0cac07f8c950c22180423c4075815202ac078846b013a11b41b5846300ea03cc32d80f90bfe5c54b9a92d3143503e65958637171103ce1398bca80eb118c235836b013a54cc03a87ed22f6251c451865b125a47cc5b6407588d60dac07f809d08da2d845788a770bfe01bc07981a72bae10fca938edd1e1a0e6403a95c281e711ac5b0809d14ee01bc2318c410cb617fc62b8bc115e20dac07f846d1dbe3c4c1cc81b70c22084c3a887692b860a1a054c0f1023202ac09880f32762240c476890710860c6c29e971d08da089461180f9006e0e043f0922109e6358c60482d108c6059c319863902ae313c96e821d25f61d4caba809f01520484207929908e2112c36284b7032a0cf49c4419588da118c621824f01fe027462586fb267e0f8419b819528723ac20abc46d0262046405580f3063614f4b8e803701f24ec448388431ac630242318c4311ca0894611809d08d654cc3f081c502ae0b4490287692cae47249c496ad077209da0abc46d1896055c2a8844e82cf11b401b824f01fe095c90281a70aa23c3a079c46d01e62bcc31b81ba81e70274235953308c603cc0b380f881e718dc079411981560274078811903ee08d451095b315ed08d605580f1023202742359533026208d427987d714fa4b944518463125a46ec543423588da571c2c58909121e24b44538df90bfe5d7432d84631889046604e831f147204645b3413182622cc411a80f1178d08d604e95b3149904c6055801708da01149d8853d121e229c6ef80f11646118c5dd85ff0261089632c93b1120a212c29e94d1054255c203ac075293103ce11280f3002e0df4b968adb09e62852112c23504820b5c1bd822516010906b968adb09e62a1a11aca4d044a2f42079c53d06fe03ca0ddc09d037611aca998463046a090418d8225188909061128bba846b2bac112c4f32d7d07de04e846d044a2a8c08c8c5a82cf0df408c40f988d6027423687d7143a2a6c9918a788157000c05580f92ac502ae1fe80470156118c11a410189f6529a055c0f901e203fc001899109c6059c235809d08da052c08081a70082011413685ff1d9602ac28a873a820303e407880ff00062644271816703924884235809d0202010413681899d9a3afc0c48e528203052c12080f9278e488491e948c819b000cadd87f10dca040413e91932b0a33140668397071a0aec1c181f70b350aee07c8481244211b415d427d89020d443af80f92b764884236827d05771b540d38c3284fb11b47e8426f85f6047211ac46d006e03c4235836d046a09bc72e427398da18dc638426f8c6e515a136c06f16a1098e28795c11bc614e455e4257813a11b4b548c5b0892313a11ac46b013a11b401b86c715b628cc5b682352bb9093e04e846d2a59092e2fd85ff007d07e6177824b01f203c404e846308d610a40a5848f2a6607e4475804083f3138c078846d03f20112125c0f91821077622581dd25210436035810c846f021440a828c844308844dc422588da011458c837b18b507e6584820b178251047f98b08819700c40c9809d2baa04fc0cd855d044a032c1c481f9052a0b0a112c193013a0664bc341f980f20c14a8f81c683d71844081c7fd044a25b400183c5041e084408182bd1fa254c4a9d81272e120ae41af82dc82071ff400183c5041e07acb8485e3020609ca0f5c003244237f4b2a92b1248600ec16141e986aa00da0eec6310ce106ee53e8a410636284a013c027086d06263568e9683033af40e982f70a81056e199814882730e349b5411b8dea0ca4392410d8476599c21786c2803f1d7400f40e5934a270429e89c681c3361c5d9820b176d02fe33b8106816f02dca9395a50dfe0f8c2ed82c6816f192416187f1016e5db43a340b78f0a0622056c0ad2f0a02dc05682c7077e0cec1618adf01b215b42378443085619240dd85de816f15ac05686e30ac902b634d86e30ad61e7c34e82ed02b501d682a839880bb01746758eb680bb0fec20390b6806f02b45c28075138602dc5c6803701a6011201bc05d007e02dc5c680ad170a01d44e18045006e2d8cb0a88a5121613c4a03403780ea270c01b80ad170a02dc5c687e1017e181c51a40bf867e02fa01bc31d006e02fc51a403780ea2ae41c880e10296011402e803f016e2e340568b85138613d41948b470d322d541bb80fd02ea00da070cab9013e558a05fc0751386017401f80ad170a13c405b8b8d0fc2500c481888f120e239455c82c32c061f043df83910486052c02280cf0aaa2ddc5bf80bf168e1be499083df16de037422e842d2ac502fe34c931d16aa0b241bb91e2817319d436c405d80ea02b405c846f00ea270c0568b85016e2e3402280d3157215a405b8b8d00ea270c0568b85047602fc07588311212502c7a08b7f09ca2ddc20e805c817f01d402d87ad079502e605b804500ea270c0568b85171a034c55c80b90ad2081406280c716722dbc33b80e10a6e2dfc979841d1b860a545aa89130ea20f7c238847f16ee4bf427284c3112e02fa070c075138602dc02280ad170a2e340698ab901724d1cb048b6281a714f409c40b9ac124bda05bc075058e02dc05c811b146902e60568b850af6)) (q (ReplayFast.packedGroup 6 0x86c033846f089a528c76e8175191a03fa080c48d224903fe04388b5119a5a9c7224067863a44cc21f807d01fa110c10d81f5244244b47bb842b2246160422f8591242e0634892850724de123403391350632002465c40eb88de02262c6844a80fb02244c1807d2af201440498f77052e39e40288edd028a5a2203ec05101263ddc4c19133063a0bec03e84a52226123c8928dab115622bc8cb81af23a20bec89a80eb00a2024c7bb898322660ba42a190a320ce260414b90228113216c910911300a2528c89985bd01260bec7bb913500560222040c0bd001303f49109113238222ac42f88b50b7e00b4040912d009a528c0e99133191a1accbb3877702e200242ce868914e60cc419482672045020607f808101f903fe9109113009a00ac07584a10113022417490a281130c743628d4f011250a2040c0df224a00cc244808081bf000c86c80eb01be3b749109113238222c449288ab10be00b4019810b0d4e014452f895f17c205c41948a732046559c33c911a81d716fc2dd9113108a44ca06fd2212226042c95380bd80064362040d221032d01f66a7818680b7526c0e482eb039a428a026c0511eee024c07e802d007237048e088ab116a22c48cc883f124a4a3421691332246186400584172c461104896877702d65d9c28985990cb61a8c3f283428017002c040880f017900be018804d2dea11a401780df08d20134b7a8031005e2f945e087e908da016c2308130805f01f42368031009a00bc4e9867b2dea18240b880eb065a1cd2075c23f0062013423485f32b1900be018804d2dea040463e804d2dea11a403e823f006217cc09f802f0d36016c9858d4301fe4e1c07588f315b61fbc1b68915026e054c1d9821881d708ec5e287e701d65392080c469009a01f411f80310be608ec01796f500b62c24ac681010fce53946a180ff01d724544848bbb10620ecc07580c517290406584958d1746553c080404d8d3a055c66c402f80fa0134b7a82bf056200bc0c7803303f5037e5958be5065a2f02017c07d01be00bc09940df8ad24bd2045d5a703a2434a024c07d0336067c582803308da055c1e783072442547c03c91c3060a168c2d285a70092022c93282e30e16059a045c46d00e20fc4385846510021a4cba581130a4e1482038c0972682049a018c07d01161a740028139006201c417c80df0e9501c60188139000a1a74045807d00e2037e0cf819b0d3611b4019830705f20b8c91083050b4a4d0431580af01be201c7aa8149a1960a8482540dfa1163e74150804e815f3edc79582a11fed01c603e808b0d3a01c4236951f02720014019922105ee125463a814880e304e4582807d05c64992018c07d0d3a2c1409c8195015e00c4236951f00e2069c002808b00664884171849518ea49940a4403188da01e4a8f869b027e00c40c9830503b20d640e382bd02f902be0388139160a01f423682f7092a0552038c19502720014582808b00fa11a434d846d01be01c4027803305c6470c93280af00920fc4b7a8393070a06b413d830115562d145a58225167d06b6299900880e31a6c0458b05000a04e40ca81a700fa066c91080df0e3606dc0d682e3007e09ec0388f9f05423e9a0dbc2e3007e09ec3308070835b022c38d869b160a04e40ca92210d3a0474236867b100e470434488b1115a249440586d1076209ec1fc834505c6403206fc07d033e11b40d683a3060a118406f41ad82724d042d28306834f065434e976100f9065617c813882fb0e643f9945c82732c1403e846d0e1604e40b3cb03060e006402485a52cf20a6c1f841398066488403e870b000a1a74045846d027204fc0cd82fb0e9605261a283150446029c10a4139800a01f409c823f250a07b412e83cf0b4e052209cd22100fa1c2c0028b050d3a022c34d846d02ce0f3c58183070d261a7c1d3801b0092049c1a583f1012e04e40d689ed063e1ba4265821482cf0f3c910807d0e162c1434e846d16060e9c024812707e2025c0d68cee8117001402080330d360f3c236951f04ba169414d81392386473415e804924421a740b3807d21be066c0d6808b06ba049a045c69d02ce022c03e839906b20e8c91090de811701f411f813f08da0104183951f011611120b3c46d0689055e284807d88da01f20aac21f07e104c65e089cf2e6e2f2a08cc229051904065919365165503fe1c5967881f3118418c40f18cee530a06acef522c2101cb5b40cd88863e3204ec44125e101d625d81010971015e9eb805680a301d437880f100a201d424080ff0006159c1f180d51321014607880f9013a03fc177805100ea03348af409d80ea0e4c23580ff013a2644066850d0232252c386816d27810466235807501fe2644066846d0c22138c1c988650ace440207cc07501e20e4c23580ff013a03e44c880cd0a1a046417291c9129607e208cd22100ea027429a80ff01e203e44c880cd08d61434236861124aa12e426484cd06b6027403a80ff132203341c993c1129503e603a853501e2488407f82ef00a2033425d40f1800603c2079c71b007d03c603a9225244211ac07f809d08da264406686110a1a03c40d38567251a260c2e1835b056e4f42078d33900e902ae3cf80a98942049a03ac46d00ea0114054846b192e02ac5888381013a2a6c11580f118a61f8c8bd88a51182228442180370656) (q (ReplayFast.packedGroup 6 0xa3c267824d0556016c1de84c92946110c0018041087610fc25e82eb2d0e45f414a8aa902c60a7484081a92091099614780a309f608f400b824f0d36011414784e30446028c31984fd04ca1654484892d0a3a1a12132c69b008a2f940e082651655093e118822d038108f634d84432ac60e4402d42238446000c1c9924504221a6c3fb86510ace028c378879b167a093c1f581d483b3101c79540d795460ddc53740a381ae028c34d8d1d01e9058e326903c81eb014c08340d781ae0a2a074c24915b2069470c815f04ea058a06bc0a30d36172c3298625047902fe1d480e881470a3c0ec8789014602fc06b850d08b603d206bc003014602fca5180d6817f028c34d80bf03b21e243c787930ca219242b3869b049e136c00c810700b6366c02941d981460764139828e83b3076432886490006159c34d827b1abe0f7459e85e1049d09ce34d80030a1a5cf402d4213836a14e463d4133842604ca051c69b0006016c1c980a28267237c099827285571a6c68e429b9f0a3d547b488071f390a5672f8f97080e3e0a147c0031c790a2e34d81d483b31a6c001821101ba49140ec42878bf6564213ed6f92bfd032e06592b084f71a6c36b8785051e099a0e6c1cd2b7a22a213bc1451c31037e08080df032d07f61d080c503f904ce11c813280a313e4029400b80a2002a110c051044107a602881e881cb014407240b780a202da056c051015909ce028854884cf01442ee426380a211da12bc0510529062e028818a84a701441ff424f80a2239a039c05100e5020e0288082848f0144486424180a223d211ac0511a0508a602885a882cb01440b2422580a20f52111c0512e3d087e0288446843b0144834421b80a20b3210cc0512c910856028949a84270144b8c41fb80a25c5a0fcc0512d1107de0288d5c83c301440f041f580a24f0a0f6c05118c5076602882c483ab014423741cd80a2094a0e5c051133d072602889b4838f01444dc41c580a227520e0c051139d06ee028898e836f01444e541ad80a2274a0d3c0511391068e02889de833f01444f0419d80a2264a0cdc05113e106660288996832f01444d1419580a227fa0c9c05113e5064602889f6831f01444fe418d80a227a20c3c051131905f602889da82f301444ce416f80a226620b5c0511341059e02889c682af0144503415580a227620a9c051135504f602889a8827301444c5413780a226c2099c051135d04c602889dc823f0144501410b80a22812080c051132903ce02889e681e30144500409980a2266a049c05113c9022e35491a1252901e6ac58be480e3098c5c18de316f9012e004827f00e9012622b845f084900ce958808b03460124045818f0346012c0e5805b0116067c0288033060a01e4a8f91c3031e068c0258b0508de024c078866f00e1024e0cf81a30066104c20f841d08ca0f143df930b00e3293c08380710569022e0288003092a0b1c025800301260144a8f85e9092a488400180311b22026401991c300a20d145828167088e005c63e808b0a8102666c8800319b1024e019809305da3644374825c81270bb40258b0500a217ac1718d9124420d141dd9265058e00c463e90de8097066c0cc8495032601440258b0505f636443a582c705d200c4234831318fa17cc07d407580ea488476840758006024c72a8075013203f40c88edb02020f5c079849f25d503ce0498e5500ea026407e81911db63af408080090b723b8438d843f1dbe36ac458892517c23b5c2448990813301d475e80931caa040400482fb1dc21c6c4c18edf1b5622c4457892523a2226c76d97510d9501d60498e5501323a641508edf08563b5403a8ed701e6260c07e40f38126395408080092406042c4558987087e3b6a03ac0931caa026474c82a11dbe10ac76a8ebd020200242dc8131115622c48cc89251a7e143c4c180fd00ea10fc73d81cd01e501d607e869b07ae024c08080091dc21c6c403922d0d123ab4350876d023e543421f8edb03aa01d47b94131812639540158101199a002204cc0931caa040400483d7052e00ec04c8edf08063b6409980eb033a04c2075c05101d611bc214923d2d064c642c882ad283614941e44131812639542268455026104ce08083d7197103ce1758eac813304041eb8cb91d7a040414b957900120f5c01d85cb0926189c04c8ee11abe03ca04cc09903820a3a049c137020200240018ebd00a2024c07e8441087a3b6c768813311863b82099c71b026504de9468ede82671ddc3444131a8fe3b52080c0510d3a5a0408182c681ff1f1c3ba875881bf1bc434d893e80bb017485890a908023aba05ec69b0cf604746e980d51b0235c47c690fd02de0a2a058ce6105463c4a040c33500cf0584033407d88c21532033c02f0279016e02882c6809b133c7b2402d9446282451582ab1465002605e802d00fa0134910913500124baa016c07d01fa019c9109113005a013489383d9116a20fc0bc812d02120bac851404da442444c03385bd00fa03f4016804d1eee037c896821b039a0f6485188b5107e02c476e808105d644d2026c441225a019c910911300fa03f401683d9115646642169123013e16f4028804d226a016c83396cf0201037e03e80fd093e122489a80df2249019e9108067224e44cca51953c80cf44cc34d807d01fa48848898051087e10ac22191231eee) (ReplayFast.packedGroup 6 0x1c40428087000600a423480050d3610e401d8d811f1a0a04a4584a102c255cc6e9829700aa0d5c65c4087800600a4234899100e6128470c408580e205b4386807909be12249ef4071806601c203cc00301f101c6038846908c2000c18c80050d36488401d80d5052e43f47c94071805211a404280712442000c2308319005211a4002869b0cf600ec6c08f8d05020a5ca748d7121fa186c00b807903a604ec0a286011fc9021600180f924420352038cb0d065a0cc4393827713e900a601483410d3a00a415e80330ff2488401d8071081100a60438029000a558a014c69d0ff2021417c9221010e00bc23480050d36000c05f8cc5007600a408b90fc810f021c34e846108d2001434d809d09c6031402c8033052e03bc1b69221005a43f406f40ef8d3a031414b803308c2016404380050d3619ec91082bf054a000c1ad804b1b0235c47c68055023209bc6e940df8266005c06f81c117962f9c5e0806d238a1f8c43640df95b62ebc56d8585121220c45dd930f036d031601980030cad02760a3869d244200cc23093ff0501021e910869d08d20314017841100622264043809c818b000c34e846108d2001434d8899010e00ec02c829721fa3974598836d063e15dc10b82eb2da902fe34e87f908c21bac3e2409d863e3972043c02d2e71021633682be80e3436c17582f90d1d018625381e4805300ec23996f500c201c401485792aad01c64c884e3000209b43054061827e08fc030406fa1160a848ba402f800600ba013c02700e100ae037806d02d500a69e8806718f9009e036818a8047088cb95400b80ee05ba003c42d013900060008ebf2ef6000475f8023005615040008ebf00163b0c0038ecf00523b1430180268053000475f8007092e3b3a003c00b1d8600ac2a080290c66000475f85bb000e01d40428ec509223b24bb781d305260312042c00b1d861864015854100023afc0438ec9093a021407d40879aca17e2042c02b08e21b1427184668057000475f802b010a0ba4755408580023afc2558ec90c321fd472984991d8a0b7ca2d402b884e3b0a013c4a91d91008e21e8e52801700042138ebe80030004766800b0ab6028a005cec900463b3c0008ecd0016110c729964d116a20a42158ec3010e00ac2df82ab1d2e01041e6818107c9002e0118ecf1d92000476680a30b021db40428e532c9a22c447d85471f4a075c00585408047009c76585b900023b340118ec90ace10d476180851ca63914455919705563a5c17c82eb00ea3aac14e80f68047008c042c00108863b32011c0271d9616e47298e45116223ec45a882900023b34051858105f615047d281d30eda0aac74b80412e81000600080bf1d9d000600080851ca6008c151800a817f0bec0004023810a394c01580231d920f6445791d1129e167cbb340858fea0002011c0010fea10a476186190002394c2568dab1d9e22bc8e8815900170bdc03a400187ae000400583d70109002e14b8022800315040008ecf004e002c72982f900ea264402a849f2d9900062a08ebf196602fc03a80851ca6008c1448001018b0b8c75540bf8a823afc07780bf1ca5021604280bfa3da002a042c0390a823afc4618ecf238222ac45888af035e24948e8808500ea0784002825d00b6168c1dd82e302ee24cc755408583620a7c14b8e9680173a1c76585d90076095475f85bd078e1fd401c805b085a150439b88c31d863b3c30c83d9115622d48cc8911107e1aa40058eab082e0b8c226921703a9008e05f8ebf1ca63a5c150861b00463b3c0138ecb010a16f43198dab027621ac0c49393115622bc33f81d1039e074c8cb91d1051a34c40628755236d02fe0118ecf05f61502011c0bf1d2e3afc7298ca1010a0a8401585bd0c6636ac4358189272622ac45781b3232e06e414680c5004502fe7298e970c360a8475f91c1027622ac33d91970a7e0a32056d0d1080e0022050c4e70de64e1410280be812714f494789051272212c481888f121e1f841ce94231bea06ccb3e87552ae202843c086a902a207f410180c3046d00b60c180930a1200b2049c575016d00b60f4866d0862464c05b8393015a138c051836d0eda13ec0f8809301be09ec28181fb1142210c09980f300da01ac01640f382ca064c27f817881bf2b6c110806f00da037a049c1330126140c0798153105e20c442188a3075a29dc8cd8c0682a704cc07391c5014e118457e40f381e605f4741817881272b6c10481c702a6040404981550a724a1c6b1420995b60824053821301ce30145af8a75105e0c94a5a420995da284c104846115d5084e0538212830707a405680b7072604cc27180a306da005c15f866d0862464c28481f103f2555c5a88605044a3a0c0c18bc1177e14e42c241e9816e0e4c02d40d180da07a205bc0d100061a6c05b428baafa0fd213dce3101e5093634d824c84e71a6c1a642078f9e081a06cc0d92b9d099e34d9510809f013c78b42658d36575a11ed1710145036606c80a2820b0dfc082406180c200ea000c5bb0001044634d811081df0a8c0774223827e191a0d4c69f0835058e0cb806d1471028e14780a30d36088c28540a384ca088c34d85cb0ca6058c221800305560104147823d014613ec27e83e713ea2c34198807082c71a6c0ea826701460a3c21d843f0992058c4c184b882c7099434d82230146)))) (q (q (ReplayFast.packedGroup 6 0x10ac910803312fe5a1487e4071809609fc7a3816880cf0b542a240658bda0a6a024c02f085a0194001921705f2097400a80130022200c128827100520ac4159922108be0124210851f054d01261288803111a012423281ff070501962d2802f1006094413880650136158c0f7845f2d3901962e685a3005e200c12882710afa00a415882b32442000c90b838500ae156c25c40578fa60f04454831102ed00ee13a8c0d0705007e3fa91eb0072168c1c2869902f6087c10a82190a9e09d41b4808d0f920ae4014400f81ba00a2003c04517da2cc40c28be6800b0114003801f00f2003c0428569001602fc11d806500761f843a98537281624144878939114e585402b8391000a1e04033831d2eaa031438d9681001100162c7800480cf011400f8079000e003c0428065007602fc29b800b0476502c48788a72c2a015c1c885690006435a032c045000e007c03c800f008e0212007c0bf0146002c05381b50a720aa402b800f01be031c9ad8e85010600ea007c0bf0146113400580a70552015c29c81b5047601c403380d30076159c0418923193e3a145cc92a301e6212406080c300ca22543ab91e3262623b4ba193630a2e2334087800e803f00bc2a8800b000e02fc051804500ee0214069801f007501de2a880f8800f0114005857d0ab6026422f807701be021c06380e300ae0f4440182511a16031427186f30216040404f8007242a0014b7480ef02ca5a04064800900a6356c2b0830882030f440058101010a029c01b92b102ca5a040688e608203156c07cc1bf2e7d038e005809908be037c0638077010e15f401d855b008a0eac11c87e31d260df415f88a111ca4afca128085013e09146c481bf0ae20314454814f2bb50266022807901320214017857d1b120914401845f23c2042c2d780c9806e4ac40b2968101a23bda04cc57d0076002c05383810a7606d422f836301bd020e1ba80f30de23a32006c3d1005d002e041800b032e15f40bc80830202032400681392e3a06ea005c0f9020200340058099027204146ef40c98016026400681390a7214ec0bc857d032d020e0dd800d0272002c04c80f90106028c0bc82410fd614e4b46831b120624140cb88ed1096159c491819d261a4b44207809f1291020e2be819702de03e43ef800d02720e0400580990a764ebc4a9892d07a205ac4db8186801703e4064845f0332020c1e8816b2272002a041c0f90192117c0cc865b001a04e40dd857d032e0e040b781010106251a064c1790376003409c80f901920c6c0cb40c98146003409c80f90de204ac0f885530f3e4954080836d25da229448580c909c646ac10d40c981f205e43f5800d027209042c5400d805e00340dd816f032e0e4412180c9242e028c0bc814b0ad25cfcb7981bf033a4fe404c40c9829658240b580f9030e17f400681bb032e0e4412180c901c606741bb80090c1e20d40ad40c9ac1205ac18e80f9030e17f400681bb02de065c36280c906ee038c0ce40a58126048c4284063a51e241449c884b1206223c11d87eb0eaa59f4a1192732ae237d41bc8b4924620294084828d059621c4437883d124a04b436880631115024e9478905109608ec049812524e5018e37a839f251e241449c89071282222442189030fd613d41948d732d324a2408d94c10d52042403185f7022a218c430883d124a220409786d3059e05cca11418f89e20a1a0c6c0331321062e15a80288313180406b418398ba0c8cab7405b80b60c94062413182d60c94098405580aa029c040416f832e18dc07c413b827618040b74181883a03ea03fc56900fd035e1258036800b001406b40e9800a03a207ac00501e9034600280d081d70014075417d800a07aa065c0050195038600280e0806f001401b416f800a3152022c00500890596002828a82c300141314159800a095a0aac00504a5054e002827882a3001444e4147800a098209dc00513ad04ce002857a823f00146094119800a0f4a08bc005146103b600280ec82230014aa1410b800a51a2083c00503e903fe00281ec81f700140ea40f9800a072a07bc00515c903ce0028a6e81df001452a40df800a2a0a062c005154102fe0028a9a817b00140c7409d800a0632043c005151902160028a1c8103001408f407d800a042a03cc005152901c6002896480cf00144b3405b800a306a02bc00514f101560028b16807700145514031800a30e2017c00500b500a60028106804f2fb458d8156800b1a749108003004e00c40024027800600cc01d802700520af486d40298006009c01d917d005231f41ad40058006009c01d917d052e001434d90fc804f01540178003004e05b4a5b870d09fa000c9588001000a1a6c0fc82972782309a013c03300aa00bc0018027091600ecb93835a804f000c07c802f08d200a40018057028a3864ab9800100ce02041ad9005084e0f6c2968027057e03fc1394067805e000c02a849d006600ec97e835a80ab00bc001802908d2015402b803329f90156001807c805f00bc2b3802f00aa01c40b0869b0de24ce492a93c080ab00a4234802f08c2000c18c8005296e1c342a6833d03521d74211848b09124ac437895a100f100be001802908d2001402a802f2dea019c230831900e205b4a5b94890a9a0cf42cb94ef2b42123403cc111017901c6001802908d201ca02ac03300f2) (q (ReplayFast.packedGroup 6 0x3410a8059007a5cec00d403d854a004438880270a1a000c10a8059048e00cc15680e1009e0a4401e84a50946122c24e8765230a07340934059a4420102024c06101b100d60068e890429009e024802e8037000c00a822f2cf238e2008c011005d006607886370179004601a80110776009c1e880190dce0e1402181df0052054c2f081588033009c00883b70ffa1d1c37f81db2bda0f440148385009a006400d944f00ab00542d2825b0379013600a83f3009900460019221002a009c01787fd078a083cb849755020600443fa801f045200d4af6834b024d004600880358dd6009a008c0550066009c0178103001a50ac3fe83c5041a33140ed84bf0022006401a82e906ce04d201ac033004e00bc08187fd001a50ac0ed8cc5097e004401a825c809f00341604035804e00bc081800d006650ac3fe81db198a12fc00c8055006a169414c82a500820b04013802f020600cc01a800d28561ff40ed8cc5097e006402a85a505320a9402096552eaa02dc027805b00b2135a027c027005e040c0198035001a50ac3fe81db198a12fc00c80550b4a0a64152804100b2013c1518e6480b3009c0178103006600d4006942b0ffa076c66284bf003201542d28299054a0104b2a97550f8a047405b84550896122402c805b00a2175c5f0893b107a22cc81a92031cad016e0ba816300160e041a94059801a37bc1518e4b03b23c8a02ac033004e00bc081800d28561ff41e2821100521ff400a82b5057219c405c87c480a300340584041801a00cca15801500ea0024a1b8cb5080e407c771811501d6218c2268455102e51fc8864035801a136497582a3080a453a013c027005d00ae00a803a804f000c00680150052009c1218041005604fc0bd852301f60ecc01a828500fd00ae020803f0056016a020c041004f00a401f968100aa15f44018251242e00cc4c88021244209c417c858d08be009c028803f2d0203546e984d30eee04ec0ab868905a5009e00a8021001a085407583a501aa134c3bb802680ab00a401f9681002a0164036805b00ba00cc01080fb056a08541d280550c6e009a02ec3932e79016e01f9681001a0054958807300020084a5b805b0c6e014c3ea4059807e5a0400a8195010204dc125805900564ac40398ecb296e04c202cc0810636055c118802904960054124973d06da0e240d181b300b2532cace89030f5e196c44781e30335016627184e51322064406580ce80a71bc449f404d82aa03ea01dc2b501f5008600680151d22339a006c0a3000600340a1802e801b013401480a30afa0994006871124e2000c00a802f2946264440192172442260c8cf85cb05f20b8c01d82591ba60084269805d087e019440383012c9d0136051857d04ca00343889271000610ec01794a313220944066943d01b600a402880a28077028c2be82ab049a133c029400d8076028c2be8265000600540069271005e200cb0194a3007e015494683a4801b0034051403b8146003401d40418722485a01dc02f014615f413292710006200c90b823d294600fc91082ab1306467c2e5824d05f20b8c22f801104ce0134074835b0496374c269805d0056201c7754031a42e00ba00ac0310afa01dc0198297244200bc01483d110060944158815104e200ec001919f049a099490b845f05c60be40088013002a008413a805905fe0c4445484650a960104033806509a5019e01d8031244200bc22f805907a2054401980cc80cb01746e9880703ce074c89d8ee90802454201dc031005e00ec024c003242d00ee910803b006201dc07f8089031900c603b803b01460a5c0188049005e0edc1c8803324420be4171818d005201040ae806f00f2028c01f806500ce09fc0388e6480cb028c032827f00e2394472b97251c9501c62ff805480cb02bc032829b100e1a2402a8637219501be171806f0e3602bc032829b100e0522037c03300ce01bc0388e65080e37b2038c2a1009e101c8ad406fa0e6101c754406780de3e72024c2f70063028c03b803b006600c417983e8806301dc051803b2442112c01885ad0b4e097400881f300ce09d2018c0a300ee00ec14b9221089614d4017817d0066000c4c88c2709c601ec0418e19010a00c4043950d00e20122043c87d05d61a3a038c0a3005e05f40198087009601c41bb8ae301ee04f42b786370d05021e01b8235156e2ab431b8efa806300bc0be803300620e0403a80fd009605d401b8a331c36002a018c02f02fa00cc018837500ea03f402594648063028c017817d00662d640388030810b028c6f34031986a00c40cf80a70add020e03d8077014600cc001899100764884225808305b61512041c0150036342412e407b852e01dc0518033005e05f4910869922fa43f203cc10709f6191203bc44100520acc01780770786007c46187f50776049c1038113048608648f6821f000601ec1248251006626448f585a5251a1e7c35f94bb038501de01482b1005e007c8f585a70b46230c01c87f5088201dc04781e10a9e4dc4093864b06e101de3fa8441006600a415882b323d6168c94688c323da488414b88a902ee05b417f830d01ea015e06a84d31b0201740458dd280935abc55e403b885a01dc017839300ee00bc1dd83bd05ee0be4214804900520ac4159922107220e1402b818108f600ea02bc26b00ae12e203bc02f02fa) (ReplayFast.packedGroup 5 0x1419f8ecb00da011400b824f04160702004c145001235fc0198e1900260c9c00d801f2d0200140148017034e2e9c309806d028214f400a8f0c801300cc18e81451c3206ac2718d7f0266006c0099681000a2cac01b801f000a002407295fb28062cc43bb958e801300dc00f80052e0a11440c789070f6619744a0872116621de40048385002e072458f80631641006e017801b006604fc8ca8e2c803700bc00d831d000a00a40a680732cd60e44ab1870d04d202d405d938e80374ac400281f90033000c0004013805e004c271800527ca0cfc24a40138052001402280050036092c01f800517ca06b43f5959d29960064036884d0f5e241c481890907be09f45e788bd11da20c449687a102b20304206801323e6103c5ef85bd2e860f9200dcbe5047606b2003ca4d000e071200cc06d279d00561ef8160802701b4073401183661f7c29e80a4801b08b4115800a800b00a40178003002608042c6800505ee0be491080330022007c3889681001a0b8c00a8001220a15048739107212a44040128db8802b0014171801300320be417b82010b1a117c00a40198a0e080200ad22100221c44b4080330afa003427c942d1b02035426980570eee0bfc3fd4013802a00ec00283bb077a0044388801302fe01cc008871124420be417b8019012a131472484cf02c1006626884cd02c212e2009c2ad000a0eec1de803305ee302c0d28e190606057c1c280110e221714026801324f1001600887112d02485c0158005092a05fa002c019063a001401982ad0022006c18e8711003a008401b801f002a00bc12483c50f7e4c2cb9e9217001a089c9108f3728560f7c01182a3031e03ac22a956a804700dc0178249001a00547cd8f390c6e2af40b38b4b043a0c040508f5516f6025c1814021802a0084151801b0749007e3888188803b002402580d6803700e40488022803300bc002833f005e00cc1529221003a013c020400580221c44013850d002a001400194b7244200cc15782a5001a006400e80412856006c2678243078612d400f87fb0702047c70a8051004218dc068401f8de202aa00dc0050036007615791eb0122007c00e80548037004438880270a1a00541568003296e00cc910800d28560c2c26480951152025c00d849f0151006e156800d002a1d940ee401986b6000426480ad009e1fd44618441097100160088711004e143401982a509c6005400194b7003600f40008019000a002402c8407087a434200cc035009100161238011001a00142fd820b220a09ec0598018800b0014035809d06fa01f201ec1110e222a6407681f7008e500c2fd97810305006e0088711054a))) (q (ReplayFast.packedGroup 4 0xbc02295ff121220c448388432c12005c0b8800900d2002c00080e703a20c9402586eb070a21f44ba8977175a00345d0401d803a00bc01981c1165601a4000832506622e9c45d8be4803b291c2848006803300bc02285f12c12005c127959c80230044014401382b200a2004c02f003600249588005005e006400980371656005c02f81c912de25c459881f91f221fac928810d013e048409181d11cf6024ca7f4009805e5824004401b87a2002200cc57d002b028c029802e80270014511401182c23c32006c3790021002e03492cb270100260178007293a00140fc8005000e0024022803f0afa06b45258bed04661f7c426845f179d00269588019003e5a0495880091e2a001c00287170e3a3c1c00a802f0722005c006800500160cc427c801280170014022800b0036288a00ac31d006100260038009063a00c40038009002a00bc00580050722011451180170fca003400dc45f109a290a00ac31d000a0cc4017921727b60b9c009c45f028d00269588018800f5a04009801f00124ac400a802f0036028c00280031d96014c08b93e5002e001c039814d0d324724164801d0662017c7c88f0c803b093c5238a3f235a162a00ac009000a07e2004c02f0036004c0028009002a00dc00b8b2b049e082a00ac0330012006c009801f2d02) (q (ReplayFast.packedGroup 2 0x645d88655120e0d44433876b0506097c07d8013031617942b04007849e1cf402281c117ce1f7c4268bcb001e06840214001831a00540038033003a00040e28509005e138cb0480170a7a093c00581c8800300cc00e8509005e138cb048017049e0004526853d0012002e02281f90bfe4f3c1ef80108003) (ReplayFast.packedGroup 1 0xc000801b005d000600280010816000400385092d01001e0009681005e000400484e3023217c402281032c1200b409481f907760e1400b80070fd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35881 : (runProg 6 (evenMask 217) (s35881,get4 s35881 0) p35881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h82 h84 h86 h88 h90 h102 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3299 127),Z7299,(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4900,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1828 36),Z5594,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2667 36),Z6608,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z194,Z3559,Z7475,Z194⟩,⟨(R (R Z992 u18 18) u24 24),Z5032,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u106 Z2112 106),Z5858,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2880 u40 40),Z6747,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3756,Z7682,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1343,Z5171,Z1343,Z1343⟩,⟨Z2275,Z6091,Z2275,Z2275⟩,⟨(R u127 Z3050 127),Z6862,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z588,Z4680,Z588,Z588⟩,⟨Z1520,(R Z5305 u84 84),Z1520,Z1520⟩,⟨Z2454,Z6404,Z2454,Z2454⟩,⟨Z3200,Z6996,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z7348,Z35⟩,⟨(R u79 Z752 79),Z4920,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),Z5659,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2727 113),Z6671,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3616,Z7584,Z249⟩,⟨Z1086,Z5054,Z1086,Z1086⟩,⟨(R u106 Z2175 106),Z5942,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2912,Z6788,Z2912,Z2912⟩⟩,⟨⟨Z459,Z3816,Z7708,Z459⟩,⟨Z1400,(R (R Z5196 u84 84) u86 86),Z1400,Z1400⟩,⟨Z2331,Z6136,Z2331,Z2331⟩,⟨Z3092,Z6890,Z3092,Z3092⟩⟩,⟨⟨Z610,Z4749,Z610,Z610⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6472,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3229,Z7057,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,Z7396,(R u1 Z91 1)⟩,⟨(R u79 Z786 79),(R Z4941 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5728,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2778 u38 38),Z6704,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z302 15),Z3658,Z7625,(R u15 Z302 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5075 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2198,Z5999,Z2198,Z2198⟩,⟨(R u113 Z2958 113),Z6820,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3860,Z7740,(R u90 Z499 90)⟩,⟨(R u90 Z1433 90),(R Z5236 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6244,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3116,Z6936,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z658 79),(R Z4780 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1650 88),(R Z5369 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2568 113),Z6521,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),Z7102,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3503,Z7436,(R u36 Z150 36)⟩,⟨Z922,Z4987,Z922,Z922⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5825,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2823 63),Z6728,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z353,Z3706,Z7644,Z353⟩,⟨(R u90 Z1318 90),Z5127,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2241,Z6043,Z2241,Z2241⟩,⟨Z3002,Z6838,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z544 79),Z3884,Z7791,(R u79 Z544 79)⟩,⟨Z1493,(R Z5264 u84 84),Z1493,Z1493⟩,⟨(R u102 Z2388 102),Z6286,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3162 127),Z6974,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,Z4848,Z705,Z705⟩,⟨(R u36 Z1770 36),(R Z5411 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2623 113),Z6563,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3267 63),Z7129,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,Z7306,(R u1 Z9 1)⟩,⟨(R u15 Z739 15),(R Z4904 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1838 36),Z5605,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2694 u100 100),Z6616,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3575,Z7486,(R u1 Z206 1)⟩,⟨Z1023,Z5042,Z1023,Z1023⟩,⟨(R u106 Z2163 106),Z5862,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6768,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3761,Z7687,(R u1 Z414 1)⟩,⟨Z1375,Z5182,Z1375,Z1375⟩,⟨(R u106 Z2284 106),Z6100,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u127 Z3061 127),Z6876,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z594,Z4732,Z594,Z594⟩,⟨Z1530,(R Z5309 u84 84),Z1530,Z1530⟩,⟨(R Z2478 u40 40),Z6420,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3212,Z7000,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,Z7357,(R u1 Z40 1)⟩,⟨Z758,(R Z4925 u84 84),Z758,Z758⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5683,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2738 113),Z6680,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z264,Z3620,Z7588,Z264⟩,⟨(R Z1154 u24 24),(R Z5058 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2179 106),Z5960,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2921 49),Z6792,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3827,Z7725,(R Z481 u42 42)⟩,⟨Z1404,(R (R Z5203 u84 84) u86 86),Z1404,Z1404⟩,⟨Z2341,Z6148,Z2341,Z2341⟩,⟨Z3096,Z6897,Z3096,Z3096⟩⟩,⟨⟨Z614,Z4756,Z614,Z614⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5349 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6480,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3235 63),Z7069,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,Z7419,(R u65 Z115 65)⟩,⟨(R u79 Z790 79),(R Z4949 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1969 102),Z5739,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2787 102),Z6712,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3666,Z7629,(R u15 Z315 15)⟩,⟨Z1235,(R Z5082 u86 86),Z1235,Z1235⟩,⟨Z2217,Z6015,Z2217,Z2217⟩,⟨Z2976,Z6825,Z2976,Z2976⟩⟩,⟨⟨(R u106 Z503 106),Z3864,Z7747,(R u106 Z503 106)⟩,⟨Z1447,(R Z5245 u84 84),Z1447,Z1447⟩,⟨(R u106 Z2375 106),Z6252,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3120,Z6959,Z3120,Z3120⟩⟩,⟨⟨Z671,(R Z4786 u86 86),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5391 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z6535,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3254 127),Z7108,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z158,Z3515,Z7444,Z158⟩,⟨Z960,Z4991,Z960,Z960⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5829,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2837 127),Z6733,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3722,Z7650,(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5137,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2249,Z6059,Z2249,Z2249⟩,⟨(R u90 Z3006 90),Z6844,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4125 u86 86),Z7796,(R u79 Z555 79)⟩,⟨Z1497,(R Z5286 u84 84),Z1497,Z1497⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6292,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3166 127),Z6979,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,Z4856,Z711,Z711⟩,⟨Z1791,(R Z5415 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2634 113),Z6571,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3271 63),Z7136,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,Z7332,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),Z4909,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,Z5640,Z1885,Z1885⟩,⟨(R (R Z2698 u84 84) u100 100),Z6627,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,Z7573,(R u65 Z226 65)⟩,⟨Z1063,Z5046,Z1063,Z1063⟩,⟨(R u106 Z2167 106),Z5866,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u88 Z2892 88),Z6777,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,Z7693,(R u65 Z434 65)⟩,⟨Z1387,Z5187,Z1387,Z1387⟩,⟨Z2300,Z6112,Z2300,Z2300⟩,⟨Z3071,Z6880,Z3071,Z3071⟩⟩,⟨⟨Z601,Z4738,Z601,Z601⟩,⟨(R u90 Z1538 90),(R Z5314 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u104 Z2498 104),Z6440,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3220,Z7028,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z7361,(R u65 Z63 65)⟩,⟨(R u15 Z762 15),(R Z4932 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1956 102),Z5702,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2745 113),Z6688,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3637,Z7594,(R Z272 u38 38)⟩,⟨(R u88 Z1161 88),(R Z5065 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2183 106),Z5980,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2940 113),Z6809,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3831,Z7729,(R (R Z485 u26 26) u42 42)⟩,⟨Z1414,(R (R Z5207 u84 84) u86 86),Z1414,Z1414⟩,⟨Z2345,Z6156,Z2345,Z2345⟩,⟨Z3105,Z6920,Z3105,Z3105⟩⟩,⟨⟨Z618,Z4766,Z618,Z618⟩,⟨Z1629,(R Z5355 u86 86),Z1629,Z1629⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6495,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3239 63),Z7074,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,Z7424,(R u65 Z126 65)⟩,⟨(R u79 Z794 79),Z4958,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2001 u40 40),Z5746,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2796 102),Z6718,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3683,Z7633,(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),(R Z5086 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2224,Z6024,Z2224,Z2224⟩,⟨(R (R Z2989 u26 26) u42 42),Z6829,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z513 15),Z3876,Z7763,(R u15 Z513 15)⟩,⟨Z1471,(R Z5252 u84 84),Z1471,Z1471⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6260,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3124,Z6966,Z3124,Z3124⟩⟩,⟨⟨Z688,(R Z4796 u86 86),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5396 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨(R u127 Z3258 127),Z7116,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z162,Z3524,Z7450,Z162⟩,⟨(R (R Z965 u81 81) u84 84),Z5000,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6738,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3737,Z7657,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1327 90),Z5144,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u36 Z2259 36),Z6067,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6848,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z565,(R (R Z4191 u84 84) u86 86),Z7848,Z565⟩,⟨Z1503,(R Z5290 u84 84),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6312,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3183,Z6984,Z3183,Z3183⟩⟩,⟨⟨Z720,Z4881,Z720,Z720⟩,⟨(R Z1814 u100 100),Z5450,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,Z6587,Z2647,Z2647⟩,⟨(R u127 Z3291 127),Z7149,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z7339,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4916,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),Z5649,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),Z6660,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3604,Z7578,(R u65 Z238 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5050,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u106 Z2171 106),Z5871,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u88 Z2900 88),Z6782,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3794,Z7700,(R u65 Z447 65)⟩,⟨Z1392,Z5191,Z1392,Z1392⟩,⟨Z2319,Z6128,Z2319,Z2319⟩,⟨Z3085,Z6885,Z3085,Z3085⟩⟩,⟨⟨Z605,Z4745,Z605,Z605⟩,⟨(R Z1550 u86 86),(R Z5321 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2511 49),Z6452,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3225,Z7033,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3415,Z7390,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z766 15),(R Z4936 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5706,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2771,Z6696,Z2771,Z2771⟩⟩,⟨⟨(R u102 Z288 102),Z3644,Z7604,(R u102 Z288 102)⟩,⟨Z1181,(R Z5070 u84 84),Z1181,Z1181⟩,⟨(R u106 Z2187 106),Z5988,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2952 113),Z6816,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3847,Z7736,(R u90 Z491 90)⟩,⟨Z1426,(R Z5219 u84 84),Z1426,Z1426⟩,⟨Z2352,Z6164,Z2352,Z2352⟩,⟨Z3111,Z6929,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z645 79),(R Z4773 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1645,(R Z5362 u86 86),Z1645,Z1645⟩,⟨(R u49 Z2544 49),Z6504,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3245 63),Z7096,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,Z7431,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4965,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2010 104),Z5750,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2811 63),Z6722,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3697,Z7640,(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),Z5122,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨(R u106 Z2994 106),Z6834,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z525 15),Z3880,Z7767,(R u15 Z525 15)⟩,⟨Z1481,(R Z5257 u84 84),Z1481,Z1481⟩,⟨(R u102 Z2383 102),Z6279,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3151 127),Z6970,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,Z4827,Z693,Z693⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5406 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),Z6555,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3263 127),Z7124,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3539,Z7462,(R (R Z190 u84 84) u100 100)⟩,⟨Z978,Z5009,Z978,Z978⟩,⟨(R Z2105 u42 42),Z5854,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2855,Z6743,Z2855,Z2855⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3745,Z7664,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5166,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u106 Z2269 106),Z6083,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3036 63),Z6854,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z581,(R Z4301 u86 86),Z581,Z581⟩,⟨Z1510,(R Z5301 u84 84),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6336,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,Z6990,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),Z4894,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1821 36),Z5495,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2661 36),Z6596,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u127 Z3295 127),Z7171,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3300 127),Z7302,(R u1 Z5 1)⟩,⟨(R u15 Z734 15),Z4901,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1832 36),Z5596,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2669,Z6611,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z3560,Z7480,(R u1 Z195 1)⟩,⟨(R (R Z993 u18 18) u24 24),Z5033,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u106 Z2113 106),Z5859,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2881 u24 24),Z6764,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z406,Z3758,Z7684,Z406⟩,⟨Z1364,Z5178,Z1364,Z1364⟩,⟨Z2278,Z6092,Z2278,Z2278⟩,⟨(R u127 Z3051 127),Z6872,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z590,Z4701,Z590,Z590⟩,⟨(R Z1526 u26 26),(R Z5306 u84 84),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R Z2475 u40 40),Z6408,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3201,Z6997,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,Z7350,(R u1 Z36 1)⟩,⟨(R u79 Z753 79),(R (R Z4921 u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1906 102),Z5660,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2731 113),Z6672,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z255,Z3617,Z7585,Z255⟩,⟨Z1096,Z5055,Z1096,Z1096⟩,⟨(R u106 Z2176 106),Z5955,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2914 49),Z6789,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z460,Z3817,Z7709,Z460⟩,⟨Z1401,(R (R Z5197 u84 84) u86 86),Z1401,Z1401⟩,⟨Z2338,Z6139,Z2338,Z2338⟩,⟨Z3093,Z6891,Z3093,Z3093⟩⟩,⟨⟨Z611,Z4750,Z611,Z611⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5341 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6474,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),Z7058,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,Z7411,(R u1 Z92 1)⟩,⟨(R u79 Z787 79),(R Z4944 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5729,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2779 u38 38),Z6707,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3661,Z7626,(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5076 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2211,Z6000,Z2211,Z2211⟩,⟨Z2961,Z6821,Z2961,Z2961⟩⟩,⟨⟨(R u106 Z500 106),Z3861,Z7744,(R u106 Z500 106)⟩,⟨(R u90 Z1436 90),(R Z5239 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2372 u38 38),Z6246,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3117,Z6938,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z659 79),(R Z4781 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1652 88),(R Z5370 u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2569 113),Z6524,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3251 127),Z7104,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z152,Z3505,Z7439,Z152⟩,⟨Z937,Z4988,Z937,Z937⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5826,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2824 63),Z6729,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,Z3716,Z7647,Z354⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5134,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2242,Z6051,Z2242,Z2242⟩,⟨(R u106 Z3003 106),Z6839,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z545 79),Z3885,Z7793,(R u79 Z545 79)⟩,⟨Z1494,(R Z5265 u84 84),Z1494,Z1494⟩,⟨(R u102 Z2389 102),Z6288,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3163 127),Z6976,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z706,Z4853,Z706,Z706⟩,⟨(R u36 Z1773 36),(R Z5412 u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2624 113),Z6564,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3268 63),Z7133,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z7322,(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R Z4905 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5606,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R Z2695 u84 84),Z6619,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3578,Z7487,(R u1 Z213 1)⟩,⟨Z1025,Z5043,Z1025,Z1025⟩,⟨(R u106 Z2164 106),Z5863,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6769,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3762,Z7688,(R u1 Z415 1)⟩,⟨Z1376,Z5183,Z1376,Z1376⟩,⟨Z2287,Z6106,Z2287,Z2287⟩,⟨(R u127 Z3062 127),Z6877,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z595,Z4733,Z595,Z595⟩,⟨(R u90 Z1532 90),(R Z5310 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2479 u40 40),Z6432,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3214,Z7004,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,Z7358,(R u1 Z42 1)⟩,⟨(R u15 Z759 15),(R Z4926 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5686,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2739 113),Z6683,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3632,Z7589,(R Z269 u38 38)⟩,⟨(R u88 Z1156 88),(R Z5060 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2180 106),Z5966,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2929 49),Z6806,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3828,Z7726,(R (R Z482 u26 26) u42 42)⟩,⟨Z1411,(R (R Z5204 u84 84) u86 86),Z1411,Z1411⟩,⟨Z2342,Z6151,Z2342,Z2342⟩,⟨Z3097,Z6898,Z3097,Z3097⟩⟩,⟨⟨Z615,Z4757,Z615,Z615⟩,⟨Z1606,(R Z5350 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6484,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3236 63),Z7070,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,Z7420,(R u65 Z116 65)⟩,⟨(R u79 Z791 79),(R Z4950 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1975 102),Z5740,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2790,Z6713,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z318 15),Z3668,Z7630,(R u15 Z318 15)⟩,⟨Z1248,(R Z5083 u86 86),Z1248,Z1248⟩,⟨Z2218,Z6016,Z2218,Z2218⟩,⟨(R Z2986 u42 42),Z6826,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z3866,Z7756,(R u106 (R u90 Z504 90) 106)⟩,⟨Z1452,(R Z5246 u84 84),Z1452,Z1452⟩,⟨(R u102 Z2376 102),Z6254,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3121,Z6960,Z3121,Z3121⟩⟩,⟨⟨Z676,(R Z4788 u86 86),Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5393 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6536,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3255 127),Z7109,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3517,Z7445,(R u36 Z159 36)⟩,⟨Z961,Z4994,Z961,Z961⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5831,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2840 127),Z6735,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3724,Z7651,(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5140,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u36 Z2250 36),Z6060,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6845,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4127 u86 86),Z7816,(R u79 Z556 79)⟩,⟨Z1499,(R Z5287 u84 84),Z1499,Z1499⟩,⟨(R u106 Z2393 106),Z6301,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3175,Z6980,Z3175,Z3175⟩⟩,⟨⟨Z712,Z4857,Z712,Z712⟩,⟨Z1808,(R Z5416 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6572,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3272 63),Z7142,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,Z7333,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),Z4910,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),Z5645,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6628,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3593,Z7574,(R u65 Z227 65)⟩,⟨Z1064,Z5047,Z1064,Z1064⟩,⟨(R u106 Z2168 106),Z5868,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6778,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,Z7694,(R u65 Z437 65)⟩,⟨Z1388,Z5188,Z1388,Z1388⟩,⟨Z2303,Z6120,Z2303,Z2303⟩,⟨Z3075,Z6881,Z3075,Z3075⟩⟩,⟨⟨Z602,Z4739,Z602,Z602⟩,⟨(R u90 Z1539 90),(R Z5315 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2503,Z6444,Z2503,Z2503⟩,⟨Z3221,Z7029,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3397,Z7365,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z763 15),(R Z4933 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1957 102),Z5703,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2753,Z6691,Z2753,Z2753⟩⟩,⟨⟨(R Z273 u38 38),Z3639,Z7595,(R Z273 u38 38)⟩,⟨(R u88 Z1162 88),(R Z5067 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2184 106),Z5981,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2943 113),Z6813,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z486,Z3832,Z7730,Z486⟩,⟨(R u90 Z1421 90),(R Z5210 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2347,Z6159,Z2347,Z2347⟩,⟨Z3106,Z6921,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z621 15),Z4767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5359 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,Z6496,Z2541,Z2541⟩,⟨(R u63 Z3241 63),Z7077,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,Z7426,(R u65 Z127 65)⟩,⟨Z810,Z4962,Z810,Z810⟩,⟨(R Z2002 u40 40),Z5747,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2801 u86 86),Z6719,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3684,Z7634,(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),(R Z5087 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2225,Z6027,Z2225,Z2225⟩,⟨(R (R Z2990 u26 26) u42 42),Z6830,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z517 15),Z3877,Z7764,(R u15 Z517 15)⟩,⟨Z1478,(R Z5254 u84 84),Z1478,Z1478⟩,⟨(R u106 Z2380 106),Z6264,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3127 63),Z6967,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,(R Z4797 u86 86),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5403 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6548,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3259 127),Z7118,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z178,Z3525,Z7452,Z178⟩,⟨(R (R Z966 u81 81) u84 84),Z5006,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2095,Z5835,Z2095,Z2095⟩,⟨(R u127 Z2849 127),Z6739,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z390,Z3739,Z7658,Z390⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5145,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u36 Z2260 36),Z6068,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u63 Z3024 63),Z6851,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z569,(R Z4243 u84 84),Z7850,Z569⟩,⟨Z1504,(R Z5291 u84 84),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6328,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,Z6987,Z3188,Z3188⟩⟩,⟨⟨Z721,Z4890,Z721,Z721⟩,⟨(R Z1815 u100 100),Z5462,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2652,Z6588,Z2652,Z2652⟩,⟨(R u127 Z3292 127),Z7164,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z7341,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),Z4917,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,Z5650,Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6664,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,Z7579,(R u65 Z239 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5051,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u106 Z2172 106),Z5872,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6783,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3810,Z7702,(R u65 Z449 65)⟩,⟨Z1393,Z5192,Z1393,Z1393⟩,⟨Z2321,Z6131,Z2321,Z2321⟩,⟨Z3086,Z6886,Z3086,Z3086⟩⟩,⟨⟨Z606,Z4746,Z606,Z606⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5323 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6456,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3226,Z7034,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3417,Z7391,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z767 15),(R Z4937 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5707,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2774 u38 38),Z6699,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3652,Z7620,(R u102 Z291 102)⟩,⟨(R u88 Z1216 88),(R Z5071 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2188 106),Z5991,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2953 113),Z6817,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3848,Z7737,(R u106 Z492 106)⟩,⟨Z1427,(R Z5220 u84 84),Z1427,Z1427⟩,⟨Z2358,Z6168,Z2358,Z2358⟩,⟨Z3113,Z6930,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z646 79),(R Z4776 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1646 88),(R Z5365 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2546 49),Z6512,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),Z7097,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z7432,Z141⟩,⟨(R u90 (R u82 Z910 82) 90),Z4980,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u104 Z2013 104),Z5751,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2814 63),Z6725,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3701,Z7641,(R u79 Z344 79)⟩,⟨(R Z1287 u81 81),Z5123,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R u106 Z2997 106),Z6835,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3881,Z7768,(R u15 Z531 15)⟩,⟨Z1482,(R Z5260 u84 84),Z1482,Z1482⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6280,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3152 127),Z6971,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,Z4834,Z694,Z694⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5408 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2610 49),Z6556,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3264,Z7125,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3542,Z7463,(R (R Z191 u84 84) u100 100)⟩,⟨Z979,Z5010,Z979,Z979⟩,⟨(R Z2107 u42 42),Z5855,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2859,Z6744,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z396 88),Z3746,Z7679,(R u88 Z396 88)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5167,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u106 Z2271 106),Z6084,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3037 63),Z6855,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z585,(R Z4303 u86 86),Z585,Z585⟩,⟨Z1514,(R Z5302 u84 84),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6340,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,Z6991,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),Z4897,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1822 36),Z5503,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2664 36),Z6599,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u127 Z3296 127),Z7295,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3316,Z7304,(R u1 Z6 1)⟩,⟨(R u15 Z735 15),Z4902,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1833 36),Z5603,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2678,Z6612,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3561,Z7481,(R u1 Z200 1)⟩,⟨(R Z995 u24 24),Z5034,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2115 106),Z5860,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6766,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z408 1),Z3759,Z7685,(R u1 Z408 1)⟩,⟨Z1366,Z5179,Z1366,Z1366⟩,⟨(R u106 Z2280 106),Z6095,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u127 Z3056 127),Z6873,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z591,Z4704,Z591,Z591⟩,⟨(R u90 Z1527 90),(R Z5307 u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2476 u40 40),Z6412,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3208,Z6998,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3376,Z7351,(R u1 Z37 1)⟩,⟨(R u79 Z755 79),(R Z4922 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,Z5661,Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z6675,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z258,Z3618,Z7586,Z258⟩,⟨Z1129,Z5056,Z1129,Z1129⟩,⟨(R u106 Z2177 106),Z5956,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u49 Z2917 49),Z6790,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z470,Z3823,Z7720,Z470⟩,⟨Z1402,(R (R Z5200 u84 84) u86 86),Z1402,Z1402⟩,⟨Z2339,Z6140,Z2339,Z2339⟩,⟨Z3094,Z6893,Z3094,Z3094⟩⟩,⟨⟨Z612,(R Z4751 u84 84),Z612,Z612⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5346 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6476,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),Z7063,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3436,Z7413,(R u1 Z100 1)⟩,⟨(R u79 Z788 79),(R Z4946 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1967 102),Z5731,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2781,Z6708,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z308 15),Z3663,Z7627,(R u15 Z308 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5077 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2212,Z6008,Z2212,Z2212⟩,⟨Z2965,Z6823,Z2965,Z2965⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z3862,Z7745,(R u106 (R u90 Z501 90) 106)⟩,⟨Z1439,(R Z5243 u84 84),Z1439,Z1439⟩,⟨(R (R Z2373 u38 38) u42 42),Z6248,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3118,Z6941,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z660 79),(R Z4782 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,(R Z5371 u86 86),Z1655,Z1655⟩,⟨(R u113 Z2570 113),Z6528,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3252 127),Z7106,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3506,Z7440,(R u36 Z154 36)⟩,⟨Z940,Z4989,Z940,Z940⟩,⟨(R u104 Z2064 104),Z5827,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2826 63),Z6730,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3719,Z7648,(R Z375 u40 40)⟩,⟨(R u90 Z1320 90),Z5135,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u36 Z2247 36),Z6052,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u90 Z3004 90),Z6840,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4109,Z7794,(R u79 Z550 79)⟩,⟨Z1495,(R Z5266 u84 84),Z1495,Z1495⟩,⟨Z2390,Z6290,Z2390,Z2390⟩,⟨(R u127 Z3164 127),Z6977,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z707,Z4854,Z707,Z707⟩,⟨(R u36 Z1774 36),(R Z5413 u86 86),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2632 113),Z6567,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3269 63),Z7134,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,Z7323,(R u1 Z15 1)⟩,⟨(R u79 Z742 79),Z4906,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5607,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6620,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3579,Z7567,(R u65 Z221 65)⟩,⟨Z1046,Z5044,Z1046,Z1046⟩,⟨(R u106 Z2165 106),Z5864,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2886,Z6774,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z423 1),Z3763,Z7689,(R u1 Z423 1)⟩,⟨Z1381,Z5185,Z1381,Z1381⟩,⟨(R Z2293 u100 100),Z6107,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3063 127),Z6878,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z599,(R Z4734 u84 84),Z599,Z599⟩,⟨(R u90 Z1533 90),(R Z5311 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u104 Z2491 104),Z6435,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3216,Z7006,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3393,Z7359,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),(R Z4929 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5694,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2743 113),Z6684,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3633,Z7591,(R Z270 u38 38)⟩,⟨(R u88 Z1158 88),(R Z5061 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2181 106),Z5968,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2930 49),Z6807,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3829,Z7727,(R (R Z483 u26 26) u42 42)⟩,⟨Z1412,(R (R Z5205 u84 84) u86 86),Z1412,Z1412⟩,⟨Z2343,Z6152,Z2343,Z2343⟩,⟨Z3099,Z6917,Z3099,Z3099⟩⟩,⟨⟨Z616,Z4763,Z616,Z616⟩,⟨(R Z1627 u24 24),(R Z5351 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),Z6488,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3237 63),Z7071,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,Z7422,(R u65 Z117 65)⟩,⟨(R u79 Z792 79),(R Z4951 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨(R u102 Z2791 102),Z6715,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3670,Z7631,(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R Z5084 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2219,Z6020,Z2219,Z2219⟩,⟨(R Z2987 u26 26),Z6827,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z3874,Z7760,(R u106 (R u90 Z505 90) 106)⟩,⟨Z1453,(R Z5247 u84 84),Z1453,Z1453⟩,⟨Z2377,Z6255,Z2377,Z2377⟩,⟨Z3122,Z6961,Z3122,Z3122⟩⟩,⟨⟨Z678,(R Z4793 u86 86),Z678,Z678⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5394 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6539,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3256 127),Z7114,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3521,Z7448,(R u36 Z160 36)⟩,⟨Z962,Z4998,Z962,Z962⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5832,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2841 127),Z6736,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3733,Z7655,(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5142,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u36 Z2251 36),Z6063,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u106 Z3008 106),Z6846,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4169,Z7846,(R u79 Z557 79)⟩,⟨Z1500,(R Z5288 u84 84),Z1500,Z1500⟩,⟨(R u102 Z2394 102),Z6304,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3177,Z6981,Z3177,Z3177⟩⟩,⟨⟨Z718,Z4858,Z718,Z718⟩,⟨(R Z1812 u100 100),(R Z5417 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3273 63),Z7144,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7335,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z4913,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),Z5647,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,Z6656,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3595,Z7575,(R u65 Z232 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5048,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u106 Z2169 106),Z5869,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u104 Z2897 104),Z6780,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,Z7695,(R u65 Z441 65)⟩,⟨Z1389,Z5189,Z1389,Z1389⟩,⟨Z2304,Z6124,Z2304,Z2304⟩,⟨Z3082,Z6882,Z3082,Z3082⟩⟩,⟨⟨Z603,Z4740,Z603,Z603⟩,⟨Z1542,(R Z5316 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2509 49),Z6446,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3223,Z7030,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,Z7367,(R u65 Z65 65)⟩,⟨(R u15 Z764 15),(R Z4934 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1958 102),Z5704,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2762,Z6692,Z2762,Z2762⟩⟩,⟨⟨(R u102 Z282 102),Z3641,Z7596,(R u102 Z282 102)⟩,⟨Z1167,(R Z5068 u84 84),Z1167,Z1167⟩,⟨(R u106 Z2185 106),Z5984,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2946 113),Z6814,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3842,Z7731,(R u90 Z488 90)⟩,⟨(R u90 Z1423 90),(R Z5214 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2348,Z6160,Z2348,Z2348⟩,⟨Z3107,Z6922,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4768 u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z5360 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2542 49),Z6500,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3242 63),Z7078,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,Z7429,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4963,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2004 104),Z5748,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2806,Z6720,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3686,Z7638,(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),Z5096,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2229,Z6028,Z2229,Z2229⟩,⟨(R (R Z2991 u26 26) u42 42),Z6831,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z518 15),Z3878,Z7765,(R u15 Z518 15)⟩,⟨Z1479,(R Z5255 u84 84),Z1479,Z1479⟩,⟨(R u106 Z2381 106),Z6272,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3128 63),Z6968,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,(R Z4798 u86 86),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5404 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6551,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3261 127),Z7119,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3536,Z7453,(R Z188 u84 84)⟩,⟨(R (R Z967 u81 81) u84 84),Z5007,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2096,Z5837,Z2096,Z2096⟩,⟨(R u127 Z2850 127),Z6740,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3741,Z7659,(R u88 Z391 88)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5146,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2261,Z6071,Z2261,Z2261⟩,⟨(R u63 Z3025 63),Z6852,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,(R Z4261 u86 86),Z7852,Z579⟩,⟨Z1508,(R Z5299 u84 84),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6332,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3189,Z6988,Z3189,Z3189⟩⟩,⟨⟨Z722,Z4891,Z722,Z722⟩,⟨Z1817,Z5484,Z1817,Z1817⟩,⟨(R u36 Z2653 36),Z6592,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨(R u127 Z3293 127),Z7165,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3355,Z7342,(R u65 Z28 65)⟩,⟨(R u79 Z750 79),Z4918,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1899 102),Z5652,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2712 49),Z6667,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z244,Z3614,Z7582,Z244⟩,⟨Z1084,Z5052,Z1084,Z1084⟩,⟨(R u106 Z2173 106),Z5882,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6784,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3813,Z7704,(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5193 u84 84) u86 86),Z1394,Z1394⟩,⟨Z2327,Z6132,Z2327,Z2327⟩,⟨Z3087,Z6888,Z3087,Z3087⟩⟩,⟨⟨Z608,Z4747,Z608,Z608⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5324 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6460,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3227,Z7035,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3418,Z7392,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z768 15),(R Z4939 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5726,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2776 u38 38),Z6700,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3654,Z7621,(R Z294 u86 86)⟩,⟨(R u88 Z1217 88),(R Z5072 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨(R u113 Z2955 113),Z6818,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3854,Z7738,(R u90 Z497 90)⟩,⟨Z1430,(R Z5221 u84 84),Z1430,Z1430⟩,⟨Z2364,Z6234,Z2364,Z2364⟩,⟨Z3114,Z6931,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z647 79),(R Z4778 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1647 88),(R Z5367 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2547 49),Z6519,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),Z7099,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z146,Z3467,Z7433,Z146⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z4983,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z2029,Z5752,Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6726,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3703,Z7642,(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5125,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2238,Z6039,Z2238,Z2238⟩,⟨(R u90 Z2998 90),Z6836,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z539 79),Z3882,Z7788,(R u79 Z539 79)⟩,⟨Z1490,(R Z5262 u84 84),Z1490,Z1490⟩,⟨(R u106 Z2386 106),Z6282,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3153 127),Z6972,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4836,Z695,Z695⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5409 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2621 113),Z6559,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3265 63),Z7126,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3553,Z7465,(R (R Z192 u84 84) u100 100)⟩,⟨Z980,Z5011,Z980,Z980⟩,⟨(R Z2108 u42 42),Z5856,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2860,Z6745,Z2860,Z2860⟩⟩,⟨⟨(R u104 Z397 104),Z3747,Z7680,(R u104 Z397 104)⟩,⟨(R u90 Z1337 90),Z5168,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u106 Z2272 106),Z6087,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3045 127),Z6857,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z586,(R Z4311 u86 86),Z586,Z586⟩,⟨Z1515,(R Z5303 u84 84),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6343,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,Z6992,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),Z4898,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1826 36),Z5504,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,⟨(R u127 Z3297 127),Z7296,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z7305,(R u1 Z7 1)⟩,⟨(R u15 Z736 15),Z4903,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u36 Z1834 36),Z5604,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2684,Z6615,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z201 1),Z3572,Z7482,(R u1 Z201 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z5035,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2135,Z5861,Z2135,Z2135⟩,⟨(R (R Z2883 u24 24) u40 40),Z6767,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z3760,Z7686,(R u1 Z411 1)⟩,⟨Z1369,Z5180,Z1369,Z1369⟩,⟨(R u106 Z2281 106),Z6099,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u127 Z3057 127),Z6875,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z593,Z4731,Z593,Z593⟩,⟨Z1529,(R Z5308 u84 84),Z1529,Z1529⟩,⟨Z2477,Z6416,Z2477,Z2477⟩,⟨Z3210,Z6999,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,Z7353,(R u1 Z39 1)⟩,⟨(R u79 Z757 79),(R Z4924 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5662,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2733 113),Z6676,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z261,Z3619,Z7587,Z261⟩,⟨(R Z1153 u24 24),(R (R Z5057 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2178 106),Z5959,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u49 Z2920 49),Z6791,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3826,Z7724,(R Z480 u26 26)⟩,⟨Z1403,(R (R Z5202 u84 84) u86 86),Z1403,Z1403⟩,⟨Z2340,Z6147,Z2340,Z2340⟩,⟨Z3095,Z6896,Z3095,Z3095⟩⟩,⟨⟨Z613,(R Z4752 u86 86),Z613,Z613⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5348 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6479,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),Z7066,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,Z7415,(R u1 Z104 1)⟩,⟨(R u79 Z789 79),(R Z4948 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1968 102),Z5738,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2782 102),Z6711,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3665,Z7628,(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5080 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2214,Z6012,Z2214,Z2214⟩,⟨Z2966,Z6824,Z2966,Z2966⟩⟩,⟨⟨(R u90 Z502 90),Z3863,Z7746,(R u90 Z502 90)⟩,⟨(R Z1445 u84 84),(R Z5244 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6250,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3119,Z6943,Z3119,Z3119⟩⟩,⟨⟨Z669,(R Z4783 u84 84),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5372 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6532,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3253 127),Z7107,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3510,Z7441,(R u36 Z157 36)⟩,⟨Z941,Z4990,Z941,Z941⟩,⟨(R u104 Z2065 104),Z5828,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2834 127),Z6732,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3721,Z7649,(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1321 90),Z5136,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2248,Z6056,Z2248,Z2248⟩,⟨(R u106 Z3005 106),Z6843,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4111,Z7795,(R u79 Z551 79)⟩,⟨Z1496,(R Z5267 u84 84),Z1496,Z1496⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6291,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3165 127),Z6978,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,Z4855,Z708,Z708⟩,⟨Z1782,(R Z5414 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2633 113),Z6568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3270 63),Z7135,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3322,Z7327,(R u1 Z18 1)⟩,⟨(R u79 Z743 79),Z4908,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5628,Z1871,Z1871⟩,⟨(R (R Z2697 u84 84) u100 100),Z6623,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3589,Z7568,(R u65 Z225 65)⟩,⟨Z1048,Z5045,Z1048,Z1048⟩,⟨(R u106 Z2166 106),Z5865,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u88 Z2889 88),Z6775,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3764,Z7692,(R u1 Z426 1)⟩,⟨Z1382,Z5186,Z1382,Z1382⟩,⟨Z2295,Z6108,Z2295,Z2295⟩,⟨Z3068,Z6879,Z3068,Z3068⟩⟩,⟨⟨Z600,(R Z4735 u86 86),Z600,Z600⟩,⟨Z1536,(R Z5312 u84 84),Z1536,Z1536⟩,⟨(R u104 Z2497 104),Z6436,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3218,Z7011,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3394,Z7360,(R u65 Z62 65)⟩,⟨(R u15 Z761 15),(R Z4931 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1955 102),Z5699,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2744 113),Z6687,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3635,Z7593,(R Z271 u38 38)⟩,⟨(R u88 Z1159 88),(R Z5062 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2182 106),Z5972,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2932 49),Z6808,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3830,Z7728,(R (R Z484 u26 26) u42 42)⟩,⟨Z1413,(R (R Z5206 u84 84) u86 86),Z1413,Z1413⟩,⟨Z2344,Z6155,Z2344,Z2344⟩,⟨Z3100,Z6919,Z3100,Z3100⟩⟩,⟨⟨Z617,Z4764,Z617,Z617⟩,⟨(R Z1628 u24 24),(R Z5352 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),Z6492,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),Z7072,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,Z7423,(R u65 Z118 65)⟩,⟨(R u79 Z793 79),Z4955,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1998 u40 40),Z5744,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u102 Z2793 102),Z6716,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3680,Z7632,(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),(R Z5085 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2223,Z6023,Z2223,Z2223⟩,⟨(R (R Z2988 u26 26) u42 42),Z6828,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z512,Z3875,Z7761,Z512⟩,⟨Z1470,(R Z5250 u84 84),Z1470,Z1470⟩,⟨Z2378,Z6256,Z2378,Z2378⟩,⟨Z3123,Z6965,Z3123,Z3123⟩⟩,⟨⟨Z682,(R Z4795 u86 86),Z682,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5395 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6540,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3257 127),Z7115,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3522,Z7449,(R u36 Z161 36)⟩,⟨(R (R Z964 u81 81) u84 84),Z4999,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5833,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2846 127),Z6737,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3735,Z7656,(R u88 Z385 88)⟩,⟨(R u90 Z1326 90),Z5143,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2252,Z6064,Z2252,Z2252⟩,⟨(R u90 Z3009 90),Z6847,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z562,(R (R Z4189 u84 84) u86 86),Z7847,Z562⟩,⟨Z1502,(R Z5289 u84 84),Z1502,Z1502⟩,⟨Z2401,Z6311,Z2401,Z2401⟩,⟨Z3182,Z6982,Z3182,Z3182⟩⟩,⟨⟨Z719,Z4879,Z719,Z719⟩,⟨(R Z1813 u100 100),Z5440,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,Z6584,Z2645,Z2645⟩,⟨(R u63 Z3274 63),Z7148,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7338,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4915,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),Z5648,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2701 49),Z6659,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3596,Z7576,(R u65 Z237 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5049,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u106 Z2170 106),Z5870,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u88 Z2898 88),Z6781,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,Z7696,(R u65 Z446 65)⟩,⟨Z1390,Z5190,Z1390,Z1390⟩,⟨Z2318,Z6126,Z2318,Z2318⟩,⟨Z3084,Z6883,Z3084,Z3084⟩⟩,⟨⟨Z604,Z4743,Z604,Z604⟩,⟨(R u90 Z1545 90),(R Z5319 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,Z7031,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,Z7389,(R u65 Z66 65)⟩,⟨(R u15 Z765 15),(R Z4935 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1960 102),Z5705,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2768,Z6695,Z2768,Z2768⟩⟩,⟨⟨Z284,Z3642,Z7602,Z284⟩,⟨Z1168,(R Z5069 u84 84),Z1168,Z1168⟩,⟨(R u106 Z2186 106),Z5987,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2947 113),Z6815,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3845,Z7733,(R u106 Z489 106)⟩,⟨(R u90 Z1424 90),(R Z5218 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2351,Z6163,Z2351,Z2351⟩,⟨Z3108,Z6927,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),(R Z4771 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1643 88),(R Z5361 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2543 49),Z6503,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3244 63),Z7079,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,Z7430,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4964,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2009 104),Z5749,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2808 63),Z6721,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3688,Z7639,(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),Z5116,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2235,Z6031,Z2235,Z2235⟩,⟨Z2992,Z6833,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),Z3879,Z7766,(R u15 Z519 15)⟩,⟨Z1480,(R Z5256 u84 84),Z1480,Z1480⟩,⟨(R u102 Z2382 102),Z6276,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3140 63),Z6969,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4807,Z691,Z691⟩,⟨Z1712,(R Z5405 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6552,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3262 127),Z7123,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3538,Z7458,(R Z189 u100 100)⟩,⟨(R Z969 u81 81),Z5008,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2104 u42 42),Z5853,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z2852 127),Z6742,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3742,Z7663,(R u104 Z392 104)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5147,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u36 Z2262 36),Z6079,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3030 63),Z6853,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z580,(R Z4263 u86 86),Z580,Z580⟩,⟨Z1509,(R Z5300 u84 84),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6335,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,Z6989,Z3194,Z3194⟩⟩,⟨⟨Z723,Z4892,Z723,Z723⟩,⟨(R u36 Z1820 36),Z5486,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2658,Z6595,Z2658,Z2658⟩,⟨(R u127 Z3294 127),Z7170,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3357,Z7343,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z751 79),Z4919,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1900 102),Z5655,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),Z6668,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3615,Z7583,Z247⟩,⟨Z1085,Z5053,Z1085,Z1085⟩,⟨(R u106 Z2174 106),Z5934,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6785,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3814,Z7707,(R u65 Z452 65)⟩,⟨Z1399,(R (R Z5195 u84 84) u86 86),Z1399,Z1399⟩,⟨Z2329,Z6135,Z2329,Z2329⟩,⟨Z3091,Z6889,Z3091,Z3091⟩⟩,⟨⟨Z609,Z4748,Z609,Z609⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5326 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6464,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3228,Z7053,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z88,Z3420,Z7395,Z88⟩,⟨(R u79 Z785 79),(R Z4940 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5727,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2777 u38 38),Z6703,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z300,Z3656,Z7624,Z300⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5073 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2191,Z5996,Z2191,Z2191⟩,⟨(R u113 Z2956 113),Z6819,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z498 106),Z3858,Z7739,(R u106 Z498 106)⟩,⟨(R u90 Z1432 90),(R Z5235 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6242,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3115,Z6934,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z648 79),(R Z4779 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1649 88),(R Z5368 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2549 49),Z6520,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3249 127),Z7101,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3498,Z7434,(R u36 Z148 36)⟩,⟨Z917,Z4986,Z917,Z917⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5824,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2820 63),Z6727,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z349,Z3704,Z7643,Z349⟩,⟨(R u90 Z1317 90),Z5126,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2240,Z6040,Z2240,Z2240⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6837,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u79 Z543 79),Z3883,Z7789,(R u79 Z543 79)⟩,⟨Z1491,(R Z5263 u84 84),Z1491,Z1491⟩,⟨(R u106 Z2387 106),Z6284,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3154 127),Z6973,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,Z4847,Z702,Z702⟩,⟨Z1765,(R Z5410 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z6560,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3266 63),Z7128,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3557,Z7467,(R (R Z193 u84 84) u100 100)⟩,⟨Z990,Z5030,Z990,Z990⟩,⟨(R u106 Z2110 106),Z5857,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2870,Z6746,Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3749,Z7681,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1341,Z5170,Z1341,Z1341⟩,⟨Z2274,Z6088,Z2274,Z2274⟩,⟨(R u127 Z3049 127),Z6860,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z587,Z4675,Z587,Z587⟩,⟨Z1516,(R Z5304 u84 84),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6348,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,Z6993,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),Z4899,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1827 36),Z5506,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2666 36),Z6607,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨(R u127 Z3298 127),Z7297,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35881 ok35881)
